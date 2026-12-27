use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::path::PathBuf;

use crate::ast::{
    BinaryOp, ExternalCallableKind, ModelFairness, StateCheckKind, Target, TsImportStyle, UnaryOp,
};
use crate::diagnostics::Span;
use crate::native_bridge::NativeBridgeArtifact;
use crate::project::{LocalNativeFile, ProjectConfig};
use crate::wasm_bridge::WasmModuleArtifact;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CheckedTemplateTypePart {
    Literal(String),
    Type(Type),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Text,
    TemplateLiteral(Vec<CheckedTemplateTypePart>),
    Whole,
    Decimal,
    Flag,
    Nothing,
    ClassRef,
    TypeParam(String),
    Future(Box<Type>),
    Stream(Box<Type>),
    List(Box<Type>),
    Map(Box<Type>, Box<Type>),
    Optional(Box<Type>),
    Result(Box<Type>, Box<Type>),
    Record {
        module_id: usize,
        name: String,
        type_args: Vec<Type>,
    },
    Choice {
        module_id: usize,
        name: String,
        type_args: Vec<Type>,
    },
    Class {
        module_id: usize,
        name: String,
        type_args: Vec<Type>,
    },
    External {
        module_id: usize,
        name: String,
        type_args: Vec<Type>,
    },
    /// Inferred value/type originating from a target host dependency (npm, Go module, Cargo crate).
    Host {
        target: Target,
        /// Optional resolved Go type descriptor (e.g. `"net/http::*http.ServeMux"`).
        go_type: Option<String>,
    },
    Function {
        params: Vec<Type>,
        ret: Box<Type>,
    },
    /// Internal placeholder during inference; must never survive past type checking.
    Unknown,
}

impl Type {
    pub fn is_valid_map_key(&self) -> bool {
        matches!(
            self,
            Type::Text | Type::TemplateLiteral(_) | Type::Whole | Type::Flag
        )
    }

    pub fn is_copy_in_rust(&self) -> bool {
        matches!(self, Type::Whole | Type::Decimal | Type::Flag | Type::Nothing)
    }

    pub fn is_printable_scalar(&self) -> bool {
        matches!(
            self,
            Type::Text
                | Type::TemplateLiteral(_)
                | Type::Whole
                | Type::Decimal
                | Type::Flag
                | Type::Host { .. }
        )
    }

    pub fn contains_unknown(&self) -> bool {
        match self {
            Type::Unknown => true,
            Type::List(t) | Type::Optional(t) | Type::Future(t) | Type::Stream(t) => {
                t.contains_unknown()
            }
            Type::Map(k, v) | Type::Result(k, v) => k.contains_unknown() || v.contains_unknown(),
            Type::Record { type_args, .. }
            | Type::Choice { type_args, .. }
            | Type::Class { type_args, .. }
            | Type::External { type_args, .. } => type_args.iter().any(Type::contains_unknown),
            Type::TemplateLiteral(parts) => parts.iter().any(|p| match p {
                CheckedTemplateTypePart::Literal(_) => false,
                CheckedTemplateTypePart::Type(t) => t.contains_unknown(),
            }),
            Type::Function { params, ret } => {
                params.iter().any(Type::contains_unknown) || ret.contains_unknown()
            }
            _ => false,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Text => write!(f, "Text"),
            Type::TemplateLiteral(parts) => {
                write!(f, "text like \"")?;
                for p in parts {
                    match p {
                        CheckedTemplateTypePart::Literal(s) => write!(f, "{}", s)?,
                        CheckedTemplateTypePart::Type(t) => write!(f, "{{{}}}", t)?,
                    }
                }
                write!(f, "\"")
            }
            Type::Whole => write!(f, "Integer"),
            Type::Decimal => write!(f, "Float"),
            Type::Flag => write!(f, "Boolean"),
            Type::Nothing => write!(f, "Nothing"),
            Type::ClassRef => write!(f, "ClassRef"),
            Type::TypeParam(name) => write!(f, "{}", name),
            Type::Future(t) => write!(f, "Future of {}", t),
            Type::Stream(t) => write!(f, "Stream of {}", t),
            Type::List(t) => write!(f, "List of {}", t),
            Type::Map(k, v) => write!(f, "Map of {} to {}", k, v),
            Type::Optional(t) => write!(f, "optional {}", t),
            Type::Result(ok, err) => write!(f, "{} or error {}", ok, err),
            Type::Record { name, type_args, .. }
            | Type::Choice { name, type_args, .. }
            | Type::Class { name, type_args, .. }
            | Type::External { name, type_args, .. } => {
                let display_name = name.replace('_', " ");
                if type_args.is_empty() {
                    write!(f, "{}", display_name)
                } else if type_args.len() == 1 {
                    write!(f, "{} of {}", display_name, type_args[0])
                } else {
                    let args = type_args
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ");
                    write!(f, "{} of ({})", display_name, args)
                }
            }
            Type::Host { target, go_type } => {
                if let Some(gt) = go_type {
                    write!(f, "Host({}:{})", target.as_str(), gt)
                } else {
                    write!(f, "Host({})", target.as_str())
                }
            }
            Type::Function { params, ret } => {
                let ps = params
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "function({}) returns {}", ps, ret)
            }
            Type::Unknown => write!(f, "<unknown>"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct CheckedProgram {
    pub config: ProjectConfig,
    pub modules: Vec<CheckedModule>,
    pub entry_module_index: usize,
    pub local_native_files: Vec<LocalNativeFile>,
}

impl CheckedProgram {
    pub fn has_main(&self) -> bool {
        self.modules[self.entry_module_index]
            .functions
            .iter()
            .any(|f| f.name == "main")
    }

    pub fn has_wasm_modules(&self) -> bool {
        self.modules.iter().any(|m| m.wasm_artifact.is_some())
    }

    pub fn has_native_bridges(&self) -> bool {
        self.modules.iter().any(|m| m.native_bridge.is_some())
    }

    pub fn has_node_builtins(&self) -> bool {
        self.modules.iter().any(|m| m.node_builtin.is_some())
    }

    pub fn record_def(&self, module_id: usize, name: &str) -> Option<&CheckedRecord> {
        self.modules
            .get(module_id)?
            .records
            .iter()
            .find(|r| r.name == name)
    }

    pub fn choice_def(&self, module_id: usize, name: &str) -> Option<&CheckedChoice> {
        self.modules
            .get(module_id)?
            .choices
            .iter()
            .find(|c| c.name == name)
    }

    pub fn class_def(&self, module_id: usize, name: &str) -> Option<&CheckedClass> {
        self.modules
            .get(module_id)?
            .classes
            .iter()
            .find(|c| c.name == name)
    }

    pub fn capability_def(&self, module_id: usize, name: &str) -> Option<&CheckedCapability> {
        self.modules
            .get(module_id)?
            .capabilities
            .iter()
            .find(|c| c.name == name)
    }

    pub fn external_type_def(&self, module_id: usize, name: &str) -> Option<&CheckedExternalType> {
        self.modules.get(module_id)?.external_types.get(name)
    }

    pub fn external_callable_def(
        &self,
        module_id: usize,
        name: &str,
    ) -> Option<&CheckedExternalCallable> {
        self.modules.get(module_id)?.external_callables.get(name)
    }
}

#[derive(Debug, Clone)]
pub struct CheckedModule {
    pub id: usize,
    pub name: String,
    pub source_path: PathBuf,
    /// True when this module was auto-transpiled from a `.ts`, `.go`, or `.rs` source file/package.
    pub is_transpiled_source: bool,
    /// Present when this opted-in package fell back to real-compiler WebAssembly compilation.
    pub wasm_artifact: Option<WasmModuleArtifact>,
    /// Present when this opted-in package fell back to a persistent native-runtime bridge.
    pub native_bridge: Option<NativeBridgeArtifact>,
    /// Present when this is a virtual portable Node.js built-in module (e.g. `"node:path"`, `"node:fs"`).
    pub node_builtin: Option<String>,
    pub local_imports: Vec<CheckedLocalImport>,
    pub external_packages: Vec<CheckedExternalPackage>,
    /// Maps normalized native specifier (e.g. `"./helper.js"`) -> original canonical source path on disk.
    pub in_place_native_paths: HashMap<String, PathBuf>,
    pub inferred_imports: Vec<CheckedInferredImport>,
    pub external_types: BTreeMap<String, CheckedExternalType>,
    pub external_decorators: BTreeMap<String, CheckedExternalDecorator>,
    pub external_callables: BTreeMap<String, CheckedExternalCallable>,
    pub type_aliases: Vec<CheckedTypeAlias>,
    pub records: Vec<CheckedRecord>,
    pub choices: Vec<CheckedChoice>,
    pub classes: Vec<CheckedClass>,
    pub capabilities: Vec<CheckedCapability>,
    pub models: Vec<CheckedModel>,
    pub properties: Vec<CheckedProperty>,
    pub tests: Vec<CheckedTest>,
    pub functions: Vec<CheckedFunction>,
}

#[derive(Debug, Clone)]
pub struct CheckedInferredImport {
    pub target: Target,
    pub package: String,
    pub local_name: String,
    pub original_name: Option<String>,
    pub is_default: bool,
    pub is_namespace: bool,
    pub type_only: bool,
}

#[derive(Debug, Clone)]
pub struct CheckedLocalImport {
    pub source_module_id: usize,
    pub source_module_name: String,
    pub symbol_name: String,
    pub local_name: String,
    pub kind: ImportedSymbolKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportedSymbolKind {
    Record,
    Choice,
    Class,
    Capability,
    Function,
    TypeAlias,
}

#[derive(Debug, Clone)]
pub struct CheckedExternalPackage {
    pub target: Target,
    pub package: String,
    pub is_local_native: bool,
    pub go_module: Option<String>,
    pub version: Option<String>,
    pub ts_types_package: Option<(String, String)>,
    pub side_effect: bool,
    pub features: Vec<String>,
    pub ts_namespace: Option<String>,
    pub rust_traits: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct CheckedExternalDecorator {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub target_packages: HashMap<Target, (String, String)>, // Target -> (package, target_symbol)
}

#[derive(Debug, Clone)]
pub struct CheckedExternalTypeSpec {
    pub package: String,
    pub target_type: String,
    pub global: bool,
}

#[derive(Debug, Clone)]
pub struct CheckedExternalType {
    pub name: String,
    pub target_types: HashMap<Target, CheckedExternalTypeSpec>,
}

#[derive(Debug, Clone)]
pub struct CheckedExternalCallable {
    pub name: String,
    pub is_async: bool,
    pub params: Vec<(String, Type)>,
    pub return_type: Type,
    pub bindings: HashMap<Target, ExternalTargetBinding>,
}

#[derive(Debug, Clone)]
pub struct ExternalTargetBinding {
    pub package: String,
    pub ts_namespace: Option<String>,
    pub kind: ExternalCallableKind,
    pub target_symbol: String,
    pub ts_import_style: TsImportStyle,
    pub self_param_index: usize,
    pub borrowed_params: Vec<bool>,
    pub param_casts: Vec<Option<String>>,
    pub fallible_text: bool,
    pub raw_return_type: Type,
}

#[derive(Debug, Clone)]
pub struct CheckedRefinement {
    pub type_name: String,
    pub binder: String,
    pub predicate: CheckedExpr,
    /// Optional closed integer interval `[lo, hi]` inferred statically from the refinement
    /// (e.g. `value is between 1 and 12` -> `Some((1, 12))`) for refinement-aware exhaustiveness.
    pub int_bounds: Option<(i64, i64)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedContract {
    pub label: Option<String>,
    pub expr: CheckedExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedTypeAlias {
    pub public: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub target: Type,
    pub refinement: Option<CheckedRefinement>,
}

/// Exact C ABI type descriptor for `IrInst::CCall` and `IrInst::CCallbackPtr`.
/// Shared single source of truth across Linux x86_64, Linux/macOS ARM64, Windows PE32+, and Wasm.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CAbiType {
    Void,
    Int,
    Int32,
    Float,
    Bool,
    Str,
    Ptr,
    Struct(Vec<CAbiType>),
    Callback {
        params: Vec<CAbiType>,
        ret: Box<CAbiType>,
    },
}

#[derive(Debug, Clone)]
pub struct CheckedRecord {
    pub public: bool,
    pub is_linear: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<(String, Type)>,
    pub c_field_abi: Option<Vec<CAbiType>>,
    pub invariants: Vec<CheckedContract>,
}

#[derive(Debug, Clone)]
pub struct CheckedChoice {
    pub public: bool,
    pub is_linear: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub variants: Vec<CheckedVariant>,
}

#[derive(Debug, Clone)]
pub struct CheckedVariant {
    pub name: String,
    pub fields: Vec<(String, Type)>,
}

#[derive(Debug, Clone)]
pub struct CheckedDecoratorCall {
    pub name: String,
    pub args: Vec<CheckedExpr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedClass {
    pub public: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub decorators: Vec<CheckedDecoratorCall>,
    pub injected_fields: Vec<CheckedClassField>,
    pub methods: Vec<CheckedClassMethod>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedClassField {
    pub name: String,
    pub ty: Type,
    pub decorators: Vec<CheckedDecoratorCall>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedClassMethod {
    pub public: bool,
    pub is_async: bool,
    pub is_generator: bool,
    pub name: String,
    pub params: Vec<CheckedParam>,
    pub return_type: Type,
    pub decorators: Vec<CheckedDecoratorCall>,
    pub body: Vec<CheckedStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedParam {
    pub name: String,
    pub ty: Type,
    pub decorators: Vec<CheckedDecoratorCall>,
}

#[derive(Debug, Clone)]
pub struct CheckedFunction {
    pub public: bool,
    pub is_pure: bool,
    pub is_async: bool,
    pub is_generator: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<(String, Type)>,
    pub param_refinements: Vec<Option<CheckedRefinement>>,
    pub return_type: Type,
    pub return_refinement: Option<CheckedRefinement>,
    pub inferred_return_type: bool,
    pub uses: Vec<String>,
    /// Declared typed capabilities in `uses` that carry runtime handler methods: `(name, module_id)`.
    pub runtime_caps: Vec<(String, usize)>,
    pub requires: Vec<CheckedContract>,
    pub ensures: Vec<CheckedContract>,
    pub decreases: Option<CheckedExpr>,
    pub budget: Option<crate::ast::BudgetClause>,
    pub body: CheckedFunctionBody,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedCapability {
    pub public: bool,
    pub name: String,
    pub methods: Vec<CheckedCapabilityMethod>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedCapabilityMethod {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub return_type: Type,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedCapabilityHandlerMethod {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub return_type: Type,
    pub body: Vec<CheckedStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedProvideBinding {
    pub capability: String,
    pub module_id: Option<usize>,
    pub handlers: Vec<CheckedCapabilityHandlerMethod>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedModel {
    pub public: bool,
    pub name: String,
    pub state_fields: Vec<CheckedModelStateField>,
    pub symmetry_groups: Vec<Vec<String>>,
    pub properties: Vec<CheckedModelProperty>,
    pub transitions: Vec<CheckedModelTransition>,
    pub fairness: ModelFairness,
    pub max_states: Option<usize>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedModelStateField {
    pub name: String,
    pub ty: Type,
    pub initial: CheckedExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum CheckedModelPropertyKind {
    Always(CheckedExpr),
    Eventually(CheckedExpr),
    AlwaysEventually(CheckedExpr),
    LeadsTo {
        trigger: CheckedExpr,
        target: CheckedExpr,
    },
    NoDeadlock,
}

#[derive(Debug, Clone)]
pub struct CheckedModelProperty {
    pub name: String,
    pub kind: CheckedModelPropertyKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedModelTransition {
    pub name: String,
    pub guard: Option<CheckedExpr>,
    pub body: Vec<CheckedStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedProperty {
    pub name: String,
    pub params: Vec<CheckedPropertyParam>,
    pub trials: Option<usize>,
    pub seed: Option<u64>,
    pub body: Vec<CheckedStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedPropertyParam {
    pub name: String,
    pub ty: Type,
    pub refinement: Option<CheckedRefinement>,
    pub range: Option<(i64, i64, bool)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CheckedTest {
    pub name: String,
    pub skip: bool,
    pub tags: Vec<String>,
    pub body: Vec<CheckedStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum CheckedFunctionBody {
    Portable(Vec<CheckedStmt>),
    TargetSpecific(HashMap<Target, Vec<CheckedStmt>>),
}

#[derive(Debug, Clone)]
pub struct CheckedStmt {
    pub kind: CheckedStmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum CheckedStmtKind {
    Let {
        name: String,
        mutable: bool,
        ty: Type,
        value: CheckedExpr,
    },
    LetMatch {
        name: String,
        mutable: bool,
        ty: Type,
        match_stmt: Box<CheckedStmt>,
    },
    LetOrReturn {
        name: String,
        mutable: bool,
        ty: Type,
        expr: CheckedExpr,
        fallback: CheckedExpr,
        is_option: bool,
    },
    TargetBlock(HashMap<Target, Vec<CheckedStmt>>),
    Set {
        name: String,
        value: CheckedExpr,
    },
    Append {
        value: CheckedExpr,
        target: String,
        elem_ty: Type,
    },
    Put {
        value: CheckedExpr,
        key: CheckedExpr,
        target: String,
        key_ty: Type,
        val_ty: Type,
        is_list: bool,
    },
    Remove {
        key: CheckedExpr,
        target: String,
        key_ty: Type,
    },
    If {
        condition: CheckedExpr,
        then_stmts: Vec<CheckedStmt>,
        else_stmts: Option<Vec<CheckedStmt>>,
    },
    ForEachList {
        var: String,
        elem_ty: Type,
        list: CheckedExpr,
        invariants: Vec<CheckedContract>,
        body: Vec<CheckedStmt>,
    },
    ForEachMap {
        key_var: String,
        val_var: String,
        key_ty: Type,
        val_ty: Type,
        map: CheckedExpr,
        body: Vec<CheckedStmt>,
    },
    ForRange {
        var: String,
        start: CheckedExpr,
        end: CheckedExpr,
        inclusive: bool,
        invariants: Vec<CheckedContract>,
        body: Vec<CheckedStmt>,
    },
    ForEachAwait {
        var: String,
        item_ty: Type,
        stream: CheckedExpr,
        body: Vec<CheckedStmt>,
    },
    While {
        condition: CheckedExpr,
        invariants: Vec<CheckedContract>,
        decreases: Option<CheckedExpr>,
        body: Vec<CheckedStmt>,
    },
    Match {
        subject: CheckedExpr,
        arms: Vec<CheckedMatchArm>,
    },
    Return(Option<CheckedExpr>),
    Throw(CheckedExpr),
    Yield(CheckedExpr),
    YieldAll(CheckedExpr),
    Stop,
    Skip,
    Always(CheckedExpr),
    Prove(CheckedExpr),
    Provide {
        capabilities: Vec<String>,
        bindings: Vec<CheckedProvideBinding>,
        body: Vec<CheckedStmt>,
    },
    Together(Vec<(String, CheckedExpr)>),
    Race {
        name: String,
        mutable: bool,
        ty: Type,
        branches: Vec<(Option<String>, CheckedExpr)>,
    },
    Discard(CheckedExpr),
    Consume(CheckedExpr),
    Expr(CheckedExpr),
}

#[derive(Debug, Clone)]
pub struct CheckedMatchArm {
    pub pattern: CheckedPattern,
    pub guard: Option<CheckedExpr>,
    pub body: Vec<CheckedStmt>,
}

#[derive(Debug, Clone)]
pub enum CheckedPattern {
    Wildcard,
    Bind {
        name: String,
        ty: Type,
    },
    IntLit(i64),
    DecimalLit(f64),
    BoolLit(bool),
    StringLit(String),
    Ok(Box<CheckedPattern>),
    Error(Box<CheckedPattern>),
    Some(Box<CheckedPattern>),
    None,
    Variant {
        module_id: usize,
        choice_name: String,
        variant_name: String,
        fields: Vec<(String, Type, CheckedPattern)>,
    },
    Record {
        module_id: usize,
        record_name: String,
        fields: Vec<(String, Type, CheckedPattern)>,
    },
    List {
        elem_ty: Type,
        elements: Vec<CheckedPattern>,
        rest: Option<String>,
    },
    Or(Vec<CheckedPattern>),
}

#[derive(Debug, Clone)]
pub struct CheckedExpr {
    pub kind: CheckedExprKind,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum CheckedExprKind {
    IntLit(i64),
    DecimalLit(f64),
    BoolLit(bool),
    StringLit(String),
    InterpolatedString(Vec<CheckedStringPart>),
    LocalVar(String),
    SelfField(String),
    ClassRef {
        module_id: usize,
        name: String,
    },
    ClassMethodCall {
        receiver: Box<CheckedExpr>,
        class_module_id: usize,
        class_name: String,
        method_name: String,
        args: Vec<CheckedExpr>,
    },
    Await(Box<CheckedExpr>),
    FuncRef {
        module_id: usize,
        name: String,
    },
    ExternalFuncRef {
        module_id: usize,
        name: String,
    },
    NoneLit,
    ListLit(Vec<CheckedExpr>),
    MapLit(Vec<(CheckedExpr, CheckedExpr)>),
    ObjectLit(Vec<(String, CheckedExpr)>),
    TargetCast {
        expr: Box<CheckedExpr>,
        target_type: String,
    },
    HostSymbol {
        target: Target,
        package: String,
        local_name: String,
        original_name: Option<String>,
        is_namespace: bool,
    },
    HostMember {
        target_expr: Box<CheckedExpr>,
        member: String,
        host_target: Target,
    },
    HostCall {
        callee: Box<CheckedExpr>,
        args: Vec<CheckedExpr>,
        host_target: Target,
        go_int_casts: Vec<bool>,
        go_returns_error: bool,
        go_wrap_int64: bool,
    },
    HostNew {
        callee: Box<CheckedExpr>,
        args: Vec<CheckedExpr>,
        host_target: Target,
    },
    RecordLit {
        module_id: usize,
        name: String,
        fields: Vec<(String, CheckedExpr)>,
    },
    RecordUpdate {
        module_id: usize,
        name: String,
        base: Box<CheckedExpr>,
        updates: Vec<(String, CheckedExpr)>,
    },
    ChoiceUnit {
        module_id: usize,
        choice_name: String,
        variant_name: String,
    },
    ChoiceConstruct {
        module_id: usize,
        choice_name: String,
        variant_name: String,
        args: Vec<(String, CheckedExpr)>,
    },
    FieldAccess {
        target: Box<CheckedExpr>,
        field: String,
    },
    Call {
        callee: CallTarget,
        args: Vec<CheckedExpr>,
    },
    CapabilityCall {
        capability: String,
        module_id: usize,
        method: String,
        args: Vec<CheckedExpr>,
    },
    Combinator {
        receiver: Box<CheckedExpr>,
        kind: CombinatorKind,
        arg: Box<CheckedExpr>,
    },
    Lambda {
        params: Vec<(String, Type)>,
        ret_ty: Type,
        captures: Vec<(String, Type)>,
        body: CheckedLambdaBody,
    },
    Unary {
        op: UnaryOp,
        expr: Box<CheckedExpr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<CheckedExpr>,
        right: Box<CheckedExpr>,
    },
    Between {
        value: Box<CheckedExpr>,
        low: Box<CheckedExpr>,
        high: Box<CheckedExpr>,
        negated: bool,
    },
    StateCheck {
        expr: Box<CheckedExpr>,
        check: StateCheckKind,
    },
    OrFail {
        expr: Box<CheckedExpr>,
        ok_ty: Type,
        err_ty: Type,
        enclosing_ok_ty: Type,
        in_generator: bool,
    },
    OrDefault {
        expr: Box<CheckedExpr>,
        fallback: Box<CheckedExpr>,
        is_result: bool,
    },
    LengthOf(Box<CheckedExpr>),
    Retry {
        call: Box<CheckedExpr>,
        policy: crate::ast::RetryPolicy<(u32, Box<CheckedExpr>)>,
    },
    Batch {
        item: String,
        list: Box<CheckedExpr>,
        limit: u32,
        call: Box<CheckedExpr>,
    },
    Rows {
        list: Box<CheckedExpr>,
        filters: Vec<CheckedExpr>,
        order: Option<(String, bool)>,
        take: Option<Box<CheckedExpr>>,
    },
    Distinct(Box<CheckedExpr>),
    OptionalField {
        target: Box<CheckedExpr>,
        field: String,
        flatten: bool,
    },
    Clamp {
        value: Box<CheckedExpr>,
        low: Box<CheckedExpr>,
        high: Box<CheckedExpr>,
    },
    Round(Box<CheckedExpr>),
    Percent {
        value: Box<CheckedExpr>,
        rate: Box<CheckedExpr>,
        subtract: bool,
    },
    LastOf(Box<CheckedExpr>),
    FilterList {
        item_var: String,
        item_ty: Type,
        list: Box<CheckedExpr>,
        predicate: Box<CheckedExpr>,
    },
    MapList {
        item_var: String,
        item_ty: Type,
        list: Box<CheckedExpr>,
        transform: Box<CheckedExpr>,
        out_ty: Type,
    },
    SumOf {
        list: Box<CheckedExpr>,
        is_float: bool,
        associative: bool,
    },
    JoinText {
        list: Box<CheckedExpr>,
        sep: Box<CheckedExpr>,
    },
    ItemAt {
        index: Box<CheckedExpr>,
        list: Box<CheckedExpr>,
    },
    ValueAt {
        key: Box<CheckedExpr>,
        map: Box<CheckedExpr>,
    },
    IfExpr {
        condition: Box<CheckedExpr>,
        then_expr: Box<CheckedExpr>,
        else_expr: Box<CheckedExpr>,
    },
    IfNarrow {
        subject: Box<CheckedExpr>,
        binding: String,
        is_result: bool,
        guard: Option<Box<CheckedExpr>>,
        then_expr: Box<CheckedExpr>,
        else_expr: Box<CheckedExpr>,
    },
    Handle {
        capabilities: Vec<String>,
        bindings: Vec<CheckedProvideBinding>,
        body: Vec<CheckedStmt>,
    },
    Resume(Box<CheckedExpr>),
}

#[derive(Debug, Clone)]
pub enum CheckedStringPart {
    Literal(String),
    Expr(CheckedExpr),
}

#[derive(Debug, Clone)]
pub enum CallTarget {
    ModuleFunc { module_id: usize, name: String },
    External { module_id: usize, name: String },
    CExtern {
        library: String,
        symbol: String,
        param_types: Vec<Type>,
        return_type: Type,
        c_param_types: Vec<CAbiType>,
        c_return_type: CAbiType,
        variadic_fixed: Option<usize>,
    },
    Builtin(BuiltinFunc),
    Indirect(Box<CheckedExpr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinFunc {
    Print,
    ReadFile,
    WriteFile,
    ClockMs,
    ServeHttpOnce,
    ToText,
    JsonEscape,
    SqlEscape,
    ParseWhole,
    ParseDecimal,
    SafeDivide,
    Contains,
    KeysOf,
    Combine,
    Ok,
    Error,
    Some,
    CReadI64,
    CWriteI64,
    CReadF64,
    CWriteF64,
    CReadU8,
    CWriteU8,
    CReadCStr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CombinatorKind {
    ResultMap,
    ResultAndThen,
    ResultMapError,
    ResultOrElse,
    ResultUnwrapOr,
    OptionMap,
    OptionAndThen,
    OptionUnwrapOr,
    OptionOkOr,
}

#[derive(Debug, Clone)]
pub enum CheckedLambdaBody {
    Expr(Box<CheckedExpr>),
    Block(Vec<CheckedStmt>),
}
