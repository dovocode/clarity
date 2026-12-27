use crate::diagnostics::{FileId, Span};

#[derive(Debug, Clone, Copy, Default)]
pub struct RetryPolicy<Deadline = u32> {
    pub retries: u32,
    pub wait_ms: u32,
    pub timeout: Option<Deadline>,
}

pub const QUERY_ROW: &str = "$queryRow";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Target {
    TypeScript,
    Go,
    Rust,
}

impl Target {
    pub fn as_str(self) -> &'static str {
        match self {
            Target::TypeScript => "typescript",
            Target::Go => "go",
            Target::Rust => "rust",
        }
    }

    pub fn parse_name(s: &str) -> Option<Self> {
        match s {
            "typescript" | "ts" => Some(Target::TypeScript),
            "go" | "golang" => Some(Target::Go),
            "rust" | "rs" => Some(Target::Rust),
            _ => None,
        }
    }

    pub fn all() -> [Target; 3] {
        [Target::TypeScript, Target::Go, Target::Rust]
    }
}

/// Returns true when a package/import specifier points to a local filesystem path
/// (`./...`, `../...`, or `/...`) rather than a registry or stdlib package name.
pub fn is_local_native_path(path: &str) -> bool {
    path.starts_with("./") || path.starts_with("../") || path.starts_with('/')
}

/// Infers a native host target from a source file extension (`.ts`, `.tsx`, `.mts`, `.cts`,
/// `.js`, `.mjs`, `.cjs`, `.go`, `.rs`). Returns `None` for `.clarity` or extensionless paths.
pub fn infer_target_from_file_ext(path: &str) -> Option<Target> {
    let (_, ext) = path.rsplit_once('.')?;
    // Guard against dots only in directory segments like `../foo` or `./v1.0/bar`
    if ext.contains('/') || ext.contains('\\') {
        return None;
    }
    match ext.to_ascii_lowercase().as_str() {
        "ts" | "tsx" | "mts" | "cts" | "js" | "mjs" | "cjs" => Some(Target::TypeScript),
        "go" => Some(Target::Go),
        "rs" => Some(Target::Rust),
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub struct Module {
    pub file: FileId,
    pub name: String,
    pub name_span: Span,
    pub imports: Vec<ImportDecl>,
    pub externals: Vec<ExternalPackageDecl>,
    pub c_externs: Vec<CExternDecl>,
    pub aliases: Vec<TypeAliasDecl>,
    pub records: Vec<RecordDecl>,
    pub choices: Vec<ChoiceDecl>,
    pub classes: Vec<ClassDecl>,
    pub capabilities: Vec<CapabilityDecl>,
    pub models: Vec<ModelDecl>,
    pub properties: Vec<PropertyDecl>,
    pub tests: Vec<TestDecl>,
    pub functions: Vec<FunctionDecl>,
}

/// First-class typed capability declaration (effect interface):
/// ```clarity
/// public capability Audit {
///     function record(entry: Text) returns Boolean
/// }
/// ```
#[derive(Debug, Clone)]
pub struct CapabilityDecl {
    pub public: bool,
    pub name: String,
    pub derives: Vec<String>,
    pub methods: Vec<CapabilityMethodDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CapabilityMethodDecl {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub return_type: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CapabilityHandlerMethod {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub return_type: Option<TypeExpr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ProvideBinding {
    pub capability: String,
    pub handlers: Vec<CapabilityHandlerMethod>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CExternDecl {
    pub library: String,
    pub records: Vec<RecordDecl>,
    pub functions: Vec<CExternFn>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CExternFn {
    pub name: String,
    pub symbol: String,
    pub params: Vec<ParamDecl>,
    pub is_variadic: bool,
    pub return_type: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ImportDecl {
    pub path: String,
    pub items: Vec<ImportedItem>,
    /// True when written as `transpile from ...` to cross-transpile source-available
    /// TS/Go/Rust files or packages through Clarity into any target.
    pub transpile: bool,
    /// True when written as `transpile wasm from ...` to opt this specific import into
    /// WebAssembly fallback if native source-to-source transpiling fails.
    pub allow_wasm: bool,
    /// True when written as `transpile native from ...` to opt this specific import into
    /// a persistent native-runtime bridge (supports C/C++ addons, CGO, OS, network, DB, full runtimes).
    pub allow_native: bool,
    /// Optional explicit source language for `transpile [wasm|native] from typescript|go|rust "..."`.
    pub source_target: Option<Target>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ImportedItem {
    pub name: String,
    pub alias: Option<String>,
    pub type_only: bool,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExternalImportKind {
    Explicit,
    DependencyOnly,
    Namespace { alias: String, is_default: bool },
    InferredNamed(Vec<InferredImportItem>),
}

#[derive(Debug, Clone)]
pub struct InferredImportItem {
    pub name: String,
    pub alias: Option<String>,
    pub type_only: bool,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ExternalPackageDecl {
    pub target: Target,
    pub package: String,
    pub go_module: Option<String>,
    pub version: Option<String>,
    pub ts_types_package: Option<(String, String)>,
    pub side_effect: bool,
    pub import_kind: ExternalImportKind,
    pub features: Vec<String>,
    pub ts_namespace: Option<String>,
    pub rust_traits: Vec<String>,
    pub items: Vec<ExternalItem>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TsImportStyle {
    Named,
    Default,
    Namespace,
}

#[derive(Debug, Clone)]
pub enum ExternalItem {
    Type {
        name: String,
        target_type: String,
        global: bool,
        span: Span,
    },
    Decorator {
        name: String,
        params: Vec<ExternalParam>,
        target_symbol: String,
        span: Span,
    },
    Callable {
        kind: ExternalCallableKind,
        is_async: bool,
        name: String,
        phrase_slots: Vec<Vec<String>>,
        params: Vec<ExternalParam>,
        return_type: TypeExpr,
        fallible_text: bool,
        target_symbol: String,
        ts_import_style: TsImportStyle,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalCallableKind {
    Function,
    Constructor,
    Method,
    Property,
}

#[derive(Debug, Clone)]
pub struct ExternalParam {
    pub name: String,
    pub ty: TypeExpr,
    pub borrowed: bool,
    pub target_cast: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct RefinementClause {
    pub binder: String,
    pub predicate: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ContractClause {
    pub label: Option<String>,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct BudgetClause {
    pub max_allocs: Option<u64>,
    pub max_steps: Option<u64>,
    pub max_stack: Option<u64>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypeAliasDecl {
    pub public: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub target: TypeExpr,
    pub refinement: Option<RefinementClause>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct RecordDecl {
    pub public: bool,
    pub is_linear: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub derives: Vec<String>,
    pub fields: Vec<FieldDecl>,
    pub invariants: Vec<ContractClause>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FieldDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ChoiceDecl {
    pub public: bool,
    pub is_linear: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct VariantDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CallArg {
    pub name: Option<(String, Span)>,
    pub value: Expr,
    pub span: Span,
}

impl CallArg {
    pub fn positional(value: Expr) -> Self {
        let span = value.span;
        Self {
            name: None,
            value,
            span,
        }
    }
}

#[derive(Debug, Clone)]
pub struct DecoratorCall {
    pub name: String,
    pub args: Vec<CallArg>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ClassDecl {
    pub public: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub decorators: Vec<DecoratorCall>,
    pub injected_fields: Vec<ClassInjectedField>,
    pub methods: Vec<ClassMethodDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ClassInjectedField {
    pub name: String,
    pub ty: TypeExpr,
    pub decorators: Vec<DecoratorCall>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ClassMethodDecl {
    pub public: bool,
    pub is_async: bool,
    pub is_generator: bool,
    pub name: String,
    pub phrase_slots: Vec<Vec<String>>,
    pub params: Vec<ParamDecl>,
    pub return_type: TypeExpr,
    pub decorators: Vec<DecoratorCall>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FunctionDecl {
    pub retryable: bool,
    pub is_pure: bool,
    pub public: bool,
    pub is_async: bool,
    pub is_generator: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub phrase_slots: Vec<Vec<String>>,
    pub params: Vec<ParamDecl>,
    pub return_type: Option<TypeExpr>,
    pub uses: Vec<(String, Span)>,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
    pub decreases: Option<Expr>,
    pub budget: Option<BudgetClause>,
    pub body: FunctionBody,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModelFairness {
    None,
    Weak,
    Strong,
}

#[derive(Debug, Clone)]
pub struct ModelDecl {
    pub public: bool,
    pub name: String,
    pub state_fields: Vec<ModelStateField>,
    pub symmetry_groups: Vec<Vec<(String, Span)>>,
    pub properties: Vec<ModelPropertyDecl>,
    pub transitions: Vec<ModelTransitionDecl>,
    pub fairness: ModelFairness,
    pub max_states: Option<usize>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ModelStateField {
    pub name: String,
    pub ty: TypeExpr,
    pub initial: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ModelPropertyKind {
    Always(Expr),
    Eventually(Expr),
    AlwaysEventually(Expr),
    LeadsTo { trigger: Expr, target: Expr },
    NoDeadlock,
}

#[derive(Debug, Clone)]
pub struct ModelPropertyDecl {
    pub name: Option<String>,
    pub kind: ModelPropertyKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ModelTransitionDecl {
    pub name: String,
    pub guard: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct PropertyDecl {
    pub name: String,
    pub params: Vec<PropertyParamDecl>,
    pub trials: Option<usize>,
    pub seed: Option<u64>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct PropertyParamDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub range: Option<(Expr, Expr, bool)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TestDecl {
    pub name: String,
    pub skip: bool,
    pub tags: Vec<String>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum FunctionBody {
    Portable(Block),
    TargetSpecific(Vec<TargetBlock>),
}

#[derive(Debug, Clone)]
pub struct TargetBlock {
    pub target: Target,
    pub block: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TargetMatchArm {
    pub targets: Vec<Target>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ParamDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub decorators: Vec<DecoratorCall>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum TemplateTypePart {
    Literal(String),
    Type(TypeExpr),
}

#[derive(Debug, Clone)]
pub enum TypeExprKind {
    Named(String),
    Generic {
        name: String,
        args: Vec<TypeExpr>,
    },
    TemplateLiteral(Vec<TemplateTypePart>),
    List(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Optional(Box<TypeExpr>),
    Result(Box<TypeExpr>, Box<TypeExpr>),
    Stream(Box<TypeExpr>),
    Function {
        params: Vec<TypeExpr>,
        ret: Box<TypeExpr>,
    },
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    Let {
        name: String,
        mutable: bool,
        ty: Option<TypeExpr>,
        value: Expr,
    },
    LetMatch {
        name: String,
        mutable: bool,
        ty: Option<TypeExpr>,
        subject: Expr,
        arms: Vec<MatchArm>,
    },
    LetOrReturn {
        name: String,
        mutable: bool,
        ty: Option<TypeExpr>,
        value: Expr,
        fallback: Expr,
    },
    Always(Expr),
    Prove(Expr),
    Provide {
        bindings: Vec<ProvideBinding>,
        body: Block,
    },
    Together(Vec<(String, Expr)>),
    Race {
        name: String,
        mutable: bool,
        ty: Option<TypeExpr>,
        branches: Vec<(Option<String>, Expr)>,
    },
    Discard(Expr),
    Consume(Expr),
    Set {
        name: String,
        value: Expr,
    },
    Append {
        value: Expr,
        target: String,
    },
    Put {
        value: Expr,
        key: Expr,
        target: String,
    },
    Remove {
        key: Expr,
        target: String,
    },
    If {
        condition: Expr,
        then_block: Block,
        else_branch: Option<ElseBranch>,
    },
    /// Conditional pattern / narrowing branch:
    /// - `if expr has value name { ... } [else/otherwise { ... }]`
    /// - `if expr succeeds with name { ... } [else/otherwise { ... }]`
    /// - `if expr fails with errName { ... } [else/otherwise { ... }]`
    IfPattern {
        subject: Expr,
        kind: IfPatternKind,
        binding: String,
        binding_span: Span,
        then_block: Block,
        else_branch: Option<ElseBranch>,
    },
    Repeat {
        count: Expr,
        body: Block,
    },
    ForEach {
        var: String,
        value_var: Option<String>,
        iterable: Iterable,
        invariants: Vec<ContractClause>,
        body: Block,
    },
    ForEachAwait {
        var: String,
        stream: Expr,
        body: Block,
    },
    While {
        condition: Expr,
        invariants: Vec<ContractClause>,
        decreases: Option<Expr>,
        body: Block,
    },
    Match {
        subject: Expr,
        arms: Vec<MatchArm>,
    },
    MatchTarget {
        arms: Vec<TargetMatchArm>,
    },
    Return(Option<Expr>),
    Throw(Expr),
    Yield(Expr),
    YieldAll(Expr),
    Stop,
    Skip,
    Expr(Expr),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IfPatternKind {
    HasValue,
    SucceedsWith,
    FailsWith,
}

#[derive(Debug, Clone)]
pub enum ElseBranch {
    ElseIf(Box<Stmt>),
    Else(Block),
}

#[derive(Debug, Clone)]
pub enum Iterable {
    Expr(Expr),
    Range {
        start: Expr,
        end: Expr,
        inclusive: bool,
    },
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum PatternKind {
    Wildcard,
    /// Bare spaced name: resolves in the checker to either a Choice variant
    /// (unit or payload-ignored) or a variable binding depending on subject type.
    NameOrVariant(String),
    IntLit(i64),
    DecimalLit(f64),
    BoolLit(bool),
    StringLit(String),
    Ok(Option<Box<Pattern>>),
    Error(Option<Box<Pattern>>),
    Some(Option<Box<Pattern>>),
    None,
    Variant {
        choice_name: Option<String>,
        name: String,
        args: Vec<Pattern>,
    },
    Record {
        name: String,
        fields: Vec<(String, Pattern, Span)>,
    },
    List {
        elements: Vec<Pattern>,
        rest: Option<String>,
    },
    Or(Vec<Pattern>),
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    IntLit(i64),
    DecimalLit(f64),
    BoolLit(bool),
    StringLit(String),
    InterpolatedString(Vec<StringPart>),
    Ident(String),
    NoneLit,
    ListLit(Vec<Expr>),
    MapLit(Vec<(Expr, Expr)>),
    ObjectLit(Vec<(String, Expr)>),
    TypedEmpty {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    TargetCast {
        expr: Box<Expr>,
        target_type: String,
    },
    New {
        callee: Box<Expr>,
        args: Vec<CallArg>,
    },
    RecordLit {
        name: String,
        fields: Vec<(String, Expr, Span)>,
    },
    RecordUpdate {
        base: Box<Expr>,
        updates: Vec<(String, Expr, Span)>,
    },
    FieldAccess {
        target: Box<Expr>,
        field: String,
    },
    Index {
        target: Box<Expr>,
        index: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<CallArg>,
        phrase_slots: Option<Vec<Vec<String>>>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<CallArg>,
        phrase_slots: Option<Vec<Vec<String>>>,
    },
    Lambda {
        params: Vec<LambdaParam>,
        body: LambdaBody,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Between {
        value: Box<Expr>,
        low: Box<Expr>,
        high: Box<Expr>,
        negated: bool,
    },
    StateCheck {
        expr: Box<Expr>,
        check: StateCheckKind,
    },
    IsEmpty {
        expr: Box<Expr>,
        negated: bool,
    },
    OrFail(Box<Expr>),
    OrFailWith {
        expr: Box<Expr>,
        error_expr: Box<Expr>,
    },
    OrFailVia {
        expr: Box<Expr>,
        mapper: Box<Expr>,
    },
    OrError {
        expr: Box<Expr>,
        error_expr: Box<Expr>,
    },
    OrDefault {
        expr: Box<Expr>,
        fallback: Box<Expr>,
    },
    Transform {
        expr: Box<Expr>,
        mapper: Box<Expr>,
    },
    TryChain {
        expr: Box<Expr>,
        mapper: Box<Expr>,
    },
    Recover {
        expr: Box<Expr>,
        handler: Box<Expr>,
    },
    ChangeError {
        expr: Box<Expr>,
        mapper: Box<Expr>,
    },
    LengthOf(Box<Expr>),
    Retry {
        call: Box<Expr>,
        policy: crate::ast::RetryPolicy,
    },
    Batch {
        item: String,
        list: Box<Expr>,
        limit: u32,
        call: Box<Expr>,
    },
    Rows {
        list: Box<Expr>,
        filters: Vec<Expr>,
        order: Option<(String, bool)>,
        take: Option<Box<Expr>>,
    },
    Distinct(Box<Expr>),
    OptionalField {
        target: Box<Expr>,
        field: String,
    },
    Clamp {
        value: Box<Expr>,
        low: Box<Expr>,
        high: Box<Expr>,
    },
    Round(Box<Expr>),
    Percent {
        value: Box<Expr>,
        rate: Box<Expr>,
        subtract: bool,
    },
    LastOf(Box<Expr>),
    FilterList {
        item_var: String,
        list: Box<Expr>,
        predicate: Box<Expr>,
    },
    MapList {
        item_var: String,
        list: Box<Expr>,
        transform: Box<Expr>,
    },
    SumOf(Box<Expr>),
    FastSumOf(Box<Expr>),
    JoinText {
        list: Box<Expr>,
        sep: Box<Expr>,
    },
    ItemAt {
        index: Box<Expr>,
        list: Box<Expr>,
    },
    ValueAt {
        key: Box<Expr>,
        map: Box<Expr>,
    },
    IfExpr {
        condition: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Handle {
        bindings: Vec<ProvideBinding>,
        body: Block,
    },
    Resume(Box<Expr>),
    Await(Box<Expr>),
}

#[derive(Debug, Clone)]
pub enum StringPart {
    Literal(String),
    Expr(Expr),
}

#[derive(Debug, Clone)]
pub struct LambdaParam {
    pub name: String,
    pub ty: Option<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum LambdaBody {
    Expr(Box<Expr>),
    Block(Block),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    JoinText,
    Eq,
    Neq,
    Lt,
    Gt,
    Lte,
    Gte,
    And,
    Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateCheckKind {
    IsOk,
    IsError,
    IsSome,
    IsNone,
}
