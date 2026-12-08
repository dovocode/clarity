use crate::diagnostics::{FileId, Span};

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

#[derive(Debug, Clone)]
pub struct Module {
    pub file: FileId,
    pub name: String,
    pub name_span: Span,
    pub imports: Vec<ImportDecl>,
    pub externals: Vec<ExternalPackageDecl>,
    pub aliases: Vec<TypeAliasDecl>,
    pub records: Vec<RecordDecl>,
    pub choices: Vec<ChoiceDecl>,
    pub classes: Vec<ClassDecl>,
    pub functions: Vec<FunctionDecl>,
}

#[derive(Debug, Clone)]
pub struct ImportDecl {
    pub path: String,
    pub items: Vec<ImportedItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ImportedItem {
    pub name: String,
    pub alias: Option<String>,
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
pub struct TypeAliasDecl {
    pub public: bool,
    pub name: String,
    pub target: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct RecordDecl {
    pub public: bool,
    pub name: String,
    pub fields: Vec<FieldDecl>,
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
    pub name: String,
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
    pub params: Vec<ParamDecl>,
    pub return_type: TypeExpr,
    pub decorators: Vec<DecoratorCall>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FunctionDecl {
    pub public: bool,
    pub is_async: bool,
    pub is_generator: bool,
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub return_type: Option<TypeExpr>,
    pub body: FunctionBody,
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
pub enum TypeExprKind {
    Named(String),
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
    ForEach {
        var: String,
        value_var: Option<String>,
        iterable: Iterable,
        body: Block,
    },
    ForEachAwait {
        var: String,
        stream: Expr,
        body: Block,
    },
    While {
        condition: Expr,
        body: Block,
    },
    Match {
        subject: Expr,
        arms: Vec<MatchArm>,
    },
    Return(Option<Expr>),
    Yield(Expr),
    YieldAll(Expr),
    Stop,
    Skip,
    Expr(Expr),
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
    Variant {
        name: String,
        bindings: Vec<String>,
    },
    Ok(String),
    Error(String),
    Some(String),
    None,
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
    Call {
        callee: Box<Expr>,
        args: Vec<CallArg>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<CallArg>,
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
    StateCheck {
        expr: Box<Expr>,
        check: StateCheckKind,
    },
    OrFail(Box<Expr>),
    OrDefault {
        expr: Box<Expr>,
        fallback: Box<Expr>,
    },
    LengthOf(Box<Expr>),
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
