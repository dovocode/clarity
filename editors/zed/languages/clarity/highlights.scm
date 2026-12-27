; Clarity syntax highlighting queries for Zed / Tree-sitter.

[
  "from"
  "use"
  "as"
  "public"
  "pure"
  "linear"
  "record"
  "choice"
  "capability"
  "model"
  "property"
  "test"
  "skip"
  "tag"
  "derives"
  "deriving"
  "function"
  "async"
  "returns"
  "uses"
  "require"
  "ensure"
  "prove"
  "decreases"
  "budget"
  "let"
  "mutable"
  "set"
  "if"
  "else"
  "match"
  "for"
  "each"
  "in"
  "while"
  "return"
  "continue"
  "break"
  "together"
  "race"
  "provide"
  "with"
  "append"
  "to"
] @keyword

[
  "Integer"
  "Whole"
  "Decimal"
  "Text"
  "Boolean"
  "Nothing"
  "List"
  "Map"
  "Result"
  "Optional"
] @type.builtin

[
  "true"
  "false"
  "none"
] @constant.builtin

(line_comment) @comment
(block_comment) @comment
(string_literal) @string
(number_literal) @number
(identifier) @variable
