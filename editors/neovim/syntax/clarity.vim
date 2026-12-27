" Vim/Neovim syntax file for Clarity (.clarity)
if exists("b:current_syntax")
  finish
endif

syn keyword clarityDecl public pub pure linear record choice class type capability model property test skip tag derives deriving function fn to async stream
syn keyword clarityControl if then else otherwise match check when where for each in while repeat times return continue break stop skip_loop together race provide with require ensure prove decreases budget try catch finally fail succeed or default
syn keyword clarityImport from use as transpile wasm native
syn keyword clarityStorage let var mutable const set append to uses handling
syn keyword clarityType Integer Whole Decimal Float Number Text String Boolean Flag Nothing List Map Optional Result
syn keyword clarityBool true false none ok some error

syn match clarityComment "//.*$"
syn region clarityBlockComment start="/\*" end="\*/" contains=clarityBlockComment
syn region clarityString start=+"+ skip=+\\\\\|\\"+ end=+"+ contains=clarityInterp
syn region clarityInterp start="{" end="}" contained
syn match clarityNumber "\<\d\+\(\.\d\+\)\?\>"
syn match clarityTypeName "\<[A-Z][A-Za-z0-9_]*\>"

hi def link clarityDecl Keyword
hi def link clarityControl Conditional
hi def link clarityImport Include
hi def link clarityStorage StorageClass
hi def link clarityType Type
hi def link clarityBool Boolean
hi def link clarityComment Comment
hi def link clarityBlockComment Comment
hi def link clarityString String
hi def link clarityInterp Special
hi def link clarityNumber Number
hi def link clarityTypeName Type

let b:current_syntax = "clarity"
