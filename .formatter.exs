# Used by "mix format"
[
  inputs: ["{mix,.formatter}.exs", "{config,lib,test}/**/*.{ex,exs}"],
  # The macros of Lynx.Case used in test/laws. Lynx is a test-only dependency, so
  # import_deps would fail when formatting in :dev (as CI's lint job does).
  locals_without_parens: [
    law: 2,
    laws: 2,
    termination_suffix: 2,
    cutoff: 1,
    cutoff_impls: 1,
    cutoff_impls: 2,
    postlude: 1
  ]
]
