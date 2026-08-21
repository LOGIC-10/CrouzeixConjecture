# RMT4 vendored source

This directory vendors the Lean source of **RMT4**, by Vincent Beffara.

- Upstream: <https://github.com/vbeffara/RMT4>
- Revision: `69a9efe77e912647d651aa7368856955b24dca2f`
- License: Apache License 2.0; see `LICENSE` in this directory.
- Original author information: see `AUTHORS` in this directory.

The files `to_mathlib.lean` and `etape2.lean` contain five small API
compatibility edits required by Lean 4.28.0 and the Mathlib revision pinned by
the surrounding project. These edits change theorem invocations only; they do
not weaken or alter the mathematical statements.
