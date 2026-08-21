import Lake

open Lake DSL

package «crouzeix-formalization» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "8f9d9cff6bd728b17a24e163c9402775d9e6a365"

/-!
The pinned `crouzeix-conjecture` package serves two documented roles.  Several
Luo-route modules reuse its lower-level numerical-range, simple-spectrum,
radial-contour, and functional-calculus infrastructure.  Separately,
`IndependentEndpointBridge` imports its complete endpoint as a cross-check.
The Luo endpoint never invokes that package's endpoint estimates; the two
endpoint proof terms remain distinct, while foundational lemmas are reused
rather than copied.
-/
require «crouzeix-conjecture» from git
  "https://github.com/jinshanmu/CrouzeixConjecture.git" @
  "f9d5c8d39bece41ceedf6346ef50ad1fb393260e" / "Lean"

lean_lib RMT4

@[default_target]
lean_lib CrouzeixFormalization

@[default_script]
script verify do
  let child ← IO.Process.spawn {
    cmd := "sh"
    args := #["verify.sh"]
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait
