/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation
import TNLean.MPS.Examples.Z3.Z3AnomalyTreeData

/-!
# Local identities of the fusion trees of the triple `(g,g,g)`

The two-letter intertwining identities and the single-letter relation of the two fusion
trees of the triple `(g,g,g)` for `Z3Anomalous.family`, checked over `ℤ[ω]` by kernel evaluation.
-/

open scoped Matrix
open MPSTensor EisensteinInt

namespace Z3Anomalous

set_option maxRecDepth 8000 in
/-- The tree of `(g,g,g)` fusing the first two factors first intertwines two letters of the triple
product with the identity tensor. -/
theorem leftUUU_pair : ∀ a b : Fin 3 × Fin 3,
    leftUUUEis * tripleUUUTable a * tripleUUUTable b =
      identityEis a * leftUUUEis * tripleUUUTable b := by
  decide_sparse [leftUUUEis, kronIdEis]

set_option maxRecDepth 8000 in
/-- The tree of `(g,g,g)` fusing the last two factors first intertwines two letters of the triple
product with the identity tensor. -/
theorem rightUUU_pair : ∀ a b : Fin 3 × Fin 3,
    rightUUUEis * tripleUUUTable a * tripleUUUTable b =
      identityEis a * rightUUUEis * tripleUUUTable b := by
  decide_sparse [rightUUUEis, idKronEis]

set_option maxRecDepth 8000 in
/-- On one letter of the triple product, the two trees of `(g,g,g)` differ by `-1 - ω`. -/
theorem UUU_letter : ∀ a : Fin 3 × Fin 3,
    leftUUUEis * tripleUUUTable a =
      (⟨-1, -1⟩ : EisensteinInt) • (rightUUUEis * tripleUUUTable a) := by
  decide_sparse [leftUUUEis, rightUUUEis, kronIdEis,
    idKronEis]

end Z3Anomalous
