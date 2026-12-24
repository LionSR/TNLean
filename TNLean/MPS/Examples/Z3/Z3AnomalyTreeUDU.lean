/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation
public import TNLean.MPS.Examples.Z3.Z3AnomalyTreeData

/-!
# Local identities of the fusion trees of the triple `(g,g²,g)`

The two-letter intertwining identities and the single-letter relation of the two fusion
trees of the triple `(g,g²,g)` for `Z3Anomalous.family`, checked over `ℤ[ω]` by kernel evaluation.
-/

@[expose] public section

open scoped Matrix
open MPSTensor EisensteinInt

namespace Z3Anomalous

/-- The tree of `(g,g²,g)` fusing the first two factors first intertwines two letters of the triple
product with `U`. -/
theorem leftUDU_pair : ∀ a b : Fin 3 × Fin 3,
    leftUDUEis * tripleUDUTable a * tripleUDUTable b =
      uEis a * leftUDUEis * tripleUDUTable b := by
  decide_sparse [leftUDUEis, kronIdEis]

/-- The tree of `(g,g²,g)` fusing the last two factors first intertwines two letters of the triple
product with `U`. -/
theorem rightUDU_pair : ∀ a b : Fin 3 × Fin 3,
    rightUDUEis * tripleUDUTable a * tripleUDUTable b =
      uEis a * rightUDUEis * tripleUDUTable b := by
  decide_sparse [rightUDUEis, idKronEis]

/-- On one letter of the triple product, the two trees of `(g,g²,g)` agree. -/
theorem UDU_letter : ∀ a : Fin 3 × Fin 3,
    leftUDUEis * tripleUDUTable a = rightUDUEis * tripleUDUTable a := by
  decide_sparse [leftUDUEis, rightUDUEis, kronIdEis,
    idKronEis]

end Z3Anomalous
