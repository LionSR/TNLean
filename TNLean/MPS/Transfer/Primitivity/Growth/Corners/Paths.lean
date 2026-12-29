/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Edges

/-!
# Products passing through all three blocks

Take all two-edge paths with distinct endpoints and the three-edge
cycles. Prefixing or appending a single edge reduces the result to
one of these paths or to zero. This observation separates products
traversing three blocks from products alternating between just two.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

namespace Split

variable (s : Split (lieNormalizer T)) {i j k l : Fin 3} {Z U : End F V}

omit [Module.Finite F V]

/-- A two-edge path through three vertices, or a three-edge cycle. -/
inductive Path : End F V → Prop
  | pair {i j k : Fin 3} {X Y : End F V} (hx : s.Edge i j X) (hy : s.Edge j k Y)
      (h : i ≠ k) : Path (X * Y)
  | cycle {i j k : Fin 3} {X Y Z : End F V} (hx : s.Edge i j X) (hy : s.Edge j k Y)
      (hz : s.Edge k i Z) : Path (X * Y * Z)

/-- The linear span of the paths through all three blocks. -/
def paths : Submodule F (End F V) := Submodule.span F {X | s.Path X}

variable {s}

/-- Inclusion of each path in its span. -/
theorem Path.mem (h : s.Path X) : X ∈ s.paths := Submodule.subset_span h

/-- Prepending an edge preserves the path span. -/
theorem Path.prepend (h : s.Path X) (hu : s.Edge i j U) : U * X ∈ s.paths := by
  cases h with
  | @pair a b c X Y hx hy hac =>
    by_cases hja : j = a
    · subst a
      by_cases hic : i = c
      · subst c
        rw [← mul_assoc]
        exact (Path.cycle hu hx hy).mem
      exact (Path.pair hu (hx.join hy hac) hic).mem
    rw [← mul_assoc, hu.zero_mul hx hja, zero_mul]
    exact s.paths.zero_mem
  | @cycle a b c X Y Z hx hy hz =>
    by_cases hja : j = a
    · subst a
      by_cases hic : i = c
      · subst c
        rw [mul_assoc X, ← mul_assoc U]
        exact (Path.pair (hu.join hx hy.ne.symm) (hy.join hz hx.ne.symm) hu.ne).mem
      rw [← mul_assoc]
      exact (Path.pair (hu.join (hx.join hy hz.ne.symm) hic) hz hu.ne).mem
    rw [← mul_assoc, ← mul_assoc, hu.zero_mul hx hja, zero_mul, zero_mul]
    exact s.paths.zero_mem

/-- Appending an edge preserves the path span. -/
theorem Path.append (h : s.Path X) (hu : s.Edge i j U) : X * U ∈ s.paths := by
  cases h with
  | @pair a b c X Y hx hy hac =>
    by_cases hci : c = i
    · subst c
      by_cases haj : a = j
      · subst a
        exact (Path.cycle hx hy hu).mem
      exact (Path.pair (hx.join hy hac) hu haj).mem
    rw [mul_assoc, hy.zero_mul hu hci, mul_zero]
    exact s.paths.zero_mem
  | @cycle a b c X Y Z hx hy hz =>
    by_cases hai : a = i
    · subst a
      by_cases hbj : b = j
      · subst b
        rw [mul_assoc]
        exact (Path.pair (hx.join hy hz.ne.symm) (hz.join hu hy.ne.symm) hu.ne).mem
      rw [mul_assoc X, mul_assoc X]
      exact (Path.pair hx ((hy.join hz hx.ne.symm).join hu hbj) hu.ne).mem
    rw [mul_assoc, hz.zero_mul hu hai, mul_zero]
    exact s.paths.zero_mem

/-- Off-diagonal blocks of a path belong to the Lie normalizer. -/
theorem Path.block (h : s.Path X) (hij : i ≠ j) : s.p i * X * s.p j ∈ lieNormalizer T := by
  cases h with
  | @pair a b c X Y hx hy hn =>
    have hh := hx.join hy hn
    by_cases he : i = a
    · subst i
      rw [hh.left]
      by_cases hf : c = j
      · subst j
        rw [hh.right]
        exact hh.mem
      rw [hh.kill_right hf]
      exact Submodule.zero_mem _
    rw [hh.kill_left he, zero_mul]
    exact Submodule.zero_mem _
  | @cycle a b c X Y Z hx hy hz =>
    by_cases he : i = a
    · subst a
      rw [← mul_assoc, ← mul_assoc, hx.left, mul_assoc, hz.kill_right hij, mul_zero]
      exact Submodule.zero_mem _
    rw [← mul_assoc, ← mul_assoc, hx.kill_left he, zero_mul, zero_mul, zero_mul]
    exact Submodule.zero_mem _

end Split

end MPSTensor.WordGrowth.Corners
