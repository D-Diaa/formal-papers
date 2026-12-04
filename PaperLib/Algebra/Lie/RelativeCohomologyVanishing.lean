/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.RelativeCohomology
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Positive-Degree Vanishing in Relative Lie Algebra Cohomology

This module establishes positive-degree vanishing for the relative Chevalley--Eilenberg cochain
complex `C^•(L, K; M)` and relative Lie algebra cohomology `H^•(L, K; M)` when the subalgebra is
the full Lie algebra `K = ⊤` (the algebraic mechanism behind compact-factor vanishing in
`(𝔤, K)`-cohomology). All results are proved unconditionally under standard Lean axioms.

In any positive degree `q ≥ 1`, every `⊤`-basic alternating `q`-cochain is horizontal on all of
`L`, so its left interior product with the first argument vanishes identically. Consequently, the
relative cochain submodule `C^q(L, ⊤; M)` equals `⊥`, both `C^q(L, ⊤; M)` and `H^q(L, ⊤; M)` are
`Subsingleton`, and `Module.finrank k (H^q(L, ⊤; M)) = 0` over any field `k`. By contrast, in
degree `0`, `LieModule.RelativeCohomology.cohomologyZeroEquiv` identifies `H^0(L, ⊤; M)` with the
module of `L`-invariants `M^L`.

## Main definitions

None (builds directly on `LieModule.RelativeCohomology.cochain` and
`LieModule.RelativeCohomology.cohomology` from `PaperLib.Algebra.Lie.RelativeCohomology`).

## Main results

* `PaperLib.Algebra.Lie.relativeCochain_top_eq_bot_of_pos`:
  for `q ≥ 1`, `LieModule.RelativeCohomology.cochain R L ⊤ M q = ⊥`.
* `PaperLib.Algebra.Lie.subsingleton_relativeCochain_top_of_pos`:
  for `q ≥ 1`, `Subsingleton (LieModule.RelativeCohomology.cochain R L ⊤ M q)`.
* `PaperLib.Algebra.Lie.subsingleton_relativeCohomology_top_of_pos`:
  for `q ≥ 1`, `Subsingleton (LieModule.RelativeCohomology.cohomology R L ⊤ M q)`.
* `PaperLib.Algebra.Lie.finrank_relativeCohomology_top_eq_zero_of_pos`:
  over any field `k` and for `q ≥ 1`,
  `Module.finrank k (LieModule.RelativeCohomology.cohomology k L ⊤ M q) = 0`.

## References

* A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs, vol. 67, American Mathematical
  Society, Providence, RI, 2000, `doi:10.1090/surv/067`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, MA, 1996, `doi:10.1007/978-1-4757-2453-0`.
-/

public section

open CategoryTheory

namespace PaperLib.Algebra.Lie

section RelativeCohomologyTopVanishing

variable (R : Type*) [CommRing R]
variable (L : Type*) [LieRing L] [LieAlgebra R L]
variable (M : Type*) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Positive-degree cochain vanishing for `K = ⊤`: for `q ≥ 1`, every `⊤`-basic alternating
`q`-cochain in `LieModule.RelativeCohomology.cochain R L ⊤ M q` vanishes identically. -/
theorem relativeCochain_top_eq_bot_of_pos {q : ℕ} (hq : 1 ≤ q) :
    LieModule.RelativeCohomology.cochain R L ⊤ M q = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
  rw [Submodule.eq_bot_iff]
  intro ω hω
  obtain ⟨hhoriz, _⟩ := (LieModule.RelativeCohomology.mem_cochain_succ_iff R L ⊤ M ω).mp hω
  ext v
  have hcur : ω.curryLeft (v 0) = 0 := hhoriz (v 0) trivial
  have hv : ω v = (ω.curryLeft (v 0)) (Fin.tail v) := by
    rw [AlternatingMap.curryLeft_apply_apply]
    exact congrArg ω (Matrix.cons_head_tail v).symm
  rw [hv, hcur, zero_apply, zero_apply]

/-- For `q ≥ 1`, the `R`-module of relative `(L, ⊤)`-cochains is `Subsingleton`. -/
theorem subsingleton_relativeCochain_top_of_pos {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (LieModule.RelativeCohomology.cochain R L ⊤ M q) := by
  rw [relativeCochain_top_eq_bot_of_pos R L M hq]
  infer_instance

/-- Positive-degree vanishing of relative Lie algebra cohomology for `K = ⊤`: for `q ≥ 1`,
`LieModule.RelativeCohomology.cohomology R L ⊤ M q` is trivial (`Subsingleton`). -/
theorem subsingleton_relativeCohomology_top_of_pos {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (LieModule.RelativeCohomology.cohomology R L ⊤ M q) := by
  have hsub : Subsingleton (LieModule.RelativeCohomology.cochain R L ⊤ M q) :=
    subsingleton_relativeCochain_top_of_pos R L M hq
  let S := (LieModule.RelativeCohomology.cochainComplex R L ⊤ M).sc q
  have hX₂ : Limits.IsZero S.X₂ := by
    rw [ModuleCat.isZero_iff_subsingleton]
    change Subsingleton ((LieModule.RelativeCohomology.cochainComplex R L ⊤ M).X q)
    rw [LieModule.RelativeCohomology.cochainComplex_X]
    exact hsub
  rw [LieModule.RelativeCohomology.cohomology_def]
  exact ModuleCat.isZero_iff_subsingleton.mp (S.isZero_homology_of_isZero_X₂ hX₂)

end RelativeCohomologyTopVanishing

section FieldFinrank

variable (k : Type*) [Field k]
variable (L : Type*) [LieRing L] [LieAlgebra k L]
variable (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- Over any field `k`, positive-degree relative Lie algebra cohomology with respect to `K = ⊤`
has dimension zero: `Module.finrank k (LieModule.RelativeCohomology.cohomology k L ⊤ M q) = 0`
for all `q ≥ 1`. -/
theorem finrank_relativeCohomology_top_eq_zero_of_pos {q : ℕ} (hq : 1 ≤ q) :
    Module.finrank k (LieModule.RelativeCohomology.cohomology k L ⊤ M q) = 0 := by
  have : Subsingleton (LieModule.RelativeCohomology.cohomology k L ⊤ M q) :=
    subsingleton_relativeCohomology_top_of_pos k L M hq
  exact Module.finrank_zero_of_subsingleton

end FieldFinrank

section Examples

example :
    let _ : LieRing ℚ := LieRing.ofAssociativeRing
    Module.finrank ℚ (LieModule.RelativeCohomology.cohomology ℚ ℚ ⊤ ℚ 0) = 1 ∧
      Subsingleton (LieModule.RelativeCohomology.cohomology ℚ ℚ ⊤ ℚ 1) := by
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  have hmem : ∀ m : ℚ, m ∈ LieModule.maxTrivSubmodule ℚ ℚ ℚ := fun m ↦ by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    change x * m - m * x = 0
    exact sub_eq_zero.mpr (mul_comm x m)
  let eRat : LieModule.maxTrivSubmodule ℚ ℚ ℚ ≃ₗ[ℚ] ℚ :=
    { toFun := Subtype.val
      invFun := fun m ↦ ⟨m, hmem m⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin : Module.finrank ℚ (LieModule.RelativeCohomology.cohomology ℚ ℚ ⊤ ℚ 0) = 1 := by
    rw [((LieModule.RelativeCohomology.cohomologyZeroEquiv ℚ ℚ ⊤ ℚ).trans eRat).finrank_eq,
      Module.finrank_self]
  exact ⟨hfin, subsingleton_relativeCohomology_top_of_pos ℚ ℚ ℚ le_rfl⟩

end Examples

end PaperLib.Algebra.Lie
