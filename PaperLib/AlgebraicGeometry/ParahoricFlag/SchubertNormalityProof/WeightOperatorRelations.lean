/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.HighestWeightOperators
public import TauCeti.Algebra.Lie.Presentation.Serre.Automorphism

import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Weyl.Bruhat
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Weyl.RankOne

/-!
# Braid, Torus, Bruhat, Conjugation, and Reduced-Word Relations on `hwtBaseChange`

For a field `k : Type u`, a finite index type `B : Type` with `[DecidableEq B]`, and a
generalized Cartan matrix `A : Matrix B B ℤ` (`A i i = 2`, `A i j ≤ 0` for `i ≠ j`,
`A i j = 0 ↔ A j i = 0`), this module establishes the full suite of group relations among the
root subgroup, Weyl, torus, and Kostant-form operators on `hwtBaseChange k A hdiag hoff hsymm`:

1. The length-2, length-3, length-4, and length-6 Coxeter braid relations for `hwtR`.
2. Weyl reflection on the split torus (`weylReflectTorus`, `hwtR_conj_hwtT`), torus conjugation
   of simple root subgroups (`hwtT_conj_hwtX`), `hwtR_sq`, Weyl conjugation
   `hwtR_inv_conj_hwtX_eq_hwtY`, and the rank-one Bruhat identity `hwtR_inv_conj_hwtX_bruhat`.
3. Intertwining of `hwtR` and `hwtR⁻¹` with `hwtBaseEnd` via `serreWeylUEAEquiv`
   (`hwtR_conj_hwtBaseEnd`, `hwtR_inv_conj_hwtBaseEnd`).
4. Reduced-word non-stabilization (`hwtR_word_apply_hwtBaseGen`): every nonempty reduced Coxeter
   word maps `hwtBaseGen` into a nonzero homogeneous component of nonzero multidegree outside
   the highest-weight line `Submodule.span k {hwtBaseGen}`.

## Main declarations

* `AlgebraicGeometry.Parahoric.weylReflectTorus`,
  `AlgebraicGeometry.Parahoric.hwtR_braid_two`, `AlgebraicGeometry.Parahoric.hwtR_braid_three`,
  `AlgebraicGeometry.Parahoric.hwtR_braid_four`, `AlgebraicGeometry.Parahoric.hwtR_braid_six`:
  torus reflection and Coxeter braid relations.
* `AlgebraicGeometry.Parahoric.hwtR_conj_hwtT`, `AlgebraicGeometry.Parahoric.hwtT_conj_hwtX`,
  `AlgebraicGeometry.Parahoric.hwtR_sq`,
  `AlgebraicGeometry.Parahoric.hwtR_inv_conj_hwtX_eq_hwtY`,
  `AlgebraicGeometry.Parahoric.hwtR_inv_conj_hwtX_bruhat`: rank-one torus and Bruhat relations.
* `AlgebraicGeometry.Parahoric.hwtR_conj_hwtBaseEnd`,
  `AlgebraicGeometry.Parahoric.hwtR_inv_conj_hwtBaseEnd`,
  `AlgebraicGeometry.Parahoric.hwtR_word_apply_hwtBaseGen`: Kostant-form conjugation and
  reduced-word separation.
-/

public section

namespace AlgebraicGeometry.Parahoric

open TauCeti PaperLib.LieModule TensorProduct

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

section Relations

variable (k : Type u) [Field k] {B : Type} [DecidableEq B] (A : Matrix B B ℤ)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

/-! ### 1. Coxeter Braid Relations for `hwtR` -/

private theorem hwtR_word_eq_of_hwtWeylOp_word_eq (w₁ w₂ : List B)
    (h : (w₁.map (hwtWeylOp A hdiag hoff hsymm)).prod =
      (w₂.map (hwtWeylOp A hdiag hoff hsymm)).prod) :
    (w₁.map (hwtR k A hdiag hoff hsymm)).prod =
      (w₂.map (hwtR k A hdiag hoff hsymm)).prod := by
  have hlat : ∀ (w : List B) (c : k) (x : hwtLattice A hdiag hoff hsymm),
      (w.map (hwtR k A hdiag hoff hsymm)).prod (c ⊗ₜ[ℤ] x) =
        c ⊗ₜ[ℤ] (w.map (hwtWeylLatticeEquiv A hdiag hoff hsymm)).prod x := fun w ↦ by
    induction w with
    | nil => intro c x; simp
    | cons i w ih =>
      intro c x
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [ih c x, hwtR_tmul]
  have hcoe : ∀ (w : List B) (x : hwtLattice A hdiag hoff hsymm),
      (((w.map (hwtWeylLatticeEquiv A hdiag hoff hsymm)).prod x :
        hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) =
        (w.map (hwtWeylOp A hdiag hoff hsymm)).prod (x : hwtSpace A (fun _ ↦ 1)) := fun w ↦ by
    induction w with
    | nil => intro x; simp
    | cons i w ih =>
      intro x
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
        coe_hwtWeylLatticeEquiv_apply, ih]
  refine LinearEquiv.ext fun v ↦ ?_
  induction v using TensorProduct.inductionOn with
  | tmul c x =>
    rw [hlat w₁, hlat w₂]
    congr 1
    apply Subtype.ext
    rw [hcoe w₁, hcoe w₂, h]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]

/-- **Length-two Coxeter braid relation on `hwtBaseChange`**: when `A i j = 0`, `hwtR k ... i`
and `hwtR k ... j` commute. -/
theorem hwtR_braid_two {i j : B} (h0 : A i j = 0) :
    hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j =
      hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i := by
  simpa using hwtR_word_eq_of_hwtWeylOp_word_eq k A hdiag hoff hsymm [i, j] [j, i]
    (by simpa using hwtWeylOp_braid_two A hdiag hoff hsymm h0)

/-- **Length-three Coxeter braid relation on `hwtBaseChange`**: when `A i j * A j i = 1`,
`s_i * s_j * s_i = s_j * s_i * s_j`. -/
theorem hwtR_braid_three {i j : B} (h1 : A i j * A j i = 1) :
    hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i =
      hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j := by
  simpa [mul_assoc] using hwtR_word_eq_of_hwtWeylOp_word_eq k A hdiag hoff hsymm [i, j, i] [j, i, j]
    (by simpa [mul_assoc] using hwtWeylOp_braid_three A hdiag hoff hsymm h1)

/-- **Length-four Coxeter braid relation on `hwtBaseChange`**: when `A i j * A j i = 2`,
`s_i * s_j * s_i * s_j = s_j * s_i * s_j * s_i`. -/
theorem hwtR_braid_four {i j : B} (h2 : A i j * A j i = 2) :
    hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j *
        hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j =
      hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i *
        hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i := by
  simpa [mul_assoc] using hwtR_word_eq_of_hwtWeylOp_word_eq k A hdiag hoff hsymm
    [i, j, i, j] [j, i, j, i]
    (by simpa [mul_assoc] using hwtWeylOp_braid_four A hdiag hoff hsymm h2)

/-- **Length-six Coxeter braid relation on `hwtBaseChange`**: when `A i j * A j i = 3`,
`(s_i * s_j)^3 = (s_j * s_i)^3`. -/
theorem hwtR_braid_six {i j : B} (h3 : A i j * A j i = 3) :
    hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j *
        hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j *
        hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm j =
      hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i *
        hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i *
        hwtR k A hdiag hoff hsymm j * hwtR k A hdiag hoff hsymm i := by
  simpa [mul_assoc] using hwtR_word_eq_of_hwtWeylOp_word_eq k A hdiag hoff hsymm
    [i, j, i, j, i, j] [j, i, j, i, j, i]
    (by simpa [mul_assoc] using hwtWeylOp_braid_six A hdiag hoff hsymm h3)

/-! ### 2. Torus Reflection, Square, and Rank-One Bruhat Identities -/

private theorem hwtBaseChange_rankOne_cases
    {f g : hwtBaseChange k A hdiag hoff hsymm ≃ₗ[k] hwtBaseChange k A hdiag hoff hsymm}
    (i : B)
    (hzero : ∀ (β : B →₀ ℕ) (x : hwtLattice A hdiag hoff hsymm)
        (_hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm β)
        (x₀ : hwtRankOneLattice A hdiag hoff hsymm i (β.erase i))
        (_hx₀ : hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i) x₀ = x)
        (hμ₀ : (β.erase i) i = 0),
        (1 : k) ⊗ₜ[ℤ] x =
          (hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i)).baseChange k
            ((1 : k) ⊗ₜ[ℤ] x₀) →
        rankOneRep A hdiag hoff hsymm i hμ₀
          (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)) = 0 →
        f ((1 : k) ⊗ₜ[ℤ] x) = g ((1 : k) ⊗ₜ[ℤ] x))
    (hnonzero : ∀ (β : B →₀ ℕ) (x : hwtLattice A hdiag hoff hsymm)
        (_hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm β)
        (x₀ : hwtRankOneLattice A hdiag hoff hsymm i (β.erase i))
        (_hx₀ : hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i) x₀ = x)
        (hμ₀ : (β.erase i) i = 0),
        (1 : k) ⊗ₜ[ℤ] x =
          (hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i)).baseChange k
            ((1 : k) ⊗ₜ[ℤ] x₀) →
        IsSl2Triple
          (rankOneRep A hdiag hoff hsymm i hμ₀
            (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)))
          (rankOneRep A hdiag hoff hsymm i hμ₀
            (UniversalEnvelopingAlgebra.ι ℚ (rankOneRoot A i true)))
          (rankOneRep A hdiag hoff hsymm i hμ₀
            (UniversalEnvelopingAlgebra.ι ℚ (rankOneRoot A i false))) →
        f ((1 : k) ⊗ₜ[ℤ] x) = g ((1 : k) ⊗ₜ[ℤ] x)) :
    f = g := by
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun β x hx ↦ ?_
  obtain ⟨x₀, hx₀⟩ := exists_hwtRankOneLatticeIncl_eq A hdiag hoff hsymm i hx
  have hμ₀ : (β.erase i) i = 0 := Finsupp.erase_same
  have htmul : (1 : k) ⊗ₜ[ℤ] x =
      (hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i)).baseChange k
        ((1 : k) ⊗ₜ[ℤ] x₀) := by
    rw [LinearMap.baseChange_tmul, hx₀]
  by_cases hH0 : rankOneRep A hdiag hoff hsymm i hμ₀
      (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)) = 0
  · exact hzero β x hx x₀ hx₀ hμ₀ htmul hH0
  · exact hnonzero β x hx x₀ hx₀ hμ₀ htmul (isSl2Triple_rankOneRep A hdiag hoff hsymm i hμ₀ hH0)

private theorem baseChangeExp_rankOne_eq_self (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0)
    (hH0 : rankOneRep A hdiag hoff hsymm i hμ₀
      (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)) = 0)
    (b : Bool) (t : k)
    (z : k ⊗[ℤ] (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup) :
    TauCeti.baseChangeExp
      (rankOneRep A hdiag hoff hsymm i hμ₀
        (UniversalEnvelopingAlgebra.ι ℚ (rankOneRoot A i b)))
      (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup
      (fun n _ hv ↦
        TauCeti.UniversalEnvelopingAlgebra.dividedPower_apply_mem_of_kostantForm_apply_mem
          (rankOneRoot A i) (rankOneCartan A i) (rankOneRep A hdiag hoff hsymm i hμ₀)
          (fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw)
          b n hv) t z = z := by
  obtain ⟨hE0, hF0⟩ := rankOneRep_roots_eq_zero_of_cartan_eq_zero A hdiag hoff hsymm i hμ₀ hH0
  have h1 : rankOneRep A hdiag hoff hsymm i hμ₀
      (UniversalEnvelopingAlgebra.ι ℚ (rankOneRoot A i b)) ^ 1 = 0 := by
    rw [pow_one]; cases b <;> assumption
  rw [TauCeti.baseChangeExp_of_pow_eq_zero _ _ _ h1, Finset.sum_range_one]
  simp

private theorem hwtR_rankOne_eq_self (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0)
    (hH0 : rankOneRep A hdiag hoff hsymm i hμ₀
      (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)) = 0)
    (z : k ⊗[ℤ] (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup) :
    hwtR k A hdiag hoff hsymm i
        ((hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k z) =
      (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k z := by
  rw [hwtR_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
    TauCeti.UniversalEnvelopingAlgebra.kostantWeylGL_val,
    TauCeti.UniversalEnvelopingAlgebra.kostantWeylPoints_toLinearMap_eq,
    mul_apply_eq_comp, mul_apply_eq_comp,
    baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 true 1,
    baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 false (-1),
    baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 true 1]

private theorem hwtX_comp_rankOneIncl_param (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) (t : k)
    (z : k ⊗[ℤ] (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup) :
    hwtX k A hdiag hoff hsymm i t
        ((hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k z) =
      (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k
        ((TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam (rankOneRoot A i)
          (rankOneCartan A i) (rankOneRep A hdiag hoff hsymm i hμ₀)
          (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup
          (fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw)
          true (isNilpotent_rankOneRep_true A hdiag hoff hsymm i hμ₀) (CommAlgCat.of ℤ k)
          (Multiplicative.ofAdd t)).val z) := by
  have hv := TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam_val_apply
    (rankOneRoot A i) (rankOneCartan A i) (rankOneRep A hdiag hoff hsymm i hμ₀)
    (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup
    (fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw)
    true (isNilpotent_rankOneRep_true A hdiag hoff hsymm i hμ₀) (CommAlgCat.of ℤ k)
    (Multiplicative.ofAdd t) z
  change _ = (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k _
  rw [hv]
  exact hwtX_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀ t z

private theorem hwtY_comp_rankOneIncl_param (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) (t : k)
    (z : k ⊗[ℤ] (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup) :
    hwtY k A hdiag hoff hsymm i t
        ((hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k z) =
      (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k
        ((TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam (rankOneRoot A i)
          (rankOneCartan A i) (rankOneRep A hdiag hoff hsymm i hμ₀)
          (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup
          (fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw)
          false (isNilpotent_rankOneRep_false A hdiag hoff hsymm i hμ₀) (CommAlgCat.of ℤ k)
          (Multiplicative.ofAdd t)).val z) := by
  have hv := TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam_val_apply
    (rankOneRoot A i) (rankOneCartan A i) (rankOneRep A hdiag hoff hsymm i hμ₀)
    (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup
    (fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw)
    false (isNilpotent_rankOneRep_false A hdiag hoff hsymm i hμ₀) (CommAlgCat.of ℤ k)
    (Multiplicative.ofAdd t) z
  change _ = (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀).baseChange k _
  rw [hv]
  exact hwtY_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀ t z

/-- Conjugating `hwtX k ... i c` by `(hwtR k ... i)⁻¹` gives `hwtY k ... i (-c)`. -/
theorem hwtR_inv_conj_hwtX_eq_hwtY [Finite B] (i : B) (c : k) :
    (hwtR k A hdiag hoff hsymm i)⁻¹ * hwtX k A hdiag hoff hsymm i c *
        hwtR k A hdiag hoff hsymm i =
      hwtY k A hdiag hoff hsymm i (-c) := by
  refine hwtBaseChange_rankOne_cases k A hdiag hoff hsymm i
    (fun β x _ x₀ _ hμ₀ htmul hH0 ↦ ?_) (fun β x _ x₀ _ hμ₀ htmul hT ↦ ?_)
  · change (hwtR k A hdiag hoff hsymm i)⁻¹
        (hwtX k A hdiag hoff hsymm i c (hwtR k A hdiag hoff hsymm i ((1 : k) ⊗ₜ[ℤ] x))) =
      hwtY k A hdiag hoff hsymm i (-c) ((1 : k) ⊗ₜ[ℤ] x)
    rw [htmul, hwtR_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0,
      hwtX_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
      baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 true c,
      hwtY_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
      baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 false (-c)]
    apply (hwtR k A hdiag hoff hsymm i).injective
    change hwtR k A hdiag hoff hsymm i ((hwtR k A hdiag hoff hsymm i).symm _) = _
    rw [(hwtR k A hdiag hoff hsymm i).apply_symm_apply,
      hwtR_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0]
  · change (hwtR k A hdiag hoff hsymm i)⁻¹
        (hwtX k A hdiag hoff hsymm i c (hwtR k A hdiag hoff hsymm i ((1 : k) ⊗ₜ[ℤ] x))) =
      hwtY k A hdiag hoff hsymm i (-c) ((1 : k) ⊗ₜ[ℤ] x)
    have hconj :=
      TauCeti.UniversalEnvelopingAlgebra.kostantWeylParam_conj_kostantRootSubgroupParam_e
        (rankOneRoot A i) (rankOneCartan A i) (rankOneRep A hdiag hoff hsymm i hμ₀) _
        (fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw)
        (isNilpotent_rankOneRep_true A hdiag hoff hsymm i hμ₀)
        (isNilpotent_rankOneRep_false A hdiag hoff hsymm i hμ₀) _ _
        (isCartanWeightVector_rankOneBasis A hdiag hoff hsymm i hμ₀) hT
        (rankOne_lie_cartan_true A i) (rankOne_lie_cartan_false A i) (CommAlgCat.of ℤ k) (-1) c
    rw [← TauCeti.UniversalEnvelopingAlgebra.kostantWeylParam_inv,
      TauCeti.UniversalEnvelopingAlgebra.kostantWeylParam_one, inv_inv] at hconj
    simp only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_sq, one_pow, one_mul] at hconj
    rw [htmul, hwtR_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
      hwtX_comp_rankOneIncl_param k A hdiag hoff hsymm i hμ₀ c,
      hwtR_inv_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
      hwtY_comp_rankOneIncl_param k A hdiag hoff hsymm i hμ₀ (-c)]
    congr 1
    rw [← mul_apply_eq_comp, ← Units.val_mul, ← mul_apply_eq_comp, ← Units.val_mul]
    exact LinearMap.congr_fun (congrArg Units.val hconj) ((1 : k) ⊗ₜ[ℤ] x₀)

section TorusAndBruhat

variable [Fintype B]

/-- The simple Weyl reflection `s ↦ s * Pi.mulSingle i (∏ j, s j ^ A j i)⁻¹` on split-torus
points `B → kˣ`. -/
noncomputable def weylReflectTorus (s : B → kˣ) (i : B) : B → kˣ :=
  TauCeti.weylReflectTorusPoint (fun j ↦ A j i) i s

/-- Definitional unfolding of `weylReflectTorus`. -/
theorem weylReflectTorus_def (s : B → kˣ) (i : B) :
    weylReflectTorus k A s i = s * Pi.mulSingle i (∏ j : B, s j ^ A j i)⁻¹ := by
  rw [weylReflectTorus, TauCeti.weylReflectTorusPoint_apply, TauCeti.torusCharacter_def]

/-- Conjugating a torus element `hwtT k ... s` by `hwtR k ... i` reflects the torus parameter via
`weylReflectTorus`. -/
theorem hwtR_conj_hwtT (i : B) (s : B → kˣ) :
    hwtR k A hdiag hoff hsymm i * hwtT k A hdiag hoff hsymm s * (hwtR k A hdiag hoff hsymm i)⁻¹ =
      hwtT k A hdiag hoff hsymm (weylReflectTorus k A s i) := by
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun δ x hx ↦ ?_
  have hmem := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  by_cases hbot : hwtDeg A (fun _ ↦ 1) δ = ⊥
  · have hx0 : x = 0 := by
      apply Subtype.ext
      have h1 := (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hx
      rwa [hbot, Submodule.mem_bot] at h1
    simp [hx0]
  · have hnonneg := cartanAffineStep_nonneg_of_hwtDeg_ne_bot A hdiag hoff hsymm i hbot
    let β : B →₀ ℕ := (cartanAffineStep A i (natToIntRootDeg δ)).mapRange Int.toNat rfl
    have hβ : natToIntRootDeg β = cartanAffineStep A i (natToIntRootDeg δ) := by
      ext r; simp only [β, natToIntRootDeg_apply, Finsupp.mapRange_apply]
      exact Int.toNat_of_nonneg (hnonneg r)
    have hinv_mem : (hwtR k A hdiag hoff hsymm i)⁻¹ ((1 : k) ⊗ₜ[ℤ] x) ∈
        hwtBaseDeg k A hdiag hoff hsymm β :=
      hwtR_inv_apply_mem_hwtBaseDeg k A hdiag hoff hsymm i hβ hmem
    change (hwtR k A hdiag hoff hsymm i) (hwtT k A hdiag hoff hsymm s
        ((hwtR k A hdiag hoff hsymm i)⁻¹ ((1 : k) ⊗ₜ[ℤ] x))) =
      hwtT k A hdiag hoff hsymm (weylReflectTorus k A s i) ((1 : k) ⊗ₜ[ℤ] x)
    rw [hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm s hinv_mem, map_smul,
      show (hwtR k A hdiag hoff hsymm i)⁻¹ = (hwtR k A hdiag hoff hsymm i).symm from rfl,
      (hwtR k A hdiag hoff hsymm i).apply_symm_apply,
      hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm (weylReflectTorus k A s i) hmem]
    congr 1
    have hwt_eq : ∀ j : B, hwtWeight A j β = hwtWeight A j δ - A j i * hwtWeight A i δ := by
      intro j
      rw [hwtWeight_eq_natToIntRootDeg, hwtWeight_eq_natToIntRootDeg, hβ, cartanAffineStep_def,
        ← hwtWeight_eq_natToIntRootDeg]
      have hsum : ∑ r ∈ (natToIntRootDeg δ + hwtWeight A i δ • Finsupp.single i (1 : ℤ)).support,
            A j r * (natToIntRootDeg δ + hwtWeight A i δ • Finsupp.single i (1 : ℤ)) r =
          (∑ r ∈ (natToIntRootDeg δ).support, A j r * (natToIntRootDeg δ) r) +
            A j i * hwtWeight A i δ := by
        change (natToIntRootDeg δ + hwtWeight A i δ • Finsupp.single i (1 : ℤ)).sum
            (fun r c ↦ A j r * c) =
          (natToIntRootDeg δ).sum (fun r c ↦ A j r * c) + A j i * hwtWeight A i δ
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
          Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
      rw [hsum]; ring
    have hchar : TauCeti.torusCharacter (weylReflectTorus k A s i) (fun j ↦ hwtWeight A j δ) =
        TauCeti.torusCharacter s (fun j ↦ hwtWeight A j β) := by
      rw [weylReflectTorus,
        TauCeti.torusCharacter_weylReflectTorusPoint (fun j ↦ A j i) i s
          (fun j ↦ hwtWeight A j δ)]
      congr 1
      funext j
      simp [hwt_eq j, mul_comm]
    have hval := congrArg (Units.coeHom k) hchar
    simp only [TauCeti.torusCharacter_def, map_prod, map_zpow, Units.coeHom_apply] at hval
    exact hval.symm

/-- Conjugating `hwtX k ... i c` by `hwtT k ... s` rescales the parameter by
`∏ j : B, (s j : k) ^ (A j i)`. -/
theorem hwtT_conj_hwtX (s : B → kˣ) (i : B) (c : k) :
    hwtT k A hdiag hoff hsymm s * hwtX k A hdiag hoff hsymm i c *
        (hwtT k A hdiag hoff hsymm s)⁻¹ =
      hwtX k A hdiag hoff hsymm i ((∏ j : B, (s j : k) ^ (A j i)) * c) := by
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ x hx ↦ ?_
  have hmem := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  have hinv : (hwtT k A hdiag hoff hsymm s)⁻¹ ((1 : k) ⊗ₜ[ℤ] x) =
      (∏ j : B, (s j : k) ^ (-hwtWeight A j γ)) • ((1 : k) ⊗ₜ[ℤ] x) := by
    have hs : (hwtT k A hdiag hoff hsymm s)⁻¹ = hwtT k A hdiag hoff hsymm s⁻¹ := by
      rw [inv_eq_iff_mul_eq_one, ← hwtT_mul, mul_inv_cancel, hwtT_one]
    rw [hs, hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm s⁻¹ hmem]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [zpow_neg]
  change (hwtT k A hdiag hoff hsymm s)
      (hwtX k A hdiag hoff hsymm i c ((hwtT k A hdiag hoff hsymm s)⁻¹ ((1 : k) ⊗ₜ[ℤ] x))) =
    hwtX k A hdiag hoff hsymm i ((∏ j : B, (s j : k) ^ A j i) * c) ((1 : k) ⊗ₜ[ℤ] x)
  rw [hinv, map_smul, map_smul,
    hwtX_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm i c hmem,
    hwtX_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm i _ hmem,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hle : n ≤ γ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hdeg_div : TauCeti.Associative.dividedPower n
      (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A i)) ∈
      serreUEADeg A (natToIntRootDeg (Finsupp.single i n)) := by
    rw [TauCeti.Associative.dividedPower_def]
    refine Submodule.smul_mem _ _ ?_
    have hpow : ∀ m : ℕ, UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A i) ^ m ∈
        serreUEADeg A (natToIntRootDeg (Finsupp.single i m)) := fun m ↦ by
      induction m with
      | zero =>
        simp only [pow_zero, Finsupp.single_zero, natToIntRootDeg_zero]
        exact SetLike.GradedOne.one_mem
      | succ m ih =>
        rw [pow_succ', show natToIntRootDeg (Finsupp.single i (m + 1)) =
          Finsupp.single i 1 + natToIntRootDeg (Finsupp.single i m) by
          simp only [natToIntRootDeg_single, ← Finsupp.single_add, Nat.cast_add, Nat.cast_one,
            add_comm]]
        exact SetLike.GradedMul.mul_mem
          (ι_mem_serreUEADeg A (serreE_mem_serreLieDeg A i)) ih
    exact hpow n
  have hterm_mem := hwtBaseEnd_apply_mem_hwtBaseDeg k A hdiag hoff hsymm
    ⟨TauCeti.Associative.dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A i)),
      TauCeti.dividedPower_serreE_mem A i n⟩ hdeg_div hmem
  rw [map_smul, hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm s hterm_mem, smul_smul, smul_smul]
  congr 1
  have hwt_sub : ∀ j : B, hwtWeight A j (γ - Finsupp.single i n) =
      hwtWeight A j γ + A j i * (n : ℤ) := fun j ↦ by
    have hadd : (γ - Finsupp.single i n) + Finsupp.single i n = γ := by
      ext r; by_cases hri : r = i
      · subst hri; simp; omega
      · simp [hri]
    have h1 := hwtWeight_add_single A j i (γ - Finsupp.single i n) n
    rw [hadd] at h1
    omega
  calc (∏ j : B, (s j : k) ^ (-hwtWeight A j γ)) * c ^ n *
        (∏ j : B, (s j : k) ^ (hwtWeight A j (γ - Finsupp.single i n)))
      = ((∏ j : B, (s j : k) ^ (-hwtWeight A j γ)) *
          (∏ j : B, (s j : k) ^ (hwtWeight A j γ + A j i * (n : ℤ)))) * c ^ n := by
        simp_rw [hwt_sub]; ring
    _ = (∏ j : B, (s j : k) ^ (A j i * (n : ℤ))) * c ^ n := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← zpow_add₀ (s j).ne_zero]
        ring_nf
    _ = ((∏ j : B, (s j : k) ^ A j i) * c) ^ n := by
        rw [mul_pow, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [zpow_mul, zpow_natCast]

private theorem hwtT_single_eq_self_of_cartan_eq_zero (i : B) {β : B →₀ ℕ}
    {x : hwtLattice A hdiag hoff hsymm} (hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm β)
    {x₀ : hwtRankOneLattice A hdiag hoff hsymm i (β.erase i)}
    (hx₀ : hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i) x₀ = x)
    (hμ₀ : (β.erase i) i = 0)
    (hH0 : rankOneRep A hdiag hoff hsymm i hμ₀
      (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)) = 0) (u : kˣ) :
    hwtT k A hdiag hoff hsymm (Pi.mulSingle i u) ((1 : k) ⊗ₜ[ℤ] x) = (1 : k) ⊗ₜ[ℤ] x := by
  by_cases hxzero : (x : hwtSpace A (fun _ ↦ 1)) = 0
  · have : x = 0 := Subtype.ext hxzero
    simp [this]
  · have hwt0 : hwtWeight A i β = 0 := by
      have hHval : hwtH A (fun _ ↦ 1) i (x : hwtSpace A (fun _ ↦ 1)) = 0 := by
        have hfun := LinearMap.congr_fun hH0 x₀.1
        rw [rankOneRep_ι_cartan] at hfun
        have h2 := congrArg Subtype.val hfun
        have hx0val : (x₀.1 : hwtSpace A (fun _ ↦ 1)) = (x : hwtSpace A (fun _ ↦ 1)) := by
          rw [← coe_hwtRankOneLatticeIncl A hdiag hoff hsymm i (β.erase i) x₀, hx₀]
        simpa [hx0val] using h2
      rw [hwtH_apply_of_mem_hwtDeg_weight A i ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hx)]
        at hHval
      exact_mod_cast (smul_eq_zero.mp hHval).resolve_right hxzero
    rw [hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm _
      (tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx)]
    have hprod : ∏ j : B, ((Pi.mulSingle i u : B → kˣ) j : k) ^ hwtWeight A j β = 1 := by
      rw [Finset.prod_eq_single i]
      · simp [hwt0]
      · intro j _ hji; simp [Pi.mulSingle_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod, one_smul]

private theorem rankOne_kostant_sq_and_bruhat (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0)
    (hT : IsSl2Triple
      (rankOneRep A hdiag hoff hsymm i hμ₀
        (UniversalEnvelopingAlgebra.ι ℚ (rankOneCartan A i i)))
      (rankOneRep A hdiag hoff hsymm i hμ₀
        (UniversalEnvelopingAlgebra.ι ℚ (rankOneRoot A i true)))
      (rankOneRep A hdiag hoff hsymm i hμ₀
        (UniversalEnvelopingAlgebra.ι ℚ (rankOneRoot A i false)))) :
    let r := rankOneRoot A i
    let h := rankOneCartan A i
    let ρ := rankOneRep A hdiag hoff hsymm i hμ₀
    let M := (hwtRankOneLattice A hdiag hoff hsymm i μ₀).toAddSubgroup
    let hM := fun _ hu _ hw ↦ rankOneRep_kostantForm_mem A hdiag hoff hsymm i hμ₀ hu hw
    let hnt := isNilpotent_rankOneRep_true A hdiag hoff hsymm i hμ₀
    let hnf := isNilpotent_rankOneRep_false A hdiag hoff hsymm i hμ₀
    let b := rankOneBasis A hdiag hoff hsymm i μ₀
    let wt := rankOneWeight A hdiag hoff hsymm i μ₀
    (TauCeti.UniversalEnvelopingAlgebra.kostantWeylGL r h ρ M hM hnt hnf (CommAlgCat.of ℤ k) *
        TauCeti.UniversalEnvelopingAlgebra.kostantWeylGL r h ρ M hM hnt hnf (CommAlgCat.of ℤ k) =
      TauCeti.UniversalEnvelopingAlgebra.kostantCoordinateCocharacter M b wt
        (CommAlgCat.of ℤ k) i (-1)) ∧
    (∀ u : kˣ,
      TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam r h ρ M hM false hnf
          (CommAlgCat.of ℤ k) (Multiplicative.ofAdd (u : k)) =
        TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam r h ρ M hM true hnt
          (CommAlgCat.of ℤ k) (Multiplicative.ofAdd ((u⁻¹ : kˣ) : k)) *
        TauCeti.UniversalEnvelopingAlgebra.kostantCoordinateCocharacter M b wt
          (CommAlgCat.of ℤ k) i (-u⁻¹) *
        TauCeti.UniversalEnvelopingAlgebra.kostantWeylGL r h ρ M hM hnt hnf (CommAlgCat.of ℤ k) *
        TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam r h ρ M hM true hnt
          (CommAlgCat.of ℤ k) (Multiplicative.ofAdd ((u⁻¹ : kˣ) : k))) := by
  open TauCeti.UniversalEnvelopingAlgebra in
  exact ⟨kostantWeylGL_mul_self
      _ _ _ _ _ _ _ _ _ (isCartanWeightVector_rankOneBasis A hdiag hoff hsymm i hμ₀) hT
      (rankOne_lie_cartan_true A i) (rankOne_lie_cartan_false A i) (CommAlgCat.of ℤ k),
    fun u ↦ kostantRootSubgroupParam_f_eq_mul_kostantCoordinateCocharacter_mul_kostantWeylGL_mul
      _ _ _ _ _ _ _ _ _ (isCartanWeightVector_rankOneBasis A hdiag hoff hsymm i hμ₀) hT
      (rankOne_lie_cartan_true A i) (rankOne_lie_cartan_false A i) (CommAlgCat.of ℤ k) u⟩

/-- The square of `hwtR k ... i` equals the coroot torus element
`hwtT k ... (Pi.mulSingle i (-1))`. -/
theorem hwtR_sq (i : B) :
    hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm i =
      hwtT k A hdiag hoff hsymm (Pi.mulSingle i (-1)) := by
  refine hwtBaseChange_rankOne_cases k A hdiag hoff hsymm i
    (fun β x hx x₀ hx₀ hμ₀ htmul hH0 ↦ ?_) (fun β x _ x₀ _ hμ₀ htmul hT ↦ ?_)
  · have hR1 : hwtR k A hdiag hoff hsymm i ((1 : k) ⊗ₜ[ℤ] x) = (1 : k) ⊗ₜ[ℤ] x := by
      rw [htmul, hwtR_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0]
    have hT1 := hwtT_single_eq_self_of_cartan_eq_zero k A hdiag hoff hsymm i hx hx₀ hμ₀ hH0 (-1)
    change hwtR k A hdiag hoff hsymm i (hwtR k A hdiag hoff hsymm i ((1 : k) ⊗ₜ[ℤ] x)) =
      hwtT k A hdiag hoff hsymm (Pi.mulSingle i (-1)) ((1 : k) ⊗ₜ[ℤ] x)
    rw [hR1, hR1, hT1]
  · have hsq := (rankOne_kostant_sq_and_bruhat k A hdiag hoff hsymm i hμ₀ hT).1
    change hwtR k A hdiag hoff hsymm i (hwtR k A hdiag hoff hsymm i ((1 : k) ⊗ₜ[ℤ] x)) =
      hwtT k A hdiag hoff hsymm (Pi.mulSingle i (-1)) ((1 : k) ⊗ₜ[ℤ] x)
    rw [htmul, hwtR_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
      hwtR_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀, hwtT_comp_rankOneIncl]
    congr 1
    rw [← mul_apply_eq_comp, ← Units.val_mul,
      ← TauCeti.UniversalEnvelopingAlgebra.kostantCoordinateCocharacter_apply]
    exact LinearMap.congr_fun (congrArg Units.val hsq) ((1 : k) ⊗ₜ[ℤ] x₀)

/-- **Rank-one Bruhat identity on `hwtBaseChange`**: for `c ≠ 0`,
`(hwtR k i)⁻¹ * hwtX k i c * hwtR k i =
  hwtX k i (-c⁻¹) * hwtT k (Pi.mulSingle i (Units.mk0 c hc)⁻¹) * hwtR k i * hwtX k i (-c⁻¹)`. -/
theorem hwtR_inv_conj_hwtX_bruhat (i : B) {c : k} (hc : c ≠ 0) :
    (hwtR k A hdiag hoff hsymm i)⁻¹ * hwtX k A hdiag hoff hsymm i c *
        hwtR k A hdiag hoff hsymm i =
      hwtX k A hdiag hoff hsymm i (-c⁻¹) *
        hwtT k A hdiag hoff hsymm (Pi.mulSingle i (Units.mk0 c hc)⁻¹) *
        hwtR k A hdiag hoff hsymm i *
        hwtX k A hdiag hoff hsymm i (-c⁻¹) := by
  rw [hwtR_inv_conj_hwtX_eq_hwtY]
  refine hwtBaseChange_rankOne_cases k A hdiag hoff hsymm i
    (fun β x hx x₀ hx₀ hμ₀ htmul hH0 ↦ ?_) (fun β x _ x₀ _ hμ₀ htmul hT ↦ ?_)
  · have hX1 : hwtX k A hdiag hoff hsymm i (-c⁻¹) ((1 : k) ⊗ₜ[ℤ] x) = (1 : k) ⊗ₜ[ℤ] x := by
      rw [htmul, hwtX_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
        baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 true (-c⁻¹)]
    have hY1 : hwtY k A hdiag hoff hsymm i (-c) ((1 : k) ⊗ₜ[ℤ] x) = (1 : k) ⊗ₜ[ℤ] x := by
      rw [htmul, hwtY_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀,
        baseChangeExp_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0 false (-c)]
    have hR1 : hwtR k A hdiag hoff hsymm i ((1 : k) ⊗ₜ[ℤ] x) = (1 : k) ⊗ₜ[ℤ] x := by
      rw [htmul, hwtR_rankOne_eq_self k A hdiag hoff hsymm i hμ₀ hH0]
    have hT1 := hwtT_single_eq_self_of_cartan_eq_zero k A hdiag hoff hsymm i hx hx₀ hμ₀ hH0
      (Units.mk0 c hc)⁻¹
    change hwtY k A hdiag hoff hsymm i (-c) ((1 : k) ⊗ₜ[ℤ] x) =
      hwtX k A hdiag hoff hsymm i (-c⁻¹)
        (hwtT k A hdiag hoff hsymm (Pi.mulSingle i (Units.mk0 c hc)⁻¹)
          (hwtR k A hdiag hoff hsymm i
            (hwtX k A hdiag hoff hsymm i (-c⁻¹) ((1 : k) ⊗ₜ[ℤ] x))))
    rw [hY1, hX1, hR1, hT1, hX1]
  · let u : kˣ := -(Units.mk0 c hc)
    have hu_val : (u : k) = -c := by simp [u]
    have hu_inv_val : ((u⁻¹ : kˣ) : k) = -c⁻¹ := by
      simp [u, Units.val_inv_eq_inv_val]
    have hneguinv : -u⁻¹ = (Units.mk0 c hc)⁻¹ := by simp [u]
    have hbr := (rankOne_kostant_sq_and_bruhat k A hdiag hoff hsymm i hμ₀ hT).2 u
    change hwtY k A hdiag hoff hsymm i (-c) ((1 : k) ⊗ₜ[ℤ] x) =
      hwtX k A hdiag hoff hsymm i (-c⁻¹)
        (hwtT k A hdiag hoff hsymm (Pi.mulSingle i (Units.mk0 c hc)⁻¹)
          (hwtR k A hdiag hoff hsymm i
            (hwtX k A hdiag hoff hsymm i (-c⁻¹) ((1 : k) ⊗ₜ[ℤ] x))))
    rw [htmul, hwtY_comp_rankOneIncl_param k A hdiag hoff hsymm i hμ₀ (-c),
      hwtX_comp_rankOneIncl_param k A hdiag hoff hsymm i hμ₀ (-c⁻¹),
      hwtR_comp_rankOneIncl k A hdiag hoff hsymm i hμ₀, hwtT_comp_rankOneIncl,
      hwtX_comp_rankOneIncl_param k A hdiag hoff hsymm i hμ₀ (-c⁻¹)]
    congr 1
    rw [← hu_val, ← hu_inv_val, ← hneguinv,
      ← TauCeti.UniversalEnvelopingAlgebra.kostantCoordinateCocharacter_apply]
    have hval := LinearMap.congr_fun (congrArg Units.val hbr) ((1 : k) ⊗ₜ[ℤ] x₀)
    simpa only [Units.val_mul, mul_apply_eq_comp] using hval

end TorusAndBruhat

/-! ### 3. Kostant-Form Intertwining and Reduced-Word Separation -/

section ConjugationAndWords

private theorem pow_mul_eq_sum_choose_ad_pow {R : Type*} [Ring R] (a b : R) (n : ℕ) :
    a ^ n * b = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep : ∀ j : ℕ, a * ((n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j))) =
        (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n - j)) +
          (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j + 1)) := fun j ↦ by
      have hcomm : a * (LieAlgebra.ad ℤ R a ^ j) b =
          (LieAlgebra.ad ℤ R a ^ (j + 1)) b + (LieAlgebra.ad ℤ R a ^ j) b * a := by
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
        change a * _ = (a * _ - _ * a) + _ * a
        abel
      calc a * ((n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j)))
          = (a * (n.choose j : R)) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j)) := by
            rw [mul_assoc]
        _ = ((n.choose j : R) * a) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j)) := by
            rw [Nat.cast_comm]
        _ = (n.choose j : R) * ((a * (LieAlgebra.ad ℤ R a ^ j) b) * a ^ (n - j)) := by
            rw [mul_assoc, mul_assoc]
        _ = (n.choose j : R) *
              (((LieAlgebra.ad ℤ R a ^ (j + 1)) b + (LieAlgebra.ad ℤ R a ^ j) b * a) *
                a ^ (n - j)) := by rw [hcomm]
        _ = _ := by
            rw [add_mul, mul_add, mul_assoc, ← pow_succ']
    simp_rw [hstep, Finset.sum_add_distrib]
    have hshift : ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n - j)) =
        (∑ j ∈ Finset.range n,
            (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n - j))) +
          (LieAlgebra.ad ℤ R a ^ (n + 1)) b * a ^ 0 := by
      rw [Finset.sum_range_succ]
      simp
    have hsplit : ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n - j + 1)) =
        (b * a ^ (n + 1)) +
          ∑ j ∈ Finset.range n,
            (n.choose (j + 1) : R) *
              ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n - (j + 1) + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hshift, hsplit]
    have hmid : (∑ j ∈ Finset.range n,
          (n.choose j : R) * ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n - j))) +
        (∑ j ∈ Finset.range n,
          (n.choose (j + 1) : R) * ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n - (j + 1) + 1))) =
        ∑ j ∈ Finset.range n,
          ((Nat.choose (n + 1) (j + 1) : R) *
            ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n + 1 - (j + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have hexp1 : n - (j + 1) + 1 = n - j := by omega
      have hexp2 : n + 1 - (j + 1) = n - j := by omega
      rw [hexp1, hexp2, ← add_mul, Nat.choose_succ_succ, Nat.cast_add]
    have hrhs : ∑ j ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose j : R) * ((LieAlgebra.ad ℤ R a ^ j) b * a ^ (n + 1 - j)) =
        (b * a ^ (n + 1)) +
          (∑ j ∈ Finset.range n,
            ((n + 1).choose (j + 1) : R) *
              ((LieAlgebra.ad ℤ R a ^ (j + 1)) b * a ^ (n + 1 - (j + 1)))) +
          ((LieAlgebra.ad ℤ R a ^ (n + 1)) b * a ^ 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [add_comm, add_left_comm]
    rw [hrhs, ← hmid]
    abel

private theorem locallyNilpotentExp_intertwine_taylorExp {L V : Type*}
    [LieRing L] [LieAlgebra ℚ L] [AddCommGroup V] [Module ℚ V]
    (ρL : L →ₗ⁅ℚ⁆ Module.End ℚ V) (e : L)
    (had : ∀ x : L, ∃ n, (LieDerivation.ad ℚ L e)^[n] x = 0)
    (hf : ∀ v : V, ∃ n, (ρL e ^ n) v = 0) (x : L) (v : V) :
    Module.End.locallyNilpotentExp (ρL e) hf (ρL x v) =
      ρL (LieDerivation.taylorExp (LieDerivation.ad ℚ L e) had x)
        (Module.End.locallyNilpotentExp (ρL e) hf v) := by
  obtain ⟨N₁, hN₁⟩ := had x
  obtain ⟨N₂, hN₂⟩ := hf v
  have had_map : ∀ j : ℕ,
      ρL ((LieDerivation.ad ℚ L e)^[j] x) =
        (LieAlgebra.ad ℤ (Module.End ℚ V) (ρL e) ^ j) (ρL x) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
        LieDerivation.ad_apply_apply, LieHom.map_lie, ih]
  have had_zero : ∀ j ≥ N₁, (LieAlgebra.ad ℤ (Module.End ℚ V) (ρL e) ^ j) (ρL x) = 0 := by
    intro j hj
    rw [← had_map j]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, Function.iterate_add_apply, hN₁]
    have h0 : ∀ m : ℕ, (LieDerivation.ad ℚ L e)^[m] 0 = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0 d, map_zero]
  have hf_zero : ∀ m ≥ N₂, (ρL e ^ m) v = 0 := fun m hm ↦
    Module.End.pow_map_zero_of_le hm hN₂
  have hkill : (ρL e ^ (N₁ + N₂)) (ρL x v) = 0 := by
    rw [← mul_apply_eq_comp, pow_mul_eq_sum_choose_ad_pow, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    by_cases h1 : N₁ ≤ j
    · rw [had_zero j h1, LinearMap.zero_apply, map_zero]
    · have h2 : N₂ ≤ N₁ + N₂ - j := by omega
      rw [hf_zero _ h2, map_zero, map_zero]
  have hrhs : ρL (LieDerivation.taylorExp (LieDerivation.ad ℚ L e) had x) =
      ∑ j ∈ Finset.range N₁,
        (j.factorial : ℚ)⁻¹ • (LieAlgebra.ad ℤ (Module.End ℚ V) (ρL e) ^ j) (ρL x) := by
    rw [LieDerivation.taylorExp_apply_eq_sum _ had hN₁, ← LieHom.coe_toLinearMap, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LieHom.coe_toLinearMap, had_map]
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ hf hkill, hrhs,
    Module.End.locallyNilpotentExp_apply_eq_sum _ hf hN₂, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, map_sum, map_smul]
  have hdiv : ∀ n : ℕ, (n.factorial : ℚ)⁻¹ • (ρL e ^ n) (ρL x v) =
      ∑ j ∈ Finset.range (n + 1),
        ((j.factorial : ℚ)⁻¹ • (LieAlgebra.ad ℤ (Module.End ℚ V) (ρL e) ^ j) (ρL x))
          (((n - j).factorial : ℚ)⁻¹ • (ρL e ^ (n - j)) v) := fun n ↦ by
    rw [← mul_apply_eq_comp, pow_mul_eq_sum_choose_ad_pow, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, map_smul, smul_smul]
    have hnat : ((n.choose j : Module.End ℚ V)) = (n.choose j : ℚ) • (1 : Module.End ℚ V) := by
      ext w; simp [Nat.cast_smul_eq_nsmul]
    rw [hnat, LinearMap.smul_apply, one_apply_eq_self, smul_smul]
    congr 1
    have hfac : (n.choose j : ℚ) * ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) =
        (n.factorial : ℚ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    linarith [hfac]
  simp_rw [hdiv]
  let g : ℕ → ℕ → V := fun j m ↦
    ((j.factorial : ℚ)⁻¹ • (LieAlgebra.ad ℤ (Module.End ℚ V) (ρL e) ^ j) (ρL x))
      ((m.factorial : ℚ)⁻¹ • (ρL e ^ m) v)
  have hg_zero : ∀ j m, N₁ + N₂ ≤ j + m → g j m = 0 := fun j m h ↦ by
    dsimp only [g]
    by_cases h1 : N₁ ≤ j
    · rw [had_zero j h1, smul_zero, LinearMap.zero_apply]
    · have h2 : N₂ ≤ m := by omega
      rw [hf_zero m h2, smul_zero, map_zero]
  have hrhs_simp : ∑ j ∈ Finset.range N₁, (j.factorial : ℚ)⁻¹ •
        ∑ m ∈ Finset.range N₂, (m.factorial : ℚ)⁻¹ •
          ((LieAlgebra.ad ℤ (Module.End ℚ V) (ρL e) ^ j) (ρL x)) ((ρL e ^ m) v) =
      ∑ j ∈ Finset.range N₁, ∑ m ∈ Finset.range N₂, g j m := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [g]
    rw [LinearMap.smul_apply, map_smul, smul_comm]
  rw [hrhs_simp]
  change ∑ n ∈ Finset.range (N₁ + N₂), ∑ j ∈ Finset.range (n + 1), g j (n - j) =
    ∑ j ∈ Finset.range N₁, ∑ m ∈ Finset.range N₂, g j m
  rw [← Finset.sum_product']
  have hrhs_ext : ∑ p ∈ Finset.range N₁ ×ˢ Finset.range N₂, g p.1 p.2 =
      ∑ p ∈ Finset.range (N₁ + N₂) ×ˢ Finset.range (N₁ + N₂), g p.1 p.2 := by
    refine Finset.sum_subset
      (Finset.product_subset_product (Finset.range_mono (Nat.le_add_right _ _))
        (Finset.range_mono (Nat.le_add_left _ _))) ?_
    rintro ⟨j, m⟩ _ hnot
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hnot
    dsimp only [g]
    rcases hnot with h1 | h2
    · rw [had_zero j h1, smul_zero, LinearMap.zero_apply]
    · rw [hf_zero m h2, smul_zero, map_zero]
  rw [hrhs_ext]
  let T : Finset (ℕ × ℕ) := (Finset.range (N₁ + N₂) ×ˢ Finset.range (N₁ + N₂)).filter
    fun p ↦ p.1 + p.2 < N₁ + N₂
  have hT_eq : ∑ p ∈ Finset.range (N₁ + N₂) ×ˢ Finset.range (N₁ + N₂), g p.1 p.2 =
      ∑ p ∈ T, g p.1 p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hge : N₁ + N₂ ≤ p.1 + p.2 := by
      simp only [T, Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot hp
    exact hg_zero p.1 p.2 hge
  rw [hT_eq, Finset.sum_sigma']
  refine (Finset.sum_nbij' (fun p : Σ n : ℕ, ℕ ↦ (p.2, p.1 - p.2))
    (fun q : ℕ × ℕ ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_)
  · rintro ⟨n, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨j, m⟩ hq
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨hq.2, by omega⟩
  · rintro ⟨n, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hjn : j + (n - j) = n := by omega
    exact Sigma.ext hjn (heq_of_eq rfl)
  · rintro ⟨j, m⟩ _
    exact Prod.ext rfl (Nat.add_sub_cancel_left j m)
  · rintro ⟨n, j⟩ _
    rfl

private theorem hwtWeylOp_intertwine_hwtRep (i : B)
    (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) (v : hwtSpace A (fun _ ↦ 1)) :
    hwtWeylOp A hdiag hoff hsymm i (hwtRep A hdiag hoff hsymm u v) =
      hwtRep A hdiag hoff hsymm
        (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ
          ((TauCeti.isSerreSystem_serre ℚ A).weylAut
            (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i) u)
        (hwtWeylOp A hdiag hoff hsymm i v) := by
  let wLie := (TauCeti.isSerreSystem_serre ℚ A).weylAut
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i
  let ρL : Matrix.ToLieAlgebra ℚ A →ₗ⁅ℚ⁆ Module.End ℚ (hwtSpace A (fun _ ↦ 1)) :=
    { toFun := fun z ↦ hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ z)
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp
      map_lie' := fun {a b} ↦ by
        rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul]; rfl }
  have hlie : ∀ (x : Matrix.ToLieAlgebra ℚ A) (z : hwtSpace A (fun _ ↦ 1)),
      hwtWeylOp A hdiag hoff hsymm i (ρL x z) =
        ρL (wLie x) (hwtWeylOp A hdiag hoff hsymm i z) := by
    intro x z
    have hE_eq : ρL (TauCeti.serreE ℚ A i) = hwtE A (fun _ ↦ 1) hdiag hoff hsymm i :=
      hwtRep_ι_serreE A hdiag hoff hsymm i
    have hnegF_eq : ρL (-TauCeti.serreF ℚ A i) = -hwtF A (fun _ ↦ 1) i := by
      rw [map_neg]
      exact congrArg Neg.neg (hwtRep_ι_serreF A hdiag hoff hsymm i)
    have hE_nil : ∀ w, ∃ n, (ρL (TauCeti.serreE ℚ A i) ^ n) w = 0 := by
      rw [hE_eq]; exact exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i
    have hnegF_nil : ∀ w, ∃ n, (ρL (-TauCeti.serreF ℚ A i) ^ n) w = 0 := by
      rw [hnegF_eq]; exact exists_neg_hwtF_pow_apply_eq_zero A i
    have hexpE : ∀ w, Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
        (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i) w =
        Module.End.locallyNilpotentExp (ρL (TauCeti.serreE ℚ A i)) hE_nil w := fun w ↦ by
      obtain ⟨n, hn⟩ := exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i w
      have hn' : (ρL (TauCeti.serreE ℚ A i) ^ n) w = 0 := by rwa [hE_eq]
      rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ hn,
        Module.End.locallyNilpotentExp_apply_eq_sum _ _ hn', hE_eq]
    have hexpF : ∀ w, Module.End.locallyNilpotentExp (-hwtF A (fun _ ↦ 1) i)
        (exists_neg_hwtF_pow_apply_eq_zero A i) w =
        Module.End.locallyNilpotentExp (ρL (-TauCeti.serreF ℚ A i)) hnegF_nil w := fun w ↦ by
      obtain ⟨n, hn⟩ := exists_neg_hwtF_pow_apply_eq_zero A i w
      have hn' : (ρL (-TauCeti.serreF ℚ A i) ^ n) w = 0 := by rwa [hnegF_eq]
      rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ hn,
        Module.End.locallyNilpotentExp_apply_eq_sum _ _ hn', hnegF_eq]
    rw [hwtWeylOp_apply, hwtWeylOp_apply, hexpE, hexpF, hexpE, hexpE, hexpF, hexpE,
      locallyNilpotentExp_intertwine_taylorExp ρL (TauCeti.serreE ℚ A i)
        ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i) hE_nil,
      locallyNilpotentExp_intertwine_taylorExp ρL (-TauCeti.serreF ℚ A i)
        ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_neg_F_eq_zero
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i) hnegF_nil,
      locallyNilpotentExp_intertwine_taylorExp ρL (TauCeti.serreE ℚ A i)
        ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i) hE_nil]
    dsimp only [wLie]
    rw [TauCeti.IsSerreSystem.weylAut_apply]
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι ℚ (Matrix.ToLieAlgebra ℚ A)
      generalizing v with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    exact hlie x v
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, mul_apply_eq_comp, ha, hb]

/-- Conjugation of `hwtBaseEnd k ... u` by `hwtR k ... i` corresponds to applying the Serre Weyl
automorphism `wLie` to `u` in the universal enveloping algebra. -/
theorem hwtR_conj_hwtBaseEnd (i : B) (u u' : TauCeti.serreKostantForm A)
    (hu : (u' : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) =
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ
        ((TauCeti.isSerreSystem_serre ℚ A).weylAut
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i)
        (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A))) :
    (hwtR k A hdiag hoff hsymm i).toLinearMap * hwtBaseEnd k A hdiag hoff hsymm u =
      hwtBaseEnd k A hdiag hoff hsymm u' * (hwtR k A hdiag hoff hsymm i).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul c x =>
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, hwtBaseEnd_tmul, hwtR_tmul]
    congr 1
    apply Subtype.ext
    rw [coe_hwtWeylLatticeEquiv_apply, coe_hwtLatticeEnd_apply, coe_hwtLatticeEnd_apply,
      coe_hwtWeylLatticeEquiv_apply, hu]
    exact hwtWeylOp_intertwine_hwtRep A hdiag hoff hsymm i u.1 x.1

/-- Inverse conjugation of `hwtBaseEnd k ... u` by `(hwtR k ... i)⁻¹` corresponds to applying the
inverse Serre Weyl automorphism `wLie.symm` to `u`. -/
theorem hwtR_inv_conj_hwtBaseEnd (i : B) (u u' : TauCeti.serreKostantForm A)
    (hu : (u' : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) =
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ
        ((TauCeti.isSerreSystem_serre ℚ A).weylAut
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i).symm
        (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A))) :
    ((hwtR k A hdiag hoff hsymm i)⁻¹).toLinearMap * hwtBaseEnd k A hdiag hoff hsymm u =
      hwtBaseEnd k A hdiag hoff hsymm u' * ((hwtR k A hdiag hoff hsymm i)⁻¹).toLinearMap := by
  let wLie := (TauCeti.isSerreSystem_serre ℚ A).weylAut
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i
  have hu' : (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) =
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ wLie
        (u' : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) := by
    rw [hu, ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
    exact (AlgEquiv.apply_symm_apply _ _).symm
  have hfwd := hwtR_conj_hwtBaseEnd k A hdiag hoff hsymm i u' u hu'
  refine LinearMap.ext fun v ↦ ?_
  have h1 := LinearMap.congr_fun hfwd ((hwtR k A hdiag hoff hsymm i)⁻¹ v)
  simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at h1 ⊢
  have hcancel : hwtR k A hdiag hoff hsymm i ((hwtR k A hdiag hoff hsymm i)⁻¹ v) = v := by
    change hwtR k A hdiag hoff hsymm i ((hwtR k A hdiag hoff hsymm i).symm v) = v
    exact (hwtR k A hdiag hoff hsymm i).apply_symm_apply v
  rw [hcancel] at h1
  apply (hwtR k A hdiag hoff hsymm i).injective
  rw [← h1]
  change hwtR k A hdiag hoff hsymm i ((hwtR k A hdiag hoff hsymm i).symm _) = _
  exact (hwtR k A hdiag hoff hsymm i).apply_symm_apply _

omit [DecidableEq B] in
private theorem isReduced_tail {M : CoxeterMatrix B} {i : B} {l : List B}
    (hred : M.toCoxeterSystem.IsReduced (i :: l)) :
    M.toCoxeterSystem.IsReduced l := by
  have hlen : M.toCoxeterSystem.length
      (M.toCoxeterSystem.simple i * M.toCoxeterSystem.wordProd l) = l.length + 1 := by
    simpa [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons] using hred
  have hle1 : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd l) ≤ l.length :=
    M.toCoxeterSystem.length_wordProd_le l
  have hle2 : M.toCoxeterSystem.length
      (M.toCoxeterSystem.simple i * M.toCoxeterSystem.wordProd l) ≤
      1 + M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd l) := by
    have h := M.toCoxeterSystem.length_mul_le (M.toCoxeterSystem.simple i)
      (M.toCoxeterSystem.wordProd l)
    rwa [M.toCoxeterSystem.length_simple] at h
  rw [CoxeterSystem.IsReduced]
  omega

/-- Along any reduced word `l : List B`, applying `(l.map (hwtR k ...)).prod` to `hwtBaseGen`
yields a nonzero vector in `hwtBaseDeg k ... δ` with
`natToIntRootDeg δ = cartanAffineApplyList A l 0`,
which lies outside the highest-weight line `Submodule.span k {hwtBaseGen}` whenever `l ≠ []`. -/
theorem hwtR_word_apply_hwtBaseGen {M : CoxeterMatrix B}
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {l : List B} (hred : M.toCoxeterSystem.IsReduced l) :
    (l.map (hwtR k A hdiag hoff hsymm)).prod (hwtBaseGen k A hdiag hoff hsymm) ≠ 0 ∧
      ∃ δ : B →₀ ℕ,
        natToIntRootDeg δ = cartanAffineApplyList A l 0 ∧
        (l.map (hwtR k A hdiag hoff hsymm)).prod (hwtBaseGen k A hdiag hoff hsymm) ∈
          hwtBaseDeg k A hdiag hoff hsymm δ ∧
        (l ≠ [] →
          (l.map (hwtR k A hdiag hoff hsymm)).prod (hwtBaseGen k A hdiag hoff hsymm) ∉
            Submodule.span k {hwtBaseGen k A hdiag hoff hsymm}) := by
  have hne : (l.map (hwtR k A hdiag hoff hsymm)).prod (hwtBaseGen k A hdiag hoff hsymm) ≠ 0 :=
    (map_ne_zero_iff _ ((l.map (hwtR k A hdiag hoff hsymm)).prod).injective).mpr
      (hwtBaseGen_ne_zero k A hdiag hoff hsymm)
  have hex : ∀ (l : List B), M.toCoxeterSystem.IsReduced l →
      ∃ δ : B →₀ ℕ,
        natToIntRootDeg δ = cartanAffineApplyList A l 0 ∧
        (l.map (hwtR k A hdiag hoff hsymm)).prod (hwtBaseGen k A hdiag hoff hsymm) ∈
          hwtBaseDeg k A hdiag hoff hsymm δ := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, by simp, by simpa using hwtBaseGen_mem_hwtBaseDeg_zero k A hdiag hoff hsymm⟩
    | cons i l ih =>
      intro hred'
      obtain ⟨δ', hδ', hmem'⟩ := ih (isReduced_tail hred')
      have hnonneg : 0 ≤ cartanAffineApplyList A (i :: l) 0 :=
        cartanAffineApplyList_nonneg_of_isReduced hdiag hoff hsymm hM hred'
      let δ : B →₀ ℕ := (cartanAffineApplyList A (i :: l) 0).mapRange Int.toNat rfl
      have hδ : natToIntRootDeg δ = cartanAffineApplyList A (i :: l) 0 := by
        ext r
        simp only [δ, natToIntRootDeg_apply, Finsupp.mapRange_apply]
        exact Int.toNat_of_nonneg (hnonneg r)
      have hstep : natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg δ') := by
        rw [hδ, cartanAffineApplyList_cons, hδ']
      refine ⟨δ, hδ, ?_⟩
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      exact hwtR_apply_mem_hwtBaseDeg k A hdiag hoff hsymm i hstep hmem'
  obtain ⟨δ, hδ, hmem⟩ := hex l hred
  refine ⟨hne, δ, hδ, hmem, fun hl ↦ ?_⟩
  have hδne : δ ≠ 0 := fun h0 ↦ hl <|
    eq_nil_of_cartanAffineApplyList_eq_zero hdiag hoff hsymm hM hred (by
      rw [← hδ, h0, natToIntRootDeg_zero])
  exact notMem_span_hwtBaseGen_of_mem_hwtBaseDeg_ne_zero k A hdiag hoff hsymm hδne hmem hne

end ConjugationAndWords

end Relations

end AlgebraicGeometry.Parahoric
