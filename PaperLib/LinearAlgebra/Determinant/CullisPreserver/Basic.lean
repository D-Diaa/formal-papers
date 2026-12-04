/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Determinant.Cullis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Generic Polynomial, Equal-Rows Radical, and Shifts for Cullis' Determinant

Building on `Matrix.cullisDet` (`PaperLib.LinearAlgebra.Determinant.Cullis`), this module
develops the order-embedding sign formula, alternating-map realization, generic multivariate
polynomial, Cauchy–Binet multiplicative action, equal-rows submodule $W_{n,k}$ with odd-parity
translation invariance and last-row difference reduction, and signed cyclic shift automorphisms
$S^{\mathrm{even}}_{i,j}$ and $S^{\mathrm{odd}}_{i,j}$ for rectangular matrices
`X : Matrix (Fin n) (Fin k) R` over a commutative ring `R`.

## Main declarations

* `Matrix.cullisSign`, `Matrix.cullisSign_def`, `Matrix.cullisSign_mul_self`,
  `Matrix.cullisSign_id`, `Matrix.cullisSign_eq_neg_one_pow_add`,
  `Matrix.cullisDet_eq_sum_orderEmb`: Cullis order-embedding sign and expansion of
  `Matrix.cullisDet` over `Fin k ↪o Fin n`.
* `Matrix.cullisDetAlt`, `Matrix.cullisDetAlt_apply`, `Matrix.cullisDet_eq_cullisDetAlt`:
  alternating-map realization in the columns of `X`.
* `Matrix.cullisDetPoly`, `Matrix.cullisDetPoly_def`, `Matrix.eval_cullisDetPoly`,
  `Matrix.isHomogeneous_cullisDetPoly`, `Matrix.totalDegree_cullisDetPoly_le`,
  `Matrix.degreeOf_cullisDetPoly_le`, `Matrix.cullisDetPoly_ne_zero`,
  `Matrix.totalDegree_cullisDetPoly`: generic Cullis determinant polynomial and degree bounds.
* `Matrix.cullisDet_eq_zero_of_col_eq_zero`, `Matrix.cullisDet_eq_zero_of_col_eq`,
  `Matrix.cullisDet_eq_zero_of_col_mem_span`,
  `Matrix.cullisDet_eq_zero_of_not_linearIndependent_col`, `Matrix.cullisDet_submatrix_col_perm`,
  `Matrix.cullisDet_submatrix_col_swap`, `Matrix.cullisDet_updateCol_add_smul_col`,
  `Matrix.cullisDet_updateCol_add_sum_col`: column-vector properties via `Matrix.col`.
* `Matrix.mixCols`, `Matrix.mixCols_apply`, `Matrix.cullisDet_add_X_smul_eq_sum`,
  `Matrix.eval_cullisDet_add_X_smul`, `Matrix.coeff_cullisDet_add_X_smul`,
  `Matrix.coeff_one_cullisDet_add_X_smul`: polynomial pencil `mixCols` expansion, evaluation, and
  coefficients.
* `Matrix.cullisDet_mul_right`, `Matrix.cullisDet_mul_left`, `Matrix.cullisDet_mul_mul_eq_iff`:
  Cauchy–Binet multiplicative action and two-sided preserver characterization.
* `Matrix.equalRowsSubmodule`, `Matrix.mem_equalRowsSubmodule_iff`,
  `Matrix.finrank_equalRowsSubmodule`, `Matrix.cullisDet_eq_zero_of_const_col`,
  `Matrix.cullisDet_add_of_mem_equalRowsSubmodule`, `Matrix.diffLastRow`,
  `Matrix.diffLastRow_apply`, `Matrix.padZeroLastRow`, `Matrix.padZeroLastRow_castSucc`,
  `Matrix.padZeroLastRow_last`, `Matrix.diffLastRow_padZeroLastRow`, `Matrix.ker_diffLastRow`,
  `Matrix.cullisDet_padZeroLastRow`, `Matrix.cullisDet_eq_cullisDet_diffLastRow`: equal-rows
  subspace, odd-parity additive invariance, and last-row difference reduction.
* `Matrix.cullisShiftEven`, `Matrix.cullisShiftEven_apply`, `Matrix.cullisShiftEven_symm_apply`,
  `Matrix.cullisShiftEven_zero_zero`, `Matrix.cullisDet_cullisShiftEven`,
  `Matrix.cullisShiftOdd`, `Matrix.cullisShiftOdd_apply`, `Matrix.cullisShiftOdd_symm_apply`,
  `Matrix.cullisShiftOdd_zero_zero`, `Matrix.cullisShiftOdd_one_zero`,
  `Matrix.cullisDet_cullisShiftOdd`: signed cyclic shift linear equivalences.
* `Matrix.cullisDet_fin_three_two_int_witness`, `Matrix.cullisDet_fin_four_two_int_witness`:
  concrete evaluation witnesses over `ℤ` for `(n, k) = (3, 2)` and `(4, 2)`.
-/

public section

namespace Matrix

/-! ### 1. Cullis sign, Cullis determinant, alternating map, and generic polynomial -/

section Basic

private lemma orderEmb_eq_of_range_eq {n k : ℕ} {σ τ : Fin k ↪o Fin n}
    (h : Set.range σ = Set.range τ) : σ = τ := by
  apply Set.powersetCard.ofFinEmbEquiv.injective; apply Subtype.ext; ext x
  change x ∈ Set.powersetCard.ofFinEmbEquiv σ ↔ x ∈ Set.powersetCard.ofFinEmbEquiv τ
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, h]

private lemma val_le_orderEmb_apply {n k : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    (j : ℕ) ≤ (σ j : ℕ) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hσ : (σ ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) < (σ ⟨m + 1, hm⟩ : ℕ) :=
      Fin.lt_def.mp (σ.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
    have ihm : m ≤ (σ ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) := ih (Nat.lt_of_succ_lt hm)
    change m + 1 ≤ (σ ⟨m + 1, hm⟩ : ℕ); omega

/-- The Cullis sign $(-1)^{\sum_j (\sigma(j) - j)} \in \mathbb{Z}$ of `σ : Fin k ↪o Fin n`. -/
def cullisSign {n k : ℕ} (σ : Fin k ↪o Fin n) : ℤ :=
  (-1) ^ (∑ j : Fin k, ((σ j : ℕ) - (j : ℕ)))

/-- Definitional expansion of `Matrix.cullisSign`. -/
theorem cullisSign_def {n k : ℕ} (σ : Fin k ↪o Fin n) :
    cullisSign σ = (-1) ^ (∑ j : Fin k, ((σ j : ℕ) - (j : ℕ))) := by unfold cullisSign; rfl

/-- The square of `Matrix.cullisSign σ` in any commutative ring is `1`. -/
@[simp]
theorem cullisSign_mul_self {R : Type*} [CommRing R] {n k : ℕ} (σ : Fin k ↪o Fin n) :
    (cullisSign σ : R) * (cullisSign σ : R) = 1 := by
  rw [cullisSign_def, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow]; simp

/-- The identity order embedding `OrderEmbedding.id (Fin n)` has Cullis sign `1`. -/
@[simp]
theorem cullisSign_id (n : ℕ) : cullisSign (OrderEmbedding.id (Fin n)) = 1 := by
  simp [cullisSign_def]

/-- Parity expression for `Matrix.cullisSign`: replacing `σ j - j` by `σ j + j` preserves the
exponent modulo `2`. -/
theorem cullisSign_eq_neg_one_pow_add {n k : ℕ} (σ : Fin k ↪o Fin n) :
    cullisSign σ = (-1) ^ ((∑ j : Fin k, (σ j : ℕ)) + ∑ j : Fin k, (j : ℕ)) := by
  have hsum : (∑ j : Fin k, ((σ j : ℕ) - (j : ℕ))) + ∑ j : Fin k, (j : ℕ) =
      ∑ j : Fin k, (σ j : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (val_le_orderEmb_apply σ j)
  rw [cullisSign_def, show (∑ j : Fin k, (σ j : ℕ)) + ∑ j : Fin k, (j : ℕ) =
    (∑ j : Fin k, ((σ j : ℕ) - (j : ℕ))) + 2 * ∑ j : Fin k, (j : ℕ) by omega,
    pow_add, pow_mul]; simp

/-- Expansion of `Matrix.cullisDet` as an alternating sum over order embeddings `Fin k ↪o Fin n`
weighted by `Matrix.cullisSign`. -/
theorem cullisDet_eq_sum_orderEmb {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) :
    cullisDet X = ∑ σ : Fin k ↪o Fin n, (cullisSign σ : R) * (X.submatrix σ id).det := by
  rw [cullisDet_def, ← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let c : Set.powersetCard (Fin n) k := Set.powersetCard.ofFinEmbEquiv σ
  have hemb : c.val.orderEmbOfFin c.prop = σ := by
    rw [← Set.powersetCard.ofFinEmbEquiv_symm_apply, Equiv.symm_apply_apply]
  have hsum : ∑ i ∈ c.val, (i : ℕ) = ∑ j : Fin k, (σ j : ℕ) :=
    (Finset.sum_bij (fun j _ ↦ σ j)
      (fun j _ ↦ (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range σ (σ j)).mpr ⟨j, rfl⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun i hi ↦ let ⟨j, hj⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range σ i).mp hi
        ⟨j, Finset.mem_univ j, hj⟩)
      (fun _ _ ↦ rfl)).symm
  have hsign : ((Set.powersetCard.sign c : ℤˣ) : ℤ) = cullisSign σ := by
    rw [Set.powersetCard.sign_eq_neg_one_pow_sum, hsum, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, cullisSign_eq_neg_one_pow_add]
  change ((Set.powersetCard.sign c : ℤˣ) : ℤ) •
      (X.submatrix (c.val.orderEmbOfFin c.prop) id).det = _
  rw [hemb, hsign, zsmul_eq_mul]

/-- `Matrix.cullisDet` bundled as an alternating multilinear map in the `k` columns of `X`. -/
noncomputable def cullisDetAlt (n k : ℕ) (R : Type*) [CommRing R] :
    (Fin n → R) [⋀^Fin k]→ₗ[R] R :=
  ∑ σ : Fin k ↪o Fin n, (cullisSign σ : R) •
    (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft R R (σ : Fin k → Fin n)))

@[simp]
theorem cullisDetAlt_apply {R : Type*} [CommRing R] {n k : ℕ} (v : Fin k → Fin n → R) :
    cullisDetAlt n k R v = cullisDet (Matrix.of fun i j ↦ v j i) := by
  rw [cullisDetAlt, cullisDet_eq_sum_orderEmb, _root_.sum_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [smul_apply, smul_eq_mul, AlternatingMap.compLinearMap_apply, ← det_transpose]; rfl

/-- Expressing `Matrix.cullisDet X` via `Matrix.cullisDetAlt` applied to the columns of `X`. -/
theorem cullisDet_eq_cullisDetAlt {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) : cullisDet X = cullisDetAlt n k R (fun j ↦ X.col j) := by
  rw [cullisDetAlt_apply]; rfl

/-- The generic `n × k` Cullis determinant polynomial in `MvPolynomial (Fin n × Fin k) R`. -/
noncomputable def cullisDetPoly (n k : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n × Fin k) R :=
  cullisDet (Matrix.of fun i j ↦ MvPolynomial.X (i, j))

/-- Definitional expansion of `Matrix.cullisDetPoly`. -/
theorem cullisDetPoly_def (n k : ℕ) (R : Type*) [CommRing R] :
    cullisDetPoly n k R = cullisDet (Matrix.of fun i j ↦ MvPolynomial.X (i, j)) := by
  unfold cullisDetPoly; rfl

@[simp]
theorem eval_cullisDetPoly {R : Type*} [CommRing R] {n k : ℕ} (X : Matrix (Fin n) (Fin k) R) :
    MvPolynomial.eval (Function.uncurry X) (cullisDetPoly n k R) = cullisDet X := by
  rw [cullisDetPoly_def, map_cullisDet]; congr 1; ext i j; simp [Function.uncurry]

private lemma smul_perm_sign_eq_C_mul {R : Type*} [CommRing R] {k : ℕ} {σ : Type*}
    (π : Equiv.Perm (Fin k)) (p : MvPolynomial σ R) :
    Equiv.Perm.sign π • p = MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : R) * p := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- The generic Cullis determinant polynomial `Matrix.cullisDetPoly n k R` is homogeneous of
degree `k`. -/
theorem isHomogeneous_cullisDetPoly (n k : ℕ) (R : Type*) [CommRing R] :
    (cullisDetPoly n k R).IsHomogeneous k := by
  rw [cullisDetPoly_def, cullisDet_eq_sum_orderEmb]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [show (cullisSign σ : MvPolynomial (Fin n × Fin k) R) =
      MvPolynomial.C (cullisSign σ : R) by simp]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _; rw [det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  change (Equiv.Perm.sign π •
    ∏ i : Fin k, (MvPolynomial.X (σ (π i), i) : MvPolynomial (Fin n × Fin k) R)).IsHomogeneous k
  rw [smul_perm_sign_eq_C_mul]; refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin k ↦ (MvPolynomial.X (σ (π i), i) : MvPolynomial (Fin n × Fin k) R))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X R (σ (π i), i))

/-- The total degree of `Matrix.cullisDetPoly n k R` is at most `k`. -/
theorem totalDegree_cullisDetPoly_le (n k : ℕ) (R : Type*) [CommRing R] :
    (cullisDetPoly n k R).totalDegree ≤ k :=
  (isHomogeneous_cullisDetPoly n k R).totalDegree_le

/-- Each variable appears with degree at most `1` in `Matrix.cullisDetPoly n k R`. -/
theorem degreeOf_cullisDetPoly_le (n k : ℕ) (R : Type*) [CommRing R] (p : Fin n × Fin k) :
    (cullisDetPoly n k R).degreeOf p ≤ 1 := by
  classical
  rw [cullisDetPoly_def, cullisDet_eq_sum_orderEmb]
  refine (MvPolynomial.degreeOf_sum_le p _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  rw [show (cullisSign σ : MvPolynomial (Fin n × Fin k) R) =
      MvPolynomial.C (cullisSign σ : R) by simp]
  refine (MvPolynomial.degreeOf_C_mul_le _ p _).trans ?_; rw [det_apply]
  refine (MvPolynomial.degreeOf_sum_le p _ _).trans (Finset.sup_le fun π _ ↦ ?_)
  change (Equiv.Perm.sign π •
    ∏ i : Fin k, (MvPolynomial.X (σ (π i), i) : MvPolynomial (Fin n × Fin k) R)).degreeOf p ≤ 1
  rw [smul_perm_sign_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ p _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le p _ _).trans ?_
  rw [Finset.sum_eq_single p.2]
  · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      (MvPolynomial.isHomogeneous_X R _).totalDegree_le
  · intro j _ hne; exact MvPolynomial.degreeOf_X_of_ne fun heq ↦ hne (congrArg Prod.snd heq).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma det_submatrix_indicator_eq {R : Type*} [CommRing R] {n k : ℕ}
    [DecidableEq (Fin k ↪o Fin n)] (σ₀ σ : Fin k ↪o Fin n) :
    ((Matrix.of fun i j ↦ if i = σ₀ j then (1 : R) else 0).submatrix σ id).det =
      if σ = σ₀ then 1 else 0 := by
  by_cases h : σ = σ₀
  · subst h
    have h1 : (Matrix.of fun i j ↦ if i = σ j then (1 : R) else 0).submatrix σ id = 1 := by
      ext r c; simp [Matrix.one_apply, σ.injective.eq_iff]
    rw [ite_eq_left rfl, h1, det_one]
  · rw [ite_eq_right h]
    have hex : ∃ r : Fin k, σ r ∉ Set.range σ₀ := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image σ ⊆ Finset.univ.image σ₀ := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        rcases hall r with ⟨c, hc⟩; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
      have hcard : (Finset.univ.image σ).card = (Finset.univ.image σ₀).card := by
        rw [Finset.card_image_of_injective _ σ.injective,
          Finset.card_image_of_injective _ σ₀.injective]
      exact h (orderEmb_eq_of_range_eq (by
        ext x; simpa using Finset.ext_iff.mp
          (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)) x))
    rcases hex with ⟨r, hr⟩
    exact det_eq_zero_of_row_eq_zero r fun c ↦ ite_eq_right fun heq ↦ hr ⟨c, heq.symm⟩

/-- Over any nontrivial commutative ring `R`, `Matrix.cullisDetPoly n k R` is nonzero when
`k ≤ n`. -/
theorem cullisDetPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n k : ℕ} (hkn : k ≤ n) :
    cullisDetPoly n k R ≠ 0 := by
  classical
  intro hzero; let σ₀ : Fin k ↪o Fin n := Fin.castLEOrderEmb hkn
  let E : Matrix (Fin n) (Fin k) R := Matrix.of fun i j ↦ if i = σ₀ j then 1 else 0
  have heval := congrArg (MvPolynomial.eval (Function.uncurry E)) hzero
  rw [eval_cullisDetPoly, map_zero, cullisDet_eq_sum_orderEmb, Finset.sum_eq_single σ₀
      (fun σ _ hne ↦ by rw [det_submatrix_indicator_eq σ₀ σ, ite_eq_right hne, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    det_submatrix_indicator_eq σ₀ σ₀, ite_eq_left rfl, mul_one,
    show cullisSign σ₀ = 1 by
      rw [cullisSign_def]
      have hz : ∀ j : Fin k, ((σ₀ j : ℕ) - (j : ℕ)) = 0 := fun j ↦ by simp [σ₀, Fin.castLEOrderEmb]
      simp [hz],
    Int.cast_one] at heval
  exact one_ne_zero heval

/-- Over any nontrivial commutative ring `R`, `Matrix.cullisDetPoly n k R` has total degree `k`
when `k ≤ n`. -/
theorem totalDegree_cullisDetPoly {R : Type*} [CommRing R] [Nontrivial R] {n k : ℕ}
    (hkn : k ≤ n) : (cullisDetPoly n k R).totalDegree = k :=
  (isHomogeneous_cullisDetPoly n k R).totalDegree (cullisDetPoly_ne_zero hkn)

end Basic

/-! ### 2. Nakagami–Yanai fundamental column properties and column Laplace expansion -/

section ColumnProperties

variable {R : Type*} [CommRing R]

private lemma updateCol_self_col {α : Type*} {n k : ℕ} (X : Matrix (Fin n) (Fin k) α)
    (j : Fin k) : X.updateCol j (X.col j) = X := by
  ext i c; by_cases hc : c = j <;> simp [hc]

/-- If a column of `X` vanishes, then `Matrix.cullisDet X = 0`. -/
theorem cullisDet_eq_zero_of_col_eq_zero {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    (j : Fin k) (h : X.col j = 0) : cullisDet X = 0 := by
  rw [cullisDet_eq_cullisDetAlt]; exact (cullisDetAlt n k R).map_coord_zero j h

/-- If two distinct columns of `X` are equal, then `Matrix.cullisDet X = 0`. -/
theorem cullisDet_eq_zero_of_col_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂) (h : X.col j₁ = X.col j₂) : cullisDet X = 0 := by
  rw [cullisDet_eq_cullisDetAlt]; exact (cullisDetAlt n k R).map_eq_zero_of_eq _ h hj

/-- If one column of `X` lies in the `R`-span of the remaining columns, then
`Matrix.cullisDet X = 0`. -/
theorem cullisDet_eq_zero_of_col_mem_span {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    (j₀ : Fin k) (h : X.col j₀ ∈ Submodule.span R (X.col '' {j : Fin k | j ≠ j₀})) :
    cullisDet X = 0 := by
  have haux : ∀ v ∈ Submodule.span R (X.col '' {j : Fin k | j ≠ j₀}),
      cullisDet (X.updateCol j₀ v) = 0 := fun v hv ↦ Submodule.span_induction
    (fun _ ⟨j, hj, hjeq⟩ ↦ hjeq ▸ cullisDet_eq_zero_of_col_eq _ (Ne.symm hj)
      (funext fun i ↦ by have hj' : j ≠ j₀ := hj; simp [hj']))
    (cullisDet_eq_zero_of_col_eq_zero _ j₀ (funext fun i ↦ by simp))
    (fun _ _ _ _ hu hw ↦ by rw [cullisDet_updateCol_add, hu, hw, add_zero])
    (fun _ _ _ hu ↦ by rw [cullisDet_updateCol_smul, hu, mul_zero]) hv
  simpa [updateCol_self_col] using haux (X.col j₀) h

/-- Over an integral domain `R`, if the columns of `X` are linearly dependent, then
`Matrix.cullisDet X = 0`. -/
theorem cullisDet_eq_zero_of_not_linearIndependent_col [IsDomain R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) (h : ¬LinearIndependent R X.col) : cullisDet X = 0 := by
  rw [cullisDet_eq_cullisDetAlt]; exact (cullisDetAlt n k R).map_linearDependent X.col h

/-- Permuting the columns of `X` by `π` multiplies `Matrix.cullisDet X` by `Equiv.Perm.sign π`. -/
theorem cullisDet_submatrix_col_perm {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    (π : Equiv.Perm (Fin k)) :
    cullisDet (X.submatrix id π) = Equiv.Perm.sign π • cullisDet X := by
  rw [cullisDet_eq_cullisDetAlt, cullisDet_eq_cullisDetAlt]
  exact (cullisDetAlt n k R).map_perm (fun j ↦ X.col j) π

/-- Swapping two distinct columns of `X` negates `Matrix.cullisDet X`. -/
theorem cullisDet_submatrix_col_swap {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) :
    cullisDet (X.submatrix id (Equiv.swap j₁ j₂)) = -cullisDet X := by
  rw [cullisDet_submatrix_col_perm, Equiv.Perm.sign_swap h]; simp

/-- Adding a scalar multiple of one column to a distinct column leaves `Matrix.cullisDet`
unchanged. -/
theorem cullisDet_updateCol_add_smul_col {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) (c : R) :
    cullisDet (X.updateCol j₁ (X.col j₁ + c • X.col j₂)) = cullisDet X := by
  rw [cullisDet_updateCol_add, cullisDet_updateCol_smul, updateCol_self_col,
    show cullisDet (X.updateCol j₁ (X.col j₂)) = 0 from
      cullisDet_eq_zero_of_col_eq _ h (funext fun i ↦ by simp [h.symm]), mul_zero, add_zero]

/-- Adding any linear combination of other columns to column `j₀` leaves `Matrix.cullisDet`
unchanged. -/
theorem cullisDet_updateCol_add_sum_col {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    (j₀ : Fin k) (s : Finset (Fin k)) (hs : j₀ ∉ s) (c : Fin k → R) :
    cullisDet (X.updateCol j₀ (X.col j₀ + ∑ j ∈ s, c j • X.col j)) = cullisDet X := by
  rw [cullisDet_updateCol_add, updateCol_self_col,
    show cullisDet (X.updateCol j₀ (∑ j ∈ s, c j • X.col j)) = 0 from by
      refine cullisDet_eq_zero_of_col_mem_span _ j₀ ?_
      rw [show (X.updateCol j₀ (∑ j ∈ s, c j • X.col j)).col '' {j : Fin k | j ≠ j₀} =
          X.col '' {j : Fin k | j ≠ j₀} by
        ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, funext fun i ↦ by simpa [hj] using congrFun h i⟩,
          fun ⟨j, hj, h⟩ ↦ ⟨j, hj, funext fun i ↦ by simp [hj, ← h]⟩⟩,
        show (X.updateCol j₀ (∑ j ∈ s, c j • X.col j)).col j₀ = ∑ j ∈ s, c j • X.col j from
          funext fun i ↦ by simp]
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, fun heq ↦ hs (heq ▸ hj), rfl⟩),
    add_zero]

private lemma exists_succAbove_orderEmb {n k : ℕ} (i : Fin (n + 1)) (ρ : Fin k ↪o Fin (n + 1))
    (hi : i ∉ Set.range ρ) :
    ∃ τ : Fin k ↪o Fin n, τ.trans (Fin.succAboveOrderEmb i) = ρ := by
  classical
  have hne : ∀ t : Fin k, ρ t ≠ i := fun t h ↦ hi ⟨t, h⟩
  let A : Finset (Fin n) := Finset.univ.filter fun x ↦ i.succAbove x ∈ Set.range ρ
  have hcard : A.card = k := by
    have hbij : A.card = (Finset.univ : Finset (Fin k)).card :=
      (Finset.card_bij (fun t _ ↦ (Fin.exists_succAbove_eq (hne t)).choose)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Fin.exists_succAbove_eq (hne t)).choose_spec.symm ▸ ⟨t, rfl⟩⟩)
        (fun t₁ _ t₂ _ heq ↦ ρ.injective ((Fin.exists_succAbove_eq (hne t₁)).choose_spec.symm.trans
          ((congrArg i.succAbove heq).trans (Fin.exists_succAbove_eq (hne t₂)).choose_spec)))
        (fun x hx ↦ by
          rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht⟩
          exact ⟨t, Finset.mem_univ _, i.succAbove_right_injective
            ((Fin.exists_succAbove_eq (hne t)).choose_spec.trans ht)⟩)).symm
    simpa using hbij
  let τ : Fin k ↪o Fin n := A.orderEmbOfFin hcard
  refine ⟨τ, orderEmb_eq_of_range_eq <| Set.ext fun y ↦
    ⟨fun ⟨t, ht⟩ ↦ ht ▸ (Finset.mem_filter.mp (A.orderEmbOfFin_mem hcard t)).2,
     fun ⟨t, ht⟩ ↦ by
      rcases Fin.exists_succAbove_eq (hne t) with ⟨x, hx⟩
      have hxmem : x ∈ Set.range τ := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ ⟨t, rfl⟩⟩
      rcases hxmem with ⟨u, hu⟩; exact ⟨u, by change i.succAbove (τ u) = y; rw [hu, hx, ht]⟩⟩⟩

private lemma succAbove_val_eq_add_ite {n : ℕ} (i : Fin (n + 1)) (x : Fin n) :
    (i.succAbove x : ℕ) = (x : ℕ) + if i < i.succAbove x then 1 else 0 := by
  by_cases h : x.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i x h, ite_eq_right (not_lt_of_ge (le_of_lt h))]; simp
  · have hle : i ≤ x.castSucc := not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc i x hle,
      ite_eq_left (lt_of_le_of_lt hle Fin.castSucc_lt_succ), Fin.val_succ]

end ColumnProperties

/-! ### 3. Polynomial pencil binomial expansion and degree bound -/

section PencilExpansion

/-- The matrix obtained from `A` by replacing every column indexed by `j ∈ s` with the
corresponding column of `B`. -/
def mixCols {α : Type*} {n k : ℕ} (A B : Matrix (Fin n) (Fin k) α) (s : Finset (Fin k)) :
    Matrix (Fin n) (Fin k) α :=
  Matrix.of fun i j ↦ if j ∈ s then B i j else A i j

@[simp]
theorem mixCols_apply {α : Type*} {n k : ℕ} (A B : Matrix (Fin n) (Fin k) α)
    (s : Finset (Fin k)) (i : Fin n) (j : Fin k) :
    mixCols A B s i j = if j ∈ s then B i j else A i j := by
  unfold mixCols; rfl

variable {R : Type*} [CommRing R]

private lemma multilinear_map_add_ite {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {k : ℕ} (f : MultilinearMap (RingHom.id S) (fun _ : Fin k ↦ M) N)
    (v : Fin k → M) (t : Finset (Fin k)) :
    ∀ u : Fin k → M,
      f (fun j ↦ if j ∈ t then u j + v j else u j) =
        ∑ s ∈ t.powerset, f (fun j ↦ if j ∈ s then v j else u j) := by
  classical
  refine Finset.induction_on t (fun u ↦ by simp) fun a t' ha ih u ↦ ?_
  have h1 : (fun j ↦ if j ∈ insert a t' then u j + v j else u j) =
      Function.update (fun j ↦ if j ∈ t' then u j + v j else u j) a (u a + v a) :=
    funext fun j ↦ by by_cases hj : j = a <;> simp [hj]
  have h2 : Function.update (fun j ↦ if j ∈ t' then u j + v j else u j) a (u a) =
      (fun j ↦ if j ∈ t' then u j + v j else u j) :=
    funext fun j ↦ by by_cases hj : j = a <;> simp [hj, ha]
  have h3 : Function.update (fun j ↦ if j ∈ t' then u j + v j else u j) a (v a) =
      (fun j ↦ if j ∈ t' then Function.update u a (v a) j + v j
        else Function.update u a (v a) j) :=
    funext fun j ↦ by by_cases hj : j = a <;> simp [hj, ha]
  rw [h1, f.map_update_add, h2, h3, ih u, ih (Function.update u a (v a)),
    Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
        rcases Finset.mem_image.mp hs₂ with ⟨s', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self a s')))]
  congr 1; rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun s hs ↦ congrArg f <| funext fun j ↦ ?_
    have ha' : a ∉ s := fun hm ↦ ha (Finset.mem_powerset.mp hs hm)
    by_cases hj : j = a <;> simp [hj, ha']
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1' : a ∉ s₁ := fun hm ↦ ha (Finset.mem_powerset.mp hs₁ hm)
    have h2' : a ∉ s₂ := fun hm ↦ ha (Finset.mem_powerset.mp hs₂ hm)
    simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using
      congrArg (fun s : Finset (Fin k) ↦ s.erase a) heq

/-- **Polynomial pencil binomial expansion for Cullis' determinant.** -/
theorem cullisDet_add_X_smul_eq_sum {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) :
    cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C) =
      ∑ d ∈ Finset.range (k + 1),
        Polynomial.X ^ d *
          Polynomial.C
            (∑ s ∈ Finset.powersetCard d (Finset.univ : Finset (Fin k)),
              cullisDet (mixCols A B s)) := by
  let u : Fin k → Fin n → Polynomial R := fun j ↦ (A.map Polynomial.C).col j
  let v : Fin k → Fin n → Polynomial R :=
    fun j ↦ (Polynomial.X : Polynomial R) • (B.map Polynomial.C).col j
  have hcol :
      (fun j ↦ (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).col j) =
        fun j ↦ if j ∈ (Finset.univ : Finset (Fin k)) then u j + v j else u j := by
    funext j i; simp [u, v]
  rw [cullisDet_eq_cullisDetAlt, hcol]
  change (cullisDetAlt n k (Polynomial R)).toMultilinearMap
      (fun j ↦ if j ∈ (Finset.univ : Finset (Fin k)) then u j + v j else u j) = _
  rw [multilinear_map_add_ite]
  have hterm : ∀ s : Finset (Fin k),
      (cullisDetAlt n k (Polynomial R)).toMultilinearMap (fun j ↦ if j ∈ s then v j else u j) =
        Polynomial.X ^ s.card * Polynomial.C (cullisDet (mixCols A B s)) := fun s ↦ by
    have hsmul : (fun j ↦ if j ∈ s then v j else u j) =
        fun j ↦ (if j ∈ s then (Polynomial.X : Polynomial R) else 1) •
          ((mixCols A B s).map Polynomial.C).col j := by
      funext j i; by_cases hj : j ∈ s <;> simp [u, v, hj]
    rw [hsmul, MultilinearMap.map_smul_univ]
    have hprod : (∏ j : Fin k, if j ∈ s then (Polynomial.X : Polynomial R) else 1) =
        Polynomial.X ^ s.card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [RingHom.id_apply, hprod, smul_eq_mul]; congr 1
    change cullisDetAlt n k (Polynomial R) (fun j ↦ ((mixCols A B s).map Polynomial.C).col j) = _
    rw [← cullisDet_eq_cullisDetAlt, map_cullisDet]
  simp_rw [hterm]
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]

/-- Evaluating the Cullis determinant of the polynomial pencil `A + X • B` at `t : R` yields
`Matrix.cullisDet (A + t • B)`. -/
theorem eval_cullisDet_add_X_smul {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) (t : R) :
    (cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C)).eval t =
      cullisDet (A + t • B) := by
  change Polynomial.evalRingHom t _ = _; rw [map_cullisDet]; congr 1; ext i j
  change Polynomial.eval t (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)) =
    A i j + t * B i j
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

/-- The degree-`d` coefficient of `Matrix.cullisDet (A + X • B)`. -/
theorem coeff_cullisDet_add_X_smul {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) (d : ℕ) :
    (cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C)).coeff d =
      ∑ s ∈ Finset.powersetCard d (Finset.univ : Finset (Fin k)),
        cullisDet (mixCols A B s) := by
  rw [cullisDet_add_X_smul_eq_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  simp_rw [show ∀ (m : ℕ) (a : R), (Polynomial.X ^ m * Polynomial.C a).coeff d =
      if d = m then a else 0 from fun m a ↦ by rw [mul_comm, Polynomial.coeff_C_mul_X_pow]]
  by_cases hd : d < k + 1
  · rw [Finset.sum_eq_single d (fun m _ hne ↦ by simp [hne.symm])
      (fun h ↦ (h (Finset.mem_range.mpr hd)).elim)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right (by have := Finset.mem_range.mp hm; omega),
      Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]

/-- The linear (`X¹`) coefficient of `Matrix.cullisDet (A + X • B)` is the sum of single-column
replacements of `A` by `B`. -/
theorem coeff_one_cullisDet_add_X_smul {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) :
    (cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C)).coeff 1 =
      ∑ j : Fin k, cullisDet (A.updateCol j (B.col j)) := by
  rw [coeff_cullisDet_add_X_smul, Finset.powersetCard_one, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg cullisDet <| by
    ext i c; by_cases h : c = j <;> simp [h]

end PencilExpansion

/-! ### 4. Cauchy–Binet multiplicative action -/

section Multiplicative

variable {R : Type*} [CommRing R]

/-- Right multiplication by a square `k × k` matrix `B` scales `Matrix.cullisDet` by `B.det`. -/
theorem cullisDet_mul_right {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin k) R) : cullisDet (X * B) = cullisDet X * B.det := by
  rw [cullisDet_eq_sum_orderEmb, cullisDet_eq_sum_orderEmb, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [show (X * B).submatrix σ id = X.submatrix σ id * B by ext i j; simp [Matrix.mul_apply],
      det_mul, mul_assoc]

/-- Left multiplication by a square `n × n` matrix `A` expands `Matrix.cullisDet (A * X)` via
Cauchy–Binet. -/
theorem cullisDet_mul_left {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (X : Matrix (Fin n) (Fin k) R) :
    cullisDet (A * X) =
      ∑ σ : Fin k ↪o Fin n, (X.submatrix σ id).det * cullisDet (A.submatrix id σ) := by
  calc cullisDet (A * X)
      = ∑ τ : Fin k ↪o Fin n, (cullisSign τ : R) * (A.submatrix τ id * X).det := by
        rw [cullisDet_eq_sum_orderEmb]; exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [show (A * X).submatrix τ id = A.submatrix τ id * X by
            ext i j; simp [Matrix.mul_apply]]
    _ = ∑ τ : Fin k ↪o Fin n, ∑ σ : Fin k ↪o Fin n, (X.submatrix σ id).det *
          ((cullisSign τ : R) * ((A.submatrix id σ).submatrix τ id).det) :=
        Finset.sum_congr rfl fun τ _ ↦ by
          rw [det_mul_eq_sum_fin_orderEmb, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ by
            have hsub : (A.submatrix τ id).submatrix id σ = (A.submatrix id σ).submatrix τ id := rfl
            rw [hsub]; ring
    _ = ∑ σ : Fin k ↪o Fin n, (X.submatrix σ id).det * cullisDet (A.submatrix id σ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [← Finset.mul_sum, cullisDet_eq_sum_orderEmb]

/-- Characterization of two-sided multiplicative preservers `X ↦ A * X * B` of `Matrix.cullisDet`
over any commutative ring `R`. -/
theorem cullisDet_mul_mul_eq_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin k) (Fin k) R) :
    (∀ X : Matrix (Fin n) (Fin k) R, cullisDet (A * X * B) = cullisDet X) ↔
      ∀ σ : Fin k ↪o Fin n, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : R) := by
  classical
  refine ⟨fun h σ₀ ↦ ?_, fun h X ↦ ?_⟩
  · have hE := h (Matrix.of fun i j ↦ if i = σ₀ j then 1 else 0)
    rw [cullisDet_mul_right, cullisDet_mul_left, Finset.sum_mul, cullisDet_eq_sum_orderEmb,
      Finset.sum_eq_single σ₀
        (fun σ _ hne ↦ by
          rw [det_submatrix_indicator_eq σ₀ σ, ite_eq_right hne, zero_mul, zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      Finset.sum_eq_single σ₀
        (fun σ _ hne ↦ by rw [det_submatrix_indicator_eq σ₀ σ, ite_eq_right hne, mul_zero])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      det_submatrix_indicator_eq σ₀ σ₀, ite_eq_left rfl, one_mul, mul_one] at hE
    exact hE
  · rw [cullisDet_mul_right, cullisDet_mul_left, Finset.sum_mul, cullisDet_eq_sum_orderEmb]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_assoc, h σ, mul_comm]

end Multiplicative

/-! ### 5. Equal-rows subspace, odd-parity invariance, and row-difference reduction -/

section EqualRows

/-- The submodule $W_{n,k}$ of `Matrix (Fin n) (Fin k) R` consisting of matrices all of whose rows
are equal. -/
def equalRowsSubmodule (n k : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin n) (Fin k) R) where
  carrier := {X | ∀ i₁ i₂ j, X i₁ j = X i₂ j}
  add_mem' {X Y} hX hY i₁ i₂ j := by simp [hX i₁ i₂ j, hY i₁ i₂ j]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX i₁ i₂ j := by simp [hX i₁ i₂ j]

@[simp]
theorem mem_equalRowsSubmodule_iff {R : Type*} [CommRing R] {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) R} :
    X ∈ equalRowsSubmodule n k R ↔ ∀ i₁ i₂ j, X i₁ j = X i₂ j := Iff.rfl

/-- Over any field `F`, the equal-rows subspace `Matrix.equalRowsSubmodule n k F` has dimension `k`
when `0 < n`. -/
theorem finrank_equalRowsSubmodule {F : Type*} [Field F] {n k : ℕ} (hn : 0 < n) :
    Module.finrank F (equalRowsSubmodule n k F) = k := by
  let e : (Fin k → F) ≃ₗ[F] equalRowsSubmodule n k F :=
    { toFun := fun v ↦ ⟨Matrix.of fun _ j ↦ v j, fun _ _ _ ↦ rfl⟩
      map_add' := fun u v ↦ by ext i j; rfl
      map_smul' := fun c v ↦ by ext i j; rfl
      invFun := fun X j ↦ X.1 ⟨0, hn⟩ j
      left_inv := fun v ↦ by ext j; rfl
      right_inv := fun X ↦ by apply Subtype.ext; ext i j; exact (X.2 i ⟨0, hn⟩ j).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma sum_neg_one_pow_of_even {R : Type*} [CommRing R] {m : ℕ} (hm : Even m) :
    ∑ p : Fin m, (-1 : R) ^ (p : ℕ) = 0 := by
  rcases hm with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fintype.sum_equiv (finCongr (by omega : (t + 1) + (t + 1) = (t + t) + 1 + 1)) _
        (fun p : Fin ((t + t) + 1 + 1) ↦ (-1 : R) ^ (p : ℕ)) (fun p ↦ by simp),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, zero_add, pow_succ, show (-1 : R) ^ (t + t) = 1 by rw [← two_mul, pow_mul]; simp]; ring

private lemma odd_parity_const_col_fiber_sum {R : Type*} [CommRing R] {n k : ℕ}
    (hodd : Odd ((n + 1) + (k + 1))) (ρ : Fin k ↪o Fin (n + 1))
    [DecidablePred fun p : Fin (n + 1) × (Fin k ↪o Fin n) ↦
      p.2.trans (Fin.succAboveOrderEmb p.1) = ρ] :
    ∑ p ∈ Finset.univ.filter
        (fun p : Fin (n + 1) × (Fin k ↪o Fin n) ↦ p.2.trans (Fin.succAboveOrderEmb p.1) = ρ),
      (-1 : R) ^ (p.1 : ℕ) * (cullisSign p.2 : R) = 0 := by
  let S : Finset (Fin (n + 1)) := Finset.univ.image ρ
  let Sc : Finset (Fin (n + 1)) := Finset.univ \ S
  have hSc_card : Sc.card = n + 1 - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ ρ.injective, Finset.card_univ, Fintype.card_fin]
  let η : Fin (n + 1 - k) ↪o Fin (n + 1) := Sc.orderEmbOfFin hSc_card
  have hη_mem : ∀ q, η q ∈ Sc := fun q ↦ Sc.orderEmbOfFin_mem hSc_card q
  have hη_ne : ∀ q t, ρ t ≠ η q := fun q t heq ↦
    (Finset.mem_sdiff.mp (hη_mem q)).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq⟩)
  let mkTau : Fin (n + 1 - k) → (Fin k ↪o Fin n) := fun q ↦
    (exists_succAbove_orderEmb (η q) ρ (fun ⟨t, ht⟩ ↦ hη_ne q t ht)).choose
  have hcomp : ∀ q, (mkTau q).trans (Fin.succAboveOrderEmb (η q)) = ρ :=
    fun q ↦ (exists_succAbove_orderEmb (η q) ρ (fun ⟨t, ht⟩ ↦ hη_ne q t ht)).choose_spec
  have hbij :
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin (n + 1) × (Fin k ↪o Fin n) ↦ p.2.trans (Fin.succAboveOrderEmb p.1) = ρ),
        (-1 : R) ^ (p.1 : ℕ) * (cullisSign p.2 : R) =
      ∑ q : Fin (n + 1 - k), (-1 : R) ^ (η q : ℕ) * (cullisSign (mkTau q) : R) :=
    (Finset.sum_bij (fun q _ ↦ (η q, mkTau q))
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp q⟩)
      (fun _ _ _ _ heq ↦ η.injective (congrArg Prod.fst heq))
      (fun ⟨i, τ⟩ hp ↦ by
        have htrans : τ.trans (Fin.succAboveOrderEmb i) = ρ := (Finset.mem_filter.mp hp).2
        have hi_mem : i ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
          exact i.succAbove_ne (τ t)
            ((congrArg (fun f : Fin k ↪o Fin (n + 1) ↦ f t) htrans).trans ht)⟩
        rcases (by rw [Finset.range_orderEmbOfFin]; exact hi_mem : i ∈ Set.range η) with ⟨q, hq⟩
        refine ⟨q, Finset.mem_univ _, Prod.ext hq ?_⟩
        ext t; apply Fin.ext_iff.mp; apply i.succAbove_right_injective
        have h1 : (η q).succAbove (mkTau q t) = ρ t :=
          congrArg (fun f : Fin k ↪o Fin (n + 1) ↦ f t) (hcomp q)
        rw [hq] at h1; exact h1.trans (congrArg (fun f : Fin k ↪o Fin (n + 1) ↦ f t) htrans).symm)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  have hterm : ∀ q : Fin (n + 1 - k),
      (-1 : R) ^ (η q : ℕ) * (cullisSign (mkTau q) : R) =
        (-1 : R) ^ (q : ℕ) * ((-1 : R) ^ k * (cullisSign ρ : R)) := fun q ↦ by
    let a := (Finset.univ.filter fun t : Fin k ↦ ρ t < η q).card
    let b := (Finset.univ.filter fun t : Fin k ↦ η q < ρ t).card
    have hab : a + b = k := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ not_lt.mpr (le_of_lt h1) h2),
        show (Finset.univ.filter fun t : Fin k ↦ ρ t < η q) ∪
            (Finset.univ.filter fun t : Fin k ↦ η q < ρ t) = Finset.univ by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact lt_or_gt_of_ne (hη_ne q t),
        Finset.card_univ, Fintype.card_fin]
    have hη_eq : (η q : ℕ) = (q : ℕ) + a := by
      have h1 : (Sc.filter fun x ↦ x < η q).card = (q : ℕ) := by
        rw [← Fin.card_Iio q]
        refine (Finset.card_bij (fun r _ ↦ η r) ?_ (fun _ _ _ _ heq ↦ η.injective heq) ?_).symm
        · intro r hr; exact Finset.mem_filter.mpr ⟨hη_mem r, η.strictMono (Finset.mem_Iio.mp hr)⟩
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxSc, hxlt⟩
          rcases (by rw [Finset.range_orderEmbOfFin]; exact hxSc : x ∈ Set.range η) with ⟨r, rfl⟩
          exact ⟨r, Finset.mem_Iio.mpr (η.lt_iff_lt.mp hxlt), rfl⟩
      have h2 : (S.filter fun x ↦ x < η q).card = a :=
        (Finset.card_bij (fun t _ ↦ ρ t)
          (fun t ht ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ heq ↦ ρ.injective heq) fun x hx ↦ by
            rcases Finset.mem_filter.mp hx with ⟨hxS, hxlt⟩
            rcases Finset.mem_image.mp hxS with ⟨t, _, rfl⟩
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlt⟩, rfl⟩).symm
      rw [← Fin.card_Iio (η q), show Finset.Iio (η q) =
          (Sc.filter fun x ↦ x < η q) ∪ (S.filter fun x ↦ x < η q) by
          ext x; simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_filter, Sc,
            Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto,
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxSc hxS ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxSc).1).2 (Finset.mem_filter.mp hxS).1),
        h1, h2]
    have hsum_τ : ∑ t : Fin k, (ρ t : ℕ) = (∑ t : Fin k, (mkTau q t : ℕ)) + b := by
      have hpt : ∀ t : Fin k, (ρ t : ℕ) = (mkTau q t : ℕ) + if η q < ρ t then 1 else 0 := fun t ↦ by
        have hsa : (η q).succAbove (mkTau q t) = ρ t :=
          congrArg (fun f : Fin k ↪o Fin (n + 1) ↦ f t) (hcomp q)
        simpa [hsa] using succAbove_val_eq_add_ite (η q) (mkTau q t)
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]; rfl
    rw [cullisSign_eq_neg_one_pow_add, cullisSign_eq_neg_one_pow_add]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← pow_add, ← pow_add, ← pow_add,
      show (q : ℕ) + (k + ((∑ t : Fin k, (ρ t : ℕ)) + ∑ t : Fin k, (t : ℕ))) =
        ((η q : ℕ) + ((∑ t : Fin k, (mkTau q t : ℕ)) + ∑ t : Fin k, (t : ℕ))) + 2 * b by omega]
    conv_rhs => rw [pow_add, pow_mul]
    simp
  simp_rw [hterm, ← Finset.sum_mul]
  rcases hodd with ⟨m, hm⟩
  rw [sum_neg_one_pow_of_even (⟨m - k, by omega⟩ : Even (n + 1 - k)), zero_mul]

/-- When `n + k` is odd and `k ≤ n`, any matrix with a constant column has `Matrix.cullisDet` equal
to `0`. -/
theorem cullisDet_eq_zero_of_const_col {R : Type*} [CommRing R] {n k : ℕ} (hodd : Odd (n + k))
    (hkn : k ≤ n) (X : Matrix (Fin n) (Fin k) R) (j₀ : Fin k) (c : R) (hc : ∀ i, X i j₀ = c) :
    cullisDet X = 0 := by
  classical
  cases k with
  | zero => exact j₀.elim0
  | succ k' =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [cullisDet_eq_laplace_col X j₀]
      let g : Fin (n' + 1) × (Fin k' ↪o Fin n') → Fin k' ↪o Fin (n' + 1) :=
        fun p ↦ p.2.trans (Fin.succAboveOrderEmb p.1)
      have hrewrite :
          (∑ i : Fin (n' + 1), (-1 : R) ^ ((i : ℕ) + (j₀ : ℕ)) * X i j₀ *
                cullisDet (X.submatrix i.succAbove j₀.succAbove)) =
            (-1 : R) ^ (j₀ : ℕ) * c * ∑ p : Fin (n' + 1) × (Fin k' ↪o Fin n'),
              (-1 : R) ^ (p.1 : ℕ) * (cullisSign p.2 : R) *
                (X.submatrix (g p) j₀.succAbove).det := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc i, cullisDet_eq_sum_orderEmb, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ by
          change (-1 : R) ^ ((i : ℕ) + (j₀ : ℕ)) * c * ((cullisSign τ : R) *
            (X.submatrix (g (i, τ)) j₀.succAbove).det) = _; rw [pow_add]; ring
      rw [hrewrite, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ρ _ ↦ ?_)
      have hcongr : ∑ p ∈ Finset.univ.filter (fun p ↦ g p = ρ),
          (-1 : R) ^ (p.1 : ℕ) * (cullisSign p.2 : R) * (X.submatrix (g p) j₀.succAbove).det =
        (∑ p ∈ Finset.univ.filter (fun p ↦ g p = ρ),
          (-1 : R) ^ (p.1 : ℕ) * (cullisSign p.2 : R)) * (X.submatrix ρ j₀.succAbove).det := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr, odd_parity_const_col_fiber_sum hodd ρ, zero_mul]

/-- When `n + k` is odd and `1 ≤ k ≤ n`, `Matrix.cullisDet` is invariant under translation by any
matrix in `Matrix.equalRowsSubmodule n k R`. -/
theorem cullisDet_add_of_mem_equalRowsSubmodule {R : Type*} [CommRing R] {n k : ℕ}
    (hodd : Odd (n + k)) (hk : 1 ≤ k) (hkn : k ≤ n) (A X : Matrix (Fin n) (Fin k) R)
    (hX : X ∈ equalRowsSubmodule n k R) : cullisDet (A + X) = cullisDet A := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hk hkn
  have heval := eval_cullisDet_add_X_smul A X 1
  rw [one_smul, cullisDet_add_X_smul_eq_sum] at heval
  rw [← heval]; change Polynomial.evalRingHom (1 : R) _ = _; rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_C]
  rw [Finset.sum_eq_single 0 (fun d _ hne ↦ Finset.sum_eq_zero fun s hs ↦ by
      have hcard : s.card = d := (Finset.mem_powersetCard.mp hs).2
      rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨j₀, hj₀⟩
      refine cullisDet_eq_zero_of_const_col hodd hkn (mixCols A X s) j₀ (X ⟨0, hn⟩ j₀) fun i ↦ ?_
      simp only [mixCols_apply, ite_eq_left hj₀]; exact hX i ⟨0, hn⟩ j₀)
    (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim)]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton]; congr 1

/-- The linear map subtracting the last row of an `(n + 1) × k` matrix from its first `n` rows. -/
def diffLastRow (n k : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n + 1)) (Fin k) R →ₗ[R] Matrix (Fin n) (Fin k) R where
  toFun X := Matrix.of fun i j ↦ X i.castSucc j - X (Fin.last n) j
  map_add' X Y := by ext i j; simp; ring
  map_smul' c X := by ext i j; simp [mul_sub]

@[simp]
theorem diffLastRow_apply {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin (n + 1)) (Fin k) R) (i : Fin n) (j : Fin k) :
    diffLastRow n k R X i j = X i.castSucc j - X (Fin.last n) j := by unfold diffLastRow; rfl

/-- The linear map extending an `n × k` matrix to an `(n + 1) × k` matrix with a zero last row. -/
def padZeroLastRow (n k : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin k) R →ₗ[R] Matrix (Fin (n + 1)) (Fin k) R where
  toFun X := Matrix.of fun i j ↦ Fin.lastCases 0 (fun r ↦ X r j) i
  map_add' X Y := by ext i j; refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c X := by ext i j; refine Fin.lastCases ?_ ?_ i <;> simp

@[simp]
theorem padZeroLastRow_castSucc {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) (i : Fin n) (j : Fin k) :
    padZeroLastRow n k R X i.castSucc j = X i j := by simp [padZeroLastRow]

@[simp]
theorem padZeroLastRow_last {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) (j : Fin k) :
    padZeroLastRow n k R X (Fin.last n) j = 0 := by simp [padZeroLastRow]

@[simp]
theorem diffLastRow_padZeroLastRow {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) :
    diffLastRow n k R (padZeroLastRow n k R X) = X := by ext i j; simp

/-- The kernel of `Matrix.diffLastRow n k R` is `Matrix.equalRowsSubmodule (n + 1) k R`. -/
theorem ker_diffLastRow (n k : ℕ) (R : Type*) [CommRing R] :
    LinearMap.ker (diffLastRow n k R) = equalRowsSubmodule (n + 1) k R := by
  ext X; simp only [LinearMap.mem_ker, mem_equalRowsSubmodule_iff]
  refine ⟨fun h i₁ i₂ j ↦ ?_, fun h ↦ by ext i j; simp [h i.castSucc (Fin.last n) j]⟩
  have heq : ∀ i : Fin (n + 1), X i j = X (Fin.last n) j :=
    Fin.lastCases rfl fun r ↦ sub_eq_zero.mp (congrFun (congrFun h r) j)
  rw [heq i₁, heq i₂]

/-- Appending a zero last row preserves `Matrix.cullisDet`. -/
@[simp]
theorem cullisDet_padZeroLastRow {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) R) : cullisDet (padZeroLastRow n k R X) = cullisDet X := by
  classical
  rw [cullisDet_eq_sum_orderEmb, cullisDet_eq_sum_orderEmb]
  let P : (Fin k ↪o Fin (n + 1)) → Prop := fun σ ↦ Fin.last n ∉ Set.range σ
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ) fun σ _ hnot ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_not] at hnot
    rcases hnot with ⟨r, hr⟩; rw [det_eq_zero_of_row_eq_zero r fun c ↦ by simp [hr], mul_zero]]
  refine (Finset.sum_bij (fun τ _ ↦ τ.trans Fin.castSuccOrderEmb)
    (fun τ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun ⟨r, hr⟩ ↦ Fin.castSucc_ne_last (τ r) hr⟩)
    (fun _ _ _ _ heq ↦ by
      ext r; exact Fin.ext_iff.mp
        (Fin.castSucc_injective n (congrArg (fun f : Fin k ↪o Fin (n + 1) ↦ f r) heq)))
    (fun σ hσ ↦ by
      let τ : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun r : Fin k ↦ ⟨(σ r : ℕ), by
          have hne : (σ r : ℕ) ≠ n := fun heq ↦ (Finset.mem_filter.mp hσ).2 ⟨r, Fin.ext heq⟩
          have := (σ r).isLt; omega⟩)
        (fun _ _ hlt ↦ Fin.mk_lt_mk.mpr (Fin.lt_def.mp (σ.strictMono hlt)))
      exact ⟨τ, Finset.mem_univ _, by ext r; rfl⟩)
    (fun τ _ ↦ by
      rw [show cullisSign (τ.trans Fin.castSuccOrderEmb) = cullisSign τ by
            simp [cullisSign_def, Fin.castSuccOrderEmb],
          show (padZeroLastRow n k R X).submatrix (τ.trans Fin.castSuccOrderEmb) id =
            X.submatrix τ id by ext r c; simp [Fin.castSuccOrderEmb]])).symm

/-- **Row-difference reduction in odd parity.** When `n + 1 + k` is odd and `1 ≤ k ≤ n + 1`, the
Cullis determinant of `X : Matrix (Fin (n + 1)) (Fin k) R` equals that of
`Matrix.diffLastRow n k R X`. -/
theorem cullisDet_eq_cullisDet_diffLastRow {R : Type*} [CommRing R] {n k : ℕ}
    (hodd : Odd (n + 1 + k)) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (X : Matrix (Fin (n + 1)) (Fin k) R) : cullisDet X = cullisDet (diffLastRow n k R X) := by
  let W : Matrix (Fin (n + 1)) (Fin k) R := Matrix.of fun _ j ↦ X (Fin.last n) j
  conv_lhs => rw [show X = padZeroLastRow n k R (diffLastRow n k R X) + W by
    ext i j; refine Fin.lastCases (by simp [W]) (fun r ↦ by simp [W]) i]
  rw [cullisDet_add_of_mem_equalRowsSubmodule hodd hk hkn _ W (fun _ _ _ ↦ rfl),
    cullisDet_padZeroLastRow]

end EqualRows

/-! ### 6. Signed cyclic shift linear equivalences `S^{even}_{i,j}` and `S^{odd}_{i,j}` -/

section SignedCyclicShifts

variable {R : Type*} [CommRing R]

private lemma mod_sub_of_ge {a n : ℕ} (h1 : n ≤ a) (h2 : a < n + n) : a % n = a - n := by
  conv_lhs => rw [show a = (a - n) + n by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def rowShiftStep {n k : ℕ} (hn : 0 < n) (s : R) (X : Matrix (Fin n) (Fin k) R) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun r c ↦ if h : (r : ℕ) + 1 < n then X ⟨(r : ℕ) + 1, h⟩ c else s * X ⟨0, hn⟩ c

private lemma rowShiftStep_iterate {n k : ℕ} (hn : 0 < n) (s : R) :
    ∀ (m : ℕ), m < n → ∀ (X : Matrix (Fin n) (Fin k) R) (r : Fin n) (c : Fin k),
      (rowShiftStep hn s)^[m] X r c =
        (if (r : ℕ) + m < n then 1 else s) * X ⟨((r : ℕ) + m) % n, Nat.mod_lt _ hn⟩ c := by
  intro m; induction m with
  | zero => intro _ X r c; simp [Nat.mod_eq_of_lt r.isLt]
  | succ m ih =>
    intro hm X r c; rw [Function.iterate_succ_apply, ih (by omega) (rowShiftStep hn s X) r c]
    dsimp only [rowShiftStep, of_apply]; have hr := r.isLt
    by_cases h1 : (r : ℕ) + (m + 1) < n
    · have h2 : (r : ℕ) + m < n := by omega
      have hmod : ((r : ℕ) + m) % n = (r : ℕ) + m := Nat.mod_eq_of_lt h2
      have hmod' : ((r : ℕ) + (m + 1)) % n = (r : ℕ) + m + 1 := Nat.mod_eq_of_lt h1
      rw [ite_eq_left h2, ite_eq_left h1, dite_eq_left (by omega), one_mul, one_mul]
      congr 1; exact Fin.ext (show ((r : ℕ) + m) % n + 1 = ((r : ℕ) + (m + 1)) % n by omega)
    · by_cases h2 : (r : ℕ) + m < n
      · have hmod : ((r : ℕ) + m) % n = (r : ℕ) + m := Nat.mod_eq_of_lt h2
        have hmod' : ((r : ℕ) + (m + 1)) % n = 0 := by
          rw [show (r : ℕ) + (m + 1) = n by omega, Nat.mod_self]
        rw [ite_eq_left h2, ite_eq_right h1, dite_eq_right (by omega), one_mul]
        congr 2; exact Fin.ext hmod'.symm
      · have hmod : ((r : ℕ) + m) % n = (r : ℕ) + m - n := mod_sub_of_ge (by omega) (by omega)
        have hmod' : ((r : ℕ) + (m + 1)) % n = (r : ℕ) + m - n + 1 := by
          rw [mod_sub_of_ge (by omega) (by omega)]; omega
        rw [ite_eq_right h2, ite_eq_right h1, dite_eq_left (by omega)]
        congr 2; exact Fin.ext (show ((r : ℕ) + m) % n + 1 = ((r : ℕ) + (m + 1)) % n by omega)

private noncomputable def shiftEmbEquiv {n k : ℕ} : (Fin k ↪o Fin n) ≃ (Fin k ↪o Fin n) :=
  let rotS : Set.powersetCard (Fin n) k ≃ Set.powersetCard (Fin n) k :=
    { toFun := fun s ↦ ⟨s.1.map (finRotate n).toEmbedding, by simp⟩
      invFun := fun s ↦ ⟨s.1.map (finRotate n).symm.toEmbedding, by simp⟩
      left_inv := fun s ↦ Subtype.ext <| Finset.ext fun x ↦ by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨_, hz, hy⟩, hx⟩ ↦ by
            rw [← hy, Equiv.symm_apply_apply] at hx; exact hx ▸ hz,
          fun hx ↦ ⟨finRotate n x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply _ _⟩⟩
      right_inv := fun s ↦ Subtype.ext <| Finset.ext fun x ↦ by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨_, hz, hy⟩, hx⟩ ↦ by
            rw [← hy, Equiv.apply_symm_apply] at hx; exact hx ▸ hz,
          fun hx ↦ ⟨(finRotate n).symm x, ⟨x, hx, rfl⟩, Equiv.apply_symm_apply _ _⟩⟩ }
  Set.powersetCard.ofFinEmbEquiv.trans (rotS.trans Set.powersetCard.ofFinEmbEquiv.symm)

private lemma shiftEmbEquiv_mem_range {n k : ℕ} (σ : Fin k ↪o Fin n) (y : Fin n) :
    y ∈ Set.range (shiftEmbEquiv σ) ↔ (finRotate n).symm y ∈ Set.range σ := by
  dsimp only [shiftEmbEquiv, Equiv.trans_apply]
  rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  change y ∈ (Set.powersetCard.ofFinEmbEquiv σ).1.map (finRotate n).toEmbedding ↔ _
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Set.powersetCard.mem_coe_iff,
    Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨fun ⟨_, hz, hzy⟩ ↦ by rw [← hzy, Equiv.symm_apply_apply]; exact hz,
    fun h ↦ ⟨(finRotate n).symm y, h, Equiv.apply_symm_apply _ _⟩⟩

private lemma cullisDet_rowShiftStep {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s : R) (hs : s * (-1 : R) ^ (n - 1) = (-1 : R) ^ k) (X : Matrix (Fin n) (Fin k) R) :
    cullisDet (rowShiftStep hn s X) = (-1 : R) ^ k * cullisDet X := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [cullisDet_eq_sum_orderEmb, cullisDet_eq_sum_orderEmb, Finset.mul_sum]
      refine Fintype.sum_equiv shiftEmbEquiv _ _ fun σ ↦ ?_
      let τ : Fin (k' + 1) ↪o Fin (n' + 1) := shiftEmbEquiv σ
      change (cullisSign σ : R) * ((rowShiftStep hn s X).submatrix σ id).det =
        (-1 : R) ^ (k' + 1) * ((cullisSign τ : R) * (X.submatrix τ id).det)
      by_cases hlast : σ (Fin.last k') ≠ Fin.last n'
      · have hne_all : ∀ r, σ r ≠ Fin.last n' := fun r heq ↦
          hlast (le_antisymm (Fin.le_last _) (heq ▸ σ.monotone (Fin.le_last r)))
        have hτ_eq : ∀ r, τ r = finRotate (n' + 1) (σ r) := by
          let f : Fin (k' + 1) ↪o Fin (n' + 1) :=
            OrderEmbedding.ofStrictMono (fun r ↦ finRotate (n' + 1) (σ r)) fun r₁ r₂ hlt ↦ by
              change finRotate (n' + 1) (σ r₁) < finRotate (n' + 1) (σ r₂)
              rw [Fin.lt_def, coe_finRotate_of_ne_last (hne_all r₁),
                coe_finRotate_of_ne_last (hne_all r₂)]
              exact Nat.add_lt_add_right (Fin.lt_def.mp (σ.strictMono hlt)) 1
          have hfeq : τ = f := orderEmb_eq_of_range_eq <| Set.ext fun y ↦ by
            rw [shiftEmbEquiv_mem_range]
            exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by
                change finRotate (n' + 1) (σ r) = y; rw [hr, Equiv.apply_symm_apply]⟩,
              fun ⟨r, hr⟩ ↦ ⟨r, (finRotate (n' + 1)).eq_symm_apply.mpr hr⟩⟩
          intro r; rw [hfeq]; rfl
        have hτ_val : ∀ r, (τ r : ℕ) = (σ r : ℕ) + 1 := fun r ↦ by
          rw [hτ_eq r, coe_finRotate_of_ne_last (hne_all r)]
        have hmat : (rowShiftStep hn s X).submatrix σ id = X.submatrix τ id := by
          ext r c
          have h1 : (σ r : ℕ) + 1 < n' + 1 := by have := hτ_val r; have := (τ r).isLt; omega
          simp only [submatrix_apply, id_eq, rowShiftStep, of_apply, dite_eq_left h1]
          congr 1; exact Fin.ext (hτ_val r).symm
        have hsign : (cullisSign τ : R) = (-1 : R) ^ (k' + 1) * (cullisSign σ : R) := by
          rw [cullisSign_def, cullisSign_def, Int.cast_pow, Int.cast_pow, Int.cast_neg,
            Int.cast_one, ← pow_add]; congr 1
          have ht : ∀ r : Fin (k' + 1), ((τ r : ℕ) - (r : ℕ)) = ((σ r : ℕ) - (r : ℕ)) + 1 :=
            fun r ↦ by have := val_le_orderEmb_apply σ r; rw [hτ_val r]; omega
          simp_rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one, add_comm]
        rw [hmat, hsign]
        have hsq : (-1 : R) ^ (k' + 1) * (-1 : R) ^ (k' + 1) = 1 := by rw [← mul_pow]; simp
        calc _ = ((-1 : R) ^ (k' + 1) * (-1 : R) ^ (k' + 1)) *
              ((cullisSign σ : R) * (X.submatrix τ id).det) := by rw [hsq, one_mul]
          _ = _ := by ring
      · push Not at hlast
        have hne_cast : ∀ t : Fin k', σ t.castSucc ≠ Fin.last n' := fun t heq ↦
          ne_of_lt (σ.strictMono (Fin.castSucc_lt_last t)) (heq.trans hlast.symm)
        have hrot_cast : ∀ t : Fin k', finRotate (k' + 1) t.castSucc = t.succ := fun t ↦ Fin.ext <|
          by rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last t), Fin.val_castSucc, Fin.val_succ]
        have hτ_eq : ∀ r, τ (finRotate (k' + 1) r) = finRotate (n' + 1) (σ r) := by
          let g : Fin (k' + 1) → Fin (n' + 1) :=
            Fin.cases 0 fun t ↦ finRotate (n' + 1) (σ t.castSucc)
          let f : Fin (k' + 1) ↪o Fin (n' + 1) := OrderEmbedding.ofStrictMono g fun r₁ r₂ hlt ↦ by
            refine Fin.cases (motive := fun x ↦ ∀ y, x < y → g x < g y) ?_ (fun t₁ ↦ ?_) r₁ r₂ hlt
            · refine Fin.cases (motive := fun y ↦ 0 < y → g 0 < g y)
                (fun h ↦ (lt_irrefl _ h).elim) fun t₂ _ ↦ ?_
              change (0 : Fin (n' + 1)) < finRotate (n' + 1) (σ t₂.castSucc)
              rw [Fin.lt_def, Fin.val_zero, coe_finRotate_of_ne_last (hne_cast t₂)]; omega
            · refine Fin.cases (motive := fun y ↦ t₁.succ < y → g t₁.succ < g y)
                (fun h ↦ (not_lt_of_ge (Fin.zero_le _) h).elim) fun t₂ h ↦ ?_
              change finRotate (n' + 1) (σ t₁.castSucc) < finRotate (n' + 1) (σ t₂.castSucc)
              rw [Fin.lt_def, coe_finRotate_of_ne_last (hne_cast t₁),
                coe_finRotate_of_ne_last (hne_cast t₂)]
              exact Nat.add_lt_add_right (Fin.lt_def.mp
                (σ.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp h)))) 1
          have hfeq : τ = f := orderEmb_eq_of_range_eq <| Set.ext fun y ↦ by
            rw [shiftEmbEquiv_mem_range]
            constructor
            · rintro ⟨r, hr⟩
              refine Fin.lastCases (motive := fun x ↦ σ x = _ → _) ?_ (fun t ht ↦ ?_) r hr
              · intro hl; rw [hlast] at hl
                refine ⟨0, ?_⟩; change (0 : Fin (n' + 1)) = y
                exact finRotate_last.symm.trans ((finRotate (n' + 1)).eq_symm_apply.mp hl)
              · exact ⟨t.succ, (finRotate (n' + 1)).eq_symm_apply.mp ht⟩
            · rintro ⟨r, rfl⟩
              refine Fin.cases ?_ (fun t ↦ ⟨t.castSucc, by simp [f, g]⟩) r
              exact ⟨Fin.last k', by
                rw [hlast]; exact (finRotate (n' + 1)).eq_symm_apply.mpr finRotate_last⟩
          intro r; rw [hfeq]
          exact Fin.lastCases (by rw [finRotate_last, hlast, finRotate_last]; rfl)
            (fun t ↦ by rw [hrot_cast t]; rfl) r
        let M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) R :=
          (X.submatrix τ id).submatrix (finRotate (k' + 1)) id
        have hmat : (rowShiftStep hn s X).submatrix σ id =
            M.updateRow (Fin.last k') (s • M (Fin.last k')) := by
          ext r c; refine Fin.lastCases ?_ (fun t ↦ ?_) r
          · have hrot : τ (finRotate (k' + 1) (Fin.last k')) = 0 := by
              rw [hτ_eq, hlast, finRotate_last]
            simp only [submatrix_apply, id_eq, rowShiftStep, of_apply, hlast, Fin.val_last,
              dite_eq_right (by omega : ¬ n' + 1 < n' + 1), updateRow_self, Pi.smul_apply,
              smul_eq_mul, M, hrot]; rfl
          · have hlt : (σ t.castSucc : ℕ) + 1 < n' + 1 := by
              have h1 := Fin.lt_def.mp (σ.strictMono (Fin.castSucc_lt_last t))
              rw [hlast] at h1; exact Nat.add_lt_add_right h1 1
            have hrot : τ (finRotate (k' + 1) t.castSucc) = ⟨(σ t.castSucc : ℕ) + 1, hlt⟩ :=
              Fin.ext <| by rw [hτ_eq, coe_finRotate_of_ne_last (hne_cast t)]
            simp only [submatrix_apply, id_eq, rowShiftStep, of_apply, dite_eq_left hlt,
              updateRow_ne (Fin.castSucc_ne_last t), M, hrot]
        have hdet : ((rowShiftStep hn s X).submatrix σ id).det =
            s * (-1 : R) ^ k' * (X.submatrix τ id).det := by
          rw [hmat, det_updateRow_smul, updateRow_eq_self]
          have hMdet : M.det = (-1 : R) ^ k' * (X.submatrix τ id).det := by
            dsimp only [M]; rw [det_permute, sign_finRotate]
            simp only [Nat.add_sub_cancel, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
              Int.cast_pow, Int.cast_neg, Int.cast_one]
          rw [hMdet, mul_assoc]
        have hsign : (cullisSign σ : R) = (-1 : R) ^ (n' - k') * (cullisSign τ : R) := by
          rw [cullisSign_def, cullisSign_def, Int.cast_pow, Int.cast_pow, Int.cast_neg,
            Int.cast_one, ← pow_add]; congr 1
          have hsum_σ : ∑ r : Fin (k' + 1), ((σ r : ℕ) - (r : ℕ)) =
              (n' - k') + ∑ t : Fin k', ((σ t.castSucc : ℕ) - (t : ℕ)) := by
            rw [Fin.sum_univ_castSucc, add_comm, hlast]; simp
          have h0 : τ 0 = 0 := by
            have h := hτ_eq (Fin.last k'); rwa [finRotate_last, hlast, finRotate_last] at h
          have hsum_τ : ∑ r : Fin (k' + 1), ((τ r : ℕ) - (r : ℕ)) =
              ∑ t : Fin k', ((σ t.castSucc : ℕ) - (t : ℕ)) := by
            rw [Fin.sum_univ_succ, h0]; simp only [Fin.val_zero, Nat.sub_zero, zero_add]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have h := hτ_eq t.castSucc; rw [hrot_cast t] at h
            rw [h, coe_finRotate_of_ne_last (hne_cast t), Fin.val_succ]; omega
          rw [hsum_σ, hsum_τ]
        rw [hdet, hsign]
        calc _ = (s * ((-1 : R) ^ (n' - k') * (-1 : R) ^ k')) *
              ((cullisSign τ : R) * (X.submatrix τ id).det) := by ring
          _ = (s * (-1 : R) ^ n') * ((cullisSign τ : R) * (X.submatrix τ id).det) := by
              rw [← pow_add, show (n' - k') + k' = n' by omega]
          _ = (-1 : R) ^ (k' + 1) * ((cullisSign τ : R) * (X.submatrix τ id).det) := by
              simpa only [Nat.add_sub_cancel] using congrArg (· * _) hs

private lemma cullisDet_colSwapSigned {n k : ℕ} (j : Fin k) (X : Matrix (Fin n) (Fin k) R) :
    cullisDet (Matrix.of fun r c ↦
        (if c = ⟨0, j.pos⟩ ∧ j ≠ ⟨0, j.pos⟩ then (-1 : R) else 1) *
          X r (Equiv.swap ⟨0, j.pos⟩ j c)) = cullisDet X := by
  by_cases hj : j = ⟨0, j.pos⟩
  · congr 1; ext r c; simp [hj]
  · let Y : Matrix (Fin n) (Fin k) R := X.submatrix id (Equiv.swap ⟨0, j.pos⟩ j)
    rw [show (Matrix.of fun r c ↦
          (if c = ⟨0, j.pos⟩ ∧ j ≠ ⟨0, j.pos⟩ then (-1 : R) else 1) *
            X r (Equiv.swap ⟨0, j.pos⟩ j c)) =
          Y.updateCol ⟨0, j.pos⟩ ((-1 : R) • Y.col ⟨0, j.pos⟩) by
        ext r c; by_cases hc : c = ⟨0, j.pos⟩ <;> simp [Y, hc, hj],
      cullisDet_updateCol_smul, updateCol_self_col]
    dsimp only [Y]; rw [cullisDet_submatrix_col_swap X (Ne.symm hj)]; ring

private lemma ite_sign_sq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : R) (ha : a * a = 1) (hb : b * b = 1) :
    (if P then a else b) * (if Q then a else b) = 1 := by
  by_cases hp : P
  · simp [hp, h.mp hp, ha]
  · simp [hp, mt h.mpr hp, hb]

private lemma signedShift_cancel {a₁ a₂ b₁ b₂ g x : R} (hg : g * g = 1)
    (ha : a₁ * a₂ = 1) (hb : b₁ * b₂ = 1) :
    g * a₁ * b₁ * (g * a₂ * b₂ * x) = x := by
  calc _ = (g * g) * (a₁ * a₂) * (b₁ * b₂) * x := by ring
    _ = x := by rw [hg, ha, hb]; ring

private def signedCyclicShift {n k : ℕ} (i : Fin n) (j : Fin k) (g s : R)
    (hg : g * g = 1) (hs : s * s = 1) :
    Matrix (Fin n) (Fin k) R ≃ₗ[R] Matrix (Fin n) (Fin k) R where
  toFun X := Matrix.of fun r c ↦
    g * (if (r : ℕ) + (i : ℕ) < n then 1 else s) *
      (if c = ⟨0, j.pos⟩ ∧ j ≠ ⟨0, j.pos⟩ then -1 else 1) *
      X ⟨((r : ℕ) + (i : ℕ)) % n, Nat.mod_lt _ i.pos⟩ (Equiv.swap ⟨0, j.pos⟩ j c)
  map_add' X Y := by ext r c; simp [mul_add]
  map_smul' a X := by ext r c; change _ * (a * X _ _) = a * (_ * X _ _); ring
  invFun Y := Matrix.of fun r c ↦
    g * (if (i : ℕ) ≤ (r : ℕ) then 1 else s) *
      (if c = j ∧ j ≠ ⟨0, j.pos⟩ then -1 else 1) *
      Y ⟨((r : ℕ) + (n - (i : ℕ))) % n, Nat.mod_lt _ i.pos⟩ (Equiv.swap ⟨0, j.pos⟩ j c)
  left_inv X := by
    ext r c; simp only [of_apply]; have hr := r.isLt; have hi := i.isLt
    have hm : ∀ _ : (i : ℕ) ≤ (r : ℕ), ((r : ℕ) + (n - (i : ℕ))) % n = (r : ℕ) - (i : ℕ) :=
      fun _ ↦ by rw [mod_sub_of_ge (by omega) (by omega)]; omega
    have hcond : (i : ℕ) ≤ (r : ℕ) ↔ ((r : ℕ) + (n - (i : ℕ))) % n + (i : ℕ) < n := by
      by_cases h : (i : ℕ) ≤ (r : ℕ)
      · rw [hm h]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hidx : (((r : ℕ) + (n - (i : ℕ))) % n + (i : ℕ)) % n = (r : ℕ) := by
      by_cases h : (i : ℕ) ≤ (r : ℕ)
      · rw [hm h, Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
      · have h0 : ((r : ℕ) + (n - (i : ℕ))) % n = (r : ℕ) + (n - (i : ℕ)) :=
          Nat.mod_eq_of_lt (by omega)
        rw [h0, show (r : ℕ) + (n - (i : ℕ)) + (i : ℕ) = (r : ℕ) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [show (⟨(((r : ℕ) + (n - (i : ℕ))) % n + (i : ℕ)) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = r
        from Fin.ext hidx, Equiv.swap_apply_self]
    exact signedShift_cancel hg (ite_sign_sq hcond (1 : R) s (one_mul 1) hs)
      (ite_sign_sq (and_congr_left fun _ ↦ ⟨fun h ↦ by subst h; simp,
        fun h ↦ by simpa using congrArg (Equiv.swap ⟨0, j.pos⟩ j) h⟩) (-1 : R) 1 (by ring)
        (one_mul 1))
  right_inv Y := by
    ext r c; simp only [of_apply]; have hr := r.isLt; have hi := i.isLt
    have hcond : (r : ℕ) + (i : ℕ) < n ↔ (i : ℕ) ≤ ((r : ℕ) + (i : ℕ)) % n := by
      by_cases h : (r : ℕ) + (i : ℕ) < n
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [mod_sub_of_ge (by omega) (by omega)]; omega
    have hidx : (((r : ℕ) + (i : ℕ)) % n + (n - (i : ℕ))) % n = (r : ℕ) := by
      by_cases h : (r : ℕ) + (i : ℕ) < n
      · rw [Nat.mod_eq_of_lt h, show (r : ℕ) + (i : ℕ) + (n - (i : ℕ)) = (r : ℕ) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      · have h0 : ((r : ℕ) + (i : ℕ)) % n = (r : ℕ) + (i : ℕ) - n :=
          mod_sub_of_ge (by omega) (by omega)
        rw [h0, show (r : ℕ) + (i : ℕ) - n + (n - (i : ℕ)) = (r : ℕ) by omega, Nat.mod_eq_of_lt hr]
    rw [show (⟨(((r : ℕ) + (i : ℕ)) % n + (n - (i : ℕ))) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = r
        from Fin.ext hidx, Equiv.swap_apply_self]
    exact signedShift_cancel hg (ite_sign_sq hcond (1 : R) s (one_mul 1) hs)
      (ite_sign_sq (and_congr_left fun _ ↦ ⟨fun h ↦ by subst h; simp,
        fun h ↦ by simpa using congrArg (Equiv.swap ⟨0, j.pos⟩ j) h⟩) (-1 : R) 1 (by ring)
        (one_mul 1))

private lemma cullisDet_signedCyclicShift {n k : ℕ} (hkn : k ≤ n) (i : Fin n) (j : Fin k)
    (g s : R) (hg : g * g = 1) (hs : s * s = 1)
    (hstep : s * (-1 : R) ^ (n - 1) = (-1 : R) ^ k)
    (hglob : g ^ k * ((-1 : R) ^ k) ^ (i : ℕ) = 1) (X : Matrix (Fin n) (Fin k) R) :
    cullisDet (signedCyclicShift i j g s hg hs X) = cullisDet X := by
  let Y : Matrix (Fin n) (Fin k) R := Matrix.of fun r c ↦
    (if c = ⟨0, j.pos⟩ ∧ j ≠ ⟨0, j.pos⟩ then (-1 : R) else 1) * X r (Equiv.swap ⟨0, j.pos⟩ j c)
  have hmat : signedCyclicShift i j g s hg hs X = g • (rowShiftStep i.pos s)^[i.val] Y := by
    ext r c; unfold signedCyclicShift
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.smul_apply,
      smul_eq_mul, rowShiftStep_iterate i.pos s i.val i.isLt Y r c, Y]; ring
  have hiter : ∀ m : ℕ, cullisDet ((rowShiftStep i.pos s)^[m] Y) =
      ((-1 : R) ^ k) ^ m * cullisDet Y := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Function.iterate_succ_apply',
        cullisDet_rowShiftStep i.pos j.pos hkn s hstep, ihm, pow_succ]; ring
  rw [hmat, cullisDet_smul, hiter, ← mul_assoc, hglob, one_mul, cullisDet_colSwapSigned j X]

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rcases h with ⟨m, hm⟩
  have h1 : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, show a + b = 2 * m by omega, pow_mul]; simp
  have h2 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by rw [← mul_pow]; simp
  calc (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [h2, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
    _ = (-1 : R) ^ b := by rw [h1, one_mul]

/-- The signed cyclic shift linear equivalence $S^{\mathrm{even}}_{i,j}$ on
`Matrix (Fin n) (Fin k) R`, shifting row `i` to row `0` with sign flip on wrapped rows, swapping
columns `0` and `j`, and multiplying by $(-1)^{n - 1 - i}$. -/
def cullisShiftEven {n k : ℕ} (i : Fin n) (j : Fin k) :
    Matrix (Fin n) (Fin k) R ≃ₗ[R] Matrix (Fin n) (Fin k) R :=
  signedCyclicShift i j ((-1 : R) ^ (n - 1 - (i : ℕ))) (-1)
    (by rw [← mul_pow]; simp) (by ring)

@[simp]
theorem cullisShiftEven_apply {n k : ℕ} (i : Fin n) (j : Fin k) (X : Matrix (Fin n) (Fin k) R)
    (r : Fin n) (c : Fin k) : cullisShiftEven i j X r c =
      (-1 : R) ^ (n - 1 - (i : ℕ)) * (if (r : ℕ) + (i : ℕ) < n then 1 else -1) *
        (if c = ⟨0, j.pos⟩ ∧ j ≠ ⟨0, j.pos⟩ then -1 else 1) *
        X ⟨((r : ℕ) + (i : ℕ)) % n, Nat.mod_lt _ i.pos⟩ (Equiv.swap ⟨0, j.pos⟩ j c) := by
  unfold cullisShiftEven signedCyclicShift; rfl

@[simp]
theorem cullisShiftEven_symm_apply {n k : ℕ} (i : Fin n) (j : Fin k) (Y : Matrix (Fin n) (Fin k) R)
    (r : Fin n) (c : Fin k) : (cullisShiftEven i j).symm Y r c =
      (-1 : R) ^ (n - 1 - (i : ℕ)) * (if (i : ℕ) ≤ (r : ℕ) then 1 else -1) *
        (if c = j ∧ j ≠ ⟨0, j.pos⟩ then -1 else 1) *
        Y ⟨((r : ℕ) + (n - (i : ℕ))) % n, Nat.mod_lt _ i.pos⟩ (Equiv.swap ⟨0, j.pos⟩ j c) := by
  unfold cullisShiftEven signedCyclicShift; rfl

/-- Evaluating `Matrix.cullisShiftEven i j X` at `(0, 0)` extracts `X i j` up to sign. -/
theorem cullisShiftEven_zero_zero {n k : ℕ} (i : Fin n) (j : Fin k)
    (X : Matrix (Fin n) (Fin k) R) : cullisShiftEven i j X ⟨0, i.pos⟩ ⟨0, j.pos⟩ =
      (-1 : R) ^ (n - 1 - (i : ℕ)) * (if j = ⟨0, j.pos⟩ then 1 else -1) * X i j := by
  simp only [cullisShiftEven_apply, zero_add, i.isLt, ↓reduceIte, mul_one, true_and,
    Nat.mod_eq_of_lt i.isLt, Fin.eta, Equiv.swap_apply_left]
  by_cases hj : j = ⟨0, j.pos⟩ <;> simp [hj]

/-- When `n + k` is even and `k ≤ n`, `Matrix.cullisShiftEven i j` preserves `Matrix.cullisDet`. -/
theorem cullisDet_cullisShiftEven {n k : ℕ} (heven : Even (n + k)) (hkn : k ≤ n)
    (i : Fin n) (j : Fin k) (X : Matrix (Fin n) (Fin k) R) :
    cullisDet (cullisShiftEven i j X) = cullisDet X := by
  refine cullisDet_signedCyclicShift hkn i j _ _ _ _ ?_ ?_ X
  · rw [show (-1 : R) * (-1 : R) ^ (n - 1) = (-1 : R) ^ n by
      conv_rhs => rw [show n = (n - 1) + 1 by have := i.pos; omega, pow_succ, mul_comm]]
    exact neg_one_pow_eq_of_even_add heven
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    have hmul : Even ((n - 1 - (i : ℕ)) * k + k * (i : ℕ)) := by
      have hi : (i : ℕ) ≤ n - 1 := by have := i.isLt; omega
      rw [show (n - 1 - (i : ℕ)) * k + k * (i : ℕ) = k * (n - 1) by
        rw [mul_comm _ k, ← mul_add, Nat.sub_add_cancel hi]]
      rcases heven with ⟨m, hm⟩
      by_cases hk : Even k
      · exact hk.mul_right (n - 1)
      · rcases Nat.not_even_iff_odd.mp hk with ⟨t, rfl⟩
        exact Even.mul_left ⟨m - t - 1, by have := i.pos; omega⟩ _
    rcases hmul with ⟨t, ht⟩; rw [ht, ← two_mul, pow_mul]; simp

/-- The signed cyclic shift linear equivalence $S^{\mathrm{odd}}_{i,j}$ on
`Matrix (Fin n) (Fin k) R`, shifting row `i` to row `0`, swapping columns `0` and `j`, and
multiplying by $(-1)^i$. -/
def cullisShiftOdd {n k : ℕ} (i : Fin n) (j : Fin k) :
    Matrix (Fin n) (Fin k) R ≃ₗ[R] Matrix (Fin n) (Fin k) R :=
  signedCyclicShift i j ((-1 : R) ^ (i : ℕ)) 1 (by rw [← mul_pow]; simp) (one_mul 1)

@[simp]
theorem cullisShiftOdd_apply {n k : ℕ} (i : Fin n) (j : Fin k) (X : Matrix (Fin n) (Fin k) R)
    (r : Fin n) (c : Fin k) : cullisShiftOdd i j X r c =
      (-1 : R) ^ (i : ℕ) * (if c = ⟨0, j.pos⟩ ∧ j ≠ ⟨0, j.pos⟩ then -1 else 1) *
        X ⟨((r : ℕ) + (i : ℕ)) % n, Nat.mod_lt _ i.pos⟩ (Equiv.swap ⟨0, j.pos⟩ j c) := by
  unfold cullisShiftOdd signedCyclicShift; simp

@[simp]
theorem cullisShiftOdd_symm_apply {n k : ℕ} (i : Fin n) (j : Fin k) (Y : Matrix (Fin n) (Fin k) R)
    (r : Fin n) (c : Fin k) : (cullisShiftOdd i j).symm Y r c =
      (-1 : R) ^ (i : ℕ) * (if c = j ∧ j ≠ ⟨0, j.pos⟩ then -1 else 1) *
        Y ⟨((r : ℕ) + (n - (i : ℕ))) % n, Nat.mod_lt _ i.pos⟩ (Equiv.swap ⟨0, j.pos⟩ j c) := by
  unfold cullisShiftOdd signedCyclicShift; simp

/-- Evaluating `Matrix.cullisShiftOdd i j X` at `(0, 0)` extracts `X i j` up to sign. -/
theorem cullisShiftOdd_zero_zero {n k : ℕ} (i : Fin n) (j : Fin k)
    (X : Matrix (Fin n) (Fin k) R) :
    cullisShiftOdd i j X ⟨0, i.pos⟩ ⟨0, j.pos⟩ =
      (-1 : R) ^ (i : ℕ) * (if j = ⟨0, j.pos⟩ then 1 else -1) * X i j := by
  simp only [cullisShiftOdd_apply, zero_add, true_and, Nat.mod_eq_of_lt i.isLt, Fin.eta,
    Equiv.swap_apply_left]
  by_cases hj : j = ⟨0, j.pos⟩ <;> simp [hj]

/-- Evaluating `Matrix.cullisShiftOdd i j X` at `(1, 0)` when `i + 1 < n` extracts `X (i + 1) j`
with the same sign as `Matrix.cullisShiftOdd_zero_zero`. -/
theorem cullisShiftOdd_one_zero {n k : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) (j : Fin k)
    (X : Matrix (Fin n) (Fin k) R) :
    cullisShiftOdd i j X ⟨1, by omega⟩ ⟨0, j.pos⟩ =
      (-1 : R) ^ (i : ℕ) * (if j = ⟨0, j.pos⟩ then 1 else -1) * X ⟨(i : ℕ) + 1, hi⟩ j := by
  have hmod : (1 + (i : ℕ)) % n = (i : ℕ) + 1 := by rw [add_comm, Nat.mod_eq_of_lt hi]
  simp only [cullisShiftOdd_apply, true_and, hmod, Equiv.swap_apply_left]
  by_cases hj : j = ⟨0, j.pos⟩ <;> simp [hj]

/-- When `n + k` is odd and `k ≤ n`, `Matrix.cullisShiftOdd i j` preserves `Matrix.cullisDet`. -/
theorem cullisDet_cullisShiftOdd {n k : ℕ} (hodd : Odd (n + k)) (hkn : k ≤ n)
    (i : Fin n) (j : Fin k) (X : Matrix (Fin n) (Fin k) R) :
    cullisDet (cullisShiftOdd i j X) = cullisDet X := by
  refine cullisDet_signedCyclicShift hkn i j _ _ _ _ ?_ ?_ X
  · rw [one_mul]; rcases hodd with ⟨m, hm⟩
    exact neg_one_pow_eq_of_even_add ⟨m, by have := i.pos; omega⟩
  · rw [← pow_mul, ← pow_mul, ← pow_add,
      show (i : ℕ) * k + k * (i : ℕ) = 2 * (k * (i : ℕ)) by ring, pow_mul]; simp

end SignedCyclicShifts

/-! ### 7. Concrete evaluation witnesses over `ℤ` -/

section Witnesses

/-- Concrete evaluation witness over `ℤ` for `(n, k) = (3, 2)` (odd parity). -/
theorem cullisDet_fin_three_two_int_witness :
    let X : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | _, _ => 0
    cullisDet X = -2 ∧ cullisDet (cullisShiftOdd ⟨1, by omega⟩ ⟨1, by omega⟩ X) = -2 := by
  intro X
  have hval : cullisDet X = -2 := by
    rw [cullisDet_eq_cullisDet_diffLastRow (⟨2, by omega⟩ : Odd (2 + 1 + 2)) (by omega)
      (by omega), cullisDet_self_eq_det, det_fin_two]; simp [X]
  exact ⟨hval, by rw [cullisDet_cullisShiftOdd (⟨2, by omega⟩ : Odd (3 + 2)) (by omega), hval]⟩

/-- Concrete evaluation witness over `ℤ` for `(n, k) = (4, 2)` (even parity). -/
theorem cullisDet_fin_four_two_int_witness :
    let Y : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with | 0, 0 => 1 | 1, 1 => 1 | 3, 0 => 1 | 3, 1 => 1 | _, _ => 0
    cullisDet Y = 3 ∧ cullisDet (cullisShiftEven ⟨2, by omega⟩ ⟨1, by omega⟩ Y) = 3 := by
  intro Y
  have hcol1 : ∀ v : Matrix (Fin 3) (Fin 1) ℤ, cullisDet v = v 0 0 - v 1 0 + v 2 0 := fun v ↦ by
    rw [cullisDet_one_col v, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hval : cullisDet Y = 3 := by
    rw [cullisDet_eq_laplace_col Y 0, Fin.sum_univ_four]
    simp only [hcol1, submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Fin.succAbove, Fin.castSucc_lt_iff_succ_le, Y, of_apply]
    decide
  exact ⟨hval, by rw [cullisDet_cullisShiftEven (⟨3, by omega⟩ : Even (4 + 2)) (by omega), hval]⟩

end Witnesses

end Matrix
