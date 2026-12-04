/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.MixedCharpoly
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interlacing Family Min-Max Root Selection for Mixed Characteristic Polynomials

This module proves the Marcus–Spielman–Srivastava interlacing-families min-max root selection
principle for binary mixed characteristic polynomials (`Matrix.binaryMixedCharpoly`) of real
symmetric matrices perturbed by sums of rank-one outer products under standard Lean axioms.

## Main declarations

- `Matrix.IsSymm.orderedRootRe_last_mem_roots_binaryMixedCharpoly`,
  `Matrix.IsSymm.le_orderedRootRe_last_of_mem_roots_binaryMixedCharpoly`,
  `Matrix.IsSymm.exists_bool_maxEigenvalue_le_orderedRootRe_binaryMixedCharpoly`,
  `Matrix.IsSymm.exists_bool_maxEigenvalue_le_root_binaryMixedCharpoly`,
  `Matrix.IsSymm.exists_bool_forall_root_charpoly_le_root_binaryMixedCharpoly`.
-/

public section

open scoped Finset Matrix

/-! ### 1. Interlacing Family Min-Max Root Selection -/

namespace Matrix

section InterlacingMinMax

private noncomputable def maxOrderedRootRe (d : ℕ) (hd : 0 < d) (q : Polynomial ℝ) : ℝ :=
  Complex.orderedRootRe d ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
    (fun j ↦ (q.coeff j.1 : ℂ))

private lemma eq_monicCoeffPoly_of_monic_of_natDegree {d : ℕ} {q : Polynomial ℝ}
    (hqm : q.Monic) (hqd : q.natDegree = d) :
    q = Polynomial.monicCoeffPoly (fun j : Fin d ↦ q.coeff j.1) := by
  ext m
  by_cases hlt : m < d
  · simp [Polynomial.coeff_monicCoeffPoly_of_lt _ hlt]
  · by_cases heq : m = d
    · subst heq
      rw [Polynomial.coeff_monicCoeffPoly_self, ← hqd]
      exact hqm.leadingCoeff
    · have hgt : d < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hqd ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_monicCoeffPoly (fun j : Fin d ↦ q.coeff j.1)).symm ▸ hgt)]

private lemma orderedRootRe_eq_sortedFun_of_splits {d : ℕ} {q : Polynomial ℝ}
    (hqm : q.Monic) (hqd : q.natDegree = d) (hqs : q.Splits) :
    ∃ r₀ : Fin d → ℝ,
      Multiset.ofList (List.ofFn r₀) = q.roots ∧
        ∀ k : Fin d,
          Complex.orderedRootRe d k (fun j ↦ (q.coeff j.1 : ℂ)) = Tuple.sortedFun r₀ k := by
  have hcard : q.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hqs.natDegree_eq_card_roots, hqd]
  let r₀ : Fin d → ℝ := fun i ↦ q.roots.toList[i.1]'(by omega)
  have hr₀_list : List.ofFn r₀ = q.roots.toList := by
    refine List.ext_getElem (by simp [hcard]) fun i hi₁ hi₂ ↦ ?_
    simp [r₀]
  have hr₀_roots : Multiset.ofList (List.ofFn r₀) = q.roots := by
    rw [hr₀_list, Multiset.coe_toList]
  have hq_eq : q = Polynomial.monicCoeffPoly (fun j : Fin d ↦ q.coeff j.1) :=
    eq_monicCoeffPoly_of_monic_of_natDegree hqm hqd
  have hmap : q.map (algebraMap ℝ ℂ) =
      Polynomial.monicCoeffPoly (fun j : Fin d ↦ (q.coeff j.1 : ℂ)) := by
    conv_lhs => rw [hq_eq]
    rw [Polynomial.map_monicCoeffPoly]
    rfl
  have hrootsC : Multiset.ofList (List.ofFn (fun i : Fin d ↦ (r₀ i : ℂ))) =
      (Polynomial.monicCoeffPoly (fun j : Fin d ↦ (q.coeff j.1 : ℂ))).roots := by
    rw [← hmap, hqs.roots_map (algebraMap ℝ ℂ), ← hr₀_roots]
    simp [List.ofFn_comp']
  refine ⟨r₀, hr₀_roots, fun k ↦ ?_⟩
  rw [Complex.orderedRootRe_eq_sortedFun k hrootsC]
  simp only [Complex.ofReal_re]

private lemma maxOrderedRootRe_mem_roots {d : ℕ} (hd : 0 < d) {q : Polynomial ℝ}
    (hqm : q.Monic) (hqd : q.natDegree = d) (hqs : q.Splits) :
    maxOrderedRootRe d hd q ∈ q.roots := by
  obtain ⟨r₀, hr₀, hsort⟩ := orderedRootRe_eq_sortedFun_of_splits hqm hqd hqs
  obtain ⟨i, hi⟩ := Tuple.exists_eq_sortedFun r₀ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have heq : maxOrderedRootRe d hd q = r₀ i := by
    rw [maxOrderedRootRe, hsort, hi]
  rw [heq, ← hr₀]
  exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)

private lemma le_maxOrderedRootRe_of_mem_roots {d : ℕ} (hd : 0 < d) {q : Polynomial ℝ}
    (hqm : q.Monic) (hqd : q.natDegree = d) (hqs : q.Splits) {μ : ℝ} (hμ : μ ∈ q.roots) :
    μ ≤ maxOrderedRootRe d hd q := by
  obtain ⟨r₀, hr₀, hsort⟩ := orderedRootRe_eq_sortedFun_of_splits hqm hqd hqs
  rw [← hr₀] at hμ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hμ)
  obtain ⟨k, hk⟩ := Tuple.exists_sortedFun_eq r₀ i
  have hle : k ≤ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := Nat.le_pred_of_lt k.2
  rw [← hk, maxOrderedRootRe, hsort]
  exact Tuple.monotone_sortedFun r₀ hle

private lemma isSymm_maxEigenvalue_mem_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.maxEigenvalue ∈ A.charpoly.roots := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hmul : (diagonal (fun _ ↦ hA.maxEigenvalue) - A) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, show diagonal (fun _ ↦ hA.maxEigenvalue) *ᵥ v =
      hA.maxEigenvalue • v from by ext i; simp, heig, sub_self]
  have hnot_inj : ¬ Function.Injective (diagonal (fun _ ↦ hA.maxEigenvalue) - A).mulVec :=
    fun hinj ↦ hv_ne (hinj (by simp [hmul]))
  have hdet0 : (diagonal (fun _ ↦ hA.maxEigenvalue) - A).det = 0 := by
    by_contra hne
    exact hnot_inj ((Matrix.mulVec_injective_iff_isUnit).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hne)))
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  exact hdet0

private lemma le_maxEigenvalue_of_mem_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {μ : ℝ} (hμ : μ ∈ A.charpoly.roots) :
    μ ≤ hA.maxEigenvalue := by
  have hdet0 : (diagonal (fun _ ↦ μ) - A).det = 0 := by
    have hroot := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hμ
    rwa [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  have hnot_inj : ¬ Function.Injective (diagonal (fun _ ↦ μ) - A).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  obtain ⟨v₁, v₂, hmv, hne⟩ := Function.not_injective_iff.mp hnot_inj
  let v := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hAv : A *ᵥ v = μ • v := by
    have hsub : (diagonal (fun _ ↦ μ) - A) *ᵥ v = 0 := by
      dsimp [v]; rw [Matrix.mulVec_sub, hmv, sub_self]
    rw [Matrix.sub_mulVec, show diagonal (fun _ ↦ μ) *ᵥ v = μ • v from by ext i; simp,
      sub_eq_zero] at hsub
    exact hsub.symm
  exact (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hAv).2

private lemma maxEigenvalue_eq_maxOrderedRootRe_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.maxEigenvalue = maxOrderedRootRe (Fintype.card n) Fintype.card_pos A.charpoly := by
  have hsp : A.charpoly.Splits := (isHermitian_iff_isSymm.mpr hA).splits_charpoly
  have hle₁ : hA.maxEigenvalue ≤ maxOrderedRootRe (Fintype.card n) Fintype.card_pos A.charpoly :=
    le_maxOrderedRootRe_of_mem_roots Fintype.card_pos A.charpoly_monic
      (Matrix.charpoly_natDegree_eq_dim A) hsp (isSymm_maxEigenvalue_mem_roots_charpoly hA)
  have hle₂ : maxOrderedRootRe (Fintype.card n) Fintype.card_pos A.charpoly ≤ hA.maxEigenvalue :=
    le_maxEigenvalue_of_mem_roots_charpoly hA (maxOrderedRootRe_mem_roots Fintype.card_pos
      A.charpoly_monic (Matrix.charpoly_natDegree_eq_dim A) hsp)
  exact le_antisymm hle₁ hle₂

private lemma binaryMixedCharpoly_update {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ) {k : ι} {s : Finset ι} (hk : k ∉ s)
    (t : ℝ) :
    binaryMixedCharpoly B r (Function.update p k t) s = binaryMixedCharpoly B r p s := by
  rw [binaryMixedCharpoly_def, binaryMixedCharpoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hik : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
  simp [Function.update_of_ne hik]

private lemma binaryMixedCharpoly_insert_update {ι n : Type*} [DecidableEq ι] [Fintype n]
    [DecidableEq n] (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    {k : ι} {s : Finset ι} (hk : k ∉ s) (t : ℝ) :
    binaryMixedCharpoly B r (Function.update p k t) (insert k s) =
      Polynomial.C t * binaryMixedCharpoly (B + vecMulVec (r k true) (r k true)) r p s +
        Polynomial.C (1 - t) *
          binaryMixedCharpoly (B + vecMulVec (r k false) (r k false)) r p s := by
  rw [binaryMixedCharpoly_insert B r (Function.update p k t) hk, Function.update_self,
    binaryMixedCharpoly_update _ r p hk, binaryMixedCharpoly_update _ r p hk]

private lemma min_maxOrderedRootRe_insert_le {ι n : Type*} [DecidableEq ι] [Fintype n]
    [DecidableEq n] [Nonempty n] {B : Matrix n n ℝ} (hB : B.IsSymm) (r : ι → Bool → n → ℝ)
    {p : ι → ℝ} {k : ι} {s : Finset ι} (hk : k ∉ s)
    (hp : ∀ i ∈ insert k s, 0 ≤ p i ∧ p i ≤ 1) :
    min
        (maxOrderedRootRe (Fintype.card n) Fintype.card_pos
          (binaryMixedCharpoly (B + vecMulVec (r k true) (r k true)) r p s))
        (maxOrderedRootRe (Fintype.card n) Fintype.card_pos
          (binaryMixedCharpoly (B + vecMulVec (r k false) (r k false)) r p s)) ≤
      maxOrderedRootRe (Fintype.card n) Fintype.card_pos
        (binaryMixedCharpoly B r p (insert k s)) := by
  let d := Fintype.card n
  have hd : 0 < d := Fintype.card_pos
  let B₁ := B + vecMulVec (r k true) (r k true)
  let B₀ := B + vecMulVec (r k false) (r k false)
  let P₁ := binaryMixedCharpoly B₁ r p s
  let P₀ := binaryMixedCharpoly B₀ r p s
  let Q : ℝ → Polynomial ℝ := fun t ↦ Polynomial.C t * P₁ + Polynomial.C (1 - t) * P₀
  let f : ℝ → ℝ := fun t ↦ maxOrderedRootRe d hd (Q t)
  have hQ_eq : ∀ t : ℝ, binaryMixedCharpoly B r (Function.update p k t) (insert k s) = Q t :=
    fun t ↦ binaryMixedCharpoly_insert_update B r p hk t
  have hQ_pk : binaryMixedCharpoly B r p (insert k s) = Q (p k) := by
    rw [binaryMixedCharpoly_insert B r p hk]
  have hQ_one : P₁ = Q 1 := by simp [Q]
  have hQ_zero : P₀ = Q 0 := by simp [Q]
  have hp_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ insert k s,
      0 ≤ Function.update p k t i ∧ Function.update p k t i ≤ 1 := by
    intro t ht i hi
    by_cases hik : i = k
    · subst hik; simpa [Function.update_self] using ht
    · rw [Function.update_of_ne hik]; exact hp i hi
  have hf_root : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).IsRoot (f t) := by
    intro t ht
    have hrt := hB.isRoot_orderedRootRe_binaryMixedCharpoly r (hp_sub t ht)
      ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
    simpa only [f, maxOrderedRootRe, hQ_eq t] using hrt
  have hpk_mem : p k ∈ Set.Icc (0 : ℝ) 1 := hp k (Finset.mem_insert_self k s)
  rcases hpk_mem.1.eq_or_lt with hpk0 | hpk0
  · change min (maxOrderedRootRe d hd P₁) (maxOrderedRootRe d hd P₀) ≤
      maxOrderedRootRe d hd (binaryMixedCharpoly B r p (insert k s))
    rw [hQ_pk, ← hpk0, ← hQ_zero]
    exact min_le_right _ _
  · rcases hpk_mem.2.eq_or_lt with hpk1 | hpk1
    · change min (maxOrderedRootRe d hd P₁) (maxOrderedRootRe d hd P₀) ≤
        maxOrderedRootRe d hd (binaryMixedCharpoly B r p (insert k s))
      rw [hQ_pk, hpk1, ← hQ_one]
      exact min_le_left _ _
    · by_contra hlt
      change ¬ (min (maxOrderedRootRe d hd P₁) (maxOrderedRootRe d hd P₀) ≤
        maxOrderedRootRe d hd (binaryMixedCharpoly B r p (insert k s))) at hlt
      rw [not_le, lt_min_iff] at hlt
      let M := maxOrderedRootRe d hd (binaryMixedCharpoly B r p (insert k s))
      let R₁ := maxOrderedRootRe d hd P₁
      let R₀ := maxOrderedRootRe d hd P₀
      have hM_lt_R₁ : M < R₁ := hlt.1
      have hM_lt_R₀ : M < R₀ := hlt.2
      have hcont : Continuous f := by
        refine (Complex.continuous_orderedRootRe d
          ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩).comp ?_
        refine continuous_pi fun j ↦ Complex.continuous_ofReal.comp ?_
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        fun_prop
      have hf_pk : f (p k) = M := by simp [f, M, hQ_pk]
      have hf_zero : f 0 = R₀ := by simp [f, R₀, hQ_zero]
      have hf_one : f 1 = R₁ := by simp [f, R₁, hQ_one]
      let y := (M + min R₀ R₁) / 2
      have hM_lt_y : M < y := by dsimp [y]; linarith [lt_min hM_lt_R₀ hM_lt_R₁]
      have hy_lt_R₀ : y < R₀ := by dsimp [y]; linarith [min_le_left R₀ R₁]
      have hy_lt_R₁ : y < R₁ := by dsimp [y]; linarith [min_le_right R₀ R₁]
      have hy_mem_left : y ∈ Set.Icc (f (p k)) (f 0) := by
        rw [hf_pk, hf_zero]; exact ⟨hM_lt_y.le, hy_lt_R₀.le⟩
      obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
        intermediate_value_Icc' hpk0.le hcont.continuousOn hy_mem_left
      have hy_mem_right : y ∈ Set.Icc (f (p k)) (f 1) := by
        rw [hf_pk, hf_one]; exact ⟨hM_lt_y.le, hy_lt_R₁.le⟩
      obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ :=
        intermediate_value_Icc hpk1.le hcont.continuousOn hy_mem_right
      have ht₁_lt_pk : t₁ < p k := lt_of_le_of_ne ht₁_mem.2 fun h ↦ by
        rw [h, hf_pk] at ht₁_eq; linarith
      have hpk_lt_t₂ : p k < t₂ := lt_of_le_of_ne ht₂_mem.1 fun h ↦ by
        rw [← h, hf_pk] at ht₂_eq; linarith
      have ht₁_lt_t₂ : t₁ < t₂ := ht₁_lt_pk.trans hpk_lt_t₂
      have ht₁_01 : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁_mem.1, ht₁_mem.2.trans hpk1.le⟩
      have ht₂_01 : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hpk0.le.trans ht₂_mem.1, ht₂_mem.2⟩
      have hev₁ : t₁ * P₁.eval y + (1 - t₁) * P₀.eval y = 0 := by
        have hr := hf_root t₁ ht₁_01
        rw [ht₁_eq, Polynomial.IsRoot.def] at hr
        simpa [Q] using hr
      have hev₂ : t₂ * P₁.eval y + (1 - t₂) * P₀.eval y = 0 := by
        have hr := hf_root t₂ ht₂_01
        rw [ht₂_eq, Polynomial.IsRoot.def] at hr
        simpa [Q] using hr
      have hdiff : (t₂ - t₁) * (P₁.eval y - P₀.eval y) = 0 := by linarith
      have hP_eq : P₁.eval y = P₀.eval y :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht₁_lt_t₂.ne'))
      have hP₀_zero : P₀.eval y = 0 := by
        rw [hP_eq] at hev₁
        linarith
      have hP₁_zero : P₁.eval y = 0 := hP_eq.trans hP₀_zero
      have hQ_zero_y : (binaryMixedCharpoly B r p (insert k s)).eval y = 0 := by
        rw [hQ_pk]
        simp [Q, hP₁_zero, hP₀_zero]
      have hy_root : y ∈ (binaryMixedCharpoly B r p (insert k s)).roots :=
        (Polynomial.mem_roots (binaryMixedCharpoly_ne_zero B r p (insert k s))).mpr hQ_zero_y
      have hy_le : y ≤ M := le_maxOrderedRootRe_of_mem_roots hd
        (monic_binaryMixedCharpoly B r p (insert k s))
        (natDegree_binaryMixedCharpoly B r p (insert k s))
        (hB.splits_binaryMixedCharpoly r hp) hy_root
      linarith

private lemma sum_insert_vecMulVec {ι n : Type*} [DecidableEq ι] {k : ι} {s : Finset ι}
    (hk : k ∉ s) (r : ι → Bool → n → ℝ) (b : Bool) (τ : s → Bool) :
    (∑ i : ↥(insert k s),
        let σ : ↥(insert k s) → Bool := fun j ↦
          if h : j.1 = k then b else τ ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
        vecMulVec (r i.1 (σ i)) (r i.1 (σ i))) =
      vecMulVec (r k b) (r k b) + ∑ i : s, vecMulVec (r i.1 (τ i)) (r i.1 (τ i)) := by
  let e : ↥(insert k s) ≃ Option s :=
    { toFun := fun j ↦
        if h : j.1 = k then none else some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      invFun := fun
        | none => ⟨k, Finset.mem_insert_self k s⟩
        | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      left_inv := fun j ↦ by
        by_cases h : j.1 = k
        · simp only [dite_eq_left h]; exact Subtype.ext h.symm
        · simp [h]
      right_inv := fun
        | none => by simp
        | some i => by
          have hik : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
          simp [hik] }
  rw [Fintype.sum_equiv e _ (fun x ↦ match x with
    | none => vecMulVec (r k b) (r k b)
    | some i => vecMulVec (r i.1 (τ i)) (r i.1 (τ i)))]
  · simp [Fintype.sum_option]
  · intro j
    by_cases h : j.1 = k <;> simp [e, h]

private lemma isSymm_maxEigenvalue_congr {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℝ}
    (h₁ : A₁.IsSymm) (h₂ : A₂.IsSymm) (heq : A₁ = A₂) :
    h₁.maxEigenvalue = h₂.maxEigenvalue := by
  subst heq
  rfl

private lemma exists_bool_maxOrderedRootRe_le_binaryMixedCharpoly
    {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    (r : ι → Bool → n → ℝ) (p : ι → ℝ) (s : Finset ι) :
    ∀ {B : Matrix n n ℝ} (hB : B.IsSymm), (∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) →
      ∃ σ : s → Bool,
        (hB.add_sum_vecMulVec_self (fun i : s ↦ r i.1 (σ i)) Finset.univ).maxEigenvalue ≤
          maxOrderedRootRe (Fintype.card n) Fintype.card_pos (binaryMixedCharpoly B r p s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro B hB _
    let σ : (∅ : Finset ι) → Bool := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
    refine ⟨σ, ?_⟩
    have hmat : B + ∑ i : (∅ : Finset ι), vecMulVec (r i.1 (σ i)) (r i.1 (σ i)) = B := by
      simp [Finset.univ_eq_empty]
    rw [isSymm_maxEigenvalue_congr _ hB hmat, binaryMixedCharpoly_empty,
      maxEigenvalue_eq_maxOrderedRootRe_charpoly hB]
  | @insert k s hk ih =>
    intro B hB hp
    have hmin := min_maxOrderedRootRe_insert_le hB r hk hp
    have hps : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    let B₁ := B + vecMulVec (r k true) (r k true)
    let B₀ := B + vecMulVec (r k false) (r k false)
    rcases le_total
        (maxOrderedRootRe (Fintype.card n) Fintype.card_pos (binaryMixedCharpoly B₁ r p s))
        (maxOrderedRootRe (Fintype.card n) Fintype.card_pos (binaryMixedCharpoly B₀ r p s)) with
      hle | hle
    · have hb_le : maxOrderedRootRe (Fintype.card n) Fintype.card_pos
          (binaryMixedCharpoly B₁ r p s) ≤
          maxOrderedRootRe (Fintype.card n) Fintype.card_pos
            (binaryMixedCharpoly B r p (insert k s)) := by
        rwa [min_eq_left hle] at hmin
      obtain ⟨τ, hτ⟩ := ih (hB.add_vecMulVec_self (r k true)) hps
      let σ : ↥(insert k s) → Bool := fun j ↦
        if h : j.1 = k then true else τ ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      refine ⟨σ, ?_⟩
      have hmat : B + ∑ i : ↥(insert k s), vecMulVec (r i.1 (σ i)) (r i.1 (σ i)) =
          B₁ + ∑ i : s, vecMulVec (r i.1 (τ i)) (r i.1 (τ i)) := by
        rw [sum_insert_vecMulVec hk r true τ, add_assoc]
      rw [isSymm_maxEigenvalue_congr _
        ((hB.add_vecMulVec_self (r k true)).add_sum_vecMulVec_self
          (fun i : s ↦ r i.1 (τ i)) Finset.univ) hmat]
      exact hτ.trans hb_le
    · have hb_le : maxOrderedRootRe (Fintype.card n) Fintype.card_pos
          (binaryMixedCharpoly B₀ r p s) ≤
          maxOrderedRootRe (Fintype.card n) Fintype.card_pos
            (binaryMixedCharpoly B r p (insert k s)) := by
        rwa [min_eq_right hle] at hmin
      obtain ⟨τ, hτ⟩ := ih (hB.add_vecMulVec_self (r k false)) hps
      let σ : ↥(insert k s) → Bool := fun j ↦
        if h : j.1 = k then false else τ ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      refine ⟨σ, ?_⟩
      have hmat : B + ∑ i : ↥(insert k s), vecMulVec (r i.1 (σ i)) (r i.1 (σ i)) =
          B₀ + ∑ i : s, vecMulVec (r i.1 (τ i)) (r i.1 (τ i)) := by
        rw [sum_insert_vecMulVec hk r false τ, add_assoc]
      rw [isSymm_maxEigenvalue_congr _
        ((hB.add_vecMulVec_self (r k false)).add_sum_vecMulVec_self
          (fun i : s ↦ r i.1 (τ i)) Finset.univ) hmat]
      exact hτ.trans hb_le

end InterlacingMinMax

/-- The largest ordered real-part root of `Matrix.binaryMixedCharpoly B r p s` (at rank
`Fintype.card n - 1`) is a root of `Matrix.binaryMixedCharpoly B r p s` whenever `B` is symmetric,
`n` is nonempty, and `0 ≤ p i ≤ 1` for all `i ∈ s`. -/
theorem IsSymm.orderedRootRe_last_mem_roots_binaryMixedCharpoly
    {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    Complex.orderedRootRe (Fintype.card n)
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
        (fun j ↦ ((binaryMixedCharpoly B r p s).coeff j.1 : ℂ)) ∈
      (binaryMixedCharpoly B r p s).roots :=
  maxOrderedRootRe_mem_roots Fintype.card_pos (monic_binaryMixedCharpoly B r p s)
    (natDegree_binaryMixedCharpoly B r p s) (hB.splits_binaryMixedCharpoly r hp)

/-- Every real root of `Matrix.binaryMixedCharpoly B r p s` is bounded above by the largest
ordered real-part root at rank `Fintype.card n - 1`. -/
theorem IsSymm.le_orderedRootRe_last_of_mem_roots_binaryMixedCharpoly
    {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) {μ : ℝ}
    (hμ : μ ∈ (binaryMixedCharpoly B r p s).roots) :
    μ ≤ Complex.orderedRootRe (Fintype.card n)
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
      (fun j ↦ ((binaryMixedCharpoly B r p s).coeff j.1 : ℂ)) :=
  le_maxOrderedRootRe_of_mem_roots Fintype.card_pos (monic_binaryMixedCharpoly B r p s)
    (natDegree_binaryMixedCharpoly B r p s) (hB.splits_binaryMixedCharpoly r hp) hμ

/-- **Interlacing family min-max root selection (`orderedRootRe` form)**: for symmetric `B`,
binary vectors `r`, finite set `s`, and weights `0 ≤ p i ≤ 1` on `s`, there exists a Boolean choice
`σ : s → Bool` whose perturbed symmetric matrix has `maxEigenvalue` at most the largest ordered
real-part root of `Matrix.binaryMixedCharpoly B r p s`. -/
theorem IsSymm.exists_bool_maxEigenvalue_le_orderedRootRe_binaryMixedCharpoly
    {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ σ : s → Bool,
      (hB.add_sum_vecMulVec_self (fun i : s ↦ r i.1 (σ i)) Finset.univ).maxEigenvalue ≤
        Complex.orderedRootRe (Fintype.card n)
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
          (fun j ↦ ((binaryMixedCharpoly B r p s).coeff j.1 : ℂ)) :=
  exists_bool_maxOrderedRootRe_le_binaryMixedCharpoly r p s hB hp

/-- **Interlacing family min-max root selection (root-membership form)**: there exists
`σ : s → Bool` and a real root `μ ∈ (binaryMixedCharpoly B r p s).roots` such that
`maxEigenvalue (B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))) ≤ μ`. -/
theorem IsSymm.exists_bool_maxEigenvalue_le_root_binaryMixedCharpoly
    {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ σ : s → Bool, ∃ μ ∈ (binaryMixedCharpoly B r p s).roots,
      (hB.add_sum_vecMulVec_self (fun i : s ↦ r i.1 (σ i)) Finset.univ).maxEigenvalue ≤ μ := by
  obtain ⟨σ, hσ⟩ := hB.exists_bool_maxEigenvalue_le_orderedRootRe_binaryMixedCharpoly r hp
  exact ⟨σ, _, hB.orderedRootRe_last_mem_roots_binaryMixedCharpoly r hp, hσ⟩

/-- **Interlacing family min-max root selection (characteristic polynomial root form)**: there
exists `σ : s → Bool` and a real root `μ ∈ (binaryMixedCharpoly B r p s).roots` such that every
real root of `(B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))).charpoly` is at most `μ`. -/
theorem IsSymm.exists_bool_forall_root_charpoly_le_root_binaryMixedCharpoly
    {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ σ : s → Bool, ∃ μ ∈ (binaryMixedCharpoly B r p s).roots,
      ∀ x ∈ (B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))).charpoly.roots, x ≤ μ := by
  obtain ⟨σ, μ, hμ, hmax⟩ := hB.exists_bool_maxEigenvalue_le_root_binaryMixedCharpoly r hp
  exact ⟨σ, μ, hμ, fun x hx ↦
    (le_maxEigenvalue_of_mem_roots_charpoly
      (hB.add_sum_vecMulVec_self (fun i : s ↦ r i.1 (σ i)) Finset.univ) hx).trans hmax⟩

end Matrix
