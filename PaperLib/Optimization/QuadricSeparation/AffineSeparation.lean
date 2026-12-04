module

public import PaperLib.Optimization.QuadricSeparation.Characterization

import Mathlib.Topology.Order.IntermediateValue

/-!
# Proportionality and Affine Reduction for Quadric Zero-Loci

This module establishes the zero-level proportionality reduction of Nguyen and Sheu (2020) for real
inhomogeneous quadratic forms `Matrix.inhomogQuad A a a₀ x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + a₀` on
`Fin n → ℝ`:

- **Proportionality reduction (`Matrix.separatesSet_zero_iff_exists_smul_and_affine`,
  Nguyen–Sheu 2020, Theorem 2.4)**:
  `{g = 0}` separates `{f = 0}` if and only if `B = lam • A` for some `lam : ℝ` and the affine
  function `g - lam • f` separates `{f = 0}`.

## Main declarations

- `Matrix.separatesSet_zero_iff_exists_smul_and_affine`: proportionality and affine-separation
  reduction for `{g = 0}` separating `{f = 0}`.
-/

public section

open Set PaperLib.Optimization.QuadricSeparation
open scoped BigOperators Matrix

namespace Matrix

/-! ### Quadratic Matrix Identification and Preconnectedness of Canonical Zero-Loci -/

section ZeroLociTopology

private def diagSignedMat (n k m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if i.val < k then (-1 : ℝ) else if i.val < m then 1 else 0

private lemma signedDiagQuad_eq_inhomog {n k m : ℕ} (hkm : k ≤ m) (c : ℝ) :
    signedDiagQuad (n := n) k m c = inhomogQuad (diagSignedMat n k m) 0 c := by
  ext y
  rw [signedDiagQuad_apply, inhomogQuad_apply, zero_dotProduct, mul_zero, add_zero]
  congr 1
  simp only [diagSignedMat, mulVec_diagonal, dotProduct]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (y i) ^ 2) =
      ∑ i : Fin n, if i.val < k then (y i) ^ 2 else 0 := Finset.sum_filter _ _
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (y i) ^ 2) =
      ∑ i : Fin n, if i.val < k then 0 else if i.val < m then (y i) ^ 2 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i.val < k
    · have him : i.val < m := lt_of_lt_of_le hik hkm
      simp [hik, him]
    · have hik' : k ≤ i.val := Nat.not_lt.mp hik
      simp [hik, hik']
  rw [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma eq_of_inhomogQuad_eq {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) {l₁ l₂ : Fin n → ℝ} {c₁ c₂ : ℝ}
    (heq : inhomogQuad Q₁ l₁ c₁ = inhomogQuad Q₂ l₂ c₂) : Q₁ = Q₂ := by
  have hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ Q₁ *ᵥ x = x ⬝ᵥ Q₂ *ᵥ x := by
    intro x
    have hp := congrFun heq x
    have hm := congrFun heq (-x)
    have h0 := congrFun heq 0
    simp only [inhomogQuad_apply, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
      mulVec_zero, dotProduct_zero, mul_zero, zero_add] at hp hm h0
    linarith
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := hquad (Pi.single i 1)
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  · have h := hquad (Pi.single i 1 + Pi.single j 1)
    have hi := hquad (Pi.single i 1)
    have hj := hquad (Pi.single j 1)
    have hsym₁ : Q₁ j i = Q₁ i j := hQ₁.apply i j
    have hsym₂ : Q₂ j i = Q₂ i j := hQ₂.apply i j
    have hexp : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
        (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ Q *ᵥ (Pi.single i 1 + Pi.single j 1) =
        Q i i + Q i j + Q j i + Q j j := by
      intro Q
      simp [dotProduct, mulVec, Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul]
      ring
    rw [hexp Q₁, hexp Q₂, hsym₁, hsym₂] at h
    have hii : Q₁ i i = Q₂ i i := by simpa [dotProduct, mulVec, Pi.single_apply] using hi
    have hjj : Q₁ j j = Q₂ j j := by simpa [dotProduct, mulVec, Pi.single_apply] using hj
    linarith

private lemma isPreconnected_of_forall_joinedIn_zero {n : ℕ} {S : Set (Fin n → ℝ)}
    (h : ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y) : IsPreconnected S := by
  intro U V hU hV hSUV ⟨u, huS, huU⟩ ⟨v, hvS, hvV⟩
  obtain ⟨γ, hγS⟩ := h u huS v hvS
  have himg_pre : IsPreconnected (Set.range γ) :=
    isPreconnected_range γ.continuous_toFun
  have himg_sub : Set.range γ ⊆ S := by
    rintro _ ⟨t, rfl⟩; exact hγS t
  obtain ⟨w, hw_img, hwUV⟩ := himg_pre U V hU hV (himg_sub.trans hSUV)
    ⟨u, ⟨0, γ.source⟩, huU⟩
    ⟨v, ⟨1, γ.target⟩, hvV⟩
  exact ⟨w, himg_sub hw_img, hwUV⟩

private lemma isPreconnected_setOf_signedDiagQuad_eq_zero_of_two_le {n k m : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) {c : ℝ} (hc : 0 < c) :
    IsPreconnected {y : Fin n → ℝ | signedDiagQuad k m c y = 0} := by
  let S := {y : Fin n → ℝ | signedDiagQuad k m c y = 0}
  let R : ℝ := Real.sqrt c
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hc
  have hR_sq : R ^ 2 = c := Real.sq_sqrt hc.le
  have hkn : k ≤ n := le_trans hkm hmn
  have hS_sphere : ∀ x : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) = R ^ 2 →
      (∀ i : Fin n, k ≤ i.val → x i = 0) → x ∈ S := by
    intro x hx_sum hx_tail
    change signedDiagQuad k m c x = 0
    rw [signedDiagQuad_apply, hx_sum, hR_sq]
    have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
        (x i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hx_tail i (Finset.mem_filter.mp hi).2.1, sq, zero_mul]
    rw [hpos0]
    ring
  have hreduce : ∀ y : Fin n → ℝ, y ∈ S →
      ∃ y' : Fin n → ℝ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (y' i) ^ 2) = R ^ 2 ∧
        (∀ i : Fin n, k ≤ i.val → y' i = 0) ∧
        JoinedIn S y y' := by
    intro y hy
    have hy0 : signedDiagQuad k m c y = 0 := hy
    rw [signedDiagQuad_apply] at hy0
    let A : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (y i) ^ 2
    let B : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (y i) ^ 2
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA_eq : A = B + c := by dsimp [A, B]; linarith
    have hA_pos : 0 < A := by linarith
    let scale : ℝ → ℝ := fun t ↦ Real.sqrt (((1 - t) ^ 2 * B + c) / A)
    have hscale_cont : Continuous scale := by fun_prop
    let γ : Icc (0 : ℝ) 1 → (Fin n → ℝ) := fun t i ↦
      if i.val < k then scale (t : ℝ) * y i else (1 - (t : ℝ)) * y i
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun i ↦ ?_
      dsimp [γ]
      split_ifs <;> fun_prop
    refine ⟨γ 1, ?_, ?_,
      ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := ?_, target' := rfl }, fun t ↦ ?_⟩⟩
    · have hs1 : scale 1 = Real.sqrt (c / A) := by simp [scale]
      have hsq1 : Real.sqrt (c / A) ^ 2 = c / A := Real.sq_sqrt (div_nonneg hc.le hA_pos.le)
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (γ 1 i) ^ 2
          = (c / A) * A := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            dsimp [γ]
            simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte, hs1, mul_pow, hsq1]
        _ = R ^ 2 := by rw [hR_sq, div_mul_cancel₀ _ hA_pos.ne']
    · intro i hi
      have hnotk : ¬ i.val < k := not_lt.mpr hi
      simp [γ, hnotk]
    · ext i
      dsimp [γ]
      split_ifs with hik
      · have hs0 : scale 0 = 1 := by
          simp only [scale, sub_zero, one_pow, one_mul, ← hA_eq, div_self hA_pos.ne',
            Real.sqrt_one]
        simp [hs0]
      · simp
    · change signedDiagQuad k m c (γ t) = 0
      rw [signedDiagQuad_apply]
      have hnum_nn : 0 ≤ ((1 - (t : ℝ)) ^ 2 * B + c) / A := by positivity
      have hsq_t : scale (t : ℝ) ^ 2 = ((1 - (t : ℝ)) ^ 2 * B + c) / A := Real.sq_sqrt hnum_nn
      have hsumA : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (γ t i) ^ 2) =
          (1 - (t : ℝ)) ^ 2 * B + c := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (γ t i) ^ 2
            = (((1 - (t : ℝ)) ^ 2 * B + c) / A) * A := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              dsimp [γ]
              simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte, mul_pow, hsq_t]
          _ = (1 - (t : ℝ)) ^ 2 * B + c := div_mul_cancel₀ _ hA_pos.ne'
      have hsumB : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
            (γ t i) ^ 2) = (1 - (t : ℝ)) ^ 2 * B := by
        dsimp [B, γ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnotk : ¬ i.val < k := not_lt.mpr (Finset.mem_filter.mp hi).2.1
        simp only [hnotk, ↓reduceIte, mul_pow]
      rw [hsumA, hsumB]
      ring
  refine isPreconnected_of_forall_joinedIn_zero fun u hu v hv ↦ ?_
  obtain ⟨u', hu'_sum, hu'_tail, huu'⟩ := hreduce u hu
  obtain ⟨v', hv'_sum, hv'_tail, hvv'⟩ := hreduce v hv
  exact (huu'.trans
    (joinedIn_negBlock_sphere hk2 hkn hR_pos hS_sphere hu'_sum hu'_tail hv'_sum hv'_tail)).trans
    hvv'.symm

private lemma isPreconnected_setOf_signedDiagQuad_eq_zero_of_psd {n m : ℕ} (hmn : m ≤ n)
    (c : ℝ) (hne_pair : ¬ (m = 1 ∧ c < 0)) :
    IsPreconnected {y : Fin n → ℝ | signedDiagQuad 0 m c y = 0} := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hempty : {y : Fin n → ℝ | signedDiagQuad 0 0 c y = 0} = ∅ := by
        ext y; simp [signedDiagQuad_apply, hc_neg.ne]
      rw [hempty]; exact isPreconnected_empty
    · have hm_ne1 : m ≠ 1 := fun h1 ↦ hne_pair ⟨h1, hc_neg⟩
      have hm2 : 2 ≤ m := by omega
      have hswap : ∀ y : Fin n → ℝ,
          signedDiagQuad 0 m c y = 0 ↔ signedDiagQuad m m (-c) y = 0 := by
        intro y
        rw [signedDiagQuad_apply, signedDiagQuad_apply]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (y i) ^ 2 = 0 := by simp
        have hm_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m),
            (y i) ^ 2) = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), (y i) ^ 2 := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val ∧ i.val < m),
            (y i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; omega
        rw [h0, hm_eq, hpos0]
        constructor <;> intro h <;> linarith
      have hset : {y : Fin n → ℝ | signedDiagQuad 0 m c y = 0} =
          {y : Fin n → ℝ | signedDiagQuad m m (-c) y = 0} := by
        ext y; exact hswap y
      rw [hset]
      exact isPreconnected_setOf_signedDiagQuad_eq_zero_of_two_le
        hm2 le_rfl hmn (neg_pos.mpr hc_neg)
  · refine Convex.isPreconnected fun u hu v hv a b ha hb hab ↦ ?_
    change signedDiagQuad 0 m 0 (a • u + b • v) = 0
    have hu0 : signedDiagQuad 0 m 0 u = 0 := hu
    have hv0 : signedDiagQuad 0 m 0 v = 0 := hv
    rw [signedDiagQuad_apply] at hu0 hv0 ⊢
    have h0 : ∀ z : Fin n → ℝ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (z i) ^ 2) = 0 := fun _ ↦ by simp
    rw [h0] at hu0 hv0 ⊢
    have hu_coord : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m), u i = 0 :=
      fun i hi ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (by linarith) i hi)
    have hv_coord : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m), v i = 0 :=
      fun i hi ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (by linarith) i hi)
    have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m),
        ((a • u + b • v) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hu_coord i hi, hv_coord i hi]
    rw [hsum0]
    ring
  · have hempty : {y : Fin n → ℝ | signedDiagQuad 0 m c y = 0} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [signedDiagQuad_apply]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (y i) ^ 2 = 0 := by simp
      have hpos_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m),
          (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    rw [hempty]; exact isPreconnected_empty

private lemma isPreconnected_setOf_signedDiagLinearQuad_eq_zero {n k m : ℕ}
    (hkm : k ≤ m) (hmn : m + 1 ≤ n) :
    IsPreconnected {y : Fin n → ℝ | signedDiagLinearQuad k m y = 0} := by
  let S := {y : Fin n → ℝ | signedDiagLinearQuad k m y = 0}
  have hm_lt : m < n := by omega
  let mFin : Fin n := ⟨m, hm_lt⟩
  let qPart : (Fin n → ℝ) → ℝ := fun x ↦ signedDiagQuad k m 0 x
  have hq_indep : ∀ (x : Fin n → ℝ) (r : ℝ), qPart (Function.update x mFin r) = qPart x := by
    intro x r
    dsimp [qPart]
    rw [signedDiagQuad_apply, signedDiagQuad_apply]
    congr 1; congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at hik; omega
      rw [Function.update_of_ne hne]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i.val < m := (Finset.mem_filter.mp hi).2.2
      have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
      rw [Function.update_of_ne hne]
  refine isPreconnected_of_forall_joinedIn_zero fun u hu v hv ↦ ?_
  let γ : Icc (0 : ℝ) 1 → (Fin n → ℝ) := fun t ↦
    let mid := (1 - (t : ℝ)) • u + (t : ℝ) • v
    Function.update mid mFin (-qPart mid)
  have hq_cont : Continuous qPart := by
    have hq_eq : qPart = fun x : Fin n → ℝ ↦
        -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (x i) ^ 2) + 0 := by
      ext x; exact signedDiagQuad_apply k m 0 x
    rw [hq_eq]
    fun_prop
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    dsimp [γ]
    by_cases hi : i = mFin
    · subst hi
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hi]
      fun_prop
  refine ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := ?_, target' := ?_ }, fun t ↦ ?_⟩
  · ext i
    dsimp [γ]
    by_cases hi : i = mFin
    · subst hi
      simp only [sub_zero, zero_smul, one_smul, add_zero, Function.update_self]
      have hu0 : signedDiagLinearQuad k m u = 0 := hu
      rw [signedDiagLinearQuad_apply] at hu0
      simp only [hm_lt, ↓reduceDIte] at hu0
      change qPart u + u mFin = 0 at hu0
      linarith
    · simp [Function.update_of_ne hi]
  · ext i
    dsimp [γ]
    by_cases hi : i = mFin
    · subst hi
      simp only [sub_self, zero_smul, one_smul, zero_add, Function.update_self]
      have hv0 : signedDiagLinearQuad k m v = 0 := hv
      rw [signedDiagLinearQuad_apply] at hv0
      simp only [hm_lt, ↓reduceDIte] at hv0
      change qPart v + v mFin = 0 at hv0
      linarith
    · simp [Function.update_of_ne hi]
  · change signedDiagLinearQuad k m (γ t) = 0
    rw [signedDiagLinearQuad_apply]
    simp only [hm_lt, ↓reduceDIte]
    dsimp [γ]
    change qPart (Function.update ((1 - (t : ℝ)) • u + (t : ℝ) • v) mFin _) +
      (Function.update ((1 - (t : ℝ)) • u + (t : ℝ) • v) mFin _) mFin = 0
    rw [hq_indep, Function.update_self]
    ring

private def blockSwapPerm (n k m : ℕ) (hkm : k ≤ m) (hmn : m ≤ n) : Fin n ≃ Fin n where
  toFun i :=
    if h1 : i.val < k then ⟨i.val + (m - k), by omega⟩
    else if h2 : i.val < m then ⟨i.val - k, by omega⟩
    else i
  invFun i :=
    if h1 : i.val < m - k then ⟨i.val + k, by omega⟩
    else if h2 : i.val < m then ⟨i.val - (m - k), by omega⟩
    else i
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
    · by_cases h2 : i.val < m
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> omega
  right_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < m - k
    · simp only [h1, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
    · by_cases h2 : i.val < m
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> omega

private lemma neg_signedDiagQuad_comp_blockSwap {n k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (c : ℝ) :
    (fun y : Fin n → ℝ ↦ -signedDiagQuad k m c (y ∘ blockSwapPerm n k m hkm hmn)) =
      signedDiagQuad (m - k) m (-c) := by
  ext y
  rw [signedDiagQuad_apply, signedDiagQuad_apply]
  let σ := blockSwapPerm n k m hkm hmn
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (y (σ i)) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m - k ≤ j.val ∧ j.val < m), (y j) ^ 2 := by
    refine Finset.sum_nbij σ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [σ, blockSwapPerm, Equiv.coe_fn_mk, hik, ↓reduceDIte]
      omega
    · intro i₁ _ i₂ _ hEq; exact σ.injective hEq
    · intro j hj
      obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      have hnot : ¬ j.val < m - k := not_lt.mpr hj1
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [σ, blockSwapPerm, Equiv.coe_fn_symm_mk, hnot, hj2, ↓reduceDIte]
      omega
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (y (σ i)) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m - k), (y j) ^ 2 := by
    refine Finset.sum_nbij σ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi
      obtain ⟨hik, him⟩ := (Finset.mem_filter.mp hi).2
      have hnot : ¬ i.val < k := not_lt.mpr hik
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [σ, blockSwapPerm, Equiv.coe_fn_mk, hnot, him, ↓reduceDIte]
      omega
    · intro i₁ _ i₂ _ hEq; exact σ.injective hEq
    · intro j hj
      have hj1 : j.val < m - k := (Finset.mem_filter.mp hj).2
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [σ, blockSwapPerm, Equiv.coe_fn_symm_mk, hj1, ↓reduceDIte]
      omega
  have h1' : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
      ((y ∘ blockSwapPerm n k m hkm hmn) i) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m - k ≤ j.val ∧ j.val < m), (y j) ^ 2 := h1
  have h2' : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
      ((y ∘ blockSwapPerm n k m hkm hmn) i) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m - k), (y j) ^ 2 := h2
  rw [h1', h2']
  ring

private lemma exists_signed_canonical_of_not_isPreconnected_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ)
    (hnot : ¬ IsPreconnected {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0}) :
    ∃ (s : ℝ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (m : ℕ) (θ : ℝ),
      (s = 1 ∨ s = -1) ∧ 1 ≤ m ∧ m ≤ n ∧ 0 < θ ∧
      (fun x : Fin n → ℝ ↦ s * inhomogQuad A a a₀ x) ∘ e = signedDiagQuad 1 m θ := by
  obtain ⟨e, hcanon⟩ := exists_affineEquiv_inhomogQuad_canonicalForm hA a a₀
  have hnot_e : ¬ IsPreconnected {y : Fin n → ℝ | (inhomogQuad A a a₀ ∘ e) y = 0} := by
    intro hpre
    have himg : IsPreconnected (e '' {y : Fin n → ℝ | (inhomogQuad A a a₀ ∘ e) y = 0}) :=
      hpre.image e e.continuous_of_finiteDimensional.continuousOn
    have heq : e '' {y : Fin n → ℝ | (inhomogQuad A a a₀ ∘ e) y = 0} =
        {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Function.comp_apply]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩
    rw [heq] at himg
    exact hnot himg
  rcases hcanon with ⟨k, m, hkm, hmn, c, hf_eq⟩ | ⟨k, m, hkm, hmn, hf_eq⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · by_cases hpair : m = 1 ∧ c < 0
      · obtain ⟨rfl, hc_neg⟩ := hpair
        refine ⟨-1, e, 1, -c, Or.inr rfl, le_rfl, hmn, neg_pos.mpr hc_neg, ?_⟩
        ext y
        have hfy := congrFun hf_eq y
        simp only [Function.comp_apply] at hfy ⊢
        rw [neg_one_mul, hfy, signedDiagQuad_apply, signedDiagQuad_apply]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (y i) ^ 2 = 0 := by simp
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < 1), (y i) ^ 2) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (y i) ^ 2 := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < 1),
            (y i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
        rw [h0, h1, hpos0]
        ring
      · exact absurd (hf_eq ▸ isPreconnected_setOf_signedDiagQuad_eq_zero_of_psd hmn c hpair) hnot_e
    · rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
      · let θ' : ℝ := -c
        have hθ' : 0 < θ' := neg_pos.mpr hc_neg
        let σ := blockSwapPerm n k m hkm hmn
        let permLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
          LinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) σ.symm
        let e' : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) := permLin.toAffineEquiv.trans e
        have hf'_eq : (fun x : Fin n → ℝ ↦ (-1 : ℝ) * inhomogQuad A a a₀ x) ∘ e' =
            signedDiagQuad (m - k) m θ' := by
          have hswap := neg_signedDiagQuad_comp_blockSwap hkm hmn c
          ext y
          have he'y : e' y = e (y ∘ σ) := by
            dsimp [e', permLin, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft']
            congr 1
            ext i
            simp [σ]
          have hfy := congrFun hf_eq (y ∘ σ)
          simp only [Function.comp_apply] at hfy ⊢
          rw [he'y, neg_one_mul, hfy]
          exact congrFun hswap y
        have hnot_e' : ¬ IsPreconnected {y : Fin n → ℝ | signedDiagQuad (m - k) m θ' y = 0} := by
          rw [← hf'_eq]
          intro hpre
          apply hnot
          have himg : IsPreconnected (e' '' {y : Fin n → ℝ |
              ((fun x ↦ (-1 : ℝ) * inhomogQuad A a a₀ x) ∘ e') y = 0}) :=
            hpre.image e' e'.continuous_of_finiteDimensional.continuousOn
          have heq : e' '' {y : Fin n → ℝ |
              ((fun x ↦ (-1 : ℝ) * inhomogQuad A a a₀ x) ∘ e') y = 0} =
              {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} := by
            ext x
            simp only [mem_image, mem_ofPred_eq, Function.comp_apply, neg_one_mul, neg_eq_zero]
            exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
              fun hx ↦ ⟨e'.symm x, by simpa using hx, e'.apply_symm_apply x⟩⟩
          rw [heq] at himg
          exact himg
        rcases Nat.eq_zero_or_pos (m - k) with hmk0 | hmk1
        · exfalso
          apply hnot_e'
          rw [hmk0]
          exact isPreconnected_setOf_signedDiagQuad_eq_zero_of_psd
            hmn θ' (fun h ↦ not_lt.mpr hθ'.le h.2)
        · by_cases hmk2 : 2 ≤ m - k
          · exact absurd
              (isPreconnected_setOf_signedDiagQuad_eq_zero_of_two_le hmk2 (by omega) hmn hθ')
              hnot_e'
          · have hmk_eq : m - k = 1 := by omega
            rw [hmk_eq] at hf'_eq
            exact ⟨-1, e', m, θ', Or.inr rfl, by omega, hmn, hθ', hf'_eq⟩
      · exfalso
        apply hnot_e
        rw [hf_eq]
        refine isPreconnected_of_forall_joinedIn_zero fun u hu v hv ↦ ?_
        have h0_mem : (0 : Fin n → ℝ) ∈ {y : Fin n → ℝ | signedDiagQuad k m 0 y = 0} := by
          simp [signedDiagQuad_apply]
        have hseg0 : ∀ w : Fin n → ℝ, w ∈ {y : Fin n → ℝ | signedDiagQuad k m 0 y = 0} →
            JoinedIn {y : Fin n → ℝ | signedDiagQuad k m 0 y = 0} w 0 := by
          intro w hw
          refine ⟨
            { toFun := fun t ↦ (1 - (t : ℝ)) • w
              continuous_toFun :=
                (continuous_const.sub continuous_subtype_val).smul continuous_const
              source' := by simp
              target' := by simp }, fun t ↦ ?_⟩
          change signedDiagQuad k m 0 ((1 - (t : ℝ)) • w) = 0
          have hw0 : signedDiagQuad k m 0 w = 0 := hw
          rw [signedDiagQuad_apply] at hw0 ⊢
          have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
              (((1 - (t : ℝ)) • w) i) ^ 2) =
              (1 - (t : ℝ)) ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (w i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
          have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
              (((1 - (t : ℝ)) • w) i) ^ 2) =
              (1 - (t : ℝ)) ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (w i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
          rw [h1, h2]
          linear_combination (1 - (t : ℝ)) ^ 2 * hw0
        exact (hseg0 u hu).trans (hseg0 v hv).symm
      · by_cases hk2 : 2 ≤ k
        · exact absurd
            (hf_eq ▸ isPreconnected_setOf_signedDiagQuad_eq_zero_of_two_le hk2 hkm hmn hc_pos)
            hnot_e
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          refine ⟨1, e, m, c, Or.inl rfl, hkm, hmn, hc_pos, ?_⟩
          ext y
          simp only [Function.comp_apply, one_mul]
          exact congrFun hf_eq y
  · exact absurd (hf_eq ▸ isPreconnected_setOf_signedDiagLinearQuad_eq_zero hkm hmn) hnot_e

end ZeroLociTopology

/-! ### Theorem 4: Proportionality and Affine Reduction for Zero-Level Separation -/

section ZeroSeparationReduction

private lemma canonical_hyperbolic_quadric_proportional {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {θ : ℝ} (hθ : 0 < θ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {b : Fin n → ℝ} {b₀ : ℝ}
    (hsep : SeparatesSet (inhomogQuad B b b₀) {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0}) :
    B = (-B ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩) • diagSignedMat n 1 m := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
  let S₀ := {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0}
  let g : (Fin n → ℝ) → ℝ := inhomogQuad B b b₀
  let e₀ : Fin n → ℝ := Pi.single i₀ 1
  have hdisj : S₀ ∩ {y : Fin n → ℝ | g y = 0} = ∅ := hsep.inter_zero_eq_empty
  have hg_cont : Continuous g := continuous_inhomogQuad'
  have hsum1 : ∀ z : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (z i) ^ 2) = (z i₀) ^ 2 := by
    intro z
    rw [Finset.sum_eq_single i₀]
    · intro j hj hne; exfalso
      have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
      apply hne; ext; simp [i₀]; omega
    · intro hnot
      exact absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
        hnot
  let α : (Fin n → ℝ) → ℝ := fun w ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (w i) ^ 2
  have hα_nn : ∀ w : Fin n → ℝ, 0 ≤ α w := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let r : (Fin n → ℝ) → ℝ → ℝ := fun w t ↦ Real.sqrt (α w * t ^ 2 + θ)
  have hr_pos : ∀ w t, 0 < r w t := fun w t ↦ by
    have : 0 < α w * t ^ 2 + θ := by
      have := mul_nonneg (hα_nn w) (sq_nonneg t); linarith
    exact Real.sqrt_pos.mpr this
  have hr_sq : ∀ w t, (r w t) ^ 2 = α w * t ^ 2 + θ := fun w t ↦ by
    have : 0 ≤ α w * t ^ 2 + θ := by
      have := mul_nonneg (hα_nn w) (sq_nonneg t); linarith
    exact Real.sq_sqrt this
  let yp : (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun w t ↦ t • w + r w t • e₀
  let ym : (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun w t ↦ t • w - r w t • e₀
  have hyp_mem : ∀ w : Fin n → ℝ, w i₀ = 0 → ∀ t : ℝ, yp w t ∈ S₀ := by
    intro w hw0 t
    change signedDiagQuad 1 m θ (yp w t) = 0
    rw [signedDiagQuad_apply, hsum1]
    have hy0 : yp w t i₀ = r w t := by simp [yp, e₀, hw0]
    have hsum_pos : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
        (yp w t i) ^ 2) = t ^ 2 * α w := by
      dsimp [α]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := by
        intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
      simp [yp, e₀, hne]; ring
    rw [hy0, hsum_pos, hr_sq]
    ring
  have hym_mem : ∀ w : Fin n → ℝ, w i₀ = 0 → ∀ t : ℝ, ym w t ∈ S₀ := by
    intro w hw0 t
    change signedDiagQuad 1 m θ (ym w t) = 0
    rw [signedDiagQuad_apply, hsum1]
    have hy0 : ym w t i₀ = -r w t := by simp [ym, e₀, hw0]
    have hsum_pos : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
        (ym w t i) ^ 2) = t ^ 2 * α w := by
      dsimp [α]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := by
        intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
      simp [ym, e₀, hne]; ring
    have hneg_sq : (-r w t) ^ 2 = r w t ^ 2 := neg_sq _
    rw [hy0, hsum_pos, hneg_sq, hr_sq]
    ring
  let p0 : Fin n → ℝ := Real.sqrt θ • e₀
  let m0 : Fin n → ℝ := (-Real.sqrt θ) • e₀
  have hyp0 : ∀ w : Fin n → ℝ, yp w 0 = p0 := fun w ↦ by
    ext i; simp [yp, p0, r]
  have hym0 : ∀ w : Fin n → ℝ, ym w 0 = m0 := fun w ↦ by
    ext i; simp [ym, m0, r]
  have hp_same : ∀ w : Fin n → ℝ, w i₀ = 0 → ∀ t : ℝ, 0 < g p0 * g (yp w t) := by
    intro w hw0 t
    have hne0 : g (yp w 0) ≠ 0 := fun h0 ↦ by
      have hmem : yp w 0 ∈ S₀ ∩ {y | g y = 0} := ⟨hyp_mem w hw0 0, h0⟩
      rw [hdisj] at hmem; exact hmem
    have hnet : g (yp w t) ≠ 0 := fun h0 ↦ by
      have hmem : yp w t ∈ S₀ ∩ {y | g y = 0} := ⟨hyp_mem w hw0 t, h0⟩
      rw [hdisj] at hmem; exact hmem
    rw [← hyp0 w]
    by_contra hle
    push Not at hle
    have hlt : g (yp w 0) * g (yp w t) < 0 := lt_of_le_of_ne hle (mul_ne_zero hne0 hnet)
    let φ : ℝ → ℝ := fun s ↦ g (yp w (s * t))
    have hr_cont : Continuous (r w) := by dsimp [r]; fun_prop
    have hφ_cont : Continuous φ :=
      hg_cont.comp (((continuous_id'.mul continuous_const).smul continuous_const).add
        ((hr_cont.comp (continuous_id'.mul continuous_const)).smul continuous_const))
    obtain ⟨s, _, hs0⟩ : ∃ s ∈ Icc (0 : ℝ) 1, φ s = 0 := by
      rcases mul_neg_iff.mp hlt with ⟨h0_pos, ht_neg⟩ | ⟨h0_neg, ht_pos⟩
      · exact intermediate_value_Icc' zero_le_one hφ_cont.continuousOn
          ⟨by simpa [φ] using ht_neg.le, by simpa [φ] using h0_pos.le⟩
      · exact intermediate_value_Icc zero_le_one hφ_cont.continuousOn
          ⟨by simpa [φ] using h0_neg.le, by simpa [φ] using ht_pos.le⟩
    have hmem : yp w (s * t) ∈ S₀ ∩ {y | g y = 0} := ⟨hyp_mem w hw0 (s * t), hs0⟩
    rw [hdisj] at hmem
    exact hmem
  have hm_same : ∀ w : Fin n → ℝ, w i₀ = 0 → ∀ t : ℝ, 0 < g m0 * g (ym w t) := by
    intro w hw0 t
    have hne0 : g (ym w 0) ≠ 0 := fun h0 ↦ by
      have hmem : ym w 0 ∈ S₀ ∩ {y | g y = 0} := ⟨hym_mem w hw0 0, h0⟩
      rw [hdisj] at hmem; exact hmem
    have hnet : g (ym w t) ≠ 0 := fun h0 ↦ by
      have hmem : ym w t ∈ S₀ ∩ {y | g y = 0} := ⟨hym_mem w hw0 t, h0⟩
      rw [hdisj] at hmem; exact hmem
    rw [← hym0 w]
    by_contra hle
    push Not at hle
    have hlt : g (ym w 0) * g (ym w t) < 0 := lt_of_le_of_ne hle (mul_ne_zero hne0 hnet)
    let φ : ℝ → ℝ := fun s ↦ g (ym w (s * t))
    have hr_cont : Continuous (r w) := by dsimp [r]; fun_prop
    have hφ_cont : Continuous φ :=
      hg_cont.comp (((continuous_id'.mul continuous_const).smul continuous_const).sub
        ((hr_cont.comp (continuous_id'.mul continuous_const)).smul continuous_const))
    obtain ⟨s, _, hs0⟩ : ∃ s ∈ Icc (0 : ℝ) 1, φ s = 0 := by
      rcases mul_neg_iff.mp hlt with ⟨h0_pos, ht_neg⟩ | ⟨h0_neg, ht_pos⟩
      · exact intermediate_value_Icc' zero_le_one hφ_cont.continuousOn
          ⟨by simpa [φ] using ht_neg.le, by simpa [φ] using h0_pos.le⟩
      · exact intermediate_value_Icc zero_le_one hφ_cont.continuousOn
          ⟨by simpa [φ] using h0_neg.le, by simpa [φ] using ht_pos.le⟩
    have hmem : ym w (s * t) ∈ S₀ ∩ {y | g y = 0} := ⟨hym_mem w hw0 (s * t), hs0⟩
    rw [hdisj] at hmem
    exact hmem
  have hp0_m0_opp : g p0 * g m0 < 0 := by
    have hsheet : ∀ y ∈ S₀, 0 < g p0 * g y ∨ 0 < g m0 * g y := by
      intro y hy
      let wy : Fin n → ℝ := Function.update y i₀ 0
      have hwy0 : wy i₀ = 0 := Function.update_self i₀ 0 y
      have hy_eq : signedDiagQuad 1 m θ y = 0 := hy
      rw [signedDiagQuad_apply, hsum1] at hy_eq
      have hα_eq : α wy =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (y i) ^ 2 := by
        dsimp [α, wy]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := by
          intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
        rw [Function.update_of_ne hne]
      have hsq : (y i₀) ^ 2 = (r wy 1) ^ 2 := by
        rw [hr_sq, one_pow, mul_one, hα_eq]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        have hyp1 : yp wy 1 = y := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [yp, wy, e₀, hpos]
          · simp [yp, wy, e₀, hi]
        rw [← hyp1]
        exact hp_same wy hwy0 1
      · right
        have hym1 : ym wy 1 = y := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [ym, wy, e₀, hneg]
          · simp [ym, wy, e₀, hi]
        rw [← hym1]
        exact hm_same wy hwy0 1
    obtain ⟨_, u, hu, v, hv, huv⟩ := separatesSet_iff_exists_mul_neg.mp hsep
    have hnep0 : g p0 ≠ 0 := by
      rw [← hyp0 0]; intro h0
      have hmem : yp 0 0 ∈ S₀ ∩ {y | g y = 0} := ⟨hyp_mem 0 rfl 0, h0⟩
      rw [hdisj] at hmem; exact hmem
    have hnem0 : g m0 ≠ 0 := by
      rw [← hym0 0]; intro h0
      have hmem : ym 0 0 ∈ S₀ ∩ {y | g y = 0} := ⟨hym_mem 0 rfl 0, h0⟩
      rw [hdisj] at hmem; exact hmem
    rcases lt_or_gt_of_ne hnep0 with hp_neg | hp_pos <;>
      rcases lt_or_gt_of_ne hnem0 with hm_neg | hm_pos
    · exfalso
      have hu_neg : g u < 0 := by
        rcases hsheet u hu with h1 | h2 <;> nlinarith
      have hv_neg : g v < 0 := by
        rcases hsheet v hv with h1 | h2 <;> nlinarith
      nlinarith
    · exact mul_neg_of_neg_of_pos hp_neg hm_pos
    · exact mul_neg_of_pos_of_neg hp_pos hm_neg
    · exfalso
      have hu_pos : 0 < g u := by
        rcases hsheet u hu with h1 | h2 <;> nlinarith
      have hv_pos : 0 < g v := by
        rcases hsheet v hv with h1 | h2 <;> nlinarith
      nlinarith
  have hopp_all : ∀ w : Fin n → ℝ, w i₀ = 0 → ∀ t s : ℝ, g (yp w t) * g (ym w s) < 0 := by
    intro w hw0 t s
    have h1 := hp_same w hw0 t
    have h2 := hm_same w hw0 s
    rcases mul_neg_iff.mp hp0_m0_opp with ⟨hp_pos, hm_neg⟩ | ⟨hp_neg, hm_pos⟩
    · have htp : 0 < g (yp w t) := by nlinarith
      have hsn : g (ym w s) < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg htp hsn
    · have htp : g (yp w t) < 0 := by nlinarith
      have hsn : 0 < g (ym w s) := by nlinarith
      exact mul_neg_of_neg_of_pos htp hsn
  have hquad_dir : ∀ w : Fin n → ℝ, w i₀ = 0 →
      w ⬝ᵥ B *ᵥ w + α w * B i₀ i₀ = 0 ∧ w ⬝ᵥ B *ᵥ e₀ = 0 := by
    intro w hw0
    have hsym_bilin : ∀ u v : Fin n → ℝ, u ⬝ᵥ B *ᵥ v = v ⬝ᵥ B *ᵥ u := fun u v ↦ by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hrc : B r c = B c r := hB.apply c r
      rw [hrc]; ring
    have he₀Be₀ : e₀ ⬝ᵥ B *ᵥ e₀ = B i₀ i₀ := by
      simp [e₀, dotProduct, mulVec, Pi.single_apply]
    have hbe₀ : b ⬝ᵥ e₀ = b i₀ := by simp [e₀, dotProduct, Pi.single_apply]
    have hbilin_comb : ∀ (a₁ a₂ : ℝ),
        inhomogQuad B b b₀ (a₁ • w + a₂ • e₀) =
          a₁ ^ 2 * (w ⬝ᵥ B *ᵥ w) + 2 * a₁ * a₂ * (w ⬝ᵥ B *ᵥ e₀) +
            a₂ ^ 2 * B i₀ i₀ + 2 * a₁ * (b ⬝ᵥ w) + 2 * a₂ * b i₀ + b₀ := by
      intro a₁ a₂
      rw [inhomogQuad_apply, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        mulVec_smul, mulVec_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hsym_bilin e₀ w, he₀Be₀, dotProduct_add, dotProduct_smul, dotProduct_smul, hbe₀]
      simp only [smul_eq_mul]
      ring
    let Q : ℝ := w ⬝ᵥ B *ᵥ w + α w * B i₀ i₀
    let C : ℝ := 2 * (w ⬝ᵥ B *ᵥ e₀)
    let L₁ : ℝ := 2 * (b ⬝ᵥ w)
    let L₂ : ℝ := 2 * b i₀
    let K : ℝ := θ * B i₀ i₀ + b₀
    have heval_p : ∀ t : ℝ, g (yp w t) =
        Q * t ^ 2 + C * t * r w t + L₁ * t + L₂ * r w t + K := by
      intro t
      change inhomogQuad B b b₀ (t • w + r w t • e₀) = _
      rw [hbilin_comb t (r w t)]
      have hsq : r w t ^ 2 = α w * t ^ 2 + θ := hr_sq w t
      dsimp [Q, C, L₁, L₂, K]
      linear_combination B i₀ i₀ * hsq
    have heval_m : ∀ t : ℝ, g (ym w t) =
        Q * t ^ 2 - C * t * r w t + L₁ * t - L₂ * r w t + K := by
      intro t
      change inhomogQuad B b b₀ (t • w - r w t • e₀) = _
      rw [sub_eq_add_neg, ← neg_smul, hbilin_comb t (-r w t)]
      have hsq : (-r w t) ^ 2 = α w * t ^ 2 + θ := by rw [neg_sq]; exact hr_sq w t
      dsimp [Q, C, L₁, L₂, K]
      linear_combination B i₀ i₀ * hsq
    have hr_even : ∀ t : ℝ, r w (-t) = r w t := fun t ↦ by simp [r]
    have hr_bounds : ∀ t : ℝ, 1 ≤ t →
        Real.sqrt (α w) * t ≤ r w t ∧ r w t ≤ (Real.sqrt (α w) + Real.sqrt θ) * t := by
      intro t ht1
      have ht_pos : 0 < t := by linarith
      have hα_sqrt_nn : 0 ≤ Real.sqrt (α w) := Real.sqrt_nonneg _
      have hθ_sqrt_nn : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg _
      refine ⟨?_, ?_⟩
      · refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (hα_nn w)]
        linarith
      · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, add_sq, Real.sq_sqrt (hα_nn w), Real.sq_sqrt hθ.le]
        have hcross_nn : 0 ≤ 2 * Real.sqrt (α w) * Real.sqrt θ := by positivity
        have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
    let A₁ : ℝ := Q + C * Real.sqrt (α w)
    let A₂ : ℝ := Q - C * Real.sqrt (α w)
    let M_rem : ℝ := |C| * Real.sqrt θ + |L₁| + |L₂| * (Real.sqrt (α w) + Real.sqrt θ) + |K| + 1
    have hM_pos : 0 < M_rem := by positivity
    have hrem_bound : ∀ t : ℝ, 1 ≤ t →
        |g (yp w t) - A₁ * t ^ 2| ≤ M_rem * t ∧
        |g (ym w (-t)) - A₁ * t ^ 2| ≤ M_rem * t ∧
        |g (yp w (-t)) - A₂ * t ^ 2| ≤ M_rem * t ∧
        |g (ym w t) - A₂ * t ^ 2| ≤ M_rem * t := by
      intro t ht1
      obtain ⟨hr_lo, hr_hi⟩ := hr_bounds t ht1
      have hr_diff_nn : 0 ≤ r w t - Real.sqrt (α w) * t := sub_nonneg.mpr hr_lo
      have hr_abs : |r w t| ≤ (Real.sqrt (α w) + Real.sqrt θ) * t := by
        rw [abs_of_pos (hr_pos w t)]; exact hr_hi
      have hr_diff_const : r w t - Real.sqrt (α w) * t ≤ Real.sqrt θ := by
        have hsq_le : (r w t) ^ 2 ≤ (Real.sqrt (α w) * t + Real.sqrt θ) ^ 2 := by
          rw [hr_sq, add_sq, mul_pow, Real.sq_sqrt (hα_nn w), Real.sq_sqrt hθ.le]
          have : 0 ≤ 2 * (Real.sqrt (α w) * t) * Real.sqrt θ := by positivity
          linarith
        have hpos2 : 0 ≤ Real.sqrt (α w) * t + Real.sqrt θ := by positivity
        have hle : r w t ≤ Real.sqrt (α w) * t + Real.sqrt θ := le_of_sq_le_sq hsq_le hpos2
        linarith
      have hdiff_abs' : |r w t - Real.sqrt (α w) * t| ≤ Real.sqrt θ := by
        rw [abs_of_nonneg hr_diff_nn]; exact hr_diff_const
      have hc_term' : |C * t * (r w t - Real.sqrt (α w) * t)| ≤ |C| * Real.sqrt θ * t := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < t)]
        calc |C| * t * |r w t - Real.sqrt (α w) * t|
            ≤ |C| * t * Real.sqrt θ := mul_le_mul_of_nonneg_left hdiff_abs' (by positivity)
          _ = |C| * Real.sqrt θ * t := by ring
      have hl1_term : |L₁ * t| ≤ |L₁| * t := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < t)]
      have hl2_term : |L₂ * r w t| ≤ |L₂| * (Real.sqrt (α w) + Real.sqrt θ) * t := by
        rw [abs_mul]
        calc |L₂| * |r w t| ≤ |L₂| * ((Real.sqrt (α w) + Real.sqrt θ) * t) :=
              mul_le_mul_of_nonneg_left hr_abs (abs_nonneg L₂)
          _ = |L₂| * (Real.sqrt (α w) + Real.sqrt θ) * t := by ring
      have hk_term : |K| ≤ |K| * t := by nlinarith [abs_nonneg K]
      have hM_expand : |C| * Real.sqrt θ * t + |L₁| * t +
          |L₂| * (Real.sqrt (α w) + Real.sqrt θ) * t + |K| * t ≤ M_rem * t := by
        have hdiff : M_rem * t - (|C| * Real.sqrt θ * t + |L₁| * t +
            |L₂| * (Real.sqrt (α w) + Real.sqrt θ) * t + |K| * t) = t := by
          dsimp [M_rem]; ring
        linarith
      have h1_id : g (yp w t) - A₁ * t ^ 2 =
          C * t * (r w t - Real.sqrt (α w) * t) + L₁ * t + L₂ * r w t + K := by
        rw [heval_p]; dsimp [A₁]; ring
      have h2_id : g (ym w (-t)) - A₁ * t ^ 2 =
          C * t * (r w t - Real.sqrt (α w) * t) - L₁ * t - L₂ * r w t + K := by
        rw [heval_m, hr_even]; dsimp [A₁]; ring
      have h3_id : g (yp w (-t)) - A₂ * t ^ 2 =
          -C * t * (r w t - Real.sqrt (α w) * t) - L₁ * t + L₂ * r w t + K := by
        rw [heval_p, hr_even]; dsimp [A₂]; ring
      have h4_id : g (ym w t) - A₂ * t ^ 2 =
          -C * t * (r w t - Real.sqrt (α w) * t) + L₁ * t - L₂ * r w t + K := by
        rw [heval_m]; dsimp [A₂]; ring
      have htri : ∀ x y z u : ℝ, |x + y + z + u| ≤ |x| + |y| + |z| + |u| := fun x y z u ↦ by
        calc |x + y + z + u| ≤ |x + y + z| + |u| := abs_add_le _ _
          _ ≤ |x + y| + |z| + |u| := by linarith [abs_add_le (x + y) z]
          _ ≤ |x| + |y| + |z| + |u| := by linarith [abs_add_le x y]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1_id]
        have := htri (C * t * (r w t - Real.sqrt (α w) * t)) (L₁ * t) (L₂ * r w t) K
        linarith
      · rw [h2_id]
        have h_eq : C * t * (r w t - Real.sqrt (α w) * t) - L₁ * t - L₂ * r w t + K =
            C * t * (r w t - Real.sqrt (α w) * t) + -(L₁ * t) + -(L₂ * r w t) + K := by ring
        rw [h_eq]
        have := htri (C * t * (r w t - Real.sqrt (α w) * t)) (-(L₁ * t)) (-(L₂ * r w t)) K
        simp only [abs_neg] at this
        linarith
      · rw [h3_id]
        have h_eq : -C * t * (r w t - Real.sqrt (α w) * t) - L₁ * t + L₂ * r w t + K =
            -(C * t * (r w t - Real.sqrt (α w) * t)) + -(L₁ * t) + L₂ * r w t + K := by ring
        rw [h_eq]
        have := htri (-(C * t * (r w t - Real.sqrt (α w) * t))) (-(L₁ * t)) (L₂ * r w t) K
        simp only [abs_neg] at this
        linarith
      · rw [h4_id]
        have h_eq : -C * t * (r w t - Real.sqrt (α w) * t) + L₁ * t - L₂ * r w t + K =
            -(C * t * (r w t - Real.sqrt (α w) * t)) + L₁ * t + -(L₂ * r w t) + K := by ring
        rw [h_eq]
        have := htri (-(C * t * (r w t - Real.sqrt (α w) * t))) (L₁ * t) (-(L₂ * r w t)) K
        simp only [abs_neg] at this
        linarith
    have hA₁ : A₁ = 0 := by
      by_contra hA₁_ne
      have hA₁_pos : 0 < |A₁| := abs_pos.mpr hA₁_ne
      let T : ℝ := max 1 ((M_rem + 1) / |A₁| + 1)
      have hT1 : 1 ≤ T := le_max_left _ _
      have hT_gt : M_rem < |A₁| * T := by
        have h1 : (M_rem + 1) / |A₁| + 1 ≤ T := le_max_right _ _
        have h2 : (M_rem + 1) / |A₁| < T := by linarith
        have h3 := (div_lt_iff₀ hA₁_pos).mp h2
        linarith [mul_comm T |A₁|]
      have hT2_gt : M_rem * T < |A₁| * T ^ 2 := by
        have hT_pos : 0 < T := by linarith
        nlinarith
      obtain ⟨hb1, hb2, _, _⟩ := hrem_bound T hT1
      have hopp := hopp_all w hw0 T (-T)
      rcases lt_or_gt_of_ne hA₁_ne with hneg | hpos
      · rw [abs_of_neg hneg] at hT2_gt
        have hp_neg : g (yp w T) < 0 := by linarith [(abs_le.mp hb1).2]
        have hm_neg : g (ym w (-T)) < 0 := by linarith [(abs_le.mp hb2).2]
        nlinarith
      · rw [abs_of_pos hpos] at hT2_gt
        have hp_pos : 0 < g (yp w T) := by linarith [(abs_le.mp hb1).1]
        have hm_pos : 0 < g (ym w (-T)) := by linarith [(abs_le.mp hb2).1]
        nlinarith
    have hA₂ : A₂ = 0 := by
      by_contra hA₂_ne
      have hA₂_pos : 0 < |A₂| := abs_pos.mpr hA₂_ne
      let T : ℝ := max 1 ((M_rem + 1) / |A₂| + 1)
      have hT1 : 1 ≤ T := le_max_left _ _
      have hT_gt : M_rem < |A₂| * T := by
        have h1 : (M_rem + 1) / |A₂| + 1 ≤ T := le_max_right _ _
        have h2 : (M_rem + 1) / |A₂| < T := by linarith
        have h3 := (div_lt_iff₀ hA₂_pos).mp h2
        linarith [mul_comm T |A₂|]
      have hT2_gt : M_rem * T < |A₂| * T ^ 2 := by
        have hT_pos : 0 < T := by linarith
        nlinarith
      obtain ⟨_, _, hb3, hb4⟩ := hrem_bound T hT1
      have hopp := hopp_all w hw0 (-T) T
      rcases lt_or_gt_of_ne hA₂_ne with hneg | hpos
      · rw [abs_of_neg hneg] at hT2_gt
        have hp_neg : g (yp w (-T)) < 0 := by linarith [(abs_le.mp hb3).2]
        have hm_neg : g (ym w T) < 0 := by linarith [(abs_le.mp hb4).2]
        nlinarith
      · rw [abs_of_pos hpos] at hT2_gt
        have hp_pos : 0 < g (yp w (-T)) := by linarith [(abs_le.mp hb3).1]
        have hm_pos : 0 < g (ym w T) := by linarith [(abs_le.mp hb4).1]
        nlinarith
    have hQ0 : Q = 0 := by dsimp [A₁, A₂] at hA₁ hA₂; linarith
    have hC_sqrt0 : C * Real.sqrt (α w) = 0 := by dsimp [A₁, A₂] at hA₁ hA₂; linarith
    refine ⟨hQ0, ?_⟩
    rcases eq_or_lt_of_le (hα_nn w) with hα0 | hα_pos
    · have hr_const : ∀ t : ℝ, r w t = Real.sqrt θ := fun t ↦ by
        simp [r, ← hα0]
      have hC0 : C = 0 := by
        by_contra hC_ne
        have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
        have hθ_sqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
        let slope_p : ℝ := C * Real.sqrt θ + L₁
        let slope_m : ℝ := -C * Real.sqrt θ + L₁
        have hsp_ne : slope_p ≠ 0 ∨ slope_m ≠ 0 := by
          by_contra hboth
          push Not at hboth
          have : 2 * (C * Real.sqrt θ) = 0 := by dsimp [slope_p, slope_m] at hboth; linarith
          have := mul_eq_zero.mp this
          rcases this with h2 | hprod
          · norm_num at h2
          · rcases mul_eq_zero.mp hprod with hC | hsq
            · exact hC_ne hC
            · exact hθ_sqrt_pos.ne' hsq
        rcases hsp_ne with hsp | hsm
        · have hne0 : g (yp w 0) ≠ 0 := fun h0 ↦ by
            have hmem : yp w 0 ∈ S₀ ∩ {y | g y = 0} := ⟨hyp_mem w hw0 0, h0⟩
            rw [hdisj] at hmem; exact hmem
          let t₀ : ℝ := -g (yp w 0) / slope_p
          have hgt₀ : g (yp w t₀) = 0 := by
            have h0_val : g (yp w 0) = L₂ * Real.sqrt θ + K := by
              rw [heval_p 0, hr_const 0]; ring
            rw [heval_p t₀, hr_const t₀, hQ0]
            have hlin : C * t₀ * Real.sqrt θ + L₁ * t₀ = slope_p * t₀ := by
              dsimp [slope_p]; ring
            rw [zero_mul, zero_add]
            calc C * t₀ * Real.sqrt θ + L₁ * t₀ + L₂ * Real.sqrt θ + K
                = slope_p * t₀ + g (yp w 0) := by linarith
              _ = -g (yp w 0) + g (yp w 0) := by
                  dsimp [t₀]; rw [mul_div_cancel₀ _ hsp]
              _ = 0 := by ring
          have hmem : yp w t₀ ∈ S₀ ∩ {y | g y = 0} := ⟨hyp_mem w hw0 t₀, hgt₀⟩
          rw [hdisj] at hmem; exact hmem
        · have hne0 : g (ym w 0) ≠ 0 := fun h0 ↦ by
            have hmem : ym w 0 ∈ S₀ ∩ {y | g y = 0} := ⟨hym_mem w hw0 0, h0⟩
            rw [hdisj] at hmem; exact hmem
          let t₀ : ℝ := -g (ym w 0) / slope_m
          have hgt₀ : g (ym w t₀) = 0 := by
            have h0_val : g (ym w 0) = -L₂ * Real.sqrt θ + K := by
              rw [heval_m 0, hr_const 0]; ring
            rw [heval_m t₀, hr_const t₀, hQ0]
            have hlin : -C * t₀ * Real.sqrt θ + L₁ * t₀ = slope_m * t₀ := by
              dsimp [slope_m]; ring
            rw [zero_mul, zero_sub]
            calc -(C * t₀ * Real.sqrt θ) + L₁ * t₀ - L₂ * Real.sqrt θ + K
                = slope_m * t₀ + g (ym w 0) := by linarith
              _ = -g (ym w 0) + g (ym w 0) := by
                  dsimp [t₀]; rw [mul_div_cancel₀ _ hsm]
              _ = 0 := by ring
          have hmem : ym w t₀ ∈ S₀ ∩ {y | g y = 0} := ⟨hym_mem w hw0 t₀, hgt₀⟩
          rw [hdisj] at hmem; exact hmem
      dsimp [C] at hC0
      linarith
    · have hsq_pos : 0 < Real.sqrt (α w) := Real.sqrt_pos.mpr hα_pos
      have hC0 : C = 0 := (mul_eq_zero.mp hC_sqrt0).resolve_right hsq_pos.ne'
      dsimp [C] at hC0
      linarith
  have hsingle_q : ∀ j : Fin n, j ≠ i₀ →
      B j j + (if j.val < m then (1 : ℝ) else 0) * B i₀ i₀ = 0 ∧ B j i₀ = 0 := by
    intro j hj
    have hw0 : (Pi.single j (1 : ℝ) : Fin n → ℝ) i₀ = 0 := by simp [hj.symm]
    obtain ⟨hq, hc⟩ := hquad_dir (Pi.single j 1) hw0
    have hqq : Pi.single j (1 : ℝ) ⬝ᵥ B *ᵥ Pi.single j 1 = B j j := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hcc : Pi.single j (1 : ℝ) ⬝ᵥ B *ᵥ e₀ = B j i₀ := by
      simp [e₀, dotProduct, mulVec, Pi.single_apply]
    have hαj : α (Pi.single j (1 : ℝ)) = if j.val < m then (1 : ℝ) else 0 := by
      have hj1 : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        omega
      by_cases hjm : j.val < m
      · simp only [hjm, ↓reduceIte, α]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hjm⟩) hnot
      · simp only [hjm, ↓reduceIte, α]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i.val < m := (Finset.mem_filter.mp hi).2.2
        have hij : i ≠ j := fun hEq ↦ hjm (hEq ▸ him)
        simp [hij]
    rw [hqq, hαj] at hq
    rw [hcc] at hc
    exact ⟨hq, hc⟩
  ext i j
  simp only [Matrix.smul_apply, diagSignedMat, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hi0 : i = i₀
  · subst hi0
    by_cases hj0 : j = i₀
    · subst hj0; simp [i₀]
    · have hi0j : i₀ ≠ j := fun h ↦ hj0 h.symm
      simp only [hi0j, ↓reduceIte, mul_zero]
      exact (hB.apply j i₀).trans (hsingle_q j hj0).2
  · by_cases hj0 : j = i₀
    · subst hj0
      simp only [hi0, ↓reduceIte, mul_zero]
      exact (hsingle_q i hi0).2
    · by_cases hij : i = j
      · subst hij
        have hi1 : ¬ i.val < 1 := by
          have : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
          omega
        simp only [↓reduceIte, hi1]
        have hdiag := (hsingle_q i hi0).1
        split_ifs with him
        · simp only [him, ↓reduceIte, one_mul] at hdiag; linarith
        · simp only [him, ↓reduceIte, zero_mul, add_zero] at hdiag; linarith
      · simp only [hij, ↓reduceIte, mul_zero]
        let wij : Fin n → ℝ := Pi.single i 1 + Pi.single j 1
        have hwij0 : wij i₀ = 0 := by simp [wij, Ne.symm hi0, Ne.symm hj0]
        obtain ⟨hqij, _⟩ := hquad_dir wij hwij0
        have hαij : α wij = α (Pi.single i 1) + α (Pi.single j 1) := by
          dsimp [α, wij]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [hij]
          · by_cases hrj : r = j
            · subst hrj; simp [hri]
            · simp [hri, hrj]
        have hq_exp : wij ⬝ᵥ B *ᵥ wij = B i i + 2 * B i j + B j j := by
          have hsym : B j i = B i j := hB.apply i j
          have hraw : wij ⬝ᵥ B *ᵥ wij = B i i + B i j + B j i + B j j := by
            simp [wij, dotProduct, mulVec, Pi.single_apply, mul_add, add_mul,
              Finset.sum_add_distrib]
            ring
          rw [hraw, hsym]
          ring
        obtain ⟨hqi, _⟩ := hquad_dir (Pi.single i 1) (by simp [Ne.symm hi0])
        obtain ⟨hqj, _⟩ := hquad_dir (Pi.single j 1) (by simp [Ne.symm hj0])
        have hqi' : Pi.single i (1 : ℝ) ⬝ᵥ B *ᵥ Pi.single i 1 = B i i := by
          simp [dotProduct, mulVec, Pi.single_apply]
        have hqj' : Pi.single j (1 : ℝ) ⬝ᵥ B *ᵥ Pi.single j 1 = B j j := by
          simp [dotProduct, mulVec, Pi.single_apply]
        rw [hαij, add_mul, hq_exp] at hqij
        rw [hqi'] at hqi
        rw [hqj'] at hqj
        linarith

/-- **Theorem 4** (Nguyen and Sheu 2020, Theorem 2.4): the zero-level set `{g = 0}` separates
`{f = 0}` if and only if `B = lam • A` for some `lam : ℝ` and the affine function `g - lam • f`
separates `{f = 0}`. -/
theorem separatesSet_zero_iff_exists_smul_and_affine {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    SeparatesSet (inhomogQuad B b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} ↔
      ∃ lam : ℝ, B = lam • A ∧
        SeparatesSet (fun x : Fin n → ℝ ↦ inhomogQuad B b b₀ x - lam * inhomogQuad A a a₀ x)
          {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} := by
  constructor
  · intro hsep
    have hnot_pre : ¬ IsPreconnected {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} :=
      hsep.not_isPreconnected continuous_inhomogQuad'.continuousOn
    obtain ⟨s, e, m, θ, hs, hm1, hmn, hθ, hf_eq⟩ :=
      exists_signed_canonical_of_not_isPreconnected_zero hA a a₀ hnot_pre
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hset_eq : {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} =
        {x : Fin n → ℝ | s * inhomogQuad A a a₀ x = 0} := by
      ext x; simp [mul_eq_zero, hs_ne]
    obtain ⟨B', b', b₀', hB'_imp, hg_eq⟩ := inhomogQuad_comp_affineEquiv B b b₀ e
    have hB' : B'.IsSymm := hB'_imp hB
    have hsep_e : SeparatesSet (inhomogQuad B' b' b₀')
        {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0} := by
      have h1 : SeparatesSet (inhomogQuad B b b₀ ∘ e)
          (e ⁻¹' {x : Fin n → ℝ | s * inhomogQuad A a a₀ x = 0}) :=
        (separatesSet_affineEquiv_iff e).mpr (hset_eq ▸ hsep)
      have hpre : e ⁻¹' {x : Fin n → ℝ | s * inhomogQuad A a a₀ x = 0} =
          {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0} := by
        ext y
        have hfy := congrFun hf_eq y
        simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply] at hfy ⊢
        rw [hfy]
      rw [hg_eq, hpre] at h1
      exact h1
    have hB'_prop := canonical_hyperbolic_quadric_proportional hm1 hmn hθ hB' hsep_e
    obtain ⟨A', a', a₀', hA'_imp, hfA_eq⟩ := inhomogQuad_comp_affineEquiv A a a₀ e
    have hA' : A'.IsSymm := hA'_imp hA
    have hsA'_eq : inhomogQuad (s • A') (s • a') (s * a₀') =
        inhomogQuad (diagSignedMat n 1 m) 0 θ := by
      rw [← signedDiagQuad_eq_inhomog (le_trans (Nat.le_refl 1) hm1) θ, ← hf_eq]
      ext y
      have hfy := congrFun hfA_eq y
      simp only [Function.comp_apply, inhomogQuad_apply, two_mul] at hfy ⊢
      simp only [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      linear_combination (-s) * hfy
    have hsA'_mat : s • A' = diagSignedMat n 1 m :=
      eq_of_inhomogQuad_eq (hA'.smul s) (isSymm_diagonal _) hsA'_eq
    let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
    let lam : ℝ := -B' i₀ i₀ * s
    have hB'_lam : B' = lam • A' := by
      rw [hB'_prop, ← hsA'_mat]
      ext i j; simp [lam]; ring
    have hB_lam : B = lam • A := by
      have hdiff_eq : inhomogQuad (B - lam • A) (b - lam • a) (b₀ - lam * a₀) ∘ e =
          inhomogQuad (B' - lam • A') (b' - lam • a') (b₀' - lam * a₀') := by
        ext y
        simp only [Function.comp_apply]
        have h1 : inhomogQuad (B - lam • A) (b - lam • a) (b₀ - lam * a₀) (e y) =
            inhomogQuad B b b₀ (e y) - lam * inhomogQuad A a a₀ (e y) := by
          simp only [inhomogQuad_apply, sub_mulVec, smul_mulVec, dotProduct_sub,
            sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        have h2 : inhomogQuad (B' - lam • A') (b' - lam • a') (b₀' - lam * a₀') y =
            inhomogQuad B' b' b₀' y - lam * inhomogQuad A' a' a₀' y := by
          simp only [inhomogQuad_apply, sub_mulVec, smul_mulVec, dotProduct_sub,
            sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        rw [h1, h2, ← congrFun hg_eq y, ← congrFun hfA_eq y]
        rfl
      have hdiff0 : inhomogQuad (B - lam • A) (b - lam • a) (b₀ - lam * a₀) ∘ e =
          inhomogQuad 0 (b' - lam • a') (b₀' - lam * a₀') := by
        rw [hdiff_eq, hB'_lam, sub_self]
      have hcomp_symm : ∀ x : Fin n → ℝ,
          inhomogQuad (B - lam • A) (b - lam • a) (b₀ - lam * a₀) x =
            (inhomogQuad 0 (b' - lam • a') (b₀' - lam * a₀') ∘ e.symm) x := fun x ↦ by
        simp only [Function.comp_apply, ← congrFun hdiff0 (e.symm x), e.apply_symm_apply]
      obtain ⟨C', c', c₀', hC'_imp, hpull⟩ :=
        inhomogQuad_comp_affineEquiv 0 (b' - lam • a') (b₀' - lam * a₀') e.symm
      have hC'_symm : C'.IsSymm := hC'_imp isSymm_zero
      have hC'_zero : C' = 0 := by
        have hzero_fn : (inhomogQuad 0 (b' - lam • a') (b₀' - lam * a₀') ∘ e.symm) =
            inhomogQuad 0 (fun k ↦ (e.symm.linear.toLinearMap.toMatrix'ᵀ *ᵥ (b' - lam • a')) k)
              (2 * ((b' - lam • a') ⬝ᵥ e.symm 0) + (b₀' - lam * a₀')) := by
          ext x
          have hesy : e.symm x =
              LinearMap.toMatrix' e.symm.linear.toLinearMap *ᵥ x + e.symm 0 := by
            have hmap : e.symm (x +ᵥ (0 : Fin n → ℝ)) = e.symm.linear x +ᵥ e.symm 0 :=
              AffineEquiv.map_vadd e.symm 0 x
            rw [vadd_eq_add, add_zero, vadd_eq_add] at hmap
            rw [hmap]
            congr 1
            exact (LinearMap.toMatrix'_mulVec e.symm.linear.toLinearMap x).symm
          simp only [Function.comp_apply, hesy, inhomogQuad_apply, zero_mulVec,
            dotProduct_zero, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose]
          ring
        rw [hzero_fn] at hpull
        exact eq_of_inhomogQuad_eq hC'_symm isSymm_zero hpull.symm
      have hmat0 : B - lam • A = 0 :=
        eq_of_inhomogQuad_eq (hB.sub (hA.smul lam)) isSymm_zero
          (funext fun x ↦ by rw [hcomp_symm x, congrFun hpull x, hC'_zero])
      exact sub_eq_zero.mp hmat0
    exact ⟨lam, hB_lam, (separatesSet_sub_mul_zero_iff lam).mpr hsep⟩
  · rintro ⟨lam, _, hsep⟩
    exact (separatesSet_sub_mul_zero_iff lam).mp hsep

end ZeroSeparationReduction

end Matrix

