module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Flat Restricted Orthogonality and Restricted Isometries

This module develops the flat restricted orthogonality property
(`Matrix.IsFlatRestrictedOrthogonal`) for real matrices, proves that unit-column flat restricted
orthogonality of order $K \ge 2$ with parameter $\theta$ implies the Restricted Isometry Property
(`PaperLib.Matrix.IsRestrictedIsometry`) of order $2K$ with distortion $150\,\theta \log K$, and
provides concrete Pythagorean column witnesses demonstrating both sharpness of $K \ge 2$ and a
nontrivial positive regime.

## Main declarations

- `Matrix.IsFlatRestrictedOrthogonal`, `Matrix.isFlatRestrictedOrthogonal_def`,
  `Matrix.isFlatRestrictedOrthogonal_iff`, `Matrix.IsFlatRestrictedOrthogonal.nonneg`,
  `Matrix.IsFlatRestrictedOrthogonal.abs_dotProduct_sum_col_le`,
  `Matrix.IsFlatRestrictedOrthogonal.mono`,
  `Matrix.isFlatRestrictedOrthogonal_iff_sum_col_dotProduct`.
- `Matrix.IsFlatRestrictedOrthogonal.isRestrictedIsometry`.
- `Matrix.pythagoreanColsTwo`, `Matrix.pythagoreanColsTwo_def`,
  `Matrix.pythagoreanColsTwo_apply`, `Matrix.isFlatRestrictedOrthogonal_pythagoreanColsTwo`,
  `Matrix.not_isRestrictedIsometry_pythagoreanColsTwo_two_zero`,
  `Matrix.pythagoreanColsThree`, `Matrix.pythagoreanColsThree_def`,
  `Matrix.pythagoreanColsThree_apply`, `Matrix.isFlatRestrictedOrthogonal_pythagoreanColsThree`,
  `Matrix.isRestrictedIsometry_pythagoreanColsThree`.
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Flat restricted orthogonality predicate and API -/

section FlatRestrictedOrthogonalDefs

/-- Flat restricted orthogonality of order $K$ with parameter $\theta \ge 0$: for all disjoint
subsets $I, J \subseteq n$ with $|I|, |J| \le K$, the inner product of the column-sum vectors
$\sum_{i \in I} \Phi_{\cdot, i}$ and $\sum_{j \in J} \Phi_{\cdot, j}$ is bounded in magnitude by
$\theta \sqrt{|I|\,|J|}$. -/
def IsFlatRestrictedOrthogonal {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℝ) (K : ℕ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ I J : Finset n, Disjoint I J → I.card ≤ K → J.card ≤ K →
    |dotProduct (fun r ↦ ∑ i ∈ I, Φ r i) (fun r ↦ ∑ j ∈ J, Φ r j)| ≤
      θ * Real.sqrt ((I.card : ℝ) * (J.card : ℝ))

/-- Definitional unfolding of `Matrix.IsFlatRestrictedOrthogonal`. -/
lemma isFlatRestrictedOrthogonal_def {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℝ) (K : ℕ) (θ : ℝ) :
    Φ.IsFlatRestrictedOrthogonal K θ =
      (0 ≤ θ ∧ ∀ I J : Finset n, Disjoint I J → I.card ≤ K → J.card ≤ K →
        |dotProduct (fun r ↦ ∑ i ∈ I, Φ r i) (fun r ↦ ∑ j ∈ J, Φ r j)| ≤
          θ * Real.sqrt ((I.card : ℝ) * (J.card : ℝ))) := rfl

/-- Characterization of `Matrix.IsFlatRestrictedOrthogonal` via disjoint flat subset column-sum
inner products. -/
lemma isFlatRestrictedOrthogonal_iff {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} :
    Φ.IsFlatRestrictedOrthogonal K θ ↔
      0 ≤ θ ∧ ∀ I J : Finset n, Disjoint I J → I.card ≤ K → J.card ≤ K →
        |dotProduct (fun r ↦ ∑ i ∈ I, Φ r i) (fun r ↦ ∑ j ∈ J, Φ r j)| ≤
          θ * Real.sqrt ((I.card : ℝ) * (J.card : ℝ)) := Iff.rfl

/-- Any flat restricted orthogonality parameter $\theta$ is nonnegative. -/
lemma IsFlatRestrictedOrthogonal.nonneg {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (h : Φ.IsFlatRestrictedOrthogonal K θ) :
    0 ≤ θ :=
  (isFlatRestrictedOrthogonal_iff.mp h).1

/-- Disjoint flat subset column-sum inner-product bound for `Matrix.IsFlatRestrictedOrthogonal`. -/
lemma IsFlatRestrictedOrthogonal.abs_dotProduct_sum_col_le {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (h : Φ.IsFlatRestrictedOrthogonal K θ)
    {I J : Finset n} (hdisj : Disjoint I J) (hI : I.card ≤ K) (hJ : J.card ≤ K) :
    |dotProduct (fun r ↦ ∑ i ∈ I, Φ r i) (fun r ↦ ∑ j ∈ J, Φ r j)| ≤
      θ * Real.sqrt ((I.card : ℝ) * (J.card : ℝ)) :=
  (isFlatRestrictedOrthogonal_iff.mp h).2 I J hdisj hI hJ

/-- Monotonicity of `Matrix.IsFlatRestrictedOrthogonal` in order $K$ and parameter $\theta$. -/
lemma IsFlatRestrictedOrthogonal.mono {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K₁ K₂ : ℕ} {θ₁ θ₂ : ℝ} (hK : K₁ ≤ K₂) (hθ : θ₁ ≤ θ₂)
    (h : Φ.IsFlatRestrictedOrthogonal K₂ θ₁) :
    Φ.IsFlatRestrictedOrthogonal K₁ θ₂ := by
  rw [isFlatRestrictedOrthogonal_iff]
  refine ⟨h.nonneg.trans hθ, fun I J hdisj hI hJ ↦ ?_⟩
  exact (h.abs_dotProduct_sum_col_le hdisj (hI.trans hK) (hJ.trans hK)).trans
    (mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg _))

private lemma dotProduct_sum_col_eq {m n : Type*} [Fintype m] (Φ : Matrix m n ℝ)
    (I J : Finset n) :
    dotProduct (fun r ↦ ∑ i ∈ I, Φ r i) (fun r ↦ ∑ j ∈ J, Φ r j) =
      ∑ i ∈ I, ∑ j ∈ J, dotProduct (fun r ↦ Φ r i) (fun r ↦ Φ r j) := by
  calc dotProduct (fun r ↦ ∑ i ∈ I, Φ r i) (fun r ↦ ∑ j ∈ J, Φ r j)
    _ = ∑ r : m, ∑ i ∈ I, ∑ j ∈ J, Φ r i * Φ r j := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i ∈ I, ∑ r : m, ∑ j ∈ J, Φ r i * Φ r j := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ r : m, Φ r i * Φ r j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, dotProduct (fun r ↦ Φ r i) (fun r ↦ Φ r j) := rfl

/-- Equivalent characterization of `Matrix.IsFlatRestrictedOrthogonal` in terms of double sums
of pairwise column inner products. -/
theorem isFlatRestrictedOrthogonal_iff_sum_col_dotProduct {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} :
    Φ.IsFlatRestrictedOrthogonal K θ ↔
      0 ≤ θ ∧ ∀ I J : Finset n, Disjoint I J → I.card ≤ K → J.card ≤ K →
        |∑ i ∈ I, ∑ j ∈ J, dotProduct (fun r ↦ Φ r i) (fun r ↦ Φ r j)| ≤
          θ * Real.sqrt ((I.card : ℝ) * (J.card : ℝ)) := by
  simp_rw [isFlatRestrictedOrthogonal_iff, dotProduct_sum_col_eq]

end FlatRestrictedOrthogonalDefs

/-! ### 2. From flat restricted orthogonality to the Restricted Isometry Property -/

section FlatOrthogonalityToRIPHelpers

private noncomputable def colDot {m n : Type*} [Fintype m] (Φ : Matrix m n ℝ)
    (i j : n) : ℝ :=
  dotProduct (fun r ↦ Φ r i) (fun r ↦ Φ r j)

private lemma colDot_comm {m n : Type*} [Fintype m] (Φ : Matrix m n ℝ) (i j : n) :
    colDot Φ i j = colDot Φ j i :=
  dotProduct_comm _ _

private lemma colDot_self_eq_one {m n : Type*} [Fintype m] {Φ : Matrix m n ℝ}
    (hunit : ∀ j : n, vecL2NormSq (fun i ↦ Φ i j) = 1) (i : n) :
    colDot Φ i i = 1 := by
  rw [colDot, ← vecL2NormSq_eq_dotProduct, hunit i]

private lemma abs_colDot_le_of_ne {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (hK : 1 ≤ K)
    (hFRO : Φ.IsFlatRestrictedOrthogonal K θ) {i j : n} (hij : i ≠ j) :
    |colDot Φ i j| ≤ θ := by
  have h := (isFlatRestrictedOrthogonal_iff_sum_col_dotProduct.mp hFRO).2
    {i} {j} (Finset.disjoint_singleton.mpr hij) (by simpa) (by simpa)
  simpa [colDot] using h

private noncomputable def offDiagQuad {m n : Type*} [Fintype m] [DecidableEq n]
    (Φ : Matrix m n ℝ) (S : Finset n) (x y : n → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else x i * y j * colDot Φ i j

private lemma offDiagQuad_comm {m n : Type*} [Fintype m] [DecidableEq n]
    (Φ : Matrix m n ℝ) (S : Finset n) (x y : n → ℝ) :
    offDiagQuad Φ S x y = offDiagQuad Φ S y x := by
  rw [offDiagQuad, offDiagQuad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, colDot_comm, mul_comm]

private lemma offDiagQuad_sub_self {m n : Type*} [Fintype m] [DecidableEq n]
    (Φ : Matrix m n ℝ) (S : Finset n) (x y : n → ℝ) :
    offDiagQuad Φ S (x - y) (x - y) =
      offDiagQuad Φ S x x - 2 * offDiagQuad Φ S x y + offDiagQuad Φ S y y := by
  have h1 : offDiagQuad Φ S (x - y) (x - y) =
      (offDiagQuad Φ S x x - offDiagQuad Φ S x y) -
        (offDiagQuad Φ S y x - offDiagQuad Φ S y y) := by
    simp only [offDiagQuad, Pi.sub_apply]
    have hpt : ∀ i j : n,
        (if i = j then (0 : ℝ) else (x i - y i) * (x j - y j) * colDot Φ i j) =
          ((if i = j then 0 else x i * x j * colDot Φ i j) -
            (if i = j then 0 else x i * y j * colDot Φ i j)) -
          ((if i = j then 0 else y i * x j * colDot Φ i j) -
            (if i = j then 0 else y i * y j * colDot Φ i j)) := fun i j ↦ by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  rw [h1, offDiagQuad_comm Φ S y x]; ring

private lemma vecL2NormSq_mulVec_sub_eq_offDiagQuad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Φ : Matrix m n ℝ} (hunit : ∀ j : n, vecL2NormSq (fun i ↦ Φ i j) = 1)
    {S : Finset n} {w : n → ℝ} (hw : ∀ j ∉ S, w j = 0) :
    vecL2NormSq (Φ *ᵥ w) - vecL2NormSq w = offDiagQuad Φ S w w := by
  have hmv : ∀ r : m, (Φ *ᵥ w) r = ∑ i ∈ S, Φ r i * w i := fun r ↦ by
    rw [mulVec, dotProduct]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [hw i hiS]).symm
  have hnorm_mv : vecL2NormSq (Φ *ᵥ w) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * colDot Φ i j := by
    rw [vecL2NormSq_def]
    simp_rw [hmv, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [colDot, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hnorm_w : vecL2NormSq w = ∑ i ∈ S, w i ^ 2 := by
    rw [vecL2NormSq_def]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [hw i hiS]).symm
  have hrow : ∀ i ∈ S, (∑ j ∈ S, w i * w j * colDot Φ i j) =
      w i ^ 2 + ∑ j ∈ S, if i = j then 0 else w i * w j * colDot Φ i j := by
    intro i hi
    rw [← Finset.add_sum_erase S (fun j ↦ w i * w j * colDot Φ i j) hi,
      ← Finset.add_sum_erase S (fun j ↦ if i = j then 0 else w i * w j * colDot Φ i j) hi,
      colDot_self_eq_one hunit i]
    simp only [ite_true, zero_add, mul_one, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    simp [hij]
  rw [hnorm_mv, hnorm_w, Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← offDiagQuad,
    add_sub_cancel_left]

private lemma sum_erase_eq_sum_ite {n : Type*} [DecidableEq n] (A : Finset n)
    (f : n → n → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A.erase i, f i j = ∑ i ∈ A, ∑ j ∈ A, if i = j then 0 else f i j := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase A (fun j ↦ if i = j then 0 else f i j) hi]
  simp only [ite_true, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
  simp [hij]

private lemma sqrt_add_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a + b) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by linarith)]
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma exists_partition_card_le {n : Type*} [DecidableEq n] (A : Finset n) (K : ℕ)
    (hA : A.card ≤ 2 * K) :
    ∃ A₁ A₂ : Finset n, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧ A₁.card ≤ K ∧ A₂.card ≤ K := by
  by_cases hle : A.card ≤ K
  · exact ⟨A, ∅, Finset.disjoint_empty_right A, Finset.union_empty A, hle, by simp⟩
  · have hlt : K ≤ A.card := Nat.le_of_not_ge hle
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hlt
    have hdisj : Disjoint A₁ (A \ A₁) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx
    refine ⟨A₁, A \ A₁, hdisj, Finset.union_sdiff_of_subset hA₁_sub, hA₁_card.le, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA₁_sub, hA₁_card]
    omega

private lemma abs_sum_colDot_disjoint_two_mul_le {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ}
    (hFRO : Φ.IsFlatRestrictedOrthogonal K θ) {A B : Finset n} (hdisj : Disjoint A B)
    (hA : A.card ≤ 2 * K) (hB : B.card ≤ 2 * K) :
    |∑ i ∈ A, ∑ j ∈ B, colDot Φ i j| ≤ 2 * θ * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  classical
  obtain ⟨A₁, A₂, hAdisj, hAun, hA₁, hA₂⟩ := exists_partition_card_le A K hA
  obtain ⟨B₁, B₂, hBdisj, hBun, hB₁, hB₂⟩ := exists_partition_card_le B K hB
  have hsubA₁ : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
  have hsubA₂ : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
  have hsubB₁ : B₁ ⊆ B := hBun ▸ Finset.subset_union_left
  have hsubB₂ : B₂ ⊆ B := hBun ▸ Finset.subset_union_right
  have hbd := (isFlatRestrictedOrthogonal_iff_sum_col_dotProduct.mp hFRO).2
  have h11 := hbd A₁ B₁ (hdisj.mono hsubA₁ hsubB₁) hA₁ hB₁
  have h12 := hbd A₁ B₂ (hdisj.mono hsubA₁ hsubB₂) hA₁ hB₂
  have h21 := hbd A₂ B₁ (hdisj.mono hsubA₂ hsubB₁) hA₂ hB₁
  have h22 := hbd A₂ B₂ (hdisj.mono hsubA₂ hsubB₂) hA₂ hB₂
  have hsum : ∑ i ∈ A, ∑ j ∈ B, colDot Φ i j =
      (∑ i ∈ A₁, ∑ j ∈ B₁, colDot Φ i j) + (∑ i ∈ A₁, ∑ j ∈ B₂, colDot Φ i j) +
        ((∑ i ∈ A₂, ∑ j ∈ B₁, colDot Φ i j) + (∑ i ∈ A₂, ∑ j ∈ B₂, colDot Φ i j)) := by
    rw [← hAun, ← hBun, Finset.sum_union hAdisj]
    simp only [Finset.sum_union hBdisj, Finset.sum_add_distrib]
  have hAcard : (A.card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
    exact_mod_cast (hAun ▸ Finset.card_union_of_disjoint hAdisj)
  have hBcard : (B.card : ℝ) = (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast (hBun ▸ Finset.card_union_of_disjoint hBdisj)
  have hsqA := sqrt_add_sqrt_le (Nat.cast_nonneg A₁.card) (Nat.cast_nonneg A₂.card)
  have hsqB := sqrt_add_sqrt_le (Nat.cast_nonneg B₁.card) (Nat.cast_nonneg B₂.card)
  rw [← hAcard] at hsqA
  rw [← hBcard] at hsqB
  have hθ := hFRO.nonneg
  calc |∑ i ∈ A, ∑ j ∈ B, colDot Φ i j|
    _ ≤ |∑ i ∈ A₁, ∑ j ∈ B₁, colDot Φ i j| + |∑ i ∈ A₁, ∑ j ∈ B₂, colDot Φ i j| +
          (|∑ i ∈ A₂, ∑ j ∈ B₁, colDot Φ i j| + |∑ i ∈ A₂, ∑ j ∈ B₂, colDot Φ i j|) := by
        rw [hsum]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ θ * Real.sqrt ((A₁.card : ℝ) * B₁.card) + θ * Real.sqrt ((A₁.card : ℝ) * B₂.card) +
          (θ * Real.sqrt ((A₂.card : ℝ) * B₁.card) + θ * Real.sqrt ((A₂.card : ℝ) * B₂.card)) := by
        exact add_le_add (add_le_add h11 h12) (add_le_add h21 h22)
    _ = θ * ((Real.sqrt A₁.card + Real.sqrt A₂.card) *
          (Real.sqrt B₁.card + Real.sqrt B₂.card)) := by
        simp only [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    _ ≤ θ * ((Real.sqrt 2 * Real.sqrt A.card) * (Real.sqrt 2 * Real.sqrt B.card)) := by
        refine mul_le_mul_of_nonneg_left ?_ hθ
        exact mul_le_mul hsqA hsqB (by positivity) (by positivity)
    _ = 2 * θ * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg A.card)]
        calc θ * ((Real.sqrt 2 * Real.sqrt A.card) * (Real.sqrt 2 * Real.sqrt B.card))
          _ = (Real.sqrt 2) ^ 2 * θ * (Real.sqrt A.card * Real.sqrt B.card) := by ring
          _ = 2 * θ * (Real.sqrt A.card * Real.sqrt B.card) := by rw [Real.sq_sqrt zero_le_two]

private lemma card_powersetCard_filter_mem_notMem {n : Type*} [DecidableEq n]
    (A : Finset n) {r : ℕ} (hr : 1 ≤ r) {i j : n} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((A.powersetCard r).filter fun R ↦ i ∈ R ∧ j ∉ R).card =
      Nat.choose (A.card - 2) (r - 1) := by
  have hj_er : j ∈ A.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hcard_er : ((A.erase i).erase j).card = A.card - 2 := by
    rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hi]; omega
  rw [← hcard_er, ← Finset.card_powersetCard (r - 1) ((A.erase i).erase j)]
  refine (Finset.card_bij (fun R' _ ↦ insert i R') ?_ ?_ ?_).symm
  · intro R' hR'
    rcases Finset.mem_powersetCard.mp hR' with ⟨hR'sub, hR'card⟩
    have hiR' : i ∉ R' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hR'sub h)).2).1 rfl
    have hjR' : j ∉ R' := fun h ↦ (Finset.mem_erase.mp (hR'sub h)).1 rfl
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.Subset.trans hR'sub
      (Finset.Subset.trans (Finset.erase_subset j (A.erase i)) (Finset.erase_subset i A))⟩, ?_⟩,
      Finset.mem_insert_self i R', fun h ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hiR', hR'card]; omega
    · rcases Finset.mem_insert.mp h with rfl | hmem
      · exact hij rfl
      · exact hjR' hmem
  · intro R₁ hR₁ R₂ hR₂ heq
    have h₁ : i ∉ R₁ := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR₁).1 h)).2).1 rfl
    have h₂ : i ∉ R₂ := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR₂).1 h)).2).1 rfl
    have h' := congrArg (fun S ↦ S.erase i) heq
    simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using h'
  · intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRpow, hiR, hjR⟩
    rcases Finset.mem_powersetCard.mp hRpow with ⟨hRA, hRcard⟩
    refine ⟨R.erase i, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩,
      Finset.insert_erase hiR⟩
    · rcases Finset.mem_erase.mp hx with ⟨hxi, hxR⟩
      exact Finset.mem_erase.mpr ⟨fun hxj ↦ hjR (hxj ▸ hxR),
        Finset.mem_erase.mpr ⟨hxi, hRA hxR⟩⟩
    · rw [Finset.card_erase_of_mem hiR, hRcard]

private lemma sum_powersetCard_sdiff_eq {m n : Type*} [Fintype m] [DecidableEq n]
    (Φ : Matrix m n ℝ) (A : Finset n) {r : ℕ} (hr : 1 ≤ r) :
    ∑ R ∈ A.powersetCard r, ∑ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j =
      (Nat.choose (A.card - 2) (r - 1) : ℝ) * ∑ i ∈ A, ∑ j ∈ A.erase i, colDot Φ i j := by
  have hrewrite : ∀ R ∈ A.powersetCard r,
      ∑ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j =
        ∑ i ∈ A, ∑ j ∈ A.erase i, (if i ∈ R ∧ j ∉ R then colDot Φ i j else 0) := by
    intro R hR
    have hRA : R ⊆ A := (Finset.mem_powersetCard.mp hR).1
    have h1 : ∀ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j =
        ∑ j ∈ A.erase i, (if i ∈ R ∧ j ∉ R then colDot Φ i j else 0) := by
      intro i hiR
      have hsub : A \ R ⊆ A.erase i := fun j hj ↦ by
        rcases Finset.mem_sdiff.mp hj with ⟨hjA, hjR⟩
        exact Finset.mem_erase.mpr ⟨fun hji ↦ hjR (hji ▸ hiR), hjA⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
        simp [hiR, hjR]
      · intro j hj_er hj_sd
        have hjA : j ∈ A := (Finset.mem_erase.mp hj_er).2
        have hjR : j ∈ R := by
          by_contra hnot
          exact hj_sd (Finset.mem_sdiff.mpr ⟨hjA, hnot⟩)
        simp [hjR]
    rw [← Finset.sum_subset hRA]
    · exact Finset.sum_congr rfl h1
    · intro i _ hiR
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hiR]
  rw [Finset.sum_congr rfl hrewrite]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := A.powersetCard r)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
  have hjA : j ∈ A := Finset.mem_of_mem_erase hj
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [card_powersetCard_filter_mem_notMem A hr hi hjA hij]

private lemma binomial_double_step {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    r * (m - r) * Nat.choose m r = m * (m - 1) * Nat.choose (m - 2) (r - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have h1 : (a + 2) * Nat.choose (a + 1) b = Nat.choose (a + 2) (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq (a + 1) b
  have h2 : Nat.choose (a + 1) (b + 1) * (b + 1) = Nat.choose (a + 1) b * (a + 1 - b) :=
    Nat.choose_succ_right_eq (a + 1) b
  have h3 : (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq a b
  have h4 : (a + 2 - (b + 1)) * Nat.choose (a + 1) b = (a + 1) * Nat.choose a b := by
    rw [show a + 2 - (b + 1) = a + 1 - b by omega, mul_comm, ← h2, ← h3]
  calc (b + 1) * (a + 2 - (b + 1)) * Nat.choose (a + 2) (b + 1)
    _ = (a + 2 - (b + 1)) * (Nat.choose (a + 2) (b + 1) * (b + 1)) := by ring
    _ = (a + 2 - (b + 1)) * ((a + 2) * Nat.choose (a + 1) b) := by rw [← h1]
    _ = (a + 2) * ((a + 2 - (b + 1)) * Nat.choose (a + 1) b) := by ring
    _ = (a + 2) * ((a + 1) * Nat.choose a b) := by rw [h4]
    _ = (a + 2) * (a + 2 - 1) * Nat.choose (a + 2 - 2) (b + 1 - 1) := by simp [mul_assoc]

private lemma abs_sum_erase_colDot_le {m n : Type*} [Fintype m] [DecidableEq n]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (hFRO : Φ.IsFlatRestrictedOrthogonal K θ)
    {A : Finset n} (hA : A.card ≤ 2 * K) :
    |∑ i ∈ A, ∑ j ∈ A.erase i, colDot Φ i j| ≤ 2 * (A.card : ℝ) * θ := by
  have hθ := hFRO.nonneg
  by_cases hm1 : A.card ≤ 1
  · have hzero : ∑ i ∈ A, ∑ j ∈ A.erase i, colDot Φ i j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have her : A.erase i = ∅ := Finset.card_eq_zero.mp (by
          rw [Finset.card_erase_of_mem hi]; omega)
        simp [her]
    rw [hzero, abs_zero]
    positivity
  have hm2 : 2 ≤ A.card := Nat.lt_of_not_ge hm1
  set r : ℕ := A.card / 2
  have hr1 : 1 ≤ r := by omega
  have hrK : r ≤ K := by omega
  have hmr1 : 1 ≤ A.card - r := by omega
  have hmrK : A.card - r ≤ K := by omega
  have hrm_le : r - 1 ≤ A.card - 2 := by omega
  have hT_eq := sum_powersetCard_sdiff_eq Φ A hr1
  have hbd_each : ∀ R ∈ A.powersetCard r,
      |∑ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j| ≤ θ * Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
    intro R hR
    rcases Finset.mem_powersetCard.mp hR with ⟨hRA, hRcard⟩
    have hcard_diff : (A \ R).card = A.card - r := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRA, hRcard]
    have hdisj : Disjoint R (A \ R) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx
    have h := (isFlatRestrictedOrthogonal_iff_sum_col_dotProduct.mp hFRO).2
      R (A \ R) hdisj (hRcard.le.trans hrK) (hcard_diff.le.trans hmrK)
    simpa [colDot, hRcard, hcard_diff] using h
  have hT_le : |∑ R ∈ A.powersetCard r, ∑ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j| ≤
      (Nat.choose A.card r : ℝ) * θ * Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
    calc |∑ R ∈ A.powersetCard r, ∑ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j|
      _ ≤ ∑ R ∈ A.powersetCard r, |∑ i ∈ R, ∑ j ∈ A \ R, colDot Φ i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _R ∈ A.powersetCard r, θ * Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) :=
          Finset.sum_le_sum hbd_each
      _ = (Nat.choose A.card r : ℝ) * θ * Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
          simp [Finset.card_powersetCard, mul_assoc]
  rw [hT_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hT_le
  set Sabs := |∑ i ∈ A, ∑ j ∈ A.erase i, colDot Φ i j|
  have hchoose_pos : (0 : ℝ) < (Nat.choose (A.card - 2) (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrm_le)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmr_pos : (0 : ℝ) < ((A.card - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : (0 : ℝ) < (r : ℝ) * ((A.card - r : ℕ) : ℝ) := mul_pos hr_pos hmr_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr hprod_pos
  have hbin : ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) * (Nat.choose A.card r : ℝ) =
      (A.card : ℝ) * ((A.card : ℝ) - 1) * (Nat.choose (A.card - 2) (r - 1) : ℝ) := by
    have hbR : ((r * (A.card - r) * Nat.choose A.card r : ℕ) : ℝ) =
        ((A.card * (A.card - 1) * Nat.choose (A.card - 2) (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast binomial_double_step hm2 hr1
    push_cast [Nat.cast_sub (by omega : 1 ≤ A.card)] at hbR
    exact hbR
  have hstep1 :
      (r : ℝ) * ((A.card - r : ℕ) : ℝ) * (Nat.choose (A.card - 2) (r - 1) : ℝ) * Sabs ≤
        (A.card : ℝ) * ((A.card : ℝ) - 1) * (Nat.choose (A.card - 2) (r - 1) : ℝ) * θ *
          Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
    have hm1 := mul_le_mul_of_nonneg_left hT_le hprod_pos.le
    calc (r : ℝ) * ((A.card - r : ℕ) : ℝ) * (Nat.choose (A.card - 2) (r - 1) : ℝ) * Sabs
      _ = (r : ℝ) * ((A.card - r : ℕ) : ℝ) *
            ((Nat.choose (A.card - 2) (r - 1) : ℝ) * Sabs) := by ring
      _ ≤ (r : ℝ) * ((A.card - r : ℕ) : ℝ) *
            ((Nat.choose A.card r : ℝ) * θ *
              Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ))) := hm1
      _ = ((r : ℝ) * ((A.card - r : ℕ) : ℝ) * (Nat.choose A.card r : ℝ)) * θ *
            Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by ring
      _ = (A.card : ℝ) * ((A.card : ℝ) - 1) * (Nat.choose (A.card - 2) (r - 1) : ℝ) * θ *
            Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by rw [hbin]
  have hstep2 :
      (r : ℝ) * ((A.card - r : ℕ) : ℝ) * Sabs ≤
        (A.card : ℝ) * ((A.card : ℝ) - 1) * θ *
          Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ hchoose_pos
    calc (r : ℝ) * ((A.card - r : ℕ) : ℝ) * Sabs * (Nat.choose (A.card - 2) (r - 1) : ℝ)
      _ = (r : ℝ) * ((A.card - r : ℕ) : ℝ) * (Nat.choose (A.card - 2) (r - 1) : ℝ) * Sabs := by ring
      _ ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) * (Nat.choose (A.card - 2) (r - 1) : ℝ) * θ *
            Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := hstep1
      _ = (A.card : ℝ) * ((A.card : ℝ) - 1) * θ *
            Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) *
            (Nat.choose (A.card - 2) (r - 1) : ℝ) := by ring
  have hstep3 :
      Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) * Sabs ≤
        (A.card : ℝ) * ((A.card : ℝ) - 1) * θ := by
    refine le_of_mul_le_mul_right ?_ hsqrt_pos
    calc Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) * Sabs *
          Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ))
      _ = (Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ))) ^ 2 * Sabs := by ring
      _ = (r : ℝ) * ((A.card - r : ℕ) : ℝ) * Sabs := by rw [Real.sq_sqrt hprod_pos.le]
      _ ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) * θ *
            Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := hstep2
  have hreal_sq : ((A.card : ℝ) - 1) ^ 2 ≤ 4 * ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
    rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hrn : r = k := by simp only [r]; omega
      have hmrn : A.card - r = k := by omega
      have hmr_r : ((A.card - r : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hmrn
      have hr_r : (r : ℝ) = (k : ℝ) := by exact_mod_cast hrn
      have hm_r : (A.card : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : A.card = 2 * k)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hr_r, hmr_r, hm_r]; nlinarith
    · have hrn : r = k := by simp only [r]; omega
      have hmrn : A.card - r = k + 1 := by omega
      have hmr_r : ((A.card - r : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hmrn
      have hr_r : (r : ℝ) = (k : ℝ) := by exact_mod_cast hrn
      have hm_r : (A.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hr_r, hmr_r, hm_r]; nlinarith
  have hm_sub_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hm2
    linarith
  have hsqrt_lb : (A.card : ℝ) - 1 ≤
      2 * Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) := by
    refine (sq_le_sq₀ hm_sub_pos.le (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hprod_pos.le]
    linarith
  have hstep4 : ((A.card : ℝ) - 1) * Sabs ≤ 2 * (A.card : ℝ) * ((A.card : ℝ) - 1) * θ := by
    calc ((A.card : ℝ) - 1) * Sabs
      _ ≤ (2 * Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ))) * Sabs :=
          mul_le_mul_of_nonneg_right hsqrt_lb (abs_nonneg _)
      _ = 2 * (Real.sqrt ((r : ℝ) * ((A.card - r : ℕ) : ℝ)) * Sabs) := by ring
      _ ≤ 2 * ((A.card : ℝ) * ((A.card : ℝ) - 1) * θ) :=
          mul_le_mul_of_nonneg_left hstep3 zero_le_two
      _ = 2 * (A.card : ℝ) * ((A.card : ℝ) - 1) * θ := by ring
  refine le_of_mul_le_mul_left ?_ hm_sub_pos
  linarith

private lemma abs_sum_offDiag_colDot_le {m n : Type*} [Fintype m] [DecidableEq n]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (hFRO : Φ.IsFlatRestrictedOrthogonal K θ)
    {A B : Finset n} (hA : A.card ≤ 2 * K) (hB : B.card ≤ 2 * K) :
    |∑ i ∈ A, ∑ j ∈ B, if i = j then 0 else colDot Φ i j| ≤
      4 * θ * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  let C : Finset n := A ∩ B
  let A' : Finset n := A \ B
  let B' : Finset n := B \ A
  have hCA' : Disjoint C A' := Finset.disjoint_left.mpr fun x hxC hxA' ↦
    (Finset.mem_sdiff.mp hxA').2 (Finset.mem_inter.mp hxC).2
  have hCB' : Disjoint C B' := Finset.disjoint_left.mpr fun x hxC hxB' ↦
    (Finset.mem_sdiff.mp hxB').2 (Finset.mem_inter.mp hxC).1
  have hA'B' : Disjoint A' B' := Finset.disjoint_left.mpr fun x hxA' hxB' ↦
    (Finset.mem_sdiff.mp hxB').2 (Finset.mem_sdiff.mp hxA').1
  have hAun : C ∪ A' = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, C, A']; tauto
  have hBun : C ∪ B' = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, C, B']; tauto
  have hC_card : C.card ≤ 2 * K := (Finset.card_le_card Finset.inter_subset_left).trans hA
  have hA'_card : A'.card ≤ 2 * K := (Finset.card_le_card Finset.sdiff_subset).trans hA
  have hB'_card : B'.card ≤ 2 * K := (Finset.card_le_card Finset.sdiff_subset).trans hB
  have hsum_disj : ∀ {X Y : Finset n}, Disjoint X Y →
      (∑ i ∈ X, ∑ j ∈ Y, if i = j then 0 else colDot Φ i j) =
        ∑ i ∈ X, ∑ j ∈ Y, colDot Φ i j := fun {X Y} hXY ↦
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hXY hi (h ▸ hj)
      simp [hij]
  have hsplit : (∑ i ∈ A, ∑ j ∈ B, if i = j then 0 else colDot Φ i j) =
      (∑ i ∈ C, ∑ j ∈ C.erase i, colDot Φ i j) +
        (∑ i ∈ C, ∑ j ∈ B', colDot Φ i j) +
        ((∑ i ∈ A', ∑ j ∈ C, colDot Φ i j) +
          (∑ i ∈ A', ∑ j ∈ B', colDot Φ i j)) := by
    rw [← hAun, ← hBun, Finset.sum_union hCA']
    simp_rw [Finset.sum_union hCB']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_erase_eq_sum_ite,
      hsum_disj hCB', hsum_disj hCA'.symm, hsum_disj hA'B']
  have hCC := abs_sum_erase_colDot_le hFRO hC_card
  have hCB'_bd := abs_sum_colDot_disjoint_two_mul_le hFRO hCB' hC_card hB'_card
  have hA'C_bd := abs_sum_colDot_disjoint_two_mul_le hFRO hCA'.symm hA'_card hC_card
  have hA'B'_bd := abs_sum_colDot_disjoint_two_mul_le hFRO hA'B' hA'_card hB'_card
  have hAcard : (A.card : ℝ) = (C.card : ℝ) + (A'.card : ℝ) := by
    exact_mod_cast (hAun ▸ Finset.card_union_of_disjoint hCA')
  have hBcard : (B.card : ℝ) = (C.card : ℝ) + (B'.card : ℝ) := by
    exact_mod_cast (hBun ▸ Finset.card_union_of_disjoint hCB')
  have hsqA := sqrt_add_sqrt_le (Nat.cast_nonneg C.card) (Nat.cast_nonneg A'.card)
  have hsqB := sqrt_add_sqrt_le (Nat.cast_nonneg C.card) (Nat.cast_nonneg B'.card)
  rw [← hAcard] at hsqA
  rw [← hBcard] at hsqB
  have hθ := hFRO.nonneg
  calc |∑ i ∈ A, ∑ j ∈ B, if i = j then 0 else colDot Φ i j|
    _ ≤ |∑ i ∈ C, ∑ j ∈ C.erase i, colDot Φ i j| + |∑ i ∈ C, ∑ j ∈ B', colDot Φ i j| +
          (|∑ i ∈ A', ∑ j ∈ C, colDot Φ i j| + |∑ i ∈ A', ∑ j ∈ B', colDot Φ i j|) := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ 2 * (C.card : ℝ) * θ + 2 * θ * Real.sqrt ((C.card : ℝ) * B'.card) +
          (2 * θ * Real.sqrt ((A'.card : ℝ) * C.card) +
            2 * θ * Real.sqrt ((A'.card : ℝ) * B'.card)) :=
        add_le_add (add_le_add hCC hCB'_bd) (add_le_add hA'C_bd hA'B'_bd)
    _ = 2 * θ * ((Real.sqrt C.card + Real.sqrt A'.card) *
          (Real.sqrt C.card + Real.sqrt B'.card)) := by
        simp only [Real.sqrt_mul (Nat.cast_nonneg _)]
        nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg C.card)]
        ring
    _ ≤ 2 * θ * ((Real.sqrt 2 * Real.sqrt A.card) * (Real.sqrt 2 * Real.sqrt B.card)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hsqA hsqB (by positivity) (by positivity)
    _ = 4 * θ * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg A.card)]
        calc 2 * θ * ((Real.sqrt 2 * Real.sqrt A.card) * (Real.sqrt 2 * Real.sqrt B.card))
          _ = 2 * (Real.sqrt 2) ^ 2 * θ * (Real.sqrt A.card * Real.sqrt B.card) := by ring
          _ = 4 * θ * (Real.sqrt A.card * Real.sqrt B.card) := by
              rw [Real.sq_sqrt zero_le_two]; ring

private lemma nat_eq_sum_testBit : ∀ k m : ℕ, m < 2 ^ k →
    m = ∑ b ∈ Finset.range k, if m.testBit b then 2 ^ b else 0
  | 0, m, hm => by simp at hm; simp [hm]
  | k + 1, m, hm => by
      rw [Finset.sum_range_succ']
      have hdiv : m / 2 < 2 ^ k := by
        rw [pow_succ'] at hm; exact Nat.div_lt_of_lt_mul hm
      have ih := nat_eq_sum_testBit k (m / 2) hdiv
      have hbitS : ∀ b : ℕ, m.testBit (b + 1) = (m / 2).testBit b := fun b ↦ by
        rw [Nat.testBit, Nat.add_comm b 1, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow m 1,
          pow_one]
        rfl
      have hbit0 : (if m.testBit 0 then 2 ^ 0 else 0) = m % 2 := by
        simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two, pow_zero]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1 <;> [simp [hm0]; simp [hm1]]
      simp_rw [hbitS, pow_succ']
      have hmul : (∑ b ∈ Finset.range k, if (m / 2).testBit b then 2 * 2 ^ b else 0) =
          2 * ∑ b ∈ Finset.range k, if (m / 2).testBit b then 2 ^ b else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      rw [hmul, ← ih, hbit0]
      omega

private noncomputable def quantize (L : ℕ) {n : Type*} (w : n → ℝ) (i : n) : ℝ :=
  (Nat.floor ((2 : ℝ) ^ L * w i) : ℝ) / (2 : ℝ) ^ L

private lemma quantize_nonneg (L : ℕ) {n : Type*} (w : n → ℝ) (i : n) :
    0 ≤ quantize L w i :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

private lemma quantize_le (L : ℕ) {n : Type*} {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : n) :
    quantize L w i ≤ w i := by
  rw [quantize, div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (mul_nonneg (hw i) (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) L))

private lemma sub_quantize_lt (L : ℕ) {n : Type*} (w : n → ℝ) (i : n) :
    w i - quantize L w i < 1 / (2 : ℝ) ^ L := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  rw [quantize, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2, mul_comm (w i)]
  linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ L * w i)]

private lemma quantize_eq_sum_testBit (L : ℕ) {n : Type*} {w : n → ℝ} (hw1 : ∀ i, w i ≤ 1)
    (i : n) :
    quantize L w i = ∑ b ∈ Finset.range (L + 1),
      if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then (2 : ℝ) ^ b / (2 : ℝ) ^ L else 0 := by
  have hle : Nat.floor ((2 : ℝ) ^ L * w i) ≤ 2 ^ L := by
    refine Nat.floor_le_of_le ?_
    calc (2 : ℝ) ^ L * w i ≤ (2 : ℝ) ^ L * 1 :=
        mul_le_mul_of_nonneg_left (hw1 i) (by positivity)
      _ = ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
  have hlt : Nat.floor ((2 : ℝ) ^ L * w i) < 2 ^ (L + 1) :=
    lt_of_le_of_lt hle (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self L))
  have hnat := nat_eq_sum_testBit (L + 1) (Nat.floor ((2 : ℝ) ^ L * w i)) hlt
  have hreal : (Nat.floor ((2 : ℝ) ^ L * w i) : ℝ) = ∑ b ∈ Finset.range (L + 1),
      if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then (2 : ℝ) ^ b else 0 := by
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hc
    simpa [apply_ite (Nat.cast (R := ℝ))] using hc
  rw [quantize, hreal, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp

private lemma sum_bit_coef_mul_sqrt_le {n : Type*} [Fintype n]
    (S : Finset n) (L : ℕ) {w : n → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hwS : ∀ i ∉ S, w i = 0) :
    ∑ b ∈ Finset.range (L + 1),
      ((2 : ℝ) ^ b / (2 : ℝ) ^ L) *
        Real.sqrt ((S.filter fun i ↦ (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b).card : ℝ) ≤
      Real.sqrt ((L : ℝ) + 1) * Real.sqrt (vecL2NormSq w) := by
  let c : ℕ → ℝ := fun b ↦ (2 : ℝ) ^ b / (2 : ℝ) ^ L
  let B : ℕ → Finset n := fun b ↦ S.filter fun i ↦ (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b
  have hc0 : ∀ b, 0 ≤ c b := fun b ↦ by positivity
  have hcs : (∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ)) ^ 2 ≤
      ((L : ℝ) + 1) * ∑ b ∈ Finset.range (L + 1), (c b) ^ 2 * ((B b).card : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L + 1))
      (fun _ ↦ (1 : ℝ)) (fun b ↦ c b * Real.sqrt ((B b).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    push_cast at h
    exact h
  have hswap : ∑ b ∈ Finset.range (L + 1), (c b) ^ 2 * ((B b).card : ℝ) =
      ∑ i ∈ S, ∑ b ∈ Finset.range (L + 1),
        (if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then c b else 0) ^ 2 := by
    have hcard : ∀ b, ((B b).card : ℝ) =
        ∑ i ∈ S, if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then (1 : ℝ) else 0 := by
      intro b
      have hc : (B b).card = ∑ i ∈ S, if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then 1 else 0 :=
        Finset.card_filter _ _
      exact_mod_cast hc
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbit : (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b = true
    · simp [hbit]
    · simp [hbit]
  have hsq_le : ∑ i ∈ S, ∑ b ∈ Finset.range (L + 1),
      (if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then c b else 0) ^ 2 ≤ vecL2NormSq w := by
    calc ∑ i ∈ S, ∑ b ∈ Finset.range (L + 1),
          (if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then c b else 0) ^ 2
      _ ≤ ∑ i ∈ S, (∑ b ∈ Finset.range (L + 1),
            if (Nat.floor ((2 : ℝ) ^ L * w i)).testBit b then c b else 0) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun b _ ↦ by
            split_ifs <;> [exact hc0 b; exact le_rfl]
      _ = ∑ i ∈ S, (quantize L w i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← quantize_eq_sum_testBit L hw1 i]
      _ ≤ ∑ i ∈ S, (w i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (quantize_nonneg L w i)
            (quantize_le L hw0 i) 2
      _ = vecL2NormSq w := by
          classical
          rw [vecL2NormSq_def]
          exact Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [hwS i hiS]
  have hcomb : (∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ)) ^ 2 ≤
      ((L : ℝ) + 1) * vecL2NormSq w :=
    hcs.trans (by rw [hswap]; exact mul_le_mul_of_nonneg_left hsq_le (by positivity))
  have hsqrt := Real.sqrt_le_sqrt hcomb
  rw [Real.sqrt_sq (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hc0 b) (Real.sqrt_nonneg _)),
    Real.sqrt_mul (by positivity)] at hsqrt
  exact hsqrt

private lemma abs_offDiagQuad_quantized_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (hFRO : Φ.IsFlatRestrictedOrthogonal K θ)
    {S : Finset n} (hS : S.card ≤ 2 * K) (L : ℕ) {w₁ w₂ : n → ℝ}
    (hw₁0 : ∀ i, 0 ≤ w₁ i) (hw₁1 : ∀ i, w₁ i ≤ 1) (hw₁S : ∀ i ∉ S, w₁ i = 0)
    (hw₂0 : ∀ i, 0 ≤ w₂ i) (hw₂1 : ∀ i, w₂ i ≤ 1) (hw₂S : ∀ i ∉ S, w₂ i = 0) :
    |offDiagQuad Φ S (quantize L w₁) (quantize L w₂)| ≤
      4 * ((L : ℝ) + 1) * θ * Real.sqrt (vecL2NormSq w₁ * vecL2NormSq w₂) := by
  let c : ℕ → ℝ := fun b ↦ (2 : ℝ) ^ b / (2 : ℝ) ^ L
  let A : ℕ → Finset n := fun a ↦ S.filter fun i ↦ (Nat.floor ((2 : ℝ) ^ L * w₁ i)).testBit a
  let B : ℕ → Finset n := fun b ↦ S.filter fun j ↦ (Nat.floor ((2 : ℝ) ^ L * w₂ j)).testBit b
  have hc0 : ∀ b, 0 ≤ c b := fun b ↦ by positivity
  have hexp : offDiagQuad Φ S (quantize L w₁) (quantize L w₂) =
      ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
        c a * c b * ∑ i ∈ A a, ∑ j ∈ B b, if i = j then 0 else colDot Φ i j := by
    rw [offDiagQuad]
    have hpt : ∀ i ∈ S, ∀ j ∈ S,
        (if i = j then (0 : ℝ) else quantize L w₁ i * quantize L w₂ j * colDot Φ i j) =
          ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
            c a * c b * (if i ∈ A a ∧ j ∈ B b then
              (if i = j then 0 else colDot Φ i j) else 0) := by
      intro i hi j hj
      rw [quantize_eq_sum_testBit L hw₁1 i, quantize_eq_sum_testBit L hw₂1 j]
      split_ifs with hij
      · simp
      · calc (∑ a ∈ Finset.range (L + 1),
              if (Nat.floor ((2 : ℝ) ^ L * w₁ i)).testBit a then c a else 0) *
            (∑ b ∈ Finset.range (L + 1),
              if (Nat.floor ((2 : ℝ) ^ L * w₂ j)).testBit b then c b else 0) * colDot Φ i j
          _ = (∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
                (if (Nat.floor ((2 : ℝ) ^ L * w₁ i)).testBit a then c a else 0) *
                  (if (Nat.floor ((2 : ℝ) ^ L * w₂ j)).testBit b then c b else 0)) *
                colDot Φ i j := by
              rw [Finset.sum_mul]
              congr 1
              exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
          _ = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
                (if (Nat.floor ((2 : ℝ) ^ L * w₁ i)).testBit a then c a else 0) *
                  (if (Nat.floor ((2 : ℝ) ^ L * w₂ j)).testBit b then c b else 0) *
                  colDot Φ i j := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul _ _ _
          _ = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
                c a * c b * (if i ∈ A a ∧ j ∈ B b then colDot Φ i j else 0) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases ha : (Nat.floor ((2 : ℝ) ^ L * w₁ i)).testBit a = true <;>
                by_cases hb : (Nat.floor ((2 : ℝ) ^ L * w₂ j)).testBit b = true <;>
                simp [A, B, hi, hj, ha, hb]
    calc ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else quantize L w₁ i * quantize L w₂ j * colDot Φ i j)
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
            c a * c b * (if i ∈ A a ∧ j ∈ B b then
              (if i = j then 0 else colDot Φ i j) else 0) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hpt i hi j hj
      _ = ∑ i ∈ S, ∑ a ∈ Finset.range (L + 1), ∑ j ∈ S, ∑ b ∈ Finset.range (L + 1),
            c a * c b * (if i ∈ A a ∧ j ∈ B b then
              (if i = j then 0 else colDot Φ i j) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a ∈ Finset.range (L + 1), ∑ i ∈ S, ∑ j ∈ S, ∑ b ∈ Finset.range (L + 1),
            c a * c b * (if i ∈ A a ∧ j ∈ B b then
              (if i = j then 0 else colDot Φ i j) else 0) := Finset.sum_comm
      _ = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
            c a * c b * ∑ i ∈ S, ∑ j ∈ S,
              if i ∈ A a ∧ j ∈ B b then (if i = j then 0 else colDot Φ i j) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          calc ∑ i ∈ S, ∑ j ∈ S, ∑ b ∈ Finset.range (L + 1),
                c a * c b * (if i ∈ A a ∧ j ∈ B b then
                  (if i = j then 0 else colDot Φ i j) else 0)
            _ = ∑ i ∈ S, ∑ b ∈ Finset.range (L + 1), ∑ j ∈ S,
                  c a * c b * (if i ∈ A a ∧ j ∈ B b then
                    (if i = j then 0 else colDot Φ i j) else 0) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ b ∈ Finset.range (L + 1), ∑ i ∈ S, ∑ j ∈ S,
                  c a * c b * (if i ∈ A a ∧ j ∈ B b then
                    (if i = j then 0 else colDot Φ i j) else 0) := Finset.sum_comm
            _ = ∑ b ∈ Finset.range (L + 1), c a * c b * ∑ i ∈ S, ∑ j ∈ S,
                  if i ∈ A a ∧ j ∈ B b then (if i = j then 0 else colDot Φ i j) else 0 := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
            c a * c b * ∑ i ∈ A a, ∑ j ∈ B b, if i = j then 0 else colDot Φ i j := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          have hsubA : A a ⊆ S := Finset.filter_subset _ _
          have hsubB : B b ⊆ S := Finset.filter_subset _ _
          rw [← Finset.sum_subset hsubA]
          · refine Finset.sum_congr rfl fun i hiA ↦ ?_
            rw [← Finset.sum_subset hsubB]
            · exact Finset.sum_congr rfl fun j hjB ↦ by simp [hiA, hjB]
            · intro j _ hjB
              simp [hjB]
          · intro i _ hiA
            exact Finset.sum_eq_zero fun j _ ↦ by simp [hiA]
  have hθ := hFRO.nonneg
  have hbd_ab : ∀ a ∈ Finset.range (L + 1), ∀ b ∈ Finset.range (L + 1),
      |c a * c b * ∑ i ∈ A a, ∑ j ∈ B b, if i = j then 0 else colDot Φ i j| ≤
        4 * θ * (c a * Real.sqrt ((A a).card : ℝ)) * (c b * Real.sqrt ((B b).card : ℝ)) := by
    intro a _ b _
    have hA_card : (A a).card ≤ 2 * K := (Finset.card_filter_le _ _).trans hS
    have hB_card : (B b).card ≤ 2 * K := (Finset.card_filter_le _ _).trans hS
    have h := abs_sum_offDiag_colDot_le hFRO hA_card hB_card
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hc0 a) (hc0 b))]
    calc c a * c b * |∑ i ∈ A a, ∑ j ∈ B b, if i = j then 0 else colDot Φ i j|
      _ ≤ c a * c b * (4 * θ * Real.sqrt (((A a).card : ℝ) * (B b).card)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (hc0 a) (hc0 b))
      _ = 4 * θ * (c a * Real.sqrt ((A a).card : ℝ)) * (c b * Real.sqrt ((B b).card : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  have hsum1 := sum_bit_coef_mul_sqrt_le S L hw₁0 hw₁1 hw₁S
  have hsum2 := sum_bit_coef_mul_sqrt_le S L hw₂0 hw₂1 hw₂S
  have hfac : ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
        4 * θ * (c a * Real.sqrt ((A a).card : ℝ)) * (c b * Real.sqrt ((B b).card : ℝ)) =
      4 * θ * (∑ a ∈ Finset.range (L + 1), c a * Real.sqrt ((A a).card : ℝ)) *
        (∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ)) := by
    calc ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
          4 * θ * (c a * Real.sqrt ((A a).card : ℝ)) * (c b * Real.sqrt ((B b).card : ℝ))
      _ = ∑ a ∈ Finset.range (L + 1),
            (4 * θ * (c a * Real.sqrt ((A a).card : ℝ))) *
              ∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ) :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ a ∈ Finset.range (L + 1), 4 * θ * (c a * Real.sqrt ((A a).card : ℝ))) *
            ∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = 4 * θ * (∑ a ∈ Finset.range (L + 1), c a * Real.sqrt ((A a).card : ℝ)) *
            ∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ) := by
          rw [← Finset.mul_sum]
  calc |offDiagQuad Φ S (quantize L w₁) (quantize L w₂)|
    _ ≤ ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
          |c a * c b * ∑ i ∈ A a, ∑ j ∈ B b, if i = j then 0 else colDot Φ i j| := by
        rw [hexp]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
          4 * θ * (c a * Real.sqrt ((A a).card : ℝ)) * (c b * Real.sqrt ((B b).card : ℝ)) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hbd_ab a ha b hb
    _ = 4 * θ * (∑ a ∈ Finset.range (L + 1), c a * Real.sqrt ((A a).card : ℝ)) *
          (∑ b ∈ Finset.range (L + 1), c b * Real.sqrt ((B b).card : ℝ)) := hfac
    _ ≤ 4 * θ * (Real.sqrt ((L : ℝ) + 1) * Real.sqrt (vecL2NormSq w₁)) *
          (Real.sqrt ((L : ℝ) + 1) * Real.sqrt (vecL2NormSq w₂)) := by
        refine mul_le_mul ?_ hsum2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ = 4 * ((L : ℝ) + 1) * θ * Real.sqrt (vecL2NormSq w₁ * vecL2NormSq w₂) := by
        rw [Real.sqrt_mul (vecL2NormSq_nonneg w₁)]
        calc 4 * θ * (Real.sqrt ((L : ℝ) + 1) * Real.sqrt (vecL2NormSq w₁)) *
              (Real.sqrt ((L : ℝ) + 1) * Real.sqrt (vecL2NormSq w₂))
          _ = 4 * (Real.sqrt ((L : ℝ) + 1)) ^ 2 * θ *
                (Real.sqrt (vecL2NormSq w₁) * Real.sqrt (vecL2NormSq w₂)) := by ring
          _ = 4 * ((L : ℝ) + 1) * θ *
                (Real.sqrt (vecL2NormSq w₁) * Real.sqrt (vecL2NormSq w₂)) := by
              rw [Real.sq_sqrt (by positivity)]

private lemma abs_offDiagQuad_sub_quantized_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (hK : 2 ≤ K)
    (hFRO : Φ.IsFlatRestrictedOrthogonal K θ) {S : Finset n} (hS : S.card ≤ 2 * K)
    {u : n → ℝ} (hu_norm : vecL2NormSq u = 1) :
    let L := 2 * Nat.clog 2 K
    let uPos : n → ℝ := fun i ↦ if 0 < u i then u i else 0
    let uNeg : n → ℝ := fun i ↦ if u i < 0 then -u i else 0
    let q : n → ℝ := quantize L uPos - quantize L uNeg
    |offDiagQuad Φ S u u - offDiagQuad Φ S q q| ≤ 4 * θ := by
  intro L uPos uNeg q
  have hθ := hFRO.nonneg
  have huPos0 : ∀ i, 0 ≤ uPos i := fun i ↦ by dsimp [uPos]; split_ifs <;> linarith
  have huNeg0 : ∀ i, 0 ≤ uNeg i := fun i ↦ by dsimp [uNeg]; split_ifs <;> linarith
  have hdiff_le : ∀ i, |u i - q i| ≤ 1 / (2 : ℝ) ^ L := fun i ↦ by
    dsimp [q, Pi.sub_apply]
    by_cases hpos : 0 < u i
    · have hneg : ¬ u i < 0 := by linarith
      have huP : uPos i = u i := by simp [uPos, hpos]
      have huN : uNeg i = 0 := by simp [uNeg, hneg]
      have hqN : quantize L uNeg i = 0 := by simp [quantize, huN]
      have hnonneg : 0 ≤ u i - quantize L uPos i :=
        sub_nonneg.mpr (by rw [← huP]; exact quantize_le L huPos0 i)
      rw [hqN, sub_zero, abs_of_nonneg hnonneg, ← huP]
      exact (sub_quantize_lt L uPos i).le
    · by_cases hneg : u i < 0
      · have huP : uPos i = 0 := by simp [uPos, hpos]
        have huN : uNeg i = -u i := by simp [uNeg, hneg]
        have hqP : quantize L uPos i = 0 := by simp [quantize, huP]
        rw [hqP, zero_sub, sub_neg_eq_add, show u i + quantize L uNeg i =
            -(uNeg i - quantize L uNeg i) by rw [huN]; ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr (quantize_le L huNeg0 i))]
        exact (sub_quantize_lt L uNeg i).le
      · have hu0 : u i = 0 := by linarith
        have huP : uPos i = 0 := by simp [uPos, hu0]
        have huN : uNeg i = 0 := by simp [uNeg, hu0]
        simp [quantize, hu0, huP, huN]
  have hq_le : ∀ i, |q i| ≤ |u i| := fun i ↦ by
    dsimp [q, Pi.sub_apply]
    by_cases hpos : 0 < u i
    · have huP : uPos i = u i := by simp [uPos, hpos]
      have huN : uNeg i = 0 := by simp [uNeg, show ¬ u i < 0 by linarith]
      have hqN : quantize L uNeg i = 0 := by simp [quantize, huN]
      rw [hqN, sub_zero, abs_of_nonneg (quantize_nonneg L uPos i), abs_of_pos hpos, ← huP]
      exact quantize_le L huPos0 i
    · by_cases hneg : u i < 0
      · have huP : uPos i = 0 := by simp [uPos, hpos]
        have huN : uNeg i = -u i := by simp [uNeg, hneg]
        have hqP : quantize L uPos i = 0 := by simp [quantize, huP]
        rw [hqP, zero_sub, abs_neg, abs_of_nonneg (quantize_nonneg L uNeg i),
          abs_of_neg hneg, ← huN]
        exact quantize_le L huNeg0 i
      · have hu0 : u i = 0 := by linarith
        have huP : uPos i = 0 := by simp [uPos, hu0]
        have huN : uNeg i = 0 := by simp [uNeg, hu0]
        simp [quantize, hu0, huP, huN]
  have hpt : ∀ i ∈ S, ∀ j ∈ S,
      |(if i = j then (0 : ℝ) else u i * u j * colDot Φ i j) -
          (if i = j then 0 else q i * q j * colDot Φ i j)| ≤
        θ * ((1 / (2 : ℝ) ^ L) * |u j| + |u i| * (1 / (2 : ℝ) ^ L)) := by
    intro i _ j _
    by_cases hij : i = j
    · simp only [hij, ite_true, sub_self, abs_zero]; positivity
    · simp only [hij, ite_false]
      rw [show u i * u j * colDot Φ i j - q i * q j * colDot Φ i j =
          ((u i - q i) * u j + q i * (u j - q j)) * colDot Φ i j by ring, abs_mul]
      have hcd := abs_colDot_le_of_ne (by omega) hFRO hij
      have htri : |(u i - q i) * u j + q i * (u j - q j)| ≤
          (1 / (2 : ℝ) ^ L) * |u j| + |u i| * (1 / (2 : ℝ) ^ L) := by
        calc |(u i - q i) * u j + q i * (u j - q j)|
          _ ≤ |(u i - q i) * u j| + |q i * (u j - q j)| := abs_add_le _ _
          _ = |u i - q i| * |u j| + |q i| * |u j - q j| := by rw [abs_mul, abs_mul]
          _ ≤ (1 / (2 : ℝ) ^ L) * |u j| + |u i| * (1 / (2 : ℝ) ^ L) :=
              add_le_add (mul_le_mul_of_nonneg_right (hdiff_le i) (abs_nonneg _))
                (mul_le_mul (hq_le i) (hdiff_le j) (abs_nonneg _) (abs_nonneg _))
      rw [mul_comm θ]
      exact mul_le_mul htri hcd (abs_nonneg _) (by positivity)
  have hsum_bd : |offDiagQuad Φ S u u - offDiagQuad Φ S q q| ≤
      2 * θ * ((S.card : ℝ) / (2 : ℝ) ^ L) * vecL1NormOn S u := by
    have hdiff_eq : offDiagQuad Φ S u u - offDiagQuad Φ S q q =
        ∑ i ∈ S, ∑ j ∈ S, ((if i = j then 0 else u i * u j * colDot Φ i j) -
          (if i = j then 0 else q i * q j * colDot Φ i j)) := by
      simp only [offDiagQuad, Finset.sum_sub_distrib]
    calc |offDiagQuad Φ S u u - offDiagQuad Φ S q q|
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, |(if i = j then 0 else u i * u j * colDot Φ i j) -
            (if i = j then 0 else q i * q j * colDot Φ i j)| := by
          rw [hdiff_eq]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, θ * ((1 / (2 : ℝ) ^ L) * |u j| + |u i| * (1 / (2 : ℝ) ^ L)) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpt i hi j hj
      _ = 2 * θ * ((S.card : ℝ) / (2 : ℝ) ^ L) * vecL1NormOn S u := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, nsmul_eq_mul, vecL1NormOn_def]
          ring
  have hl1 : vecL1NormOn S u ≤ Real.sqrt (S.card : ℝ) := by
    have h := vecL1NormOn_le_sqrt_card_mul_vecL2Norm S u
    simpa [vecL2Norm_def, hu_norm] using h
  have hK_pow : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by
    have hclog : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide) K
    have hnat : K ^ 2 ≤ 2 ^ L := by
      calc K ^ 2 ≤ (2 ^ Nat.clog 2 K) ^ 2 := Nat.pow_le_pow_left hclog 2
        _ = 2 ^ (2 * Nat.clog 2 K) := by rw [← pow_mul, mul_comm]
    exact_mod_cast hnat
  have hS_real : (S.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hS
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hfac_le : ((S.card : ℝ) / (2 : ℝ) ^ L) * Real.sqrt (S.card : ℝ) ≤ 2 := by
    have h1 : (S.card : ℝ) / (2 : ℝ) ^ L ≤ 2 * (K : ℝ) / (K : ℝ) ^ 2 :=
      div_le_div₀ (by positivity) hS_real (by positivity) hK_pow
    have h2 : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (2 * (K : ℝ)) := Real.sqrt_le_sqrt hS_real
    have h3 : (2 * (K : ℝ) / (K : ℝ) ^ 2) * Real.sqrt (2 * (K : ℝ)) ≤ 2 := by
      refine (sq_le_sq₀ (by positivity) zero_le_two).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_eq : (2 * (K : ℝ) / (K : ℝ) ^ 2) ^ 2 * (2 * (K : ℝ)) = 8 / (K : ℝ) := by
        field_simp [hK_pos.ne']; ring
      rw [hsq_eq, div_le_iff₀ hK_pos]
      linarith
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans h3
  calc |offDiagQuad Φ S u u - offDiagQuad Φ S q q|
    _ ≤ 2 * θ * ((S.card : ℝ) / (2 : ℝ) ^ L) * vecL1NormOn S u := hsum_bd
    _ ≤ 2 * θ * (((S.card : ℝ) / (2 : ℝ) ^ L) * Real.sqrt (S.card : ℝ)) := by
        rw [mul_assoc (2 * θ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl1 (by positivity)) (by positivity)
    _ ≤ 2 * θ * 2 := mul_le_mul_of_nonneg_left hfac_le (by positivity)
    _ = 4 * θ := by ring

private lemma flat_orthog_const_le {K : ℕ} (hK : 2 ≤ K) :
    16 * (Nat.clog 2 K : ℝ) + 12 ≤ 150 * Real.log K := by
  set c : ℕ := Nat.clog 2 K
  have hc1 : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
  have hpow : 2 ^ (c - 1) < K := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ (c - 1) < (K : ℝ) := by exact_mod_cast hpow
  have hlog_lt : ((c - 1 : ℕ) : ℝ) * Real.log 2 < Real.log K := by
    have h := Real.log_lt_log (by positivity) hpow_r
    rwa [Real.log_pow] at h
  have hlog_sub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  rw [hlog_sub] at hlog_lt
  have hK_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog2_le : Real.log 2 ≤ Real.log K := Real.log_le_log zero_lt_two hK_r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_mul : (c : ℝ) * Real.log 2 ≤ 2 * Real.log K := by linarith
  have h44 : (16 * (c : ℝ) + 12) * Real.log 2 ≤ 44 * Real.log K := by linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogK_nonneg : 0 ≤ Real.log K := hlog2_pos.le.trans hlog2_le
  have h150 : 44 * Real.log K ≤ (150 * Real.log K) * Real.log 2 := by
    have h69 : (44 : ℝ) ≤ 150 * Real.log 2 := by linarith
    calc 44 * Real.log K ≤ (150 * Real.log 2) * Real.log K :=
        mul_le_mul_of_nonneg_right h69 hlogK_nonneg
      _ = (150 * Real.log K) * Real.log 2 := by ring
  exact le_of_mul_le_mul_right (h44.trans h150) hlog2_pos

end FlatOrthogonalityToRIPHelpers

section FlatOrthogonalityToRIP

/-- **Flat restricted orthogonality implies RIP**: if $\Phi \in \mathbb{R}^{m \times n}$ has
unit-norm columns and satisfies `Matrix.IsFlatRestrictedOrthogonal K θ` with $K \ge 2$, then
$\Phi$ satisfies `Matrix.IsRestrictedIsometry (2 * K) (150 * θ * Real.log K)`. -/
theorem IsFlatRestrictedOrthogonal.isRestrictedIsometry {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m n ℝ} {K : ℕ} {θ : ℝ} (hK : 2 ≤ K)
    (hunit : ∀ j : n, vecL2NormSq (fun i ↦ Φ i j) = 1)
    (hFRO : Φ.IsFlatRestrictedOrthogonal K θ) :
    Φ.IsRestrictedIsometry (2 * K) (150 * θ * Real.log K) := by
  classical
  have hθ := hFRO.nonneg
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hδ : 0 ≤ 150 * θ * Real.log K := mul_nonneg (mul_nonneg (by norm_num) hθ) hlogK
  rw [isRestrictedIsometry_iff]
  refine ⟨hδ, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv_sq_pos : 0 < vecL2NormSq v :=
    lt_of_le_of_ne (vecL2NormSq_nonneg v) fun h ↦ hv0 (vecL2NormSq_eq_zero_iff.mp h.symm)
  set r : ℝ := Real.sqrt (vecL2NormSq v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_sq_pos
  set u : n → ℝ := r⁻¹ • v
  have hu_norm : vecL2NormSq u = 1 := by
    rw [vecL2NormSq_smul, inv_pow, Real.sq_sqrt hv_sq_pos.le, inv_mul_cancel₀ hv_sq_pos.ne']
  have hu_sp : IsSparseVec (2 * K) u := hv.smul r⁻¹
  obtain ⟨S, hS_card, huS⟩ := isSparseVec_iff.mp hu_sp
  set L : ℕ := 2 * Nat.clog 2 K
  let uPos : n → ℝ := fun i ↦ if 0 < u i then u i else 0
  let uNeg : n → ℝ := fun i ↦ if u i < 0 then -u i else 0
  have huPos0 : ∀ i, 0 ≤ uPos i := fun i ↦ by dsimp [uPos]; split_ifs <;> linarith
  have huNeg0 : ∀ i, 0 ≤ uNeg i := fun i ↦ by dsimp [uNeg]; split_ifs <;> linarith
  have hu_abs1 : ∀ i, |u i| ≤ 1 := fun i ↦ by
    have hsq : u i ^ 2 ≤ vecL2NormSq u := by
      rw [vecL2NormSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
    rw [hu_norm, sq_le_one_iff_abs_le_one] at hsq
    exact hsq
  have huPos1 : ∀ i, uPos i ≤ 1 := fun i ↦ by
    dsimp [uPos]; split_ifs
    · exact (le_abs_self _).trans (hu_abs1 i)
    · exact zero_le_one
  have huNeg1 : ∀ i, uNeg i ≤ 1 := fun i ↦ by
    dsimp [uNeg]; split_ifs
    · exact (neg_le_abs _).trans (hu_abs1 i)
    · exact zero_le_one
  have huPosS : ∀ i ∉ S, uPos i = 0 := fun i hi ↦ by simp [uPos, huS i hi]
  have huNegS : ∀ i ∉ S, uNeg i = 0 := fun i hi ↦ by simp [uNeg, huS i hi]
  have hnorm_split : vecL2NormSq uPos + vecL2NormSq uNeg = 1 := by
    rw [← hu_norm, vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [uPos, uNeg]
    by_cases h1 : 0 < u i
    · have h2 : ¬ u i < 0 := by linarith
      simp [h1, h2]
    · by_cases h2 : u i < 0
      · simp [h1, h2]
      · have h0 : u i = 0 := by linarith
        simp [h0]
  set qPos : n → ℝ := quantize L uPos
  set qNeg : n → ℝ := quantize L uNeg
  set q : n → ℝ := qPos - qNeg
  have hpp := abs_offDiagQuad_quantized_le hFRO hS_card L huPos0 huPos1 huPosS huPos0 huPos1 huPosS
  have hnn := abs_offDiagQuad_quantized_le hFRO hS_card L huNeg0 huNeg1 huNegS huNeg0 huNeg1 huNegS
  have hpn := abs_offDiagQuad_quantized_le hFRO hS_card L huPos0 huPos1 huPosS huNeg0 huNeg1 huNegS
  have hq_sub : |offDiagQuad Φ S q q| ≤ 8 * ((L : ℝ) + 1) * θ := by
    have ha0 : 0 ≤ vecL2NormSq uPos := vecL2NormSq_nonneg uPos
    have hb0 : 0 ≤ vecL2NormSq uNeg := vecL2NormSq_nonneg uNeg
    have hsqrt_ab : 2 * Real.sqrt (vecL2NormSq uPos * vecL2NormSq uNeg) ≤
        vecL2NormSq uPos + vecL2NormSq uNeg := by
      have h := two_mul_le_add_sq (Real.sqrt (vecL2NormSq uPos)) (Real.sqrt (vecL2NormSq uNeg))
      rw [Real.sq_sqrt ha0, Real.sq_sqrt hb0, mul_assoc, ← Real.sqrt_mul ha0] at h
      exact h
    have h2abs : |2 * offDiagQuad Φ S qPos qNeg| = 2 * |offDiagQuad Φ S qPos qNeg| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
    calc |offDiagQuad Φ S q q|
      _ = |offDiagQuad Φ S qPos qPos - 2 * offDiagQuad Φ S qPos qNeg +
            offDiagQuad Φ S qNeg qNeg| := by rw [offDiagQuad_sub_self]
      _ ≤ |offDiagQuad Φ S qPos qPos| + 2 * |offDiagQuad Φ S qPos qNeg| +
            |offDiagQuad Φ S qNeg qNeg| := by
          calc |offDiagQuad Φ S qPos qPos - 2 * offDiagQuad Φ S qPos qNeg +
                offDiagQuad Φ S qNeg qNeg|
            _ ≤ |offDiagQuad Φ S qPos qPos - 2 * offDiagQuad Φ S qPos qNeg| +
                  |offDiagQuad Φ S qNeg qNeg| := abs_add_le _ _
            _ ≤ |offDiagQuad Φ S qPos qPos| + |2 * offDiagQuad Φ S qPos qNeg| +
                  |offDiagQuad Φ S qNeg qNeg| := add_le_add (abs_sub _ _) le_rfl
            _ = |offDiagQuad Φ S qPos qPos| + 2 * |offDiagQuad Φ S qPos qNeg| +
                  |offDiagQuad Φ S qNeg qNeg| := by rw [h2abs]
      _ ≤ 4 * ((L : ℝ) + 1) * θ * Real.sqrt (vecL2NormSq uPos * vecL2NormSq uPos) +
            2 * (4 * ((L : ℝ) + 1) * θ * Real.sqrt (vecL2NormSq uPos * vecL2NormSq uNeg)) +
            4 * ((L : ℝ) + 1) * θ * Real.sqrt (vecL2NormSq uNeg * vecL2NormSq uNeg) := by
          exact add_le_add (add_le_add hpp (mul_le_mul_of_nonneg_left hpn zero_le_two)) hnn
      _ = 4 * ((L : ℝ) + 1) * θ *
            (vecL2NormSq uPos + 2 * Real.sqrt (vecL2NormSq uPos * vecL2NormSq uNeg) +
              vecL2NormSq uNeg) := by
          rw [Real.sqrt_mul_self ha0, Real.sqrt_mul_self hb0]; ring
      _ ≤ 4 * ((L : ℝ) + 1) * θ * (2 * (vecL2NormSq uPos + vecL2NormSq uNeg)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * ((L : ℝ) + 1) * θ := by rw [hnorm_split]; ring
  have htrunc := abs_offDiagQuad_sub_quantized_le hK hFRO hS_card hu_norm
  have hconst := flat_orthog_const_le hK
  have hu_off : |vecL2NormSq (Φ *ᵥ u) - vecL2NormSq u| ≤ 150 * θ * Real.log K := by
    rw [vecL2NormSq_mulVec_sub_eq_offDiagQuad hunit huS]
    calc |offDiagQuad Φ S u u|
      _ ≤ |offDiagQuad Φ S u u - offDiagQuad Φ S q q| + |offDiagQuad Φ S q q| := by
          simpa using abs_add_le (offDiagQuad Φ S u u - offDiagQuad Φ S q q) (offDiagQuad Φ S q q)
      _ ≤ 4 * θ + 8 * ((L : ℝ) + 1) * θ := add_le_add htrunc hq_sub
      _ = (16 * (Nat.clog 2 K : ℝ) + 12) * θ := by
          have hL : (L : ℝ) = 2 * (Nat.clog 2 K : ℝ) := by push_cast [L]; ring
          rw [hL]; ring
      _ ≤ (150 * Real.log K) * θ := mul_le_mul_of_nonneg_right hconst hθ
      _ = 150 * θ * Real.log K := by ring
  have hv_scale : vecL2NormSq (Φ *ᵥ v) - vecL2NormSq v =
      vecL2NormSq v * (vecL2NormSq (Φ *ᵥ u) - vecL2NormSq u) := by
    have hv_eq : v = r • u := by simp only [u, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    conv_lhs => rw [hv_eq, mulVec_smul, vecL2NormSq_smul, vecL2NormSq_smul]
    rw [Real.sq_sqrt hv_sq_pos.le]
    ring
  have hv_abs : |vecL2NormSq (Φ *ᵥ v) - vecL2NormSq v| ≤
      (150 * θ * Real.log K) * vecL2NormSq v := by
    rw [hv_scale, abs_mul, abs_of_pos hv_sq_pos]
    calc vecL2NormSq v * |vecL2NormSq (Φ *ᵥ u) - vecL2NormSq u|
      _ ≤ vecL2NormSq v * (150 * θ * Real.log K) :=
          mul_le_mul_of_nonneg_left hu_off hv_sq_pos.le
      _ = (150 * θ * Real.log K) * vecL2NormSq v := mul_comm _ _
  obtain ⟨hL, hU⟩ := abs_le.mp hv_abs
  exact ⟨by linarith, by linarith⟩

end FlatOrthogonalityToRIP

/-! ### 3. Concrete Pythagorean witnesses and $K = 1$ sharpness -/

section ConcreteFlatOrthogonalityWitnesses

/-- Concrete $2 \times 2$ matrix with unit-norm columns $(1, 0)^\top$ and $(3/5, 4/5)^\top$. -/
noncomputable def pythagoreanColsTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 3 / 5 else 4 / 5)

/-- Definitional unfolding of `Matrix.pythagoreanColsTwo`. -/
lemma pythagoreanColsTwo_def :
    pythagoreanColsTwo = Matrix.of fun (i j : Fin 2) ↦
      if j = 0 then (if i = 0 then (1 : ℝ) else 0) else (if i = 0 then 3 / 5 else 4 / 5) := rfl

/-- Entrywise evaluation of `Matrix.pythagoreanColsTwo`. -/
@[simp, grind =]
lemma pythagoreanColsTwo_apply (i j : Fin 2) :
    pythagoreanColsTwo i j =
      if j = 0 then (if i = 0 then (1 : ℝ) else 0) else (if i = 0 then 3 / 5 else 4 / 5) := rfl

private lemma pythagoreanColsTwo_isFlatRestrictedOrthogonal (K : ℕ) :
    pythagoreanColsTwo.IsFlatRestrictedOrthogonal K (3 / 5) := by
  rw [isFlatRestrictedOrthogonal_iff_sum_col_dotProduct]
  refine ⟨by norm_num, fun I J hdisj _ _ ↦ ?_⟩
  by_cases hI : I = ∅
  · simp [hI]
  by_cases hJ : J = ∅
  · simp [hJ]
  have hI1 : 1 ≤ I.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
  have hJ1 : 1 ≤ J.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
  have hIJ : I.card + J.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hIc : I.card = 1 := by omega
  have hJc : J.card = 1 := by omega
  have hdot : ∀ i ∈ I, ∀ j ∈ J,
      dotProduct (fun r ↦ pythagoreanColsTwo r i) (fun r ↦ pythagoreanColsTwo r j) = 3 / 5 := by
    intro i hi j hj
    have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [dotProduct]
    · simp [dotProduct]
    · exact (hij rfl).elim
  have hsum : ∑ i ∈ I, ∑ j ∈ J,
      dotProduct (fun r ↦ pythagoreanColsTwo r i) (fun r ↦ pythagoreanColsTwo r j) = 3 / 5 := by
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hdot i hi j hj]
    simp [hIc, hJc]
  rw [hsum, hIc, hJc]
  norm_num

/-- `Matrix.pythagoreanColsTwo` has unit-norm columns and satisfies
`Matrix.IsFlatRestrictedOrthogonal` with parameter $\theta = 3/5$ at both orders $K = 1$ and
$K = 2$. -/
theorem isFlatRestrictedOrthogonal_pythagoreanColsTwo :
    (∀ j : Fin 2, vecL2NormSq (fun i ↦ pythagoreanColsTwo i j) = 1) ∧
      pythagoreanColsTwo.IsFlatRestrictedOrthogonal 1 (3 / 5) ∧
      pythagoreanColsTwo.IsFlatRestrictedOrthogonal 2 (3 / 5) := by
  refine ⟨fun j ↦ ?_, pythagoreanColsTwo_isFlatRestrictedOrthogonal 1,
    pythagoreanColsTwo_isFlatRestrictedOrthogonal 2⟩
  fin_cases j
  · simp [vecL2NormSq_def]
  · simp [vecL2NormSq_def, Fin.sum_univ_two]; norm_num

/-- Sharpness witness for $K \ge 2$: `Matrix.pythagoreanColsTwo` satisfies
`Matrix.IsFlatRestrictedOrthogonal` at order $K = 1$ with $\theta = 3/5$, yet fails
`Matrix.IsRestrictedIsometry 2 0` (the degenerate $150\,\theta \log 1 = 0$ bound), as seen on
the $2$-sparse vector $(1, -1)^\top$. -/
theorem not_isRestrictedIsometry_pythagoreanColsTwo_two_zero :
    ¬ pythagoreanColsTwo.IsRestrictedIsometry 2 0 := by
  intro hRIP
  have hsp : IsSparseVec 2 (![1, -1] : Fin 2 → ℝ) :=
    ⟨Finset.univ, by simp, fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩
  have hlow := (isRestrictedIsometry_iff.mp hRIP).2 ![1, -1] hsp |>.1
  have hv_sq : vecL2NormSq (![1, -1] : Fin 2 → ℝ) = 2 := by
    rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num
  have hmv_sq : vecL2NormSq (pythagoreanColsTwo *ᵥ ![1, -1]) = 4 / 5 := by
    rw [vecL2NormSq_def, Fin.sum_univ_two]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hv_sq, hmv_sq] at hlow
  linarith

/-- Concrete $3 \times 3$ extension of `Matrix.pythagoreanColsTwo` with columns $(1, 0, 0)^\top$,
$(3/5, 4/5, 0)^\top$, and $(0, 0, 1)^\top$. -/
noncomputable def pythagoreanColsThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 3 / 5
    | 1, 1 => 4 / 5
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `Matrix.pythagoreanColsThree`. -/
lemma pythagoreanColsThree_def :
    pythagoreanColsThree = Matrix.of fun (i j : Fin 3) ↦
      match i, j with
      | 0, 0 => (1 : ℝ)
      | 0, 1 => 3 / 5
      | 1, 1 => 4 / 5
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `Matrix.pythagoreanColsThree`. -/
@[simp, grind =]
lemma pythagoreanColsThree_apply (i j : Fin 3) :
    pythagoreanColsThree i j =
      match i, j with
      | 0, 0 => (1 : ℝ)
      | 0, 1 => 3 / 5
      | 1, 1 => 4 / 5
      | 2, 2 => 1
      | _, _ => 0 := rfl

private lemma pythagoreanColsThree_dot_ne {i j : Fin 3} (hij : i ≠ j) :
    dotProduct (fun r ↦ pythagoreanColsThree r i) (fun r ↦ pythagoreanColsThree r j) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 5 : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | simp [dotProduct, Fin.sum_univ_three]

/-- `Matrix.pythagoreanColsThree` has unit-norm columns and satisfies
`Matrix.IsFlatRestrictedOrthogonal` of order $K = 2$ with $\theta = 3/5$. -/
theorem isFlatRestrictedOrthogonal_pythagoreanColsThree :
    (∀ j : Fin 3, vecL2NormSq (fun i ↦ pythagoreanColsThree i j) = 1) ∧
      pythagoreanColsThree.IsFlatRestrictedOrthogonal 2 (3 / 5) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · simp [vecL2NormSq_def, Fin.sum_univ_three]
    · simp [vecL2NormSq_def, Fin.sum_univ_three]; norm_num
    · simp [vecL2NormSq_def, Fin.sum_univ_three]
  rw [isFlatRestrictedOrthogonal_iff_sum_col_dotProduct]
  refine ⟨by norm_num, fun I J hdisj _ _ ↦ ?_⟩
  have hsum : ∑ i ∈ I, ∑ j ∈ J,
      dotProduct (fun r ↦ pythagoreanColsThree r i) (fun r ↦ pythagoreanColsThree r j) =
      ∑ i ∈ I, ∑ j ∈ J, if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 5 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact pythagoreanColsThree_dot_ne (fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj))
  rw [hsum]
  by_cases h01 : (0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ J
  · have h1I : (1 : Fin 3) ∉ I := fun h ↦ Finset.disjoint_left.mp hdisj h h01.2
    have h0J : (0 : Fin 3) ∉ J := fun h ↦ Finset.disjoint_left.mp hdisj h01.1 h
    have hval : (∑ i ∈ I, ∑ j ∈ J,
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 5 : ℝ) else 0) = 3 / 5 := by
      rw [Finset.sum_eq_single 0 (fun i hiI hi0 ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [hi0, show i ≠ 1 from fun h ↦ h1I (h ▸ hiI)]) (fun h ↦ (h h01.1).elim)]
      rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [hj1]) (fun h ↦ (h h01.2).elim)]
      simp
    rw [hval]
    have hI1 : (1 : ℝ) ≤ I.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h01.1⟩
    have hJ1 : (1 : ℝ) ≤ J.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, h01.2⟩
    have hsq : 1 ≤ Real.sqrt ((I.card : ℝ) * (J.card : ℝ)) :=
      Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hI1 hJ1)
    rw [abs_of_nonneg (by norm_num)]
    nlinarith
  · by_cases h10 : (1 : Fin 3) ∈ I ∧ (0 : Fin 3) ∈ J
    · have h0I : (0 : Fin 3) ∉ I := fun h ↦ Finset.disjoint_left.mp hdisj h h10.2
      have h1J : (1 : Fin 3) ∉ J := fun h ↦ Finset.disjoint_left.mp hdisj h10.1 h
      have hval : (∑ i ∈ I, ∑ j ∈ J,
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 5 : ℝ) else 0) = 3 / 5 := by
        rw [Finset.sum_eq_single 1 (fun i hiI hi1 ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [hi1, show i ≠ 0 from fun h ↦ h0I (h ▸ hiI)]) (fun h ↦ (h h10.1).elim)]
        rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ by simp [hj0]) (fun h ↦ (h h10.2).elim)]
        simp
      rw [hval]
      have hI1 : (1 : ℝ) ≤ I.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, h10.1⟩
      have hJ1 : (1 : ℝ) ≤ J.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h10.2⟩
      have hsq : 1 ≤ Real.sqrt ((I.card : ℝ) * (J.card : ℝ)) :=
        Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hI1 hJ1)
      rw [abs_of_nonneg (by norm_num)]
      nlinarith
    · have hzero : (∑ i ∈ I, ∑ j ∈ J,
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 5 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
          have hc1 : ¬ (i = 0 ∧ j = 1) := fun ⟨h0, h1⟩ ↦ h01 ⟨h0 ▸ hi, h1 ▸ hj⟩
          have hc2 : ¬ (i = 1 ∧ j = 0) := fun ⟨h1, h0⟩ ↦ h10 ⟨h1 ▸ hi, h0 ▸ hj⟩
          simp [hc1, hc2]
      rw [hzero, abs_zero]
      positivity

/-- Nontrivial positive witness ($K = 2$, $\theta = 3/5 > 0$) of
`Matrix.IsFlatRestrictedOrthogonal.isRestrictedIsometry`: `Matrix.pythagoreanColsThree` satisfies
the Restricted Isometry Property of order $4$ with distortion $90 \log 2$. -/
theorem isRestrictedIsometry_pythagoreanColsThree :
    pythagoreanColsThree.IsRestrictedIsometry 4 (90 * Real.log 2) := by
  obtain ⟨hunit, hFRO⟩ := isFlatRestrictedOrthogonal_pythagoreanColsThree
  have hrip := hFRO.isRestrictedIsometry (K := 2) le_rfl hunit
  rwa [show 2 * 2 = 4 by rfl,
    show 150 * (3 / 5 : ℝ) * Real.log ((2 : ℕ) : ℝ) = 90 * Real.log 2 by push_cast; ring] at hrip

end ConcreteFlatOrthogonalityWitnesses

end Matrix
