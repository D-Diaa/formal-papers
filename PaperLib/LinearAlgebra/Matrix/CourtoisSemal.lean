/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity

import PaperLib.LinearAlgebra.Matrix.InverseMMatrix

/-!
# The Courtois–Semal Polyhedron of Majorizing Row-Stochastic Matrices

This module formalizes, under standard Lean axioms, the Courtois–Semal polyhedral characterization
(Courtois & Semal, *J. ACM* 31(4), 804–825, 1984, Theorem 2) of stationary probability distributions
of row-stochastic matrices entrywise dominating a subcritical row-substochastic matrix `G`
(`perronRoot G < 1`):

1. **Normalized resolvent rows**: `Matrix.courtoisSemalRow G x` normalizes the `x`-th row of
   `(1 - G)⁻¹` by its row sum `∑ w, (1 - G)⁻¹ x w ≥ 1 > 0`, yielding a probability vector on `ι`
   (strictly positive when `G` is irreducible) satisfying
   `courtoisSemalRow G x ᵥ* (1 - G) = (∑ w, (1 - G)⁻¹ x w)⁻¹ • Pi.single x 1`.
2. **Courtois–Semal polyhedral theorem**: `Matrix.majorizingStationarySet G`, the set of all
   stationary probability vectors `ϕ` of row-stochastic matrices `P ≥ G`, equals the convex hull of
   the normalized resolvent rows `{courtoisSemalRow G x | x : ι}`.
3. **Linear-functional extrema and `ℓ¹` diameter bounds**: sharp minimum/maximum inner-product
   bounds over `majorizingStationarySet G`, the product-coupling `ℓ¹` bound for differences of
   convex combinations, and the resulting pairwise `ℓ¹` diameter bound on
   `majorizingStationarySet G`.
4. **Concrete `Fin 2` positive and sharpness witnesses**: explicit evaluation of the nontrivial
   polyhedron and `ℓ¹` diameter `2 / 3` on `Matrix.finTwoSubstochastic`, emptiness of
   `majorizingStationarySet G` whenever a row sum exceeds `1`, and a `Fin 2` counterexample showing
   row-substochasticity cannot be weakened to entrywise nonnegativity even when `perronRoot G = 0`.

## Main definitions

* `Matrix.courtoisSemalRow`: normalized `x`-th row of `(1 - G)⁻¹`.
* `Matrix.majorizingStationarySet`: set of stationary probability distributions of row-stochastic
  matrices entrywise dominating `G`.

## Main results

* `Matrix.courtoisSemalRow_def`, `Matrix.courtoisSemalRow_apply`,
  `Matrix.one_le_sum_inv_one_sub_row`, `Matrix.sum_inv_one_sub_row_pos`,
  `Matrix.courtoisSemalRow_nonneg`, `Matrix.sum_courtoisSemalRow_eq_one`,
  `Matrix.courtoisSemalRow_pos_of_isIrreducible`, `Matrix.courtoisSemalRow_vecMul_one_sub`.
* `Matrix.majorizingStationarySet_def`, `Matrix.mem_majorizingStationarySet_iff`,
  `Matrix.courtois_semal_majorizingStationarySet_eq`,
  `Matrix.courtoisSemalRow_mem_majorizingStationarySet`.
* `Matrix.inf'_courtoisSemalRow_dotProduct_le`, `Matrix.dotProduct_le_sup'_courtoisSemalRow`,
  `Matrix.l1VecNorm_sum_sub_smul_le_sup'`, `Matrix.l1VecNorm_sub_le_sup'_courtoisSemalRow`.
* `Matrix.exists_nontrivial_majorizingStationarySet_finTwo`,
  `Matrix.majorizingStationarySet_eq_empty_of_one_lt_rowSum`,
  `Matrix.exists_nonneg_perronRoot_lt_one_majorizingStationarySet_eq_empty_finTwo`.

## References

* P.-J. Courtois and P. Semal, *Bounds for the Positive Eigenvectors of Nonnegative Matrices and for
  their Approximations by Decomposition*, J. ACM **31** (1984), no. 4, 804–825,
  doi:10.1145/1634.1637.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, doi:10.1137/1.9781611971262.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Normalized subcritical resolvent rows -/

section NormalizedResolventRows
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized `x`-th row of the resolvent `(1 - G)⁻¹`, defining the `x`-th extreme probability
vector `(1 - G)⁻¹ x y / ∑ w, (1 - G)⁻¹ x w` of the Courtois–Semal polyhedron. -/
noncomputable def courtoisSemalRow (G : Matrix ι ι ℝ) (x : ι) : ι → ℝ :=
  fun y ↦ (1 - G)⁻¹ x y / ∑ w : ι, (1 - G)⁻¹ x w

/-- Definitional expansion of `Matrix.courtoisSemalRow`. -/
theorem courtoisSemalRow_def (G : Matrix ι ι ℝ) (x : ι) :
    courtoisSemalRow G x = fun y ↦ (1 - G)⁻¹ x y / ∑ w : ι, (1 - G)⁻¹ x w := by rfl

@[simp, grind =] theorem courtoisSemalRow_apply (G : Matrix ι ι ℝ) (x y : ι) :
    courtoisSemalRow G x y = (1 - G)⁻¹ x y / ∑ w : ι, (1 - G)⁻¹ x w := by rfl

/-- Every row sum of `(1 - G)⁻¹` is at least `1` when `0 ≤ G` entrywise and `perronRoot G < 1`. -/
theorem one_le_sum_inv_one_sub_row {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hρ : perronRoot G < 1) (x : ι) : 1 ≤ ∑ w : ι, (1 - G)⁻¹ x w := by
  have hxx : 1 ≤ (1 - G)⁻¹ x x := by
    simpa only [Matrix.one_apply_eq] using one_le_inv_one_sub_of_perronRoot_lt_one hG hρ x x
  exact hxx.trans <| Finset.single_le_sum
    (fun w _ ↦ inv_one_sub_nonneg_of_perronRoot_lt_one hG hρ x w) (Finset.mem_univ x)

/-- Every row sum of `(1 - G)⁻¹` is strictly positive when `0 ≤ G` entrywise and
`perronRoot G < 1`. -/
theorem sum_inv_one_sub_row_pos {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hρ : perronRoot G < 1) (x : ι) : 0 < ∑ w : ι, (1 - G)⁻¹ x w :=
  zero_lt_one.trans_le (one_le_sum_inv_one_sub_row hG hρ x)

/-- Every coordinate of `courtoisSemalRow G x` is nonnegative when `0 ≤ G` entrywise and
`perronRoot G < 1`. -/
theorem courtoisSemalRow_nonneg {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hρ : perronRoot G < 1) (x y : ι) : 0 ≤ courtoisSemalRow G x y :=
  div_nonneg (inv_one_sub_nonneg_of_perronRoot_lt_one hG hρ x y)
    (sum_inv_one_sub_row_pos hG hρ x).le

/-- Each normalized resolvent row `courtoisSemalRow G x` sums to `1` when `0 ≤ G` entrywise and
`perronRoot G < 1`. -/
theorem sum_courtoisSemalRow_eq_one {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hρ : perronRoot G < 1) (x : ι) : ∑ y : ι, courtoisSemalRow G x y = 1 := by
  simp only [courtoisSemalRow_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_inv_one_sub_row_pos hG hρ x).ne'

/-- When `G` is irreducible with `perronRoot G < 1`, every coordinate of `courtoisSemalRow G x` is
strictly positive. -/
theorem courtoisSemalRow_pos_of_isIrreducible {G : Matrix ι ι ℝ} (hG : G.IsIrreducible)
    (hρ : perronRoot G < 1) (x y : ι) : 0 < courtoisSemalRow G x y :=
  div_pos (inv_one_sub_pos_of_isIrreducible_of_perronRoot_lt_one hG hρ x y)
    (sum_inv_one_sub_row_pos hG.nonneg hρ x)

/-- Right multiplication of `courtoisSemalRow G x` by `1 - G` recovers the scaled standard basis
vector `(∑ w, (1 - G)⁻¹ x w)⁻¹ • Pi.single x 1` when `0 ≤ G` entrywise and `perronRoot G < 1`. -/
theorem courtoisSemalRow_vecMul_one_sub {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hρ : perronRoot G < 1) (x : ι) :
    courtoisSemalRow G x ᵥ* (1 - G) = (∑ w : ι, (1 - G)⁻¹ x w)⁻¹ • Pi.single x 1 := by
  set s : ℝ := ∑ w : ι, (1 - G)⁻¹ x w
  have hs : s ≠ 0 := (sum_inv_one_sub_row_pos hG hρ x).ne'
  have hs_row : s • courtoisSemalRow G x = Pi.single x (1 : ℝ) ᵥ* (1 - G)⁻¹ := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul, courtoisSemalRow_apply, mul_div_cancel₀ _ hs, vecMul,
      dotProduct, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · simp only [Pi.single_eq_same, one_mul]
    · intro i _ hix
      simp only [Pi.single_eq_of_ne hix, zero_mul]
  have hinv_mul : ((1 : Matrix ι ι ℝ) - G)⁻¹ * ((1 : Matrix ι ι ℝ) - G) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_perronRoot_lt_one hρ))
  have hs_mul : s • (courtoisSemalRow G x ᵥ* (1 - G)) = Pi.single x 1 := by
    rw [← smul_vecMul, hs_row, vecMul_vecMul, hinv_mul, vecMul_one]
  calc courtoisSemalRow G x ᵥ* (1 - G)
      = s⁻¹ • (s • (courtoisSemalRow G x ᵥ* (1 - G))) := (inv_smul_smul₀ hs _).symm
    _ = s⁻¹ • Pi.single x 1 := by rw [hs_mul]

end NormalizedResolventRows

/-! ### 2. Majorizing stationary set and the Courtois–Semal polyhedral theorem -/

section PolyhedralTheorem
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set of stationary probability distributions `ϕ` of row-stochastic matrices `P` entrywise
majorizing `G`. -/
def majorizingStationarySet (G : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {ϕ | (∀ i, 0 ≤ ϕ i) ∧ (∑ i, ϕ i = 1) ∧
    ∃ P ∈ rowStochastic ℝ ι, (∀ i j, G i j ≤ P i j) ∧ ϕ ᵥ* P = ϕ}

/-- Definitional expansion of `Matrix.majorizingStationarySet`. -/
theorem majorizingStationarySet_def (G : Matrix ι ι ℝ) :
    majorizingStationarySet G = {ϕ | (∀ i, 0 ≤ ϕ i) ∧ (∑ i, ϕ i = 1) ∧
      ∃ P ∈ rowStochastic ℝ ι, (∀ i j, G i j ≤ P i j) ∧ ϕ ᵥ* P = ϕ} := by rfl

@[simp, grind =] theorem mem_majorizingStationarySet_iff {G : Matrix ι ι ℝ} {ϕ : ι → ℝ} :
    ϕ ∈ majorizingStationarySet G ↔ (∀ i, 0 ≤ ϕ i) ∧ (∑ i, ϕ i = 1) ∧
      ∃ P ∈ rowStochastic ℝ ι, (∀ i j, G i j ≤ P i j) ∧ ϕ ᵥ* P = ϕ := by rfl

private lemma sum_smul_courtoisSemalRow_apply (G : Matrix ι ι ℝ) (lam : ι → ℝ) (y : ι) :
    (∑ x : ι, lam x • courtoisSemalRow G x) y = ∑ x : ι, lam x * courtoisSemalRow G x y := by
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma rankOneCompletion_mem_rowStochastic_and_stationary {G : Matrix ι ι ℝ}
    (hG : G.IsRowSubstochastic) {ϕ u q : ι → ℝ} (hϕ_sub : ϕ - ϕ ᵥ* G = u)
    (hq_nn : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (hδq : ∀ j, (∑ x, ϕ x * (1 - ∑ w, G x w)) * q j = u j) :
    let P : Matrix ι ι ℝ := fun i j ↦ G i j + (1 - ∑ w, G i w) * q j
    P ∈ rowStochastic ℝ ι ∧ (∀ i j, G i j ≤ P i j) ∧ ϕ ᵥ* P = ϕ := by
  intro P
  have hd_nn : ∀ i, 0 ≤ 1 - ∑ w, G i w := fun i ↦ sub_nonneg.mpr (hG.rowSum_le_one i)
  have hGP : ∀ i j, G i j ≤ P i j := fun i j ↦
    le_add_of_nonneg_right (mul_nonneg (hd_nn i) (hq_nn j))
  have hP_nn : ∀ i j, 0 ≤ P i j := fun i j ↦ (hG.nonneg i j).trans (hGP i j)
  have hP_row : ∀ i, ∑ j, P i j = 1 := fun i ↦ by
    simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, mul_one]; ring
  refine ⟨mem_rowStochastic_iff_sum.mpr ⟨hP_nn, hP_row⟩, hGP, ?_⟩
  ext j
  have hu_j : ϕ j - (ϕ ᵥ* G) j = u j := congrFun hϕ_sub j
  calc (ϕ ᵥ* P) j
      = ∑ i, ϕ i * G i j + (∑ i, ϕ i * (1 - ∑ w, G i w)) * q j := by
          simp only [vecMul, dotProduct, P, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
            mul_assoc]
    _ = (ϕ ᵥ* G) j + u j := by rw [hδq j]; rfl
    _ = ϕ j := by linarith

private lemma mem_convexHull_courtoisSemalRow_of_mem_majorizingStationarySet
    {G : Matrix ι ι ℝ} (hG : G.IsRowSubstochastic) (hρ : perronRoot G < 1)
    (hdet : IsUnit ((1 : Matrix ι ι ℝ) - G).det) {ϕ : ι → ℝ}
    (hϕ : (∀ i, 0 ≤ ϕ i) ∧ (∑ i, ϕ i = 1) ∧
      ∃ P ∈ rowStochastic ℝ ι, (∀ i j, G i j ≤ P i j) ∧ ϕ ᵥ* P = ϕ) :
    ∃ lam : ι → ℝ, (∀ x, 0 ≤ lam x) ∧ (∑ x, lam x = 1) ∧
      ϕ = ∑ x : ι, lam x • courtoisSemalRow G x := by
  rcases hϕ with ⟨hϕ_nn, hϕ_sum, P, _, hGP, hϕP⟩
  -- Step 1: Express `ϕ` via the nonnegative excess `u = ϕ ᵥ* (P - G) = ϕ ᵥ* (1 - G)`.
  let u : ι → ℝ := ϕ ᵥ* (P - G)
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hϕ_nn i) (sub_nonneg.mpr (hGP i x))
  have hϕ_one_sub : ϕ ᵥ* (1 - G) = u := by simp [u, vecMul_sub, hϕP]
  have hmul_inv : ((1 : Matrix ι ι ℝ) - G) * ((1 : Matrix ι ι ℝ) - G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hϕ_eq_u : ϕ = u ᵥ* (1 - G)⁻¹ := by
    calc ϕ = ϕ ᵥ* 1 := (vecMul_one ϕ).symm
      _ = ϕ ᵥ* (((1 : Matrix ι ι ℝ) - G) * ((1 : Matrix ι ι ℝ) - G)⁻¹) := by rw [hmul_inv]
      _ = u ᵥ* (1 - G)⁻¹ := by rw [← vecMul_vecMul, hϕ_one_sub]
  -- Step 2: Rescale `u` by the resolvent row sums to obtain convex weights `lam`.
  let lam : ι → ℝ := fun x ↦ u x * ∑ w : ι, (1 - G)⁻¹ x w
  have hlam_nn : ∀ x, 0 ≤ lam x := fun x ↦
    mul_nonneg (hu_nn x) (sum_inv_one_sub_row_pos hG.nonneg hρ x).le
  have hϕ_hull : ϕ = ∑ x : ι, lam x • courtoisSemalRow G x := by
    ext y
    rw [sum_smul_courtoisSemalRow_apply, hϕ_eq_u]
    simp only [vecMul, dotProduct, lam, courtoisSemalRow_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_assoc, mul_div_cancel₀ _ (sum_inv_one_sub_row_pos hG.nonneg hρ x).ne']
  have hlam_sum : ∑ x, lam x = 1 := by
    calc ∑ x, lam x
        = ∑ x, lam x * ∑ y, courtoisSemalRow G x y := Finset.sum_congr rfl fun x _ ↦ by
            rw [sum_courtoisSemalRow_eq_one hG.nonneg hρ x, mul_one]
      _ = ∑ y, (∑ x : ι, lam x • courtoisSemalRow G x) y := by
            simp_rw [sum_smul_courtoisSemalRow_apply, Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ y, ϕ y := by rw [← hϕ_hull]
      _ = 1 := hϕ_sum
  exact ⟨lam, hlam_nn, hlam_sum, hϕ_hull⟩

private lemma mem_majorizingStationarySet_of_convexComb_courtoisSemalRow
    {G : Matrix ι ι ℝ} (hG : G.IsRowSubstochastic) (hρ : perronRoot G < 1)
    (hdet : IsUnit ((1 : Matrix ι ι ℝ) - G).det) {lam : ι → ℝ}
    (hlam_nn : ∀ x, 0 ≤ lam x) (hlam_sum : ∑ x, lam x = 1) :
    let ϕ : ι → ℝ := ∑ x : ι, lam x • courtoisSemalRow G x
    (∀ i, 0 ≤ ϕ i) ∧ (∑ i, ϕ i = 1) ∧
      ∃ P ∈ rowStochastic ℝ ι, (∀ i j, G i j ≤ P i j) ∧ ϕ ᵥ* P = ϕ := by
  intro ϕ
  -- Step 1: Verify `ϕ` is a probability vector and recover `u = ϕ - ϕ ᵥ* G ≥ 0`.
  have hϕ_nn : ∀ y, 0 ≤ ϕ y := fun y ↦ by
    dsimp only [ϕ]; rw [sum_smul_courtoisSemalRow_apply]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hlam_nn x) (courtoisSemalRow_nonneg hG.nonneg hρ x y)
  have hϕ_sum : ∑ y, ϕ y = 1 := by
    calc ∑ y, ϕ y = ∑ x, lam x * ∑ y, courtoisSemalRow G x y := by
          simp_rw [ϕ, sum_smul_courtoisSemalRow_apply]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x, lam x := Finset.sum_congr rfl fun x _ ↦ by
          rw [sum_courtoisSemalRow_eq_one hG.nonneg hρ x, mul_one]
      _ = 1 := hlam_sum
  obtain ⟨x₀, _⟩ : (Finset.univ : Finset ι).Nonempty :=
    Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hlam_sum
  let u : ι → ℝ := fun x ↦ lam x / ∑ w : ι, (1 - G)⁻¹ x w
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    div_nonneg (hlam_nn x) (sum_inv_one_sub_row_pos hG.nonneg hρ x).le
  have hinv_mul : ((1 : Matrix ι ι ℝ) - G)⁻¹ * ((1 : Matrix ι ι ℝ) - G) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hϕ_u : ϕ = u ᵥ* (1 - G)⁻¹ := by
    ext y; dsimp only [ϕ]; rw [sum_smul_courtoisSemalRow_apply]
    simp only [vecMul, dotProduct, u, courtoisSemalRow_apply, mul_div_assoc', div_mul_eq_mul_div]
  have hϕ_sub : ϕ - ϕ ᵥ* G = u := by
    calc ϕ - ϕ ᵥ* G = ϕ ᵥ* (1 - G) := by rw [vecMul_sub, vecMul_one]
      _ = u := by rw [hϕ_u, vecMul_vecMul, hinv_mul, vecMul_one]
  -- Step 2: Complete `G` by a rank-one stochastic defect `d ⊗ q` preserving `ϕ`.
  let δ : ℝ := ∑ y : ι, u y
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun y _ ↦ hu_nn y
  have hδ_eq : ∑ x : ι, ϕ x * (1 - ∑ w, G x w) = δ := by
    calc ∑ x : ι, ϕ x * (1 - ∑ w, G x w)
        = ∑ x : ι, ϕ x - ∑ x : ι, ∑ y : ι, ϕ x * G x y := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ y : ι, ϕ y - ∑ y : ι, (ϕ ᵥ* G) y := by rw [Finset.sum_comm]; rfl
      _ = ∑ y : ι, (ϕ - ϕ ᵥ* G) y := (Finset.sum_sub_distrib _ _).symm
      _ = δ := by rw [hϕ_sub]
  refine ⟨hϕ_nn, hϕ_sum, ?_⟩
  rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
  · have hu0 : ∀ j, u j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hu_nn y).mp hδ0.symm j (Finset.mem_univ j)
    let q : ι → ℝ := Pi.single x₀ 1
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ by by_cases hj : j = x₀ <;> simp [q, hj]
    have hδq : ∀ j, (∑ x, ϕ x * (1 - ∑ w, G x w)) * q j = u j := fun j ↦ by
      rw [hδ_eq, ← hδ0, zero_mul, hu0 j]
    obtain ⟨hP_sto, hGP, hϕP⟩ :=
      rankOneCompletion_mem_rowStochastic_and_stationary hG hϕ_sub hq_nn (by simp [q]) hδq
    exact ⟨_, hP_sto, hGP, hϕP⟩
  · let q : ι → ℝ := fun j ↦ u j / δ
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg (hu_nn j) hδ_pos.le
    have hq_sum : ∑ j, q j = 1 := by
      simp only [q, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hδ_pos.ne'
    have hδq : ∀ j, (∑ x, ϕ x * (1 - ∑ w, G x w)) * q j = u j := fun j ↦ by
      rw [hδ_eq]; exact mul_div_cancel₀ (u j) hδ_pos.ne'
    obtain ⟨hP_sto, hGP, hϕP⟩ :=
      rankOneCompletion_mem_rowStochastic_and_stationary hG hϕ_sub hq_nn hq_sum hδq
    exact ⟨_, hP_sto, hGP, hϕP⟩

/-- **Courtois–Semal Theorem 2**: for any row-substochastic matrix `G` with `perronRoot G < 1`,
`majorizingStationarySet G` equals the convex hull of the normalized resolvent rows
`{courtoisSemalRow G x | x : ι}`. -/
theorem courtois_semal_majorizingStationarySet_eq {G : Matrix ι ι ℝ}
    (hG : G.IsRowSubstochastic) (hρ : perronRoot G < 1) :
    majorizingStationarySet G =
      {ϕ : ι → ℝ | ∃ lam : ι → ℝ, (∀ x, 0 ≤ lam x) ∧ (∑ x, lam x = 1) ∧
        ϕ = ∑ x : ι, lam x • courtoisSemalRow G x} := by
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_perronRoot_lt_one hρ)
  ext ϕ
  rw [mem_majorizingStationarySet_iff, Set.mem_ofPred_eq]
  constructor
  · exact mem_convexHull_courtoisSemalRow_of_mem_majorizingStationarySet hG hρ hdet
  · rintro ⟨lam, hlam_nn, hlam_sum, rfl⟩
    exact mem_majorizingStationarySet_of_convexComb_courtoisSemalRow hG hρ hdet hlam_nn hlam_sum

/-- Every normalized resolvent row `courtoisSemalRow G x` belongs to `majorizingStationarySet G`
when `G` is row-substochastic with `perronRoot G < 1`. -/
theorem courtoisSemalRow_mem_majorizingStationarySet {G : Matrix ι ι ℝ}
    (hG : G.IsRowSubstochastic) (hρ : perronRoot G < 1) (x : ι) :
    courtoisSemalRow G x ∈ majorizingStationarySet G := by
  rw [courtois_semal_majorizingStationarySet_eq hG hρ]
  refine ⟨Pi.single x 1, fun z ↦ by by_cases hz : z = x <;> simp [hz], by simp, ?_⟩
  symm
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · simp only [Pi.single_eq_same, one_smul]
  · intro z _ hzx
    simp only [Pi.single_eq_of_ne hzx, zero_smul]

end PolyhedralTheorem

/-! ### 3. Linear-functional extrema and `ℓ¹` diameter bounds -/

section Bounds

private lemma sum_smul_dotProduct {α ι : Type*} [Fintype α] [Fintype ι] (lam : α → ℝ)
    (τ : α → ι → ℝ) (v : ι → ℝ) :
    (∑ x : α, lam x • τ x) ⬝ᵥ v = ∑ x : α, lam x * (τ x ⬝ᵥ v) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

section DotProductBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Courtois–Semal linear-functional lower bound**: for any `ϕ ∈ majorizingStationarySet G` and
`v : ι → ℝ`, `ϕ ⬝ᵥ v` is bounded below by the minimum of `courtoisSemalRow G x ⬝ᵥ v`. -/
theorem inf'_courtoisSemalRow_dotProduct_le {G : Matrix ι ι ℝ} (hG : G.IsRowSubstochastic)
    (hρ : perronRoot G < 1) {ϕ : ι → ℝ} (hϕ : ϕ ∈ majorizingStationarySet G) (v : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun x ↦ courtoisSemalRow G x ⬝ᵥ v) ≤ ϕ ⬝ᵥ v := by
  rw [courtois_semal_majorizingStationarySet_eq hG hρ] at hϕ
  obtain ⟨lam, hlam_nn, hlam_sum, rfl⟩ := hϕ; rw [sum_smul_dotProduct]
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ courtoisSemalRow G x ⬝ᵥ v)
  calc m = (∑ x : ι, lam x) * m := by rw [hlam_sum, one_mul]
    _ = ∑ x : ι, lam x * m := Finset.sum_mul _ _ _
    _ ≤ ∑ x : ι, lam x * (courtoisSemalRow G x ⬝ᵥ v) := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.inf'_le (f := fun z ↦ courtoisSemalRow G z ⬝ᵥ v) (Finset.mem_univ x)) (hlam_nn x)

/-- **Courtois–Semal linear-functional upper bound**: for any `ϕ ∈ majorizingStationarySet G` and
`v : ι → ℝ`, `ϕ ⬝ᵥ v` is bounded above by the maximum of `courtoisSemalRow G x ⬝ᵥ v`. -/
theorem dotProduct_le_sup'_courtoisSemalRow {G : Matrix ι ι ℝ} (hG : G.IsRowSubstochastic)
    (hρ : perronRoot G < 1) {ϕ : ι → ℝ} (hϕ : ϕ ∈ majorizingStationarySet G) (v : ι → ℝ) :
    ϕ ⬝ᵥ v ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ courtoisSemalRow G x ⬝ᵥ v) := by
  rw [courtois_semal_majorizingStationarySet_eq hG hρ] at hϕ
  obtain ⟨lam, hlam_nn, hlam_sum, rfl⟩ := hϕ; rw [sum_smul_dotProduct]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ courtoisSemalRow G x ⬝ᵥ v)
  calc ∑ x : ι, lam x * (courtoisSemalRow G x ⬝ᵥ v)
      ≤ ∑ x : ι, lam x * M := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun z ↦ courtoisSemalRow G z ⬝ᵥ v) (Finset.mem_univ x)) (hlam_nn x)
    _ = (∑ x : ι, lam x) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hlam_sum, one_mul]

end DotProductBounds

section L1Diameter
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Product-coupling `ℓ¹` bound**: for any family `τ : ι → ι → ℝ` and probability vectors
`q₁, q₂ : ι → ℝ`, the `ℓ¹` norm of `∑ x, (q₁ x - q₂ x) • τ x` is bounded by the maximum pairwise
`ℓ¹` distance `max_{x, y} l1VecNorm (τ x - τ y)`. -/
theorem l1VecNorm_sum_sub_smul_le_sup' (τ : ι → ι → ℝ) {q₁ q₂ : ι → ℝ}
    (hq₁ : ∀ x, 0 ≤ q₁ x) (hq₁_sum : ∑ x, q₁ x = 1)
    (hq₂ : ∀ x, 0 ≤ q₂ x) (hq₂_sum : ∑ x, q₂ x = 1) :
    l1VecNorm (∑ x : ι, (q₁ x - q₂ x) • τ x) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ l1VecNorm (τ p.1 - τ p.2)) := by
  have hcouple : ∀ z : ι, (∑ x : ι, (q₁ x - q₂ x) • τ x) z =
      ∑ x : ι, ∑ y : ι, (q₁ x * q₂ y) * (τ x z - τ y z) := fun z ↦ by
    have h1 : ∑ x : ι, q₁ x * τ x z = ∑ x : ι, ∑ y : ι, q₁ x * q₂ y * τ x z :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum, hq₂_sum, mul_one]
    have h2 : ∑ y : ι, q₂ y * τ y z = ∑ x : ι, ∑ y : ι, q₁ x * q₂ y * τ y z := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hq₁_sum, one_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ ↦ (mul_sub _ _ _).symm
  have hprod : ∑ x : ι, ∑ y : ι, q₁ x * q₂ y = 1 := by
    simp_rw [← Finset.mul_sum, hq₂_sum, mul_one, hq₁_sum]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ l1VecNorm (τ p.1 - τ p.2))
  rw [l1VecNorm_def]
  calc ∑ z : ι, |(∑ x : ι, (q₁ x - q₂ x) • τ x) z|
      = ∑ z : ι, |∑ x : ι, ∑ y : ι, (q₁ x * q₂ y) * (τ x z - τ y z)| :=
          Finset.sum_congr rfl fun z _ ↦ by rw [hcouple z]
    _ ≤ ∑ z : ι, ∑ x : ι, ∑ y : ι, (q₁ x * q₂ y) * |τ x z - τ y z| := Finset.sum_le_sum fun z _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hq₁ x) (hq₂ y))]
    _ = ∑ x : ι, ∑ y : ι, (q₁ x * q₂ y) * l1VecNorm (τ x - τ y) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum, l1VecNorm_def]; rfl
    _ ≤ ∑ x : ι, ∑ y : ι, (q₁ x * q₂ y) * M :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun p : ι × ι ↦ l1VecNorm (τ p.1 - τ p.2))
              (Finset.mem_univ (x, y))) (mul_nonneg (hq₁ x) (hq₂ y))
    _ = (∑ x : ι, ∑ y : ι, q₁ x * q₂ y) * M := by simp_rw [← Finset.sum_mul]
    _ = M := by rw [hprod, one_mul]

/-- **Courtois–Semal `ℓ¹` diameter bound**: for any row-substochastic matrix `G` with
`perronRoot G < 1` and any `ϕ₁, ϕ₂ ∈ majorizingStationarySet G`, `l1VecNorm (ϕ₁ - ϕ₂)` is bounded
by the maximum pairwise `ℓ¹` distance between normalized resolvent rows `courtoisSemalRow G x`. -/
theorem l1VecNorm_sub_le_sup'_courtoisSemalRow [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.IsRowSubstochastic) (hρ : perronRoot G < 1) {ϕ₁ ϕ₂ : ι → ℝ}
    (hϕ₁ : ϕ₁ ∈ majorizingStationarySet G) (hϕ₂ : ϕ₂ ∈ majorizingStationarySet G) :
    l1VecNorm (ϕ₁ - ϕ₂) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × ι ↦ l1VecNorm (courtoisSemalRow G p.1 - courtoisSemalRow G p.2)) := by
  rw [courtois_semal_majorizingStationarySet_eq hG hρ] at hϕ₁ hϕ₂
  obtain ⟨lam₁, hlam₁_nn, hlam₁_sum, rfl⟩ := hϕ₁
  obtain ⟨lam₂, hlam₂_nn, hlam₂_sum, rfl⟩ := hϕ₂
  have hsub : (∑ x : ι, lam₁ x • courtoisSemalRow G x) -
      (∑ x : ι, lam₂ x • courtoisSemalRow G x) =
      ∑ x : ι, (lam₁ x - lam₂ x) • courtoisSemalRow G x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ (sub_smul _ _ _).symm
  rw [hsub]
  exact l1VecNorm_sum_sub_smul_le_sup' (courtoisSemalRow G) hlam₁_nn hlam₁_sum hlam₂_nn hlam₂_sum

end L1Diameter
end Bounds

/-! ### 4. Concrete `Fin 2` positive and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness on `Matrix.finTwoSubstochastic = ![![1/2, 1/4], ![1/4, 1/2]]`: its
extreme Courtois–Semal vectors are `![2/3, 1/3]` and `![1/3, 2/3]`, witnessing nontriviality of
`majorizingStationarySet finTwoSubstochastic` and exact `ℓ¹` diameter `2 / 3`. -/
theorem exists_nontrivial_majorizingStationarySet_finTwo :
    ∃ ϕ₀ ϕ₁ : Fin 2 → ℝ,
      ϕ₀ = courtoisSemalRow finTwoSubstochastic 0 ∧ ϕ₁ = courtoisSemalRow finTwoSubstochastic 1 ∧
      ϕ₀ = ![(2 / 3 : ℝ), 1 / 3] ∧ ϕ₁ = ![(1 / 3 : ℝ), 2 / 3] ∧
      ϕ₀ ∈ majorizingStationarySet finTwoSubstochastic ∧
      ϕ₁ ∈ majorizingStationarySet finTwoSubstochastic ∧ ϕ₀ ≠ ϕ₁ ∧
      l1VecNorm (ϕ₀ - ϕ₁) = 2 / 3 ∧
      ∀ ψ₁ ∈ majorizingStationarySet finTwoSubstochastic,
        ∀ ψ₂ ∈ majorizingStationarySet finTwoSubstochastic, l1VecNorm (ψ₁ - ψ₂) ≤ 2 / 3 := by
  obtain ⟨hstrict, _, _, _, _, _, hρ_lt, _, hinv_eq, _⟩ := finTwoSubstochastic_properties
  have hsub : finTwoSubstochastic.IsRowSubstochastic := hstrict.isRowSubstochastic
  have hrow0 : courtoisSemalRow finTwoSubstochastic 0 = ![(2 / 3 : ℝ), 1 / 3] := by
    ext y; rw [courtoisSemalRow_apply, hinv_eq]; fin_cases y <;> norm_num [Fin.sum_univ_two]
  have hrow1 : courtoisSemalRow finTwoSubstochastic 1 = ![(1 / 3 : ℝ), 2 / 3] := by
    ext y; rw [courtoisSemalRow_apply, hinv_eq]; fin_cases y <;> norm_num [Fin.sum_univ_two]
  have hmem0 := courtoisSemalRow_mem_majorizingStationarySet hsub hρ_lt 0
  have hmem1 := courtoisSemalRow_mem_majorizingStationarySet hsub hρ_lt 1
  have hne : courtoisSemalRow finTwoSubstochastic 0 ≠ courtoisSemalRow finTwoSubstochastic 1 := by
    intro heq; have h0 := congrFun heq 0; rw [hrow0, hrow1] at h0; norm_num at h0
  have hl1 : l1VecNorm
      (courtoisSemalRow finTwoSubstochastic 0 - courtoisSemalRow finTwoSubstochastic 1) =
        2 / 3 := by
    rw [hrow0, hrow1, l1VecNorm_def]; norm_num [Fin.sum_univ_two]
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin 2 × Fin 2 ↦ l1VecNorm (courtoisSemalRow finTwoSubstochastic p.1 -
        courtoisSemalRow finTwoSubstochastic p.2)) ≤ 2 / 3 := by
    refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
    fin_cases i <;> fin_cases j
    · rw [sub_self, l1VecNorm_def]; norm_num
    · exact hl1.le
    · change l1VecNorm (courtoisSemalRow finTwoSubstochastic 1 -
          courtoisSemalRow finTwoSubstochastic 0) ≤ 2 / 3
      rw [hrow1, hrow0, l1VecNorm_def]; norm_num [Fin.sum_univ_two]
    · rw [sub_self, l1VecNorm_def]; norm_num
  refine ⟨_, _, rfl, rfl, hrow0, hrow1, hmem0, hmem1, hne, hl1,
    fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ (l1VecNorm_sub_le_sup'_courtoisSemalRow hsub hρ_lt hψ₁ hψ₂).trans hsup_le⟩

/-- **Sharpness of row-substochasticity**: if any row sum of `G` strictly exceeds `1`, no
row-stochastic matrix can dominate `G` entrywise, so `majorizingStationarySet G = ∅`. -/
theorem majorizingStationarySet_eq_empty_of_one_lt_rowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} {i₀ : ι} (hrow : 1 < ∑ j : ι, G i₀ j) :
    majorizingStationarySet G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ϕ hϕ ↦ ?_
  obtain ⟨_, _, P, hP_sto, hGP, _⟩ := mem_majorizingStationarySet_iff.mp hϕ
  have hle : ∑ j : ι, G i₀ j ≤ ∑ j : ι, P i₀ j := Finset.sum_le_sum fun j _ ↦ hGP i₀ j
  linarith [sum_row_of_mem_rowStochastic hP_sto i₀]

/-- Concrete `Fin 2` sharpness counterexample: `G₀ = ![![0, 2], ![0, 0]]` is entrywise nonnegative
with `perronRoot G₀ = 0 < 1`, yet `majorizingStationarySet G₀ = ∅` and
`courtoisSemalRow G₀ 0 ∉ majorizingStationarySet G₀`, showing row-substochasticity is essential in
`Matrix.courtois_semal_majorizingStationarySet_eq`. -/
theorem exists_nonneg_perronRoot_lt_one_majorizingStationarySet_eq_empty_finTwo :
    ∃ G₀ : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ G₀ i j) ∧ ¬ G₀.IsRowSubstochastic ∧ perronRoot G₀ = 0 ∧ perronRoot G₀ < 1 ∧
      majorizingStationarySet G₀ = ∅ ∧ courtoisSemalRow G₀ 0 ∉ majorizingStationarySet G₀ := by
  let G₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![0, 0]]
  have hnn : ∀ i j : Fin 2, 0 ≤ G₀ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [G₀]
  have hrow0 : 1 < ∑ j : Fin 2, G₀ 0 j := by norm_num [G₀, Fin.sum_univ_two]
  have hnot_sub : ¬ G₀.IsRowSubstochastic := fun hsub ↦ hrow0.not_ge (hsub.rowSum_le_one 0)
  have htri : G₀.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [G₀] at hij ⊢
  have hρ : perronRoot G₀ = 0 := by
    rw [perronRoot_of_isUpperTriangular hnn htri]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [G₀]
    · exact le_trans (by norm_num [G₀])
        (Finset.le_sup' (f := fun i : Fin 2 ↦ G₀ i i) (Finset.mem_univ 0))
  have hempty : majorizingStationarySet G₀ = ∅ :=
    majorizingStationarySet_eq_empty_of_one_lt_rowSum hrow0
  refine ⟨G₀, hnn, hnot_sub, hρ, by rw [hρ]; exact zero_lt_one, hempty, ?_⟩
  rw [hempty]; exact Set.notMem_empty _

end Witnesses

end Matrix
