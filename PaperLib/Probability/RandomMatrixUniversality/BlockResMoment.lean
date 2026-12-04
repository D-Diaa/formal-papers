/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeShiftInvariance

/-!
# Truncated-Cap Moment Reduction for Interior Block Resolvents

Provides quantitative truncation bounds comparing `blockResProd` at large cap `M₁` against a fixed
cap `M₀ ≤ M₁`, reducing smooth-cap truncation error `O(1 / M₀)` to the `(k + 1)`-th moment of
`imResBlk`:
1. `abs_blockResProd_sub_prod_imResBlk_le`: pointwise comparison with the uncapped product.
2. `abs_blockResProd_sub_cap_le`: pointwise comparison between two smooth caps `0 < M₀ ≤ M₁`.
3. `abs_integral_blockResProd_sub_cap_of_moment_le`: expectation-level `2 * k² * C_mom / M₀` bound
   for any probability measure with uniform `(k + 1)`-th moment bound on `imResBlk`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ProbabilityTheory

private lemma abs_finset_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b y : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ y i) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ y i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤
      ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, y j := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have ha_x := ha x (Finset.mem_insert_self x s)
    have hb_x := hb x (Finset.mem_insert_self x s)
    have ha_s : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ y i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ y i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih ha_s hb_s
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hy_x : 0 ≤ y x := (ha_x.1).trans ha_x.2
    have hprod_b : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg fun i hi ↦ (hb_s i hi).1
    have hprod_b_le : ∏ i ∈ s, b i ≤ ∏ i ∈ s, y i :=
      Finset.prod_le_prod₀ (fun i hi ↦ (hb_s i hi).1) fun i hi ↦ (hb_s i hi).2
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    have h1 : |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| ≤
        y x * ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, y j := by
      rw [abs_mul, abs_of_nonneg ha_x.1]
      exact mul_le_mul ha_x.2 ih' (abs_nonneg _) hy_x
    have h2 : |(a x - b x) * ∏ i ∈ s, b i| ≤ |a x - b x| * ∏ i ∈ s, y i := by
      rw [abs_mul, abs_of_nonneg hprod_b]
      exact mul_le_mul_of_nonneg_left hprod_b_le (abs_nonneg _)
    have hsum_eq : ∑ i ∈ insert x s, |a i - b i| * ∏ j ∈ (insert x s).erase i, y j =
        |a x - b x| * ∏ j ∈ s, y j +
          y x * ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, y j := by
      rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hxi : x ≠ i := fun h ↦ hx (h ▸ hi)
      rw [Finset.erase_insert_of_ne hxi,
        Finset.prod_insert (fun h ↦ hx (Finset.mem_of_mem_erase h))]
      ring
    rw [hsplit, hsum_eq]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])

private lemma sq_mul_prod_erase_le_sum_pow {k : ℕ} (hk : 1 ≤ k) {y : Fin k → ℝ}
    (hy : ∀ r, 0 ≤ y r) (r : Fin k) :
    y r ^ 2 * ∏ s ∈ Finset.univ.erase r, y s ≤ ∑ s : Fin k, y s ^ (k + 1) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' hne y
  let M : ℝ := Finset.univ.sup' hne y
  have hM_nn : 0 ≤ M := (hy s₀).trans_eq hs₀.symm
  have hy_le : ∀ s : Fin k, y s ≤ M := fun s ↦ Finset.le_sup' y (Finset.mem_univ s)
  have hcard : (Finset.univ.erase r : Finset (Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  have hp1 : y r ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith only [hy r, hM_nn]) (hy_le r)
  have hp2 : ∏ s ∈ Finset.univ.erase r, y s ≤ M ^ (k - 1) := by
    calc ∏ s ∈ Finset.univ.erase r, y s
        ≤ ∏ _s ∈ Finset.univ.erase r, M :=
          Finset.prod_le_prod₀ (fun s _ ↦ hy s) fun s _ ↦ hy_le s
      _ = M ^ (Finset.univ.erase r : Finset (Fin k)).card := Finset.prod_const M
      _ = M ^ (k - 1) := by rw [hcard]
  have hexp : 2 + (k - 1) = k + 1 := by omega
  have hMpow : M ^ (k + 1) = y s₀ ^ (k + 1) := by rw [← hs₀]
  calc y r ^ 2 * ∏ s ∈ Finset.univ.erase r, y s
      ≤ M ^ 2 * M ^ (k - 1) :=
        mul_le_mul hp1 hp2 (Finset.prod_nonneg fun s _ ↦ hy s) (sq_nonneg M)
    _ = M ^ (k + 1) := by rw [← pow_add, hexp]
    _ = y s₀ ^ (k + 1) := hMpow
    _ ≤ ∑ s : Fin k, y s ^ (k + 1) :=
        Finset.single_le_sum (fun s _ ↦ pow_nonneg (hy s) (k + 1)) (Finset.mem_univ s₀)

/-- Pointwise truncation error between `blockResProd` with smooth cap `M` and the uncapped
product `∏ r, imResBlk ρ₀ N K (x r) η E' u`. -/
theorem abs_blockResProd_sub_prod_imResBlk_le {ρ₀ η M : ℝ}
    (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η) (hM : 0 < M) (N K : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → ℝ) (E' : ℝ) (u : Fin K → ℝ) :
    |blockResProd ρ₀ N K k x η M E' u - ∏ r : Fin k, imResBlk ρ₀ N K (x r) η E' u| ≤
      ((k : ℝ) / M) * ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) := by
  let y : Fin k → ℝ := fun r ↦ imResBlk ρ₀ N K (x r) η E' u
  have hy_nn : ∀ r, 0 ≤ y r := fun r ↦ imResBlk_nonneg hρ hη N K (x r) E' u
  let a : Fin k → ℝ := fun r ↦ smoothCap M (y r)
  have ha_bd : ∀ r ∈ (Finset.univ : Finset (Fin k)), 0 ≤ a r ∧ a r ≤ y r := fun r _ ↦
    ⟨smoothCap_nonneg hM (hy_nn r), smoothCap_le_self_of_nonneg hM (hy_nn r)⟩
  have hy_bd : ∀ r ∈ (Finset.univ : Finset (Fin k)), 0 ≤ y r ∧ y r ≤ y r := fun r _ ↦
    ⟨hy_nn r, le_rfl⟩
  have hprod := abs_finset_prod_sub_prod_le Finset.univ ha_bd hy_bd
  rw [blockResProd_def]
  calc |∏ r : Fin k, a r - ∏ r : Fin k, y r|
      ≤ ∑ r : Fin k, |a r - y r| * ∏ s ∈ Finset.univ.erase r, y s := hprod
    _ ≤ ∑ r : Fin k, (y r ^ 2 / M) * ∏ s ∈ Finset.univ.erase r, y s := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun s _ ↦ hy_nn s)
        rw [abs_sub_comm]
        exact abs_sub_smoothCap_le_sq_div hM (hy_nn r)
    _ = (1 / M) * ∑ r : Fin k, y r ^ 2 * ∏ s ∈ Finset.univ.erase r, y s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ (1 / M) * ∑ _r : Fin k, ∑ s : Fin k, y s ^ (k + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
        exact sq_mul_prod_erase_le_sum_pow hk hy_nn r
    _ = ((k : ℝ) / M) * ∑ s : Fin k, y s ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Pointwise truncation error between `blockResProd` with smooth caps `M₁` and `M₀ ≤ M₁`. -/
theorem abs_blockResProd_sub_cap_le {ρ₀ η M₀ M₁ : ℝ}
    (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η) (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁)
    (N K : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (E' : ℝ) (u : Fin K → ℝ) :
    |blockResProd ρ₀ N K k x η M₁ E' u - blockResProd ρ₀ N K k x η M₀ E' u| ≤
      (2 * (k : ℝ) / M₀) * ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) := by
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hM₀ hM₀₁
  have h1 := abs_blockResProd_sub_prod_imResBlk_le hρ hη hM₁ N K hk x E' u
  have h0 := abs_blockResProd_sub_prod_imResBlk_le hρ hη hM₀ N K hk x E' u
  have hsum_nn : 0 ≤ ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) :=
    Finset.sum_nonneg fun r _ ↦ pow_nonneg (imResBlk_nonneg hρ hη N K (x r) E' u) (k + 1)
  have h1' : ((k : ℝ) / M₁) * ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) ≤
      ((k : ℝ) / M₀) * ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hM₀ hM₀₁) hsum_nn
  have htri := abs_sub_le
    (blockResProd ρ₀ N K k x η M₁ E' u)
    (∏ r : Fin k, imResBlk ρ₀ N K (x r) η E' u)
    (blockResProd ρ₀ N K k x η M₀ E' u)
  rw [abs_sub_comm (∏ r : Fin k, imResBlk ρ₀ N K (x r) η E' u)] at htri
  linarith only [htri, h1, h0, h1', show (k : ℝ) / M₀ *
      ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) +
      (k : ℝ) / M₀ * ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) =
    (2 * (k : ℝ) / M₀) * ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) by ring]

/-- Expectation-level smooth-cap truncation bound from a uniform `(k + 1)`-th moment bound
on `imResBlk`. -/
theorem abs_integral_blockResProd_sub_cap_of_moment_le {K : ℕ} {μ : Measure (Fin K → ℝ)}
    [IsProbabilityMeasure μ] {ρ₀ η M₀ M₁ C_mom : ℝ}
    (hρ : 0 ≤ ρ₀) (hη : 0 < η) (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁)
    {N k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (E' : ℝ)
    (hmom : ∀ r : Fin k,
      Integrable (fun u ↦ (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1)) μ ∧
      ∫ u, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) ∂μ ≤ C_mom) :
    |(∫ u, blockResProd ρ₀ N K k x η M₁ E' u ∂μ) -
     (∫ u, blockResProd ρ₀ N K k x η M₀ E' u ∂μ)| ≤
      2 * (k : ℝ) ^ 2 * C_mom / M₀ := by
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hM₀ hM₀₁
  have hi1 : Integrable (blockResProd ρ₀ N K k x η M₁ E') μ :=
    Integrable.of_bound
      ((continuous_blockResProd ρ₀ N K k x hη.ne' hM₁.ne').comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (((4 / 3 : ℝ) * M₁) ^ k)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]
        exact abs_blockResProd_le hρ hη.le hM₁ N K k x E' u)
  have hi0 : Integrable (blockResProd ρ₀ N K k x η M₀ E') μ :=
    Integrable.of_bound
      ((continuous_blockResProd ρ₀ N K k x hη.ne' hM₀.ne').comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (((4 / 3 : ℝ) * M₀) ^ k)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]
        exact abs_blockResProd_le hρ hη.le hM₀ N K k x E' u)
  have hi_sum : Integrable (fun u ↦ (2 * (k : ℝ) / M₀) *
      ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1)) μ :=
    (integrable_finsetSum Finset.univ fun r _ ↦ (hmom r).1).const_mul _
  calc |(∫ u, blockResProd ρ₀ N K k x η M₁ E' u ∂μ) -
        (∫ u, blockResProd ρ₀ N K k x η M₀ E' u ∂μ)|
      = |∫ u, (blockResProd ρ₀ N K k x η M₁ E' u - blockResProd ρ₀ N K k x η M₀ E' u) ∂μ| := by
        rw [integral_sub hi1 hi0]
    _ ≤ ∫ u, |blockResProd ρ₀ N K k x η M₁ E' u - blockResProd ρ₀ N K k x η M₀ E' u| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u, (2 * (k : ℝ) / M₀) *
          ∑ r : Fin k, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) ∂μ :=
        integral_mono (hi1.sub hi0).abs hi_sum fun u ↦
          abs_blockResProd_sub_cap_le hρ hη.le hM₀ hM₀₁ N K hk x E' u
    _ = (2 * (k : ℝ) / M₀) *
          ∑ r : Fin k, ∫ u, (imResBlk ρ₀ N K (x r) η E' u) ^ (k + 1) ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ (hmom r).1]
    _ ≤ (2 * (k : ℝ) / M₀) * ∑ _r : Fin k, C_mom := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ (hmom r).2) (by positivity)
    _ = 2 * (k : ℝ) ^ 2 * C_mom / M₀ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end ProbabilityTheory
