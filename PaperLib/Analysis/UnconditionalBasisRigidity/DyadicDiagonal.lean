module

public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicPacking
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicKhintchine
import PaperLib.Analysis.UnconditionalBasisRigidity.GrothendieckLpOne

/-!
# Diagonalization & Grothendieck Bounds for Dyadic Square-Function Bases

Helper module for `DyadicRigidity`: establishes the sub-interval opposite bound, continuous
`ℓ^q` (`p < q ≤ 1`) coordinate bounds, Grothendieck's column `ℓ^1` bound, and double-Rademacher
`ℓ^2`-Khintchine diagonalization in both directions.
-/

public section

open Filter Finset Function Topology
open scoped ENNReal lp

namespace PolydiscHardy

section SubIntervalOpposite

/-- Opposite bound to `dyadicSquarePow_le_of_subIntervals`: mapping each rectangle `R` to an
`m`-step subinterval in coordinate `0` increases `dyadicSquarePow p` by at most `2 ^ m`. -/
theorem dyadicSquarePow_image_subIntervals_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (m : ℕ)
    (Φ : DyadicRect d → DyadicRect d)
    (hΦ0 : ∀ R, Φ R ⟨0, hd⟩ ∈ (R ⟨0, hd⟩).subIntervals m)
    (hΦrest : ∀ R (i : Fin d), i ≠ ⟨0, hd⟩ → Φ R i = R i)
    (F : Finset (DyadicRect d)) (w : DyadicRect d → ℝ) (_hw : ∀ R ∈ F, 0 ≤ w R) :
    dyadicSquarePow p (F.image Φ) (fun Q ↦ ∑ R ∈ F.filter (fun R ↦ Φ R = Q), w R) ≤
      (2 : ℝ) ^ m * dyadicSquarePow p F w := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have hΦ_inj : Injective Φ := by
    intro R₁ R₂ heq
    funext i
    by_cases hi : i = i₀
    · subst hi
      exact DyadicInterval.eq_of_mem_subIntervals (hΦ0 R₁) (heq ▸ hΦ0 R₂)
    · have := congrFun heq i
      rw [hΦrest R₁ i hi, hΦrest R₂ i hi] at this; exact this
  let wΦ : DyadicRect d → ℝ := fun Q ↦ ∑ R ∈ F.filter (fun R ↦ Φ R = Q), w R
  have hwΦ : ∀ R ∈ F, wΦ (Φ R) = w R := fun R hR ↦ by
    dsimp [wΦ]
    rw [sum_eq_single R]
    · intro R' hR' hne
      exfalso; exact hne (hΦ_inj (mem_filter.mp hR').2)
    · intro hnot; exfalso; exact hnot (mem_filter.mpr ⟨hR, rfl⟩)
  have hvol : ∀ R : DyadicRect d, (Φ R).vol = ((2 : ℝ) ^ m)⁻¹ * R.vol := fun R ↦ by
    rw [DyadicRect.vol_def, DyadicRect.vol_def,
      ← mul_prod_erase univ (fun i : Fin d ↦ (Φ R i).len) (mem_univ i₀),
      ← mul_prod_erase univ (fun i : Fin d ↦ (R i).len) (mem_univ i₀),
      DyadicInterval.len_of_mem_subIntervals (hΦ0 R), mul_assoc]
    congr 2
    refine prod_congr rfl fun i hi ↦ ?_
    rw [hΦrest R i (mem_erase.mp hi).1]
  have hvol_rpow : ∀ R : DyadicRect d,
      (Φ R).vol ^ (-(2 / p)) = ((2 : ℝ) ^ m) ^ (2 / p) * R.vol ^ (-(2 / p)) := fun R ↦ by
    rw [hvol R, Real.mul_rpow (by positivity) R.vol_nonneg,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  let N := max (DyadicRect.maxLevel F) (DyadicRect.maxLevel (F.image Φ))
  rw [dyadicSquarePow_eq_gridAvg p (F.image Φ) wΦ (le_max_right _ _),
    dyadicSquarePow_eq_gridAvg p F w (le_max_left _ _), ← dyadicGridAvg_const_mul]
  refine dyadicGridAvg_mono N fun x ↦ ?_
  have hsq_le : dyadicSqAt p (F.image Φ) wΦ N x ≤
      ((2 : ℝ) ^ m) ^ (2 / p) * dyadicSqAt p F w N x := by
    rw [dyadicSqAt_def, dyadicSqAt_def, sum_image (fun _ _ _ _ h ↦ hΦ_inj h), mul_sum]
    refine sum_le_sum fun R hR ↦ ?_
    rw [hwΦ R hR, hvol_rpow R]
    split_ifs with h1 h2
    · linarith only [show (w R) ^ 2 * (((2 : ℝ) ^ m) ^ (2 / p) * R.vol ^ (-(2 / p))) =
        ((2 : ℝ) ^ m) ^ (2 / p) * ((w R) ^ 2 * R.vol ^ (-(2 / p))) by ring]
    · exfalso; apply h2
      intro i
      by_cases hi : i = i₀
      · subst hi
        exact DyadicInterval.memGrid_of_contains
          ((DyadicInterval.mem_subIntervals_iff).mp (hΦ0 R)).2 (h1 i₀)
      · exact hΦrest R i hi ▸ h1 i
    · exact mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _))
    · rw [mul_zero]
  have hpow := Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _) hsq_le (half_pos hp).le
  rw [Real.mul_rpow (by positivity) (dyadicSqAt_nonneg _ _ _ _ _),
    ← Real.rpow_mul (by positivity), show (2 / p) * (p / 2) = 1 by field_simp [hp.ne'],
    Real.rpow_one] at hpow
  exact hpow

end SubIntervalOpposite

section Helpers

/-- Elementary pigeonhole extraction from a series summing to `1` under an `ℓ^q` (`0 < q < 1`)
row bound and uniform entry bounds: there exists an index where both factors are bounded below. -/
lemma exists_large_pair_of_hasSum_one {ι 𝕜 : Type*} [RCLike 𝕜]
    {a b : ι → 𝕜} (hsum : HasSum (fun i ↦ a i * b i) 1)
    {q Mq Ma Mb : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hMq : 0 < Mq) (hMa : 0 < Ma) (hMb : 0 < Mb)
    (hsum_q : ∀ F : Finset ι, ∑ i ∈ F, ‖a i‖ ^ q ≤ Mq)
    (ha_le : ∀ i, ‖a i‖ ≤ Ma) (hb_le : ∀ i, ‖b i‖ ≤ Mb) :
    ∃ i : ι, ((3 * Mq * Mb)⁻¹) ^ (1 / (1 - q)) ≤ ‖a i‖ ∧
      (3 * Mq * Ma ^ (1 - q))⁻¹ ≤ ‖b i‖ := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
  obtain ⟨F, hF⟩ := hsum (1 / 2 : ℝ) (by norm_num)
  have hFhalf : (1 / 2 : ℝ) ≤ ∑ i ∈ F, ‖a i * b i‖ := by
    have hdist : ‖(∑ i ∈ F, a i * b i) - 1‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hF F subset_rfl
    have hrev : 1 - ‖∑ i ∈ F, a i * b i‖ ≤ ‖(∑ i ∈ F, a i * b i) - 1‖ := by
      have h1 : (1 : ℝ) = ‖(1 : 𝕜)‖ := by simp
      calc 1 - ‖∑ i ∈ F, a i * b i‖ = ‖(1 : 𝕜)‖ - ‖∑ i ∈ F, a i * b i‖ := by rw [← h1]
        _ ≤ ‖(1 : 𝕜) - ∑ i ∈ F, a i * b i‖ := norm_sub_norm_le _ _
        _ = ‖(∑ i ∈ F, a i * b i) - 1‖ := norm_sub_rev _ _
    exact (by linarith : (1 / 2 : ℝ) ≤ ‖∑ i ∈ F, a i * b i‖).trans (norm_sum_le F _)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hex : ∃ i ∈ F, (3 * Mq)⁻¹ < ‖a i‖ ^ (1 - q) * ‖b i‖ := by
    by_contra hnot
    push Not at hnot
    have hle : ∑ i ∈ F, ‖a i * b i‖ ≤ (3 * Mq)⁻¹ * Mq := by
      calc ∑ i ∈ F, ‖a i * b i‖
          = ∑ i ∈ F, ‖a i‖ ^ q * (‖a i‖ ^ (1 - q) * ‖b i‖) := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, ← mul_assoc]
            rcases (norm_nonneg (a i)).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hq0.ne']; simp
            · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
        _ ≤ ∑ i ∈ F, ‖a i‖ ^ q * (3 * Mq)⁻¹ :=
            sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hnot i hi) (by positivity)
        _ = (3 * Mq)⁻¹ * ∑ i ∈ F, ‖a i‖ ^ q := by rw [← sum_mul, mul_comm]
        _ ≤ (3 * Mq)⁻¹ * Mq := mul_le_mul_of_nonneg_left (hsum_q F) (by positivity)
    have hthird : (3 * Mq)⁻¹ * Mq = 1 / 3 := by field_simp [hMq.ne']
    linarith
  obtain ⟨i, _, hi⟩ := hex
  refine ⟨i, ?_, ?_⟩
  · have h1 : (3 * Mq)⁻¹ ≤ ‖a i‖ ^ (1 - q) * Mb :=
      hi.le.trans (mul_le_mul_of_nonneg_left (hb_le i) (by positivity))
    have h2 : (3 * Mq * Mb)⁻¹ ≤ ‖a i‖ ^ (1 - q) := by
      rw [mul_inv]
      have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hMb.le)
      rwa [mul_assoc, mul_inv_cancel₀ hMb.ne', mul_one] at hmul
    have h3 := Real.rpow_le_rpow (by positivity) h2 (one_div_pos.mpr h1q).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h1q.ne', Real.rpow_one] at h3
  · have hMa_pow : ‖a i‖ ^ (1 - q) ≤ Ma ^ (1 - q) :=
      Real.rpow_le_rpow (norm_nonneg _) (ha_le i) h1q.le
    have h1 : (3 * Mq)⁻¹ ≤ Ma ^ (1 - q) * ‖b i‖ :=
      hi.le.trans (mul_le_mul_of_nonneg_right hMa_pow (norm_nonneg _))
    rw [mul_inv]
    have hpos : 0 < Ma ^ (1 - q) := Real.rpow_pos_of_pos hMa _
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_comm] at hmul

/-- Iterated `KX`-quasi-triangle inequality over `range K`:
`‖∑ k ∈ range K, v k‖ ≤ KX ^ K * ∑ k ∈ range K, ‖v k‖`. -/
lemma norm_sum_range_le_quasi {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) (v : ℕ → X) (K : ℕ) :
    ‖∑ k ∈ range K, v k‖ ≤ KX ^ K * ∑ k ∈ range K, ‖v k‖ := by
  have hKX1 : 1 ≤ KX := hX.one_le
  have hKX0 : 0 ≤ KX := zero_le_one.trans hKX1
  induction K with
  | zero => simp [hX.norm_zero]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h1 : ‖(∑ k ∈ range n, v k) + v n‖ ≤ KX * (‖∑ k ∈ range n, v k‖ + ‖v n‖) :=
      hX.norm_add_le _ _
    have h2 : ‖∑ k ∈ range n, v k‖ + ‖v n‖ ≤ KX ^ n * ((∑ k ∈ range n, ‖v k‖) + ‖v n‖) := by
      rw [mul_add]
      exact add_le_add ih (le_mul_of_one_le_left (hX.norm_nonneg _) (one_le_pow₀ hKX1))
    calc ‖(∑ k ∈ range n, v k) + v n‖
        ≤ KX * (KX ^ n * ((∑ k ∈ range n, ‖v k‖) + ‖v n‖)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hKX0)
      _ = KX ^ (n + 1) * ((∑ k ∈ range n, ‖v k‖) + ‖v n‖) := by rw [pow_succ']; ring

/-- `dyadicGridAvg` commutes with finite sums. -/
private lemma dyadicGridAvg_sum {d N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin d → Fin (2 ^ N)) → ℝ) :
    dyadicGridAvg N (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, dyadicGridAvg N (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [sum_empty]
    exact dyadicGridAvg_const N 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [dyadicGridAvg_add, ih]

/-- Coordinate functional bound for a seminormalized quasi-unconditional basis. -/
lemma coord_norm_le_of_basis {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)}
    {K c : ℝ} (hc : 0 < c) (hlow : ∀ n, c ≤ ‖u n‖)
    (hmult : ∀ (y : X) (σ : Finset ℕ) (β : ℕ → 𝕜), (∀ i ∈ σ, ‖β i‖ ≤ 1) →
      ‖∑ i ∈ σ, (β i * eu i y) • u i‖ ≤ K * ‖y‖) (y : X) (n : ℕ) :
    ‖eu n y‖ ≤ (K / c) * ‖y‖ := by
  have h1 := hmult y {n} (fun _ ↦ 1) (fun _ _ ↦ by simp)
  simp only [sum_singleton, one_mul, hX.norm_smul] at h1
  have h2 : ‖eu n y‖ * c ≤ K * ‖y‖ :=
    (mul_le_mul_of_nonneg_left (hlow n) (norm_nonneg _)).trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]; exact h2

/-- Step U1: For any `q > p`, coordinate sums against a `dyadicSquareNorm p`-equivalent basis
satisfy `∑ R ∈ F, ‖eu (e R) y‖ ^ q ≤ C * ‖y‖ ^ q`. -/
lemma sum_rpow_coord_le_of_dyadicEquiv {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Norm X] [UniformSpace X]
    {d : ℕ} {p q c_u K_u : ℝ} (hp : 0 < p) (hpq : p < q) (hcu : 0 < c_u) (hKu : 0 < K_u)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (e : DyadicRect d ≃ ℕ)
    (hmult : ∀ (y : X) (σ : Finset ℕ) (β : ℕ → 𝕜), (∀ i ∈ σ, ‖β i‖ ≤ 1) →
      ‖∑ i ∈ σ, (β i * eu i y) • u i‖ ≤ K_u * ‖y‖)
    (hu_lo : ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u (e R)‖)
    (y : X) (F : Finset (DyadicRect d)) :
    ∑ R ∈ F, ‖eu (e R) y‖ ^ q ≤
      ((2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
        ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p) * (K_u / c_u) ^ q) * ‖y‖ ^ q := by
  classical
  have hq : 0 < q := lt_trans hp hpq
  have hpack := sum_rpow_le_mul_dyadicSquareNorm_rpow hp hpq F
    (w := fun R ↦ ‖eu (e R) y‖) (fun _ _ ↦ norm_nonneg _)
  have hsum_eq : ∑ R ∈ F, eu (e R) y • u (e R) =
      ∑ n ∈ F.image e, ((1 : 𝕜) * eu n y) • u n := by
    rw [sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact sum_congr rfl fun _ _ ↦ by simp
  have hproj : ‖∑ R ∈ F, eu (e R) y • u (e R)‖ ≤ K_u * ‖y‖ := by
    rw [hsum_eq]; exact hmult y (F.image e) (fun _ ↦ 1) (fun _ _ ↦ by simp)
  have hsq : dyadicSquareNorm p F (fun R ↦ ‖eu (e R) y‖) ≤ (K_u / c_u) * ‖y‖ := by
    have h1 := (hu_lo F (fun R ↦ eu (e R) y)).trans hproj
    rw [div_mul_eq_mul_div, le_div_iff₀ hcu, mul_comm]; exact h1
  have hyn : 0 ≤ ‖y‖ := by
    have h0 := (mul_nonneg hcu.le (dyadicSquareNorm_nonneg p F (fun R ↦ ‖eu (e R) y‖))).trans
      ((hu_lo F (fun R ↦ eu (e R) y)).trans hproj)
    exact nonneg_of_mul_nonneg_right h0 hKu
  have hsq_q := Real.rpow_le_rpow (dyadicSquareNorm_nonneg _ _ _) hsq hq.le
  rw [Real.mul_rpow (by positivity) hyn] at hsq_q
  have hCpack_nn : 0 ≤ (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
      ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p) := by
    have h1 : (2 : ℝ) ^ (1 - q / p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (by rw [sub_lt_zero]; exact (one_lt_div hp).mpr hpq)
    have h2 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
    have h1' : 0 < 1 - (2 : ℝ) ^ (1 - q / p) := sub_pos.mpr h1
    have h2' : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr h2
    positivity
  calc ∑ R ∈ F, ‖eu (e R) y‖ ^ q
      ≤ ((2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
          ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p)) *
          (dyadicSquareNorm p F (fun R ↦ ‖eu (e R) y‖)) ^ q := hpack
    _ ≤ ((2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
          ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p)) * ((K_u / c_u) ^ q * ‖y‖ ^ q) :=
        mul_le_mul_of_nonneg_left hsq_q hCpack_nn
    _ = ((2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
          ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p) * (K_u / c_u) ^ q) * ‖y‖ ^ q := by ring

/-- Step U2 (Grothendieck column `ℓ^1` bound): for `0 < p < 1`, any seminormalized
quasi-unconditional basis `(x, ex)` satisfies `∑ n ∈ A, ‖ex n (u (e R))‖ ≤ C_G` uniformly in
`R : DyadicRect d` and finite `A : Finset ℕ`. -/
lemma grothendieck_column_lp_one_bound {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) {d : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    (e : DyadicRect d ≃ ℕ)
    {c_u C_u : ℝ} (hcu : 0 < c_u) (hCu : 0 < C_u)
    (hu_eq : ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u (e R)‖ ∧
      ‖∑ R ∈ F, a R • u (e R)‖ ≤ C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖))
    {x : ℕ → X} {ex : ℕ → (X →L[𝕜] 𝕜)}
    (hx : NormedSpace.IsSeminormalizedQuasiUnconditionalBasis x ex) :
    ∃ C_G > (0 : ℝ), ∀ (R : DyadicRect d) (A : Finset ℕ), ∑ n ∈ A, ‖ex n (u (e R))‖ ≤ C_G := by
  classical
  obtain ⟨hu_bio, hu_sum, K_u, hKu1, hu_mult⟩ :=
    (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨hx_bas, hx_semi⟩ := (NormedSpace.isSeminormalizedQuasiUnconditionalBasis_iff x ex).mp hx
  obtain ⟨hx_bio, _, K_x, hKx1, hx_mult⟩ :=
    (NormedSpace.isQuasiUnconditionalBasis_iff x ex).mp hx_bas
  obtain ⟨c_x, hcx, _, hx_norm⟩ := NormedSpace.isQuasiSeminormalizedSeq_iff.mp hx_semi
  have hKu : 0 < K_u := zero_lt_one.trans_le hKu1
  have hKx : 0 < K_x := zero_lt_one.trans_le hKx1
  have hu_upper : ∀ R : DyadicRect d, ‖u (e R)‖ ≤ C_u := fun R ↦ by
    have h1 := (hu_eq {R} (fun _ ↦ 1)).2
    have hsq : dyadicSquareNorm p {R} (fun _ ↦ (1 : ℝ)) = 1 := by
      have hp1' := dyadicSquarePow_singleton hp R (fun _ ↦ (1 : ℝ))
      rw [abs_one, Real.one_rpow, ← dyadicSquareNorm_rpow hp] at hp1'
      have h3 := congrArg (fun t : ℝ ↦ t ^ (1 / p)) hp1'
      rwa [← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _), mul_one_div_cancel hp.ne',
        Real.rpow_one, Real.one_rpow] at h3
    simpa [hsq] using h1
  let C_J : ℝ := (2 : ℝ) ^ (1 : ℝ) * ((1 - (2 : ℝ) ^ (1 - 1 / p))⁻¹) ^ d *
    ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (1 / p) * (K_u / c_u) ^ (1 : ℝ)
  have hCJ_pos : 0 < C_J := by
    have h1 : (2 : ℝ) ^ (1 - 1 / p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (by rw [sub_lt_zero]; exact (one_lt_div hp).mpr hp1)
    have h2 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
    have h1' : 0 < 1 - (2 : ℝ) ^ (1 - 1 / p) := sub_pos.mpr h1
    have h2' : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr h2
    dsimp [C_J]; positivity
  have hrow1 : ∀ (y : X) (F : Finset (DyadicRect d)), ∑ R ∈ F, ‖eu (e R) y‖ ≤ C_J * ‖y‖ := by
    intro y F
    have h := sum_rpow_coord_le_of_dyadicEquiv hp hp1 hcu hKu e hu_mult
      (fun F a ↦ (hu_eq F a).1) y F
    simpa [C_J, Real.rpow_one] using h
  let J : X → ℓ^1(DyadicRect d, 𝕜) := fun y ↦
    ⟨fun R ↦ eu (e R) y, memℓp_gen' (C := C_J * ‖y‖) fun F ↦ by
      simpa [ENNReal.toReal_one, Real.rpow_one] using hrow1 y F⟩
  have hJ_norm : ∀ y : X, ‖J y‖ ≤ C_J * ‖y‖ := fun y ↦ by
    refine lp.norm_le_of_forall_sum_le (by norm_num)
      (mul_nonneg hCJ_pos.le (hX.norm_nonneg y)) fun F ↦ ?_
    simpa [J, ENNReal.toReal_one, Real.rpow_one] using hrow1 y F
  have hJ_add : ∀ y₁ y₂ : X, J (y₁ + y₂) = J y₁ + J y₂ := fun y₁ y₂ ↦ by
    ext R; exact map_add (eu (e R)) y₁ y₂
  have hJ_smul : ∀ (a : 𝕜) (y : X), J (a • y) = a • J y := fun a y ↦ by
    ext R; exact map_smul (eu (e R)) a y
  have hJ_zero : J 0 = 0 := by ext R; exact map_zero (eu (e R))
  have hJ_sum : ∀ (s : Finset ℕ) (f : ℕ → X), J (∑ i ∈ s, f i) = ∑ i ∈ s, J (f i) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [hJ_zero]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hJ_add, ih]
  have hJ_u : ∀ R : DyadicRect d, J (u (e R)) = lp.single 1 R (1 : 𝕜) := fun R ↦ by
    ext Q
    change eu (e Q) (u (e R)) = lp.single (E := fun _ ↦ 𝕜) 1 R (1 : 𝕜) Q
    simp only [lp.single_apply, hu_bio (e Q) (e R), e.injective.eq_iff]
    by_cases h : Q = R <;> simp [h]
  let M_b : ℝ := (K_x / c_x) * C_u
  have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
  have hb_le : ∀ n R, ‖ex n (u (e R))‖ ≤ M_b := fun n R ↦
    (coord_norm_le_of_basis hX hcx (fun m ↦ (hx_norm m).1) hx_mult (u (e R)) n).trans
      (mul_le_mul_of_nonneg_left (hu_upper R) (by positivity))
  have hlp_norm : ∀ w : ℓ^1(DyadicRect d, 𝕜), HasSum (fun R ↦ ‖w R‖) ‖w‖ := fun w ↦ by
    simpa [ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) w
  have hsumm_φ : ∀ (n : ℕ) (w : ℓ^1(DyadicRect d, 𝕜)),
      Summable (fun R : DyadicRect d ↦ w R * ex n (u (e R))) := fun n w ↦
    Summable.of_norm_bounded ((hlp_norm w).summable.mul_left M_b) fun R ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hb_le n R) (norm_nonneg _)
  let φ : ℕ → StrongDual 𝕜 ℓ^1(DyadicRect d, 𝕜) := fun n ↦
    LinearMap.mkContinuous
      { toFun := fun w ↦ ∑' R : DyadicRect d, w R * ex n (u (e R))
        map_add' := fun w₁ w₂ ↦ by
          simp_rw [lp.coeFn_add, Pi.add_apply, add_mul]
          exact (hsumm_φ n w₁).tsum_add (hsumm_φ n w₂)
        map_smul' := fun c w ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
          exact tsum_mul_left }
      M_b fun w ↦
        tsum_of_norm_bounded ((hlp_norm w).mul_left M_b) fun R ↦ by
          rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hb_le n R) (norm_nonneg _)
  have hφ_J : ∀ (n : ℕ) (y : X), φ n (J y) = ex n y := fun n y ↦ by
    have hsum_R : HasSum (fun R : DyadicRect d ↦ eu (e R) y • u (e R)) y :=
      e.hasSum_iff.mpr (hu_sum y)
    have hmap : HasSum (fun R : DyadicRect d ↦ eu (e R) y * ex n (u (e R))) (ex n y) := by
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using
        hsum_R.map (ex n) (ex n).continuous
    exact hmap.tsum_eq
  let g : ℕ → ℓ^1(DyadicRect d, 𝕜) := fun n ↦ J (x n)
  have hortho : ∀ i j, φ i (g j) = (@Pi.single ℕ (fun _ ↦ 𝕜) _ (Classical.decEq ℕ) j 1) i := by
    intro i j
    rw [hφ_J, hx_bio i j]
    by_cases hij : i = j <;> simp [hij]
  have hlow : ∀ i, M_b⁻¹ ≤ ‖g i‖ := fun i ↦ by
    have h1 : (1 : ℝ) ≤ M_b * ‖g i‖ := by
      have hnorm : ‖φ i (g i)‖ = 1 := by rw [hφ_J, hx_bio i i]; simp
      rw [← hnorm]
      exact tsum_of_norm_bounded ((hlp_norm (g i)).mul_left M_b) fun R ↦ by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hb_le i R) (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMb_pos.le)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hMb_pos.ne', one_mul] at hmul
  let K_G : ℝ := C_J * K_x * C_u
  have hKG_pos : 0 < K_G := by dsimp [K_G]; positivity
  have hmult_lp : ∀ (A : Finset ℕ) (t : ℕ → 𝕜), (∀ i ∈ A, ‖t i‖ ≤ 1) →
      ∀ w : ℓ^1(DyadicRect d, 𝕜), ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K_G * ‖w‖ := by
    intro A t ht w
    let T : ℓ^1(DyadicRect d, 𝕜) →L[𝕜] ℓ^1(DyadicRect d, 𝕜) :=
      ∑ i ∈ A, t i • (φ i).smulRight (g i)
    have hT_apply : ∀ v : ℓ^1(DyadicRect d, 𝕜), T v = ∑ i ∈ A, t i • φ i v • g i := fun v ↦ by
      simp [T, ContinuousLinearMap.smulRight_apply]
    have hT_single : ∀ R : DyadicRect d, ‖T (lp.single 1 R (1 : 𝕜))‖ ≤ K_G := fun R ↦ by
      rw [hT_apply, ← hJ_u R]
      have hrew : ∑ i ∈ A, t i • φ i (J (u (e R))) • J (x i) =
          J (∑ i ∈ A, (t i * ex i (u (e R))) • x i) := by
        rw [hJ_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [hφ_J, hJ_smul, mul_smul]
      rw [hrew]
      calc ‖J (∑ i ∈ A, (t i * ex i (u (e R))) • x i)‖
          ≤ C_J * ‖∑ i ∈ A, (t i * ex i (u (e R))) • x i‖ := hJ_norm _
        _ ≤ C_J * (K_x * ‖u (e R)‖) :=
            mul_le_mul_of_nonneg_left (hx_mult (u (e R)) A t ht) hCJ_pos.le
        _ ≤ C_J * (K_x * C_u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_upper R) hKx.le) hCJ_pos.le
        _ = K_G := by dsimp [K_G]; ring
    have hsingle : HasSum (fun R : DyadicRect d ↦ w R • lp.single (E := fun _ ↦ 𝕜) 1 R 1) w := by
      simpa [← lp.single_smul, smul_eq_mul, mul_one] using lp.hasSum_single ENNReal.one_ne_top w
    have hTw : HasSum (fun R : DyadicRect d ↦ w R • T (lp.single 1 R 1)) (T w) := by
      simpa only [Function.comp_def, map_smul] using hsingle.map T T.continuous
    rw [← hT_apply w, ← hTw.tsum_eq]
    exact tsum_of_norm_bounded ((hlp_norm w).mul_left K_G) fun R ↦ by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hT_single R) (norm_nonneg _)
  refine ⟨16 * √2 * K_G ^ 2 / M_b⁻¹, by positivity, fun R A ↦ ?_⟩
  have hG := lp.sum_norm_apply_le_of_biorthogonal_lp_one hortho (inv_pos.mpr hMb_pos) hlow
    hKG_pos.le hmult_lp A (lp.single 1 R (1 : 𝕜))
  have hsingle_norm : ‖lp.single (E := fun _ : DyadicRect d ↦ 𝕜) 1 R (1 : 𝕜)‖ = 1 := by
    rw [lp.norm_single zero_lt_one, norm_one]
  rw [hsingle_norm, mul_one] at hG
  have hrew : ∑ n ∈ A, ‖ex n (u (e R))‖ = ∑ n ∈ A, ‖φ n (lp.single 1 R (1 : 𝕜))‖ :=
    sum_congr rfl fun n _ ↦ by rw [← hJ_u R, hφ_J]
  rw [hrew]; exact hG

/-- Step U3 (Direction 1): Lower diagonal bound `δ₁ ≤ ‖eu (e (g i)) (x (f i))‖` implies
`u ∘ e ∘ g` is dominated by `x ∘ f` via lower `ℓ^2`-Khintchine. -/
lemma rademacher_diag_dom_u_by_x {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) {d : ℕ} {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    (e : DyadicRect d ≃ ℕ)
    {c_u C_u : ℝ} (hcu : 0 < c_u) (hCu : 0 < C_u)
    (hu_eq : ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u (e R)‖ ∧
      ‖∑ R ∈ F, a R • u (e R)‖ ≤ C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖))
    {x : ℕ → X} {ex : ℕ → (X →L[𝕜] 𝕜)} (hx : NormedSpace.IsQuasiUnconditionalBasis x ex)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (f : I → ℕ) (g : I → DyadicRect d), Injective f → Injective g →
      (∀ i, δ₁ ≤ ‖eu (e (g i)) (x (f i))‖) → ∀ (c : I → 𝕜),
        ‖∑ i : I, c i • u (e (g i))‖ ≤ C * ‖∑ i : I, c i • x (f i)‖ := by
  classical
  obtain ⟨_, _, K_u, hKu1, hu_mult⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨_, _, K_x, hKx1, hx_mult⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff x ex).mp hx
  have hKu : 0 < K_u := zero_lt_one.trans_le hKu1
  have hKx : 0 < K_x := zero_lt_one.trans_le hKx1
  let Cpow : ℝ := (C_u * K_u * K_x / (c_u * δ₁)) ^ p * (3 : ℝ) ^ ((2 - p) / 2)
  have hCpow : 0 < Cpow := by dsimp [Cpow]; positivity
  refine ⟨Cpow ^ (1 / p), Real.rpow_pos_of_pos hCpow _, ?_⟩
  intro I _ _ f g hf hg hdiag c
  let F : Finset (DyadicRect d) := univ.image g
  let b : DyadicRect d → 𝕜 := fun Q ↦ if h : ∃ i, g i = Q then c (Classical.choose h) else 0
  have hb_g : ∀ i : I, b (g i) = c i := fun i ↦ by
    have h : ∃ j, g j = g i := ⟨i, rfl⟩
    dsimp only [b]; simp only [h, ↓reduceDIte]; rw [hg (Classical.choose_spec h)]
  have hsum_u : ∑ i : I, c i • u (e (g i)) = ∑ Q ∈ F, b Q • u (e Q) := by
    rw [sum_image (fun _ _ _ _ h ↦ hg h)]
    exact sum_congr rfl fun i _ ↦ by rw [hb_g i]
  have hu_up : ‖∑ i : I, c i • u (e (g i))‖ ^ p ≤
      C_u ^ p * dyadicSquarePow p F (fun Q ↦ ‖b Q‖) := by
    rw [hsum_u]
    have h1 := Real.rpow_le_rpow (hX.norm_nonneg _) (hu_eq F b).2 hp.le
    rwa [Real.mul_rpow hCu.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at h1
  let N := DyadicRect.maxLevel F
  let y : (I → Bool) → X := fun ε ↦ ∑ i : I, (radSign 𝕜 (ε i) * c i) • x (f i)
  have hy_bound : ∀ ε : I → Bool,
      dyadicSquarePow p F (fun R ↦ ‖eu (e R) (y ε)‖) ≤
        (K_u * K_x / c_u) ^ p * ‖∑ i : I, c i • x (f i)‖ ^ p := fun ε ↦ by
    have h1 := (hu_eq F (fun R ↦ eu (e R) (y ε))).1
    have hrew_u : ∑ R ∈ F, eu (e R) (y ε) • u (e R) =
        ∑ m ∈ F.image e, ((1 : 𝕜) * eu m (y ε)) • u m := by
      rw [sum_image (fun _ _ _ _ h ↦ e.injective h)]
      exact sum_congr rfl fun _ _ ↦ by simp
    have h2 : ‖∑ R ∈ F, eu (e R) (y ε) • u (e R)‖ ≤ K_u * ‖y ε‖ := by
      rw [hrew_u]; exact hu_mult (y ε) (F.image e) (fun _ ↦ 1) (fun _ _ ↦ by simp)
    let z := ∑ i : I, c i • x (f i)
    let β : ℕ → 𝕜 := fun n ↦ if h : ∃ i, f i = n then radSign 𝕜 (ε (Classical.choose h)) else 0
    have hβ : ∀ n ∈ univ.image f, ‖β n‖ ≤ 1 := fun n _ ↦ by
      dsimp only [β]; split_ifs with h
      · rw [norm_radSign]
      · simp
    have hrew_x : y ε = ∑ n ∈ univ.image f, (β n * ex n z) • x n := by
      rw [sum_image (fun _ _ _ _ h ↦ hf h)]
      refine sum_congr rfl fun i _ ↦ ?_
      have hex_f : ∃ j, f j = f i := ⟨i, rfl⟩
      have hβi : β (f i) = radSign 𝕜 (ε i) := by
        dsimp only [β]; simp only [hex_f, ↓reduceDIte]; rw [hf (Classical.choose_spec hex_f)]
      have heval : ex (f i) z = c i := by
        have hz_eq : z = ∑ n ∈ univ.image f,
            (if h : ∃ j, f j = n then c (Classical.choose h) else 0) • x n := by
          rw [sum_image (fun _ _ _ _ h ↦ hf h)]
          exact sum_congr rfl fun j _ ↦ by
            have hj : ∃ k, f k = f j := ⟨j, rfl⟩
            simp only [hj, ↓reduceDIte, hf (Classical.choose_spec hj)]
        rw [hz_eq, hx.eval_sum]
        have hmem : f i ∈ univ.image f := mem_image_of_mem f (mem_univ i)
        simp only [hmem, ↓reduceIte, hex_f, ↓reduceDIte, hf (Classical.choose_spec hex_f)]
      rw [hβi, heval]
    have h3 : ‖y ε‖ ≤ K_x * ‖z‖ := by rw [hrew_x]; exact hx_mult z (univ.image f) β hβ
    have h4 : dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (y ε)‖) ≤ (K_u * K_x / c_u) * ‖z‖ := by
      have hle := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hKu.le))
      rw [div_mul_eq_mul_div, le_div_iff₀ hcu]; linarith
    have hpow := Real.rpow_le_rpow (dyadicSquareNorm_nonneg _ _ _) h4 hp.le
    rwa [dyadicSquareNorm_rpow hp, Real.mul_rpow (by positivity) (hX.norm_nonneg z)] at hpow
  have hpt : ∀ t : Fin d → Fin (2 ^ N),
      (3 : ℝ) ^ (-(2 - p) / 2) * δ₁ ^ p * (dyadicSqAt p F (fun Q ↦ ‖b Q‖) N t) ^ (p / 2) ≤
        ((2 : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ ε : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (y ε)‖) N t) ^ (p / 2) := by
    intro t
    let v : I → DyadicRect d → 𝕜 := fun i R ↦
      if R.memGrid t then ((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * (c i * eu (e R) (x (f i))) else 0
    have hkh := rademacher_ell2_khintchine_lower hp hp2 F v
    have hlhs : δ₁ ^ 2 * dyadicSqAt p F (fun Q ↦ ‖b Q‖) N t ≤ ∑ R ∈ F, ∑ i : I, ‖v i R‖ ^ 2 := by
      rw [sum_comm, dyadicSqAt_def, sum_image (fun _ _ _ _ h ↦ hg h), mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hsing : ‖v i (g i)‖ ^ 2 ≤ ∑ R ∈ F, ‖v i R‖ ^ 2 :=
        single_le_sum (f := fun R ↦ ‖v i R‖ ^ 2) (fun R _ ↦ sq_nonneg _)
          (show g i ∈ F from mem_image_of_mem g (mem_univ i))
      refine le_trans ?_ hsing
      rw [hb_g i]
      dsimp only [v]
      split_ifs with hmem
      · rw [norm_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg (g i).vol_nonneg _), mul_pow, mul_pow,
          ← Real.rpow_natCast ((g i).vol ^ _), ← Real.rpow_mul (g i).vol_nonneg,
          show -(1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring]
        have hsq : δ₁ ^ 2 ≤ ‖eu (e (g i)) (x (f i))‖ ^ 2 :=
          pow_le_pow_left₀ hδ₁.le (hdiag i) 2
        calc δ₁ ^ 2 * (‖c i‖ ^ 2 * (g i).vol ^ (-(2 / p)))
            = (g i).vol ^ (-(2 / p)) * (‖c i‖ ^ 2 * δ₁ ^ 2) := by ring
          _ ≤ (g i).vol ^ (-(2 / p)) * (‖c i‖ ^ 2 * ‖eu (e (g i)) (x (f i))‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
                (Real.rpow_nonneg (g i).vol_nonneg _)
      · rw [mul_zero]; exact sq_nonneg _
    have hlhs_p : δ₁ ^ p * (dyadicSqAt p F (fun Q ↦ ‖b Q‖) N t) ^ (p / 2) ≤
        (∑ R ∈ F, ∑ i : I, ‖v i R‖ ^ 2) ^ (p / 2) := by
      have hpow := Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (dyadicSqAt_nonneg _ _ _ _ _))
        hlhs (half_pos hp).le
      rw [Real.mul_rpow (sq_nonneg _) (dyadicSqAt_nonneg _ _ _ _ _),
        ← Real.rpow_natCast δ₁ 2, ← Real.rpow_mul hδ₁.le,
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring] at hpow
      exact hpow
    have hrhs_eq : ∀ ε : I → Bool,
        ∑ R ∈ F, ‖∑ i : I, radSign 𝕜 (ε i) * v i R‖ ^ 2 =
          dyadicSqAt p F (fun R ↦ ‖eu (e R) (y ε)‖) N t := fun ε ↦ by
      rw [dyadicSqAt_def]
      refine sum_congr rfl fun R _ ↦ ?_
      dsimp only [v]
      by_cases hmem : R.memGrid t
      · simp only [hmem, ↓reduceIte]
        have hsum_i : ∑ i : I, radSign 𝕜 (ε i) *
            (((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * (c i * eu (e R) (x (f i)))) =
            ((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * eu (e R) (y ε) := by
          simp only [y, map_sum, map_smul, smul_eq_mul, mul_sum]
          refine sum_congr rfl fun i _ ↦ by ring
        rw [hsum_i, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg R.vol_nonneg _), mul_pow,
          ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg,
          show -(1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring, mul_comm]
      · simp [hmem]
    simp_rw [hrhs_eq] at hkh
    calc (3 : ℝ) ^ (-(2 - p) / 2) * δ₁ ^ p * (dyadicSqAt p F (fun Q ↦ ‖b Q‖) N t) ^ (p / 2)
        = (3 : ℝ) ^ (-(2 - p) / 2) * (δ₁ ^ p * (dyadicSqAt p F (fun Q ↦ ‖b Q‖) N t) ^ (p / 2)) := by
          ring
      _ ≤ (3 : ℝ) ^ (-(2 - p) / 2) * (∑ R ∈ F, ∑ i : I, ‖v i R‖ ^ 2) ^ (p / 2) :=
          mul_le_mul_of_nonneg_left hlhs_p (by positivity)
      _ ≤ ((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ ε : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (y ε)‖) N t) ^ (p / 2) := hkh
  have havg := dyadicGridAvg_mono N hpt
  rw [dyadicGridAvg_const_mul, dyadicGridAvg_const_mul, dyadicGridAvg_sum,
    ← dyadicSquarePow_eq_gridAvg p F (fun Q ↦ ‖b Q‖) (le_refl N)] at havg
  have havg_rhs : ∀ ε : I → Bool,
      dyadicGridAvg N (fun t ↦ (dyadicSqAt p F (fun R ↦ ‖eu (e R) (y ε)‖) N t) ^ (p / 2)) =
        dyadicSquarePow p F (fun R ↦ ‖eu (e R) (y ε)‖) := fun ε ↦
    (dyadicSquarePow_eq_gridAvg p F (fun R ↦ ‖eu (e R) (y ε)‖) (le_refl N)).symm
  simp_rw [havg_rhs] at havg
  have havg_bound : ((2 : ℝ) ^ Fintype.card I)⁻¹ *
      ∑ ε : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (y ε)‖) ≤
      (K_u * K_x / c_u) ^ p * ‖∑ i : I, c i • x (f i)‖ ^ p := by
    have h1 := sum_le_sum fun ε (_ : ε ∈ (univ : Finset (I → Bool))) ↦ hy_bound ε
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card I)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
  have hsq_le : dyadicSquarePow p F (fun Q ↦ ‖b Q‖) ≤
      (3 : ℝ) ^ ((2 - p) / 2) * (K_u * K_x / (c_u * δ₁)) ^ p * ‖∑ i : I, c i • x (f i)‖ ^ p := by
    have hcomb := havg.trans havg_bound
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ ((2 - p) / 2) * (δ₁ ^ p)⁻¹)
    have hlhs_simp : (3 : ℝ) ^ ((2 - p) / 2) * (δ₁ ^ p)⁻¹ *
        ((3 : ℝ) ^ (-(2 - p) / 2) * δ₁ ^ p * dyadicSquarePow p F (fun Q ↦ ‖b Q‖)) =
        dyadicSquarePow p F (fun Q ↦ ‖b Q‖) := by
      have h3 : (3 : ℝ) ^ ((2 - p) / 2) * (3 : ℝ) ^ (-(2 - p) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          show (2 - p) / 2 + -(2 - p) / 2 = 0 by ring, Real.rpow_zero]
      calc (3 : ℝ) ^ ((2 - p) / 2) * (δ₁ ^ p)⁻¹ *
            ((3 : ℝ) ^ (-(2 - p) / 2) * δ₁ ^ p * dyadicSquarePow p F (fun Q ↦ ‖b Q‖))
          = ((3 : ℝ) ^ ((2 - p) / 2) * (3 : ℝ) ^ (-(2 - p) / 2)) *
              ((δ₁ ^ p)⁻¹ * δ₁ ^ p) * dyadicSquarePow p F (fun Q ↦ ‖b Q‖) := by ring
        _ = dyadicSquarePow p F (fun Q ↦ ‖b Q‖) := by
            rw [h3, inv_mul_cancel₀ (Real.rpow_pos_of_pos hδ₁ p).ne', one_mul, one_mul]
    have hrhs_simp : (3 : ℝ) ^ ((2 - p) / 2) * (δ₁ ^ p)⁻¹ *
        ((K_u * K_x / c_u) ^ p * ‖∑ i : I, c i • x (f i)‖ ^ p) =
        (3 : ℝ) ^ ((2 - p) / 2) * (K_u * K_x / (c_u * δ₁)) ^ p * ‖∑ i : I, c i • x (f i)‖ ^ p := by
      have hdiv : (δ₁ ^ p)⁻¹ * (K_u * K_x / c_u) ^ p = (K_u * K_x / (c_u * δ₁)) ^ p := by
        rw [← Real.inv_rpow hδ₁.le, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hcu.ne', hδ₁.ne']
      calc (3 : ℝ) ^ ((2 - p) / 2) * (δ₁ ^ p)⁻¹ *
            ((K_u * K_x / c_u) ^ p * ‖∑ i : I, c i • x (f i)‖ ^ p)
          = (3 : ℝ) ^ ((2 - p) / 2) * ((δ₁ ^ p)⁻¹ * (K_u * K_x / c_u) ^ p) *
              ‖∑ i : I, c i • x (f i)‖ ^ p := by ring
        _ = (3 : ℝ) ^ ((2 - p) / 2) * (K_u * K_x / (c_u * δ₁)) ^ p *
              ‖∑ i : I, c i • x (f i)‖ ^ p := by rw [hdiv]
    rwa [hlhs_simp, hrhs_simp] at hmul
  have hfinal_p : ‖∑ i : I, c i • u (e (g i))‖ ^ p ≤ Cpow * ‖∑ i : I, c i • x (f i)‖ ^ p := by
    calc ‖∑ i : I, c i • u (e (g i))‖ ^ p
        ≤ C_u ^ p * dyadicSquarePow p F (fun Q ↦ ‖b Q‖) := hu_up
      _ ≤ C_u ^ p * ((3 : ℝ) ^ ((2 - p) / 2) * (K_u * K_x / (c_u * δ₁)) ^ p *
            ‖∑ i : I, c i • x (f i)‖ ^ p) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = Cpow * ‖∑ i : I, c i • x (f i)‖ ^ p := by
          dsimp only [Cpow]
          have hmul : C_u ^ p * (K_u * K_x / (c_u * δ₁)) ^ p =
              (C_u * K_u * K_x / (c_u * δ₁)) ^ p := by
            rw [← Real.mul_rpow hCu.le (by positivity)]; congr 1; ring
          calc C_u ^ p * ((3 : ℝ) ^ ((2 - p) / 2) * (K_u * K_x / (c_u * δ₁)) ^ p *
                ‖∑ i : I, c i • x (f i)‖ ^ p)
              = (C_u ^ p * (K_u * K_x / (c_u * δ₁)) ^ p) * (3 : ℝ) ^ ((2 - p) / 2) *
                  ‖∑ i : I, c i • x (f i)‖ ^ p := by ring
            _ = (C_u * K_u * K_x / (c_u * δ₁)) ^ p * (3 : ℝ) ^ ((2 - p) / 2) *
                  ‖∑ i : I, c i • x (f i)‖ ^ p := by rw [hmul]
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) _) hfinal_p
    (one_div_pos.mpr hp).le
  rwa [Real.mul_rpow hCpow.le (Real.rpow_nonneg (hX.norm_nonneg _) _),
    ← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (hX.norm_nonneg _),
    mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hroot

/-- Step U3 (Direction 2): Lower diagonal bound `δ₂ ≤ ‖ex (f i) (u (e (g i)))‖` implies
`x ∘ f` is dominated by `u ∘ e ∘ g` via triple `ℓ^2`-Khintchine (ZERO convex averaging in `X`). -/
lemma rademacher_diag_dom_x_by_u {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) {d : ℕ} {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    (e : DyadicRect d ≃ ℕ)
    {c_u C_u : ℝ} (hcu : 0 < c_u) (hCu : 0 < C_u)
    (hu_eq : ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u (e R)‖ ∧
      ‖∑ R ∈ F, a R • u (e R)‖ ≤ C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖))
    {x : ℕ → X} {ex : ℕ → (X →L[𝕜] 𝕜)} (hx : NormedSpace.IsQuasiUnconditionalBasis x ex)
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (f : I → ℕ) (g : I → DyadicRect d), Injective f → Injective g →
      (∀ i, δ₂ ≤ ‖ex (f i) (u (e (g i)))‖) → ∀ (c : I → 𝕜),
        ‖∑ i : I, c i • x (f i)‖ ≤ C * ‖∑ i : I, c i • u (e (g i))‖ := by
  classical
  obtain ⟨_, hu_sum, K_u, hKu1, hu_mult⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨_, _, K_x, hKx1, hx_mult⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff x ex).mp hx
  have hKX : 0 < KX := zero_lt_one.trans_le hX.one_le
  have hKu : 0 < K_u := zero_lt_one.trans_le hKu1
  have hKx : 0 < K_x := zero_lt_one.trans_le hKx1
  let Cpow : ℝ := (2 * KX * K_x * C_u * K_u * K_x * K_u / (c_u * δ₂)) ^ p * (3 : ℝ) ^ (2 - p)
  have hCpow : 0 < Cpow := by dsimp [Cpow]; positivity
  refine ⟨Cpow ^ (1 / p), Real.rpow_pos_of_pos hCpow _, ?_⟩
  intro I _ _ f g hf hg hdiag c
  let z : (I → Bool) → X := fun η ↦ ∑ i : I, (radSign 𝕜 (η i) * c i) • x (f i)
  -- Pick a single finite F ⊆ DyadicRect d capturing at least (2 * KX)⁻¹ of every z η
  have hF_exists : ∀ η : I → Bool, ∃ Fη : Finset (DyadicRect d), ∀ F : Finset (DyadicRect d),
      Fη ⊆ F → ‖z η‖ ≤ 2 * KX * ‖∑ R ∈ F, eu (e R) (z η) • u (e R)‖ := fun η ↦ by
    by_cases hz : z η = 0
    · refine ⟨∅, fun F _ ↦ ?_⟩
      rw [hz, hX.norm_zero]; exact mul_nonneg (by positivity) (hX.norm_nonneg _)
    · have hz_pos : 0 < ‖z η‖ :=
        lt_of_le_of_ne (hX.norm_nonneg _) (Ne.symm (mt (hX.norm_eq_zero _).mp hz))
      have hsum_R : HasSum (fun R : DyadicRect d ↦ eu (e R) (z η) • u (e R)) (z η) :=
        e.hasSum_iff.mpr (hu_sum (z η))
      rw [HasSum, SummationFilter.unconditional_filter, hX.tendsto_iff_norm_sub_tendsto,
        Metric.tendsto_atTop] at hsum_R
      obtain ⟨Fη, hFη⟩ := hsum_R ((2 * KX)⁻¹ * ‖z η‖) (by positivity)
      refine ⟨Fη, fun F hsub ↦ ?_⟩
      have hdist : ‖(∑ R ∈ F, eu (e R) (z η) • u (e R)) - z η‖ < (2 * KX)⁻¹ * ‖z η‖ := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg (hX.norm_nonneg _)] using hFη F hsub
      have htri : ‖z η‖ ≤ KX * (‖∑ R ∈ F, eu (e R) (z η) • u (e R)‖ +
          ‖z η - ∑ R ∈ F, eu (e R) (z η) • u (e R)‖) := by
        have heq : z η = (∑ R ∈ F, eu (e R) (z η) • u (e R)) +
            (z η - ∑ R ∈ F, eu (e R) (z η) • u (e R)) := by abel
        conv_lhs => rw [heq]
        exact hX.norm_add_le _ _
      have hrev : ‖z η - ∑ R ∈ F, eu (e R) (z η) • u (e R)‖ =
          ‖(∑ R ∈ F, eu (e R) (z η) • u (e R)) - z η‖ := by
        rw [← hX.norm_neg, neg_sub]
      rw [hrev] at htri
      have hhalf : KX * ((2 * KX)⁻¹ * ‖z η‖) = (1 / 2 : ℝ) * ‖z η‖ := by
        field_simp [hKX.ne']
      have hle : ‖z η‖ ≤ KX * ‖∑ R ∈ F, eu (e R) (z η) • u (e R)‖ + (1 / 2 : ℝ) * ‖z η‖ := by
        nlinarith
      linarith
  choose Fη hFη using hF_exists
  let F : Finset (DyadicRect d) := univ.biUnion Fη
  have hz_F : ∀ η : I → Bool,
      ‖∑ i : I, c i • x (f i)‖ ^ p ≤
        (2 * KX * K_x * C_u) ^ p * dyadicSquarePow p F (fun R ↦ ‖eu (e R) (z η)‖) := fun η ↦ by
    let β : ℕ → 𝕜 := fun n ↦ if h : ∃ i, f i = n then radSign 𝕜 (η (Classical.choose h)) else 0
    have hβ : ∀ n ∈ univ.image f, ‖β n‖ ≤ 1 := fun n _ ↦ by
      dsimp only [β]; split_ifs with h
      · rw [norm_radSign]
      · simp
    have hrew : ∑ i : I, c i • x (f i) = ∑ n ∈ univ.image f, (β n * ex n (z η)) • x n := by
      rw [sum_image (fun _ _ _ _ h ↦ hf h)]
      refine sum_congr rfl fun i _ ↦ ?_
      have hex_f : ∃ j, f j = f i := ⟨i, rfl⟩
      have hβi : β (f i) = radSign 𝕜 (η i) := by
        dsimp only [β]; simp only [hex_f, ↓reduceDIte]; rw [hf (Classical.choose_spec hex_f)]
      have heval : ex (f i) (z η) = radSign 𝕜 (η i) * c i := by
        have hz_eq : z η = ∑ n ∈ univ.image f,
            (if h : ∃ j, f j = n then radSign 𝕜 (η (Classical.choose h)) * c (Classical.choose h)
              else 0) • x n := by
          rw [sum_image (fun _ _ _ _ h ↦ hf h)]
          exact sum_congr rfl fun j _ ↦ by
            have hj : ∃ k, f k = f j := ⟨j, rfl⟩
            simp only [hj, ↓reduceDIte, hf (Classical.choose_spec hj)]
        rw [hz_eq, hx.eval_sum]
        have hmem : f i ∈ univ.image f := mem_image_of_mem f (mem_univ i)
        simp only [hmem, ↓reduceIte, hex_f, ↓reduceDIte, hf (Classical.choose_spec hex_f)]
      rw [hβi, heval, ← mul_assoc]
      have hsq : radSign 𝕜 (η i) * radSign 𝕜 (η i) = 1 := by
        rw [← ofReal_radSignReal, ← map_mul, radSignReal_mul_self, map_one]
      rw [hsq, one_mul]
    have h1 : ‖∑ i : I, c i • x (f i)‖ ≤ K_x * ‖z η‖ := by
      rw [hrew]; exact hx_mult (z η) (univ.image f) β hβ
    have h2 : ‖z η‖ ≤ 2 * KX * ‖∑ R ∈ F, eu (e R) (z η) • u (e R)‖ :=
      hFη η F (subset_biUnion_of_mem Fη (mem_univ η))
    have h3 : ‖∑ R ∈ F, eu (e R) (z η) • u (e R)‖ ≤
        C_u * dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (z η)‖) := (hu_eq F _).2
    have h4 : ‖∑ i : I, c i • x (f i)‖ ≤
        (2 * KX * K_x * C_u) * dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (z η)‖) := by
      calc ‖∑ i : I, c i • x (f i)‖
          ≤ K_x * (2 * KX * (C_u * dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (z η)‖))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hKx.le)
        _ = (2 * KX * K_x * C_u) * dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (z η)‖) := by ring
    have hpow := Real.rpow_le_rpow (hX.norm_nonneg _) h4 hp.le
    rwa [Real.mul_rpow (by positivity) (dyadicSquareNorm_nonneg _ _ _),
      dyadicSquareNorm_rpow hp] at hpow
  -- Now set up c', y_ε, w_{ε, δ}
  let c' : I → 𝕜 := fun i ↦ c i / ex (f i) (u (e (g i)))
  have hdiag_ne : ∀ i : I, ex (f i) (u (e (g i))) ≠ 0 := fun i h0 ↦ by
    have := hdiag i; rw [h0, norm_zero] at this; linarith
  have hc'_mul : ∀ i : I, c' i * ex (f i) (u (e (g i))) = c i := fun i ↦
    div_mul_cancel₀ _ (hdiag_ne i)
  let y : (I → Bool) → X := fun ε ↦ ∑ j : I, (radSign 𝕜 (ε j) * c' j) • u (e (g j))
  let w : (I → Bool) → (I → Bool) → X := fun ε δ ↦
    ∑ i : I, (radSign 𝕜 (δ i) * ex (f i) (y ε)) • x (f i)
  let N := DyadicRect.maxLevel F
  let S : I → (Fin d → Fin (2 ^ N)) → ℝ := fun i t ↦
    ∑ R ∈ F, if R.memGrid t then R.vol ^ (-(2 / p)) * ‖eu (e R) (x (f i))‖ ^ 2 else 0
  have hS_nn : ∀ i t, 0 ≤ S i t := fun i t ↦
    sum_nonneg fun R _ ↦ by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg R.vol_nonneg _) (sq_nonneg _)
      · exact le_rfl
  -- Pointwise triple Khintchine chain at every grid point t
  have hpt : ∀ t : Fin d → Fin (2 ^ N),
      ((2 : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ η : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (z η)‖) N t) ^ (p / 2) ≤
        (3 : ℝ) ^ (2 - p) *
          (((2 : ℝ) ^ Fintype.card I)⁻¹ * ∑ ε : I → Bool,
            (((2 : ℝ) ^ Fintype.card I)⁻¹ * ∑ δ : I → Bool,
              (dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t) ^ (p / 2))) := by
    intro t
    -- (1) Upper Khintchine over η
    let v₁ : I → DyadicRect d → 𝕜 := fun i R ↦
      if R.memGrid t then ((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * (c i * eu (e R) (x (f i))) else 0
    have h1 := rademacher_ell2_khintchine_upper hp hp2 F v₁
    have h1_lhs : ∀ η : I → Bool,
        ∑ R ∈ F, ‖∑ i : I, radSign 𝕜 (η i) * v₁ i R‖ ^ 2 =
          dyadicSqAt p F (fun R ↦ ‖eu (e R) (z η)‖) N t := fun η ↦ by
      rw [dyadicSqAt_def]
      refine sum_congr rfl fun R _ ↦ ?_
      dsimp only [v₁]
      by_cases hmem : R.memGrid t
      · simp only [hmem, ↓reduceIte]
        have hsum_i : ∑ i : I, radSign 𝕜 (η i) *
            (((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * (c i * eu (e R) (x (f i)))) =
            ((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * eu (e R) (z η) := by
          simp only [z, map_sum, map_smul, smul_eq_mul, mul_sum]
          refine sum_congr rfl fun i _ ↦ by ring
        rw [hsum_i, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg R.vol_nonneg _), mul_pow,
          ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg,
          show -(1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring, mul_comm]
      · simp [hmem]
    have h1_rhs : ∑ R ∈ F, ∑ i : I, ‖v₁ i R‖ ^ 2 = ∑ i : I, ‖c i‖ ^ 2 * S i t := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp only [S, v₁]; rw [mul_sum]
      refine sum_congr rfl fun R _ ↦ ?_
      split_ifs with hmem
      · rw [norm_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg R.vol_nonneg _), mul_pow, mul_pow,
          ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg,
          show -(1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring]; ring
      · simp
    simp_rw [h1_lhs] at h1; rw [h1_rhs] at h1
    -- (2) Lower Khintchine over ε
    let v₂ : I → I → 𝕜 := fun j i ↦
      ((Real.sqrt (S i t) : ℝ) : 𝕜) * (c' j * ex (f i) (u (e (g j))))
    have h2 := rademacher_ell2_khintchine_lower hp hp2 (univ : Finset I) v₂
    have h2_lhs : ∑ i : I, ‖c i‖ ^ 2 * S i t ≤ ∑ i : I, ∑ j : I, ‖v₂ j i‖ ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      refine le_trans ?_ (single_le_sum (fun j _ ↦ sq_nonneg _) (mem_univ i))
      dsimp only [v₂]
      rw [hc'_mul i, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hS_nn i t), mul_comm]
    have h2_rhs : ∀ ε : I → Bool,
        ∑ i : I, ‖∑ j : I, radSign 𝕜 (ε j) * v₂ j i‖ ^ 2 =
          ∑ i : I, ‖ex (f i) (y ε)‖ ^ 2 * S i t := fun ε ↦ by
      refine sum_congr rfl fun i _ ↦ ?_
      have hsum_j : ∑ j : I, radSign 𝕜 (ε j) * v₂ j i =
          ((Real.sqrt (S i t) : ℝ) : 𝕜) * ex (f i) (y ε) := by
        simp only [v₂, y, map_sum, map_smul, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun j _ ↦ by ring
      rw [hsum_j, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hS_nn i t), mul_comm]
    simp_rw [h2_rhs] at h2
    have h2' : (∑ i : I, ‖c i‖ ^ 2 * S i t) ^ (p / 2) ≤
        (3 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ ε : I → Bool, (∑ i : I, ‖ex (f i) (y ε)‖ ^ 2 * S i t) ^ (p / 2)) := by
      have hp2' := Real.rpow_le_rpow
        (sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hS_nn i t)) h2_lhs (half_pos hp).le
      have hle := (mul_le_mul_of_nonneg_left hp2' (by positivity)).trans h2
      have hmul := mul_le_mul_of_nonneg_left hle
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ ((2 - p) / 2))
      have h3 : (3 : ℝ) ^ ((2 - p) / 2) * (3 : ℝ) ^ (-(2 - p) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          show (2 - p) / 2 + -(2 - p) / 2 = 0 by ring, Real.rpow_zero]
      rwa [← mul_assoc, h3, one_mul] at hmul
    -- (3) Lower Khintchine over δ for each fixed ε
    have h3 : ∀ ε : I → Bool,
        (∑ i : I, ‖ex (f i) (y ε)‖ ^ 2 * S i t) ^ (p / 2) ≤
          (3 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ δ : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t) ^ (p / 2)) := by
      intro ε
      let v₃ : I → DyadicRect d → 𝕜 := fun i R ↦
        if R.memGrid t then ((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * (ex (f i) (y ε) * eu (e R) (x (f i)))
        else 0
      have hkh3 := rademacher_ell2_khintchine_lower hp hp2 F v₃
      have h3_lhs : ∑ R ∈ F, ∑ i : I, ‖v₃ i R‖ ^ 2 = ∑ i : I, ‖ex (f i) (y ε)‖ ^ 2 * S i t := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [S, v₃]; rw [mul_sum]
        refine sum_congr rfl fun R _ ↦ ?_
        split_ifs with hmem
        · rw [norm_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg R.vol_nonneg _), mul_pow, mul_pow,
            ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg,
            show -(1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring]; ring
        · simp
      have h3_rhs : ∀ δ : I → Bool,
          ∑ R ∈ F, ‖∑ i : I, radSign 𝕜 (δ i) * v₃ i R‖ ^ 2 =
            dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t := fun δ ↦ by
        rw [dyadicSqAt_def]
        refine sum_congr rfl fun R _ ↦ ?_
        dsimp only [v₃]
        by_cases hmem : R.memGrid t
        · simp only [hmem, ↓reduceIte]
          have hsum_i : ∑ i : I, radSign 𝕜 (δ i) *
              (((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * (ex (f i) (y ε) * eu (e R) (x (f i)))) =
              ((R.vol ^ (-(1 / p)) : ℝ) : 𝕜) * eu (e R) (w ε δ) := by
            simp only [w, map_sum, map_smul, smul_eq_mul, mul_sum]
            refine sum_congr rfl fun i _ ↦ by ring
          rw [hsum_i, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg R.vol_nonneg _), mul_pow,
            ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg,
            show -(1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring, mul_comm]
        · simp [hmem]
      rw [h3_lhs] at hkh3; simp_rw [h3_rhs] at hkh3
      have hmul := mul_le_mul_of_nonneg_left hkh3
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ ((2 - p) / 2))
      have h3c : (3 : ℝ) ^ ((2 - p) / 2) * (3 : ℝ) ^ (-(2 - p) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          show (2 - p) / 2 + -(2 - p) / 2 = 0 by ring, Real.rpow_zero]
      rwa [← mul_assoc, h3c, one_mul] at hmul
    -- Combine (1), (2), (3)
    have h3_sum : ∑ ε : I → Bool, (∑ i : I, ‖ex (f i) (y ε)‖ ^ 2 * S i t) ^ (p / 2) ≤
        (3 : ℝ) ^ ((2 - p) / 2) * ∑ ε : I → Bool,
          (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ δ : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t) ^ (p / 2)) := by
      rw [mul_sum]; exact sum_le_sum fun ε _ ↦ h3 ε
    have h3_sq : (3 : ℝ) ^ ((2 - p) / 2) * (3 : ℝ) ^ ((2 - p) / 2) = (3 : ℝ) ^ (2 - p) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1; ring
    calc ((2 : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ η : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (z η)‖) N t) ^ (p / 2)
        ≤ (∑ i : I, ‖c i‖ ^ 2 * S i t) ^ (p / 2) := h1
      _ ≤ (3 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ ε : I → Bool, (∑ i : I, ‖ex (f i) (y ε)‖ ^ 2 * S i t) ^ (p / 2)) := h2'
      _ ≤ (3 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ((3 : ℝ) ^ ((2 - p) / 2) * ∑ ε : I → Bool,
              (((2 : ℝ) ^ Fintype.card I)⁻¹ *
                ∑ δ : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t) ^ (p / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3_sum (by positivity))
            (by positivity)
      _ = (3 : ℝ) ^ (2 - p) * (((2 : ℝ) ^ Fintype.card I)⁻¹ * ∑ ε : I → Bool,
            (((2 : ℝ) ^ Fintype.card I)⁻¹ * ∑ δ : I → Bool,
              (dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t) ^ (p / 2))) := by
          rw [← h3_sq]; ring
  -- Uniform bound on dyadicSquarePow p F (eu (w ε δ)) (independent of F, ε, δ)
  have hw_bound : ∀ (ε δ : I → Bool),
      dyadicSquarePow p F (fun R ↦ ‖eu (e R) (w ε δ)‖) ≤
        (K_u * K_x * K_u / (c_u * δ₂)) ^ p * ‖∑ j : I, c j • u (e (g j))‖ ^ p := by
    intro ε δ
    have h1 := (hu_eq F (fun R ↦ eu (e R) (w ε δ))).1
    have hrew_u : ∑ R ∈ F, eu (e R) (w ε δ) • u (e R) =
        ∑ m ∈ F.image e, ((1 : 𝕜) * eu m (w ε δ)) • u m := by
      rw [sum_image (fun _ _ _ _ h ↦ e.injective h)]
      exact sum_congr rfl fun _ _ ↦ by simp
    have h2 : ‖∑ R ∈ F, eu (e R) (w ε δ) • u (e R)‖ ≤ K_u * ‖w ε δ‖ := by
      rw [hrew_u]; exact hu_mult (w ε δ) (F.image e) (fun _ ↦ 1) (fun _ _ ↦ by simp)
    -- ‖w ε δ‖ ≤ K_x * ‖y ε‖
    let βx : ℕ → 𝕜 := fun n ↦ if h : ∃ i, f i = n then radSign 𝕜 (δ (Classical.choose h)) else 0
    have hβx : ∀ n ∈ univ.image f, ‖βx n‖ ≤ 1 := fun n _ ↦ by
      dsimp only [βx]; split_ifs with h
      · rw [norm_radSign]
      · simp
    have hrew_w : w ε δ = ∑ n ∈ univ.image f, (βx n * ex n (y ε)) • x n := by
      rw [sum_image (fun _ _ _ _ h ↦ hf h)]
      refine sum_congr rfl fun i _ ↦ ?_
      have hex_f : ∃ j, f j = f i := ⟨i, rfl⟩
      dsimp only [βx]; simp only [hex_f, ↓reduceDIte, hf (Classical.choose_spec hex_f)]
    have h3 : ‖w ε δ‖ ≤ K_x * ‖y ε‖ := by rw [hrew_w]; exact hx_mult (y ε) (univ.image f) βx hβx
    -- ‖y ε‖ ≤ (K_u / δ₂) * ‖∑ j, c j • u (e (g j))‖
    let uSum := ∑ j : I, c j • u (e (g j))
    let βu : ℕ → 𝕜 := fun n ↦
      if h : ∃ j, e (g j) = n then
        ((δ₂ : ℝ) : 𝕜) * radSign 𝕜 (ε (Classical.choose h)) *
          (ex (f (Classical.choose h)) (u (e (g (Classical.choose h)))))⁻¹
      else 0
    have heg_inj : Injective (fun j : I ↦ e (g j)) := e.injective.comp hg
    have hβu : ∀ n ∈ univ.image (fun j : I ↦ e (g j)), ‖βu n‖ ≤ 1 := fun n _ ↦ by
      dsimp only [βu]; split_ifs with h
      · rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hδ₂, norm_radSign, mul_one,
          norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr (hdiag_ne _)), one_mul]
        exact hdiag _
      · simp
    have hrew_y : ((δ₂ : ℝ) : 𝕜) • y ε =
        ∑ n ∈ univ.image (fun j : I ↦ e (g j)), (βu n * eu n uSum) • u n := by
      rw [smul_sum, sum_image (fun _ _ _ _ h ↦ heg_inj h)]
      refine sum_congr rfl fun j _ ↦ ?_
      have hex_g : ∃ k, e (g k) = e (g j) := ⟨j, rfl⟩
      have hβuj : βu (e (g j)) =
          ((δ₂ : ℝ) : 𝕜) * radSign 𝕜 (ε j) * (ex (f j) (u (e (g j))))⁻¹ := by
        dsimp only [βu]; simp only [hex_g, ↓reduceDIte, heg_inj (Classical.choose_spec hex_g)]
      have heval : eu (e (g j)) uSum = c j := by
        have hu_eq' : uSum = ∑ n ∈ univ.image (fun k : I ↦ e (g k)),
            (if h : ∃ k, e (g k) = n then c (Classical.choose h) else 0) • u n := by
          rw [sum_image (fun _ _ _ _ h ↦ heg_inj h)]
          exact sum_congr rfl fun k _ ↦ by
            have hk : ∃ l, e (g l) = e (g k) := ⟨k, rfl⟩
            simp only [hk, ↓reduceDIte, heg_inj (Classical.choose_spec hk)]
        rw [hu_eq', hu.eval_sum]
        have hmem : e (g j) ∈ univ.image (fun k : I ↦ e (g k)) :=
          mem_image_of_mem _ (mem_univ j)
        simp only [hmem, ↓reduceIte, hex_g, ↓reduceDIte, heg_inj (Classical.choose_spec hex_g)]
      rw [hβuj, heval, smul_smul]; congr 1; dsimp only [c']; ring
    have h4 : ‖y ε‖ ≤ (K_u / δ₂) * ‖uSum‖ := by
      have hmult_u := hu_mult uSum (univ.image (fun j : I ↦ e (g j))) βu hβu
      rw [← hrew_y, hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hδ₂] at hmult_u
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ₂, mul_comm]; exact hmult_u
    have h5 : dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (w ε δ)‖) ≤
        (K_u * K_x * K_u / (c_u * δ₂)) * ‖uSum‖ := by
      have hle := h1.trans (h2.trans (mul_le_mul_of_nonneg_left
        (h3.trans (mul_le_mul_of_nonneg_left h4 hKx.le)) hKu.le))
      have hle' : c_u * dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (w ε δ)‖) ≤
          (K_u * K_x * K_u / δ₂) * ‖uSum‖ := by
        calc c_u * dyadicSquareNorm p F (fun R ↦ ‖eu (e R) (w ε δ)‖)
            ≤ K_u * (K_x * (K_u / δ₂ * ‖uSum‖)) := hle
          _ = (K_u * K_x * K_u / δ₂) * ‖uSum‖ := by ring
      have hmul := mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hcu.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcu.ne', one_mul] at hmul
      exact hmul.trans_eq (by field_simp [hcu.ne', hδ₂.ne'])
    have hpow := Real.rpow_le_rpow (dyadicSquareNorm_nonneg _ _ _) h5 hp.le
    rwa [dyadicSquareNorm_rpow hp, Real.mul_rpow (by positivity) (hX.norm_nonneg uSum)] at hpow
  -- Average hpt over t and combine with hz_F and hw_bound
  have havg := dyadicGridAvg_mono N hpt
  rw [dyadicGridAvg_const_mul, dyadicGridAvg_sum, dyadicGridAvg_const_mul,
    dyadicGridAvg_const_mul, dyadicGridAvg_sum] at havg
  have hrhs_swap : ∀ ε : I → Bool,
      dyadicGridAvg N (fun t ↦ ((2 : ℝ) ^ Fintype.card I)⁻¹ *
        ∑ δ : I → Bool, (dyadicSqAt p F (fun R ↦ ‖eu (e R) (w ε δ)‖) N t) ^ (p / 2)) =
      ((2 : ℝ) ^ Fintype.card I)⁻¹ *
        ∑ δ : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (w ε δ)‖) := fun ε ↦ by
    rw [dyadicGridAvg_const_mul, dyadicGridAvg_sum]
    congr 1; refine sum_congr rfl fun δ _ ↦
      (dyadicSquarePow_eq_gridAvg p F (fun R ↦ ‖eu (e R) (w ε δ)‖) (le_refl N)).symm
  have hlhs_swap : ∀ η : I → Bool,
      dyadicGridAvg N (fun t ↦ (dyadicSqAt p F (fun R ↦ ‖eu (e R) (z η)‖) N t) ^ (p / 2)) =
        dyadicSquarePow p F (fun R ↦ ‖eu (e R) (z η)‖) := fun η ↦
    (dyadicSquarePow_eq_gridAvg p F (fun R ↦ ‖eu (e R) (z η)‖) (le_refl N)).symm
  simp_rw [hrhs_swap, hlhs_swap] at havg
  have hlhs_avg : ‖∑ i : I, c i • x (f i)‖ ^ p ≤
      (2 * KX * K_x * C_u) ^ p * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
        ∑ η : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (z η)‖)) := by
    have h1 := sum_le_sum fun η (_ : η ∈ (univ : Finset (I → Bool))) ↦ hz_F η
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card I)⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
    exact h2.trans_eq (by ring)
  have hrhs_avg : ((2 : ℝ) ^ Fintype.card I)⁻¹ * ∑ ε : I → Bool,
      (((2 : ℝ) ^ Fintype.card I)⁻¹ *
        ∑ δ : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (w ε δ)‖)) ≤
      (K_u * K_x * K_u / (c_u * δ₂)) ^ p * ‖∑ j : I, c j • u (e (g j))‖ ^ p := by
    have hinner : ∀ ε : I → Bool,
        ((2 : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ δ : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (w ε δ)‖) ≤
        (K_u * K_x * K_u / (c_u * δ₂)) ^ p * ‖∑ j : I, c j • u (e (g j))‖ ^ p := fun ε ↦ by
      have h1 := sum_le_sum fun δ (_ : δ ∈ (univ : Finset (I → Bool))) ↦ hw_bound ε δ
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card I)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
    have h1 := sum_le_sum fun ε (_ : ε ∈ (univ : Finset (I → Bool))) ↦ hinner ε
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card I)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
  have hfinal_p : ‖∑ i : I, c i • x (f i)‖ ^ p ≤ Cpow * ‖∑ j : I, c j • u (e (g j))‖ ^ p := by
    calc ‖∑ i : I, c i • x (f i)‖ ^ p
        ≤ (2 * KX * K_x * C_u) ^ p * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ η : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (z η)‖)) := hlhs_avg
      _ ≤ (2 * KX * K_x * C_u) ^ p * ((3 : ℝ) ^ (2 - p) *
            (((2 : ℝ) ^ Fintype.card I)⁻¹ * ∑ ε : I → Bool,
              (((2 : ℝ) ^ Fintype.card I)⁻¹ *
                ∑ δ : I → Bool, dyadicSquarePow p F (fun R ↦ ‖eu (e R) (w ε δ)‖)))) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ ≤ (2 * KX * K_x * C_u) ^ p * ((3 : ℝ) ^ (2 - p) *
            ((K_u * K_x * K_u / (c_u * δ₂)) ^ p * ‖∑ j : I, c j • u (e (g j))‖ ^ p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs_avg (by positivity))
            (by positivity)
      _ = Cpow * ‖∑ j : I, c j • u (e (g j))‖ ^ p := by
          dsimp only [Cpow]
          have hmul : (2 * KX * K_x * C_u) ^ p * (K_u * K_x * K_u / (c_u * δ₂)) ^ p =
              (2 * KX * K_x * C_u * K_u * K_x * K_u / (c_u * δ₂)) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
          calc (2 * KX * K_x * C_u) ^ p * ((3 : ℝ) ^ (2 - p) *
                ((K_u * K_x * K_u / (c_u * δ₂)) ^ p * ‖∑ j : I, c j • u (e (g j))‖ ^ p))
              = ((2 * KX * K_x * C_u) ^ p * (K_u * K_x * K_u / (c_u * δ₂)) ^ p) *
                  (3 : ℝ) ^ (2 - p) * ‖∑ j : I, c j • u (e (g j))‖ ^ p := by ring
            _ = (2 * KX * K_x * C_u * K_u * K_x * K_u / (c_u * δ₂)) ^ p * (3 : ℝ) ^ (2 - p) *
                  ‖∑ j : I, c j • u (e (g j))‖ ^ p := by rw [hmul]
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) _) hfinal_p
    (one_div_pos.mpr hp).le
  rwa [Real.mul_rpow hCpow.le (Real.rpow_nonneg (hX.norm_nonneg _) _),
    ← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (hX.norm_nonneg _),
    mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hroot

end Helpers


end PolydiscHardy

end
