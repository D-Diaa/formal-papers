module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Fractional
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley

/-!
# Littlewood–Paley Dyadic Decomposition on Periodic Box Sobolev Spaces

This module develops the homogeneous Littlewood–Paley dyadic frequency decomposition `Δ_j` and
low-frequency cutoff `S_j` on the periodic box Sobolev spaces `PeriodicBoxSobolev L s`
(`PeriodicBox.Basic`, `PeriodicBox.Embedding`, `PeriodicBox.Fractional`), built on `TauCeti`'s
`ContDiffBump.littlewoodPaley`:

1. **Frequency vectors and standard dyadic bump**: `freqVec L k : EuclideanSpace ℝ (Fin d)`
   packages `freq L k` with `‖freqVec L k‖² = freqSq L k`, and `stdLPBump d` provides the
   canonical dyadic bump function with `rIn = 1`, `rOut = 2`.
2. **Dyadic frequency blocks `lpBlock` and low-frequency cutoffs `lpLowFreq`**: bounded `ℂ`-linear
   contractions on `PeriodicBoxSobolev L s`, self-adjoint in `⟪·, ·⟫_ℂ` and `realInner`, commuting
   with conjugation, reality, inclusions, `fracLaplacian`, `fracLaplacianL2`, `negLaplacian`, and
   `spectralProj`. Every `lpBlock` is zero-mean, vanishes when `2 ^ j * φ.rOut ≤ minFreq L`, lies
   in the spectral band `(2 ^ (j - 1) * φ.rIn, 2 ^ j * φ.rOut]`, satisfies two-sided Bernstein
   estimates for all `σ : ℝ`, and exhibits finite overlap (`2 ≤ |i - j|` for `stdLPBump d`, and
   `L_ov ≤ |i - j|` whenever `φ.rOut / φ.rIn ≤ 2 ^ (L_ov - 1)`).
3. **Partition of unity, reconstruction, and `L²` square-function bounds**: telescoping partial
   sums `∑_{a < j ≤ b} Δ_j u = S_b u - S_a u`, strong convergence `S_b u → u` as `b → ∞` and
   vanishing `S_a u = 0` for `a ≪ 0` on zero-mean fields, series reconstruction `∑' j, Δ_j u = u`,
   diagonal inner-product series for `stdLPBump d`, and two-sided `L²` Littlewood–Paley
   square-function equivalences at arbitrary regularity `σ`.

## Main declarations

* Frequency vector & standard bump: `PeriodicBox.freqVec`, `PeriodicBox.norm_freqVec_sq`,
  `PeriodicBox.norm_freqVec`, `PeriodicBox.stdLPBump`.
* Littlewood–Paley operators: `PeriodicBox.lpBlock`, `PeriodicBox.lpLowFreq`,
  `PeriodicBox.norm_lpBlock_le`, `PeriodicBox.norm_lpLowFreq_le`,
  `PeriodicBox.isZeroMean_lpBlock`, `PeriodicBox.inner_lpBlock_left`,
  `PeriodicBox.realInner_lpBlock_left`, `PeriodicBox.lpBlock_eq_zero_of_le_minFreq`,
  `PeriodicBox.lpBlock_comp_lpBlock_eq_zero`, `PeriodicBox.inner_lpBlock_lpBlock_eq_zero`,
  `PeriodicBox.lpBlock_eq_spectralBand_lpBlock`.
* Bernstein, reconstruction & square-function bounds: `PeriodicBox.sum_lpBlock_Ioc`,
  `PeriodicBox.lpLowFreq_eq_zero_of_isZeroMean`, `PeriodicBox.tendsto_lpLowFreq_atTop`,
  `PeriodicBox.hasSum_lpBlock_of_isZeroMean`, `PeriodicBox.tsum_lpBlock_of_isZeroMean`,
  `PeriodicBox.hasSum_inner_lpBlock`, `PeriodicBox.hasSum_inner_lpBlock_std`,
  `PeriodicBox.two_sided_norm_fracLaplacianL2_lpBlock`,
  `PeriodicBox.exists_tsum_norm_inclusion_lpBlock_sq_le`,
  `PeriodicBox.two_sided_lpBlock_square_function`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PaperLib.PeriodicBox
open scoped ENNReal InnerProductSpace

namespace PeriodicBox

/-! ### Private Helpers -/

private theorem hasSum_sq_normWeight_coeff_lp {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]

private theorem norm_normWeight_lp {d : ℕ} (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    ‖normWeight L s k‖ = normWeight L s k := Real.norm_of_nonneg (normWeight_nonneg L s k)

private theorem memℓp_of_forall_coeff_le_lp {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {c : (Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖c k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L t k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_normWeight_lp, norm_normWeight_lp,
    Real.norm_of_nonneg hC]
  exact h k

private theorem norm_le_of_forall_coeff_le_lp {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {v : PeriodicBoxSobolev L t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖v.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_coeff_lp v)
      ((hasSum_sq_normWeight_coeff_lp u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

private theorem littlewoodPaley_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) (j : ℤ) :
    φ.littlewoodPaley j 0 = 0 := by simp [ContDiffBump.littlewoodPaley_apply]

private theorem littlewoodPaley_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j (-ξ) = φ.littlewoodPaley j ξ := by
  simp only [ContDiffBump.littlewoodPaley_apply, smul_neg, φ.neg]

private theorem abs_littlewoodPaley_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) (j : ℤ) (ξ : E) :
    |φ.littlewoodPaley j ξ| ≤ 1 := by
  rw [ContDiffBump.littlewoodPaley_apply]
  have h1 := φ.nonneg (x := ((2 : ℝ) ^ j)⁻¹ • ξ)
  have h2 := φ.le_one (x := ((2 : ℝ) ^ j)⁻¹ • ξ)
  have h3 := φ.nonneg (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ)
  have h4 := φ.le_one (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private theorem abs_bump_sub_one_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) (ξ : E) : |φ ξ - 1| ≤ 1 := by
  have h1 := φ.nonneg (x := ξ); have h2 := φ.le_one (x := ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private theorem littlewoodPaley_mul_eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) {i j : ℤ} (hij : i + L_ov ≤ j) (ξ : E) :
    φ.littlewoodPaley i ξ * φ.littlewoodPaley j ξ = 0 := by
  have hL1 : 1 ≤ L_ov := by
    by_contra h
    have h0 : L_ov = 0 := by omega
    subst h0; norm_num at hL; linarith [φ.one_lt_rOut_div_rIn]
  have hratio : φ.rOut ≤ (2 : ℝ) ^ (L_ov - 1) * φ.rIn := (div_le_iff₀ φ.rIn_pos).1 hL
  rcases le_or_gt ‖ξ‖ ((2 : ℝ) ^ (j - 1) * φ.rIn) with hξ | hξ
  · rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ, MulZeroClass.mul_zero]
  · refine mul_eq_zero_of_left (φ.littlewoodPaley_eq_zero_of_le_norm ?_) _
    refine le_trans ?_ hξ.le
    calc
      (2 : ℝ) ^ i * φ.rOut ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (L_ov - 1) * φ.rIn) :=
        mul_le_mul_of_nonneg_left hratio (zpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (i + ((L_ov - 1 : ℕ) : ℤ)) * φ.rIn := by
        rw [← zpow_natCast (2 : ℝ) (L_ov - 1), ← _root_.mul_assoc, ← zpow_add₀ two_ne_zero]
      _ ≤ (2 : ℝ) ^ (j - 1) * φ.rIn :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le

private theorem exists_overlap_littlewoodPaley {E : Type*} [NormedAddCommGroup E]
    (φ : ContDiffBump (0 : E)) :
    ∃ L_ov : ℕ, 1 ≤ L_ov ∧ φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  exact ⟨n + 1, Nat.succ_pos n, by simpa using hn.le⟩

private theorem card_filter_littlewoodPaley_ne_zero_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) (S : Finset ℤ) (ξ : E) :
    (S.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0).card ≤ L_ov := by
  set t := S.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  · have hsub : t ⊆ Finset.Ico (t.min' ht) (t.min' ht + L_ov) := fun j hj ↦ by
      refine Finset.mem_Ico.2 ⟨t.min'_le j hj, lt_of_not_ge fun hjL ↦ ?_⟩
      exact mul_ne_zero (Finset.mem_filter.1 (t.min'_mem ht)).2 (Finset.mem_filter.1 hj).2
        (littlewoodPaley_mul_eq_zero_of_le φ hL hjL ξ)
    refine (Finset.card_le_card hsub).trans ?_; rw [Int.card_Ico]; omega

private theorem abs_sum_littlewoodPaley_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) (S : Finset ℤ) (ξ : E) :
    |∑ j ∈ S, φ.littlewoodPaley j ξ| ≤ L_ov := by
  set t := S.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0
  have hsum : ∑ j ∈ S, φ.littlewoodPaley j ξ = ∑ j ∈ t, φ.littlewoodPaley j ξ :=
    (Finset.sum_filter_of_ne (p := fun j ↦ φ.littlewoodPaley j ξ ≠ 0) (fun _ _ h ↦ h)).symm
  rw [hsum]
  calc
    |∑ j ∈ t, φ.littlewoodPaley j ξ| ≤ ∑ j ∈ t, |φ.littlewoodPaley j ξ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ t, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ abs_littlewoodPaley_le_one φ j ξ
    _ = (t.card : ℝ) := by simp
    _ ≤ (L_ov : ℝ) := by exact_mod_cast card_filter_littlewoodPaley_ne_zero_le φ hL S ξ

private theorem sum_littlewoodPaley_sq_le_of_overlap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) (S : Finset ℤ) (ξ : E) :
    ∑ j ∈ S, φ.littlewoodPaley j ξ ^ 2 ≤ L_ov := by
  set t := S.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0
  have hsum : ∑ j ∈ S, φ.littlewoodPaley j ξ ^ 2 = ∑ j ∈ t, φ.littlewoodPaley j ξ ^ 2 :=
    (Finset.sum_filter_of_ne (p := fun j ↦ φ.littlewoodPaley j ξ ≠ 0)
      fun _ _ h hz ↦ h (by rw [hz, zero_pow two_ne_zero])).symm
  rw [hsum]
  calc
    ∑ j ∈ t, φ.littlewoodPaley j ξ ^ 2 ≤ ∑ _j ∈ t, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦
        (sq_le_one_iff_abs_le_one _).2 (abs_littlewoodPaley_le_one φ j ξ)
    _ = (t.card : ℝ) := by simp
    _ ≤ (L_ov : ℝ) := by exact_mod_cast card_filter_littlewoodPaley_ne_zero_le φ hL S ξ

private theorem summable_littlewoodPaley_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) (ξ : E) :
    Summable fun j : ℤ ↦ φ.littlewoodPaley j ξ ^ 2 := by
  obtain ⟨L_ov, _, hL⟩ := exists_overlap_littlewoodPaley φ
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _)
    (fun S ↦ sum_littlewoodPaley_sq_le_of_overlap φ hL S ξ)

private theorem tsum_littlewoodPaley_sq_le_of_overlap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) (ξ : E) :
    ∑' j : ℤ, φ.littlewoodPaley j ξ ^ 2 ≤ L_ov :=
  (summable_littlewoodPaley_sq φ ξ).tsum_le_of_sum_le
    (fun S ↦ sum_littlewoodPaley_sq_le_of_overlap φ hL S ξ)

private theorem exists_finset_littlewoodPaley_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {ξ : E} (hξ : ξ ≠ 0) :
    ∃ F : Finset ℤ, ∀ j ∉ F, φ.littlewoodPaley j ξ = 0 := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rIn_pos) one_lt_two
  have ha' : (2 : ℝ) ^ a * φ.rOut ≤ ‖ξ‖ := ((lt_div_iff₀ φ.rOut_pos).1 ha).le
  have hb' : ‖ξ‖ ≤ (2 : ℝ) ^ (b + 1) * φ.rIn := (div_le_iff₀ φ.rIn_pos).1 hb
  refine ⟨Finset.Ioc a (b + 1), fun j hj ↦ ?_⟩
  rcases le_or_gt j a with hja | hja
  · exact φ.littlewoodPaley_eq_zero_of_le_norm
      ((mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hja) φ.rOut_pos.le).trans ha')
  · have hjb : b + 1 < j := by by_contra h; exact hj (Finset.mem_Ioc.2 ⟨hja, not_lt.1 h⟩)
    exact φ.littlewoodPaley_eq_zero_of_norm_le (hb'.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le))

private theorem inv_le_tsum_littlewoodPaley_sq_of_overlap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {L_ov : ℕ} (hL1 : 1 ≤ L_ov)
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) {ξ : E} (hξ : ξ ≠ 0) :
    (L_ov : ℝ)⁻¹ ≤ ∑' j : ℤ, φ.littlewoodPaley j ξ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_finset_littlewoodPaley_eq_zero φ hξ
  set t := F.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0
  have ht_zero : ∀ j ∉ t, φ.littlewoodPaley j ξ = 0 := fun j hj ↦ by
    by_cases hjF : j ∈ F
    · simpa [t, hjF] using hj
    · exact hF j hjF
  have hsum_one : ∑ j ∈ t, φ.littlewoodPaley j ξ = 1 :=
    (hasSum_sum_of_ne_finset_zero ht_zero).unique (φ.hasSum_littlewoodPaley hξ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ ↦ (1 : ℝ)) (fun j ↦ φ.littlewoodPaley j ξ)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_one] at hcs
  have hcard : (t.card : ℝ) ≤ L_ov := by
    exact_mod_cast card_filter_littlewoodPaley_ne_zero_le φ hL F ξ
  have hle_tsum : ∑ j ∈ t, φ.littlewoodPaley j ξ ^ 2 ≤ ∑' j : ℤ, φ.littlewoodPaley j ξ ^ 2 :=
    (summable_littlewoodPaley_sq φ ξ).sum_le_tsum t (fun _ _ ↦ sq_nonneg _)
  have hL_pos : (0 : ℝ) < L_ov := Nat.cast_pos.2 hL1
  exact (inv_le_iff_one_le_mul₀' hL_pos).2
    (hcs.trans (mul_le_mul hcard hle_tsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hL_pos.le))

private theorem zpow_mul_littlewoodPaley_sq_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) (σ : ℝ) (j : ℤ) (ξ : E) :
    min (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ)) * ‖ξ‖ ^ (2 * σ) *
        φ.littlewoodPaley j ξ ^ 2 ≤
      ((2 : ℝ) ^ j) ^ (2 * σ) * φ.littlewoodPaley j ξ ^ 2 ∧
    ((2 : ℝ) ^ j) ^ (2 * σ) * φ.littlewoodPaley j ξ ^ 2 ≤
      max (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ)) * ‖ξ‖ ^ (2 * σ) *
        φ.littlewoodPaley j ξ ^ 2 := by
  by_cases h0 : φ.littlewoodPaley j ξ = 0
  · rw [h0]; simp
  · have hlow : (2 : ℝ) ^ j * (φ.rIn / 2) < ‖ξ‖ := by
      have h1 : (2 : ℝ) ^ (j - 1) * φ.rIn < ‖ξ‖ :=
        lt_of_not_ge fun hle ↦ h0 (φ.littlewoodPaley_eq_zero_of_norm_le hle)
      rwa [show (2 : ℝ) ^ (j - 1) * φ.rIn = (2 : ℝ) ^ j * (φ.rIn / 2) by
        rw [zpow_sub_one₀ two_ne_zero]; ring] at h1
    have hhigh : ‖ξ‖ < (2 : ℝ) ^ j * φ.rOut :=
      lt_of_not_ge fun hle ↦ h0 (φ.littlewoodPaley_eq_zero_of_le_norm hle)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
    have hrIn2_pos : 0 < φ.rIn / 2 := half_pos φ.rIn_pos
    have hξ_pos : 0 < ‖ξ‖ := lt_trans (mul_pos h2j_pos hrIn2_pos) hlow
    have hξp : 0 ≤ ‖ξ‖ ^ (2 * σ) := Real.rpow_nonneg hξ_pos.le _
    have hleft : ‖ξ‖ * φ.rOut⁻¹ < (2 : ℝ) ^ j := by rw [mul_inv_lt_iff₀ φ.rOut_pos]; exact hhigh
    have hright : (2 : ℝ) ^ j < ‖ξ‖ * (φ.rIn / 2)⁻¹ := by
      rw [lt_mul_inv_iff₀ hrIn2_pos]; exact hlow
    have hlo_eq : ‖ξ‖ ^ (2 * σ) * φ.rOut ^ (-2 * σ) = (‖ξ‖ * φ.rOut⁻¹) ^ (2 * σ) := by
      rw [Real.mul_rpow hξ_pos.le (inv_nonneg.2 φ.rOut_pos.le),
        show (-2 * σ : ℝ) = -(2 * σ) by ring, Real.rpow_neg φ.rOut_pos.le,
        Real.inv_rpow φ.rOut_pos.le]
    have hhi_eq : ‖ξ‖ ^ (2 * σ) * (φ.rIn / 2) ^ (-2 * σ) =
        (‖ξ‖ * (φ.rIn / 2)⁻¹) ^ (2 * σ) := by
      rw [Real.mul_rpow hξ_pos.le (inv_nonneg.2 hrIn2_pos.le),
        show (-2 * σ : ℝ) = -(2 * σ) by ring, Real.rpow_neg hrIn2_pos.le,
        Real.inv_rpow hrIn2_pos.le]
    have hmid :
        min (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ)) * ‖ξ‖ ^ (2 * σ) ≤
          ((2 : ℝ) ^ j) ^ (2 * σ) ∧
        ((2 : ℝ) ^ j) ^ (2 * σ) ≤
          max (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ)) * ‖ξ‖ ^ (2 * σ) := by
      rcases le_total 0 σ with hσ | hσ
      · have h1 : ‖ξ‖ ^ (2 * σ) * φ.rOut ^ (-2 * σ) ≤ ((2 : ℝ) ^ j) ^ (2 * σ) := by
          rw [hlo_eq]
          exact Real.rpow_le_rpow (mul_nonneg hξ_pos.le (inv_nonneg.2 φ.rOut_pos.le))
            hleft.le (by linarith)
        have h2 : ((2 : ℝ) ^ j) ^ (2 * σ) ≤ ‖ξ‖ ^ (2 * σ) * (φ.rIn / 2) ^ (-2 * σ) := by
          rw [hhi_eq]; exact Real.rpow_le_rpow h2j_pos.le hright.le (by linarith)
        refine ⟨le_trans ?_ h1, h2.trans ?_⟩
        · rw [_root_.mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hξp
        · rw [_root_.mul_comm (‖ξ‖ ^ (2 * σ))]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hξp
      · have h1 : ‖ξ‖ ^ (2 * σ) * (φ.rIn / 2) ^ (-2 * σ) ≤ ((2 : ℝ) ^ j) ^ (2 * σ) := by
          rw [hhi_eq]; exact Real.rpow_le_rpow_of_nonpos h2j_pos hright.le (by linarith)
        have h2 : ((2 : ℝ) ^ j) ^ (2 * σ) ≤ ‖ξ‖ ^ (2 * σ) * φ.rOut ^ (-2 * σ) := by
          rw [hlo_eq]
          exact Real.rpow_le_rpow_of_nonpos
            (mul_pos hξ_pos (inv_pos.2 φ.rOut_pos)) hleft.le (by linarith)
        refine ⟨le_trans ?_ h1, h2.trans ?_⟩
        · rw [_root_.mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hξp
        · rw [_root_.mul_comm (‖ξ‖ ^ (2 * σ))]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hξp
    exact ⟨mul_le_mul_of_nonneg_right hmid.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right hmid.2 (sq_nonneg _)⟩

/-! ### 1. Frequency Vectors and the Standard Dyadic Bump Function -/

section FreqVecAndBump

variable {d : ℕ}

/-- The angular frequency vector `freq L k` viewed in `EuclideanSpace ℝ (Fin d)`. -/
def freqVec (L : Fin d → ℝ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (freq L k)

theorem freqVec_def (L : Fin d → ℝ) (k : Fin d → ℤ) :
    freqVec L k = (WithLp.equiv 2 (Fin d → ℝ)).symm (freq L k) := by rfl

@[simp] theorem freqVec_apply (L : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    freqVec L k j = freq L k j := by rfl

@[simp] theorem freqVec_zero (L : Fin d → ℝ) : freqVec L 0 = 0 := by ext j; simp

@[simp] theorem freqVec_neg (L : Fin d → ℝ) (k : Fin d → ℤ) :
    freqVec L (-k) = -freqVec L k := by ext j; simp

/-- Additivity of the frequency vector in the integer mode `k`. -/
theorem freqVec_add (L : Fin d → ℝ) (k m : Fin d → ℤ) :
    freqVec L (k + m) = freqVec L k + freqVec L m := by ext j; simp [freq_add]

/-- The squared Euclidean norm of `freqVec L k` equals `freqSq L k`. -/
theorem norm_freqVec_sq (L : Fin d → ℝ) (k : Fin d → ℤ) : ‖freqVec L k‖ ^ 2 = freqSq L k := by
  rw [PiLp.norm_sq_eq_of_L2, freqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, freqVec_apply]

/-- The Euclidean norm of `freqVec L k` equals `√(freqSq L k)`. -/
theorem norm_freqVec (L : Fin d → ℝ) (k : Fin d → ℤ) :
    ‖freqVec L k‖ = Real.sqrt (freqSq L k) := by
  rw [← norm_freqVec_sq L k, Real.sqrt_sq (norm_nonneg _)]

/-- Every nonzero Fourier mode `k ≠ 0` has nonzero frequency vector `freqVec L k ≠ 0`. -/
theorem freqVec_ne_zero {L : Fin d → ℝ} {k : Fin d → ℤ} (hk : k ≠ 0) : freqVec L k ≠ 0 := by
  intro h
  have hsq : freqSq L k = 0 := by rw [← norm_freqVec_sq L k, h, norm_zero, zero_pow two_ne_zero]
  exact (freqSq_pos_of_ne_zero L hk).ne' hsq

@[simp] theorem freqVec_eq_zero_iff (L : Fin d → ℝ) (k : Fin d → ℤ) :
    freqVec L k = 0 ↔ k = 0 :=
  ⟨fun h ↦ by by_contra hk; exact freqVec_ne_zero hk h, by rintro rfl; exact freqVec_zero L⟩

/-- Every nonzero Fourier mode `k ≠ 0` satisfies `minFreq L ≤ ‖freqVec L k‖`. -/
theorem minFreq_le_norm_freqVec {L : Fin d → ℝ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    minFreq L ≤ ‖freqVec L k‖ := by rw [norm_freqVec]; exact minFreq_le_sqrt_freqSq hk

/-- The standard dyadic smooth bump function at `0 : EuclideanSpace ℝ (Fin d)` with inner
radius `1` and outer radius `2`, giving dyadic annuli `{2^(j-1) < ‖ξ‖ < 2^(j+1)}`. -/
def stdLPBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

theorem stdLPBump_def (d : ℕ) : stdLPBump d = ⟨1, 2, zero_lt_one, one_lt_two⟩ := by rfl

@[simp] theorem stdLPBump_rIn (d : ℕ) : (stdLPBump d).rIn = 1 := by rfl

@[simp] theorem stdLPBump_rOut (d : ℕ) : (stdLPBump d).rOut = 2 := by rfl

end FreqVecAndBump

/-! ### 2. Littlewood–Paley Dyadic Blocks `lpBlock` and Low-Frequency Cutoffs `lpLowFreq` -/

section LittlewoodPaleyOperators

variable {d : ℕ}

private theorem lpBlock_coeff_bound (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L s k * ‖(φ.littlewoodPaley j (freqVec L k) : ℂ) * u.coeff k‖ ≤
      1 * (normWeight L s k * ‖u.coeff k‖) := by
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (normWeight_nonneg L s k) (abs_littlewoodPaley_le_one φ j _))
    (norm_nonneg _)

/-- The homogeneous Littlewood–Paley dyadic block `Δ_j : Hˢ →L[ℂ] Hˢ` multiplying the `k`-th
Fourier coefficient by `(φ.littlewoodPaley j (freqVec L k) : ℂ)`. -/
def lpBlock (L : Fin d → ℝ) (s : ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (j : ℤ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun k ↦ (φ.littlewoodPaley j (freqVec L k) : ℂ) * u.coeff k,
          memℓp_of_forall_coeff_le_lp zero_le_one (lpBlock_coeff_bound L s φ j u)⟩
      map_add' := fun u v ↦ by ext k; simp [_root_.mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_coeff_le_lp zero_le_one (lpBlock_coeff_bound L s φ j u)

theorem lpBlock_def (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    (lpBlock L s φ j u).coeff =
      fun k ↦ (φ.littlewoodPaley j (freqVec L k) : ℂ) * u.coeff k := by rfl

@[simp] theorem lpBlock_coeff (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (lpBlock L s φ j u).coeff k = (φ.littlewoodPaley j (freqVec L k) : ℂ) * u.coeff k := by rfl

private theorem lpLowFreq_coeff_bound (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L s k * ‖(φ (((2 : ℝ) ^ j)⁻¹ • freqVec L k) : ℂ) * u.coeff k‖ ≤
      1 * (normWeight L s k * ‖u.coeff k‖) := by
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg φ.nonneg, ← _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (normWeight_nonneg L s k) φ.le_one) (norm_nonneg _)

/-- The Littlewood–Paley low-frequency cutoff `S_j : Hˢ →L[ℂ] Hˢ` multiplying the `k`-th
Fourier coefficient by `(φ (((2 : ℝ) ^ j)⁻¹ • freqVec L k) : ℂ)`. -/
def lpLowFreq (L : Fin d → ℝ) (s : ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (j : ℤ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun k ↦ (φ (((2 : ℝ) ^ j)⁻¹ • freqVec L k) : ℂ) * u.coeff k,
          memℓp_of_forall_coeff_le_lp zero_le_one (lpLowFreq_coeff_bound L s φ j u)⟩
      map_add' := fun u v ↦ by ext k; simp [_root_.mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_coeff_le_lp zero_le_one (lpLowFreq_coeff_bound L s φ j u)

theorem lpLowFreq_def (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    (lpLowFreq L s φ j u).coeff =
      fun k ↦ (φ (((2 : ℝ) ^ j)⁻¹ • freqVec L k) : ℂ) * u.coeff k := by rfl

@[simp] theorem lpLowFreq_coeff (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (lpLowFreq L s φ j u).coeff k =
      (φ (((2 : ℝ) ^ j)⁻¹ • freqVec L k) : ℂ) * u.coeff k := by rfl

/-- Each Littlewood–Paley dyadic block `lpBlock L s φ j` is a contraction on `Hˢ`. -/
theorem norm_lpBlock_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    ‖lpBlock L s φ j u‖ ≤ ‖u‖ :=
  (norm_le_of_forall_coeff_le_lp zero_le_one (lpBlock_coeff_bound L s φ j u)).trans_eq (one_mul _)

theorem opNorm_lpBlock_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) : ‖lpBlock L s φ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    (norm_lpBlock_le L s φ j u).trans_eq (one_mul _).symm

/-- Each Littlewood–Paley low-frequency cutoff `lpLowFreq L s φ j` is a contraction on `Hˢ`. -/
theorem norm_lpLowFreq_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    ‖lpLowFreq L s φ j u‖ ≤ ‖u‖ :=
  (norm_le_of_forall_coeff_le_lp zero_le_one (lpLowFreq_coeff_bound L s φ j u)).trans_eq
    (one_mul _)

theorem opNorm_lpLowFreq_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) : ‖lpLowFreq L s φ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    (norm_lpLowFreq_le L s φ j u).trans_eq (one_mul _).symm

/-- Every dyadic block `lpBlock L s φ j u` is automatically zero-mean because `ψ_j(0) = 0`. -/
theorem isZeroMean_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    IsZeroMean (lpBlock L s φ j u) := by simp [isZeroMean_iff]

theorem lpLowFreq_coeff_zero (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    (lpLowFreq L s φ j u).coeff 0 = u.coeff 0 := by
  rw [lpLowFreq_coeff, freqVec_zero, smul_zero, φ.one_of_mem_closedBall
    (Metric.mem_closedBall_self φ.rIn_pos.le), Complex.ofReal_one, one_mul]

theorem isZeroMean_lpLowFreq_iff (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    IsZeroMean (lpLowFreq L s φ j u) ↔ IsZeroMean u := by
  rw [isZeroMean_iff, lpLowFreq_coeff_zero, isZeroMean_iff]

theorem IsZeroMean.lpLowFreq (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) : IsZeroMean (lpLowFreq L s φ j u) :=
  (isZeroMean_lpLowFreq_iff L s φ j u).2 hu

theorem lpBlock_conj (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    lpBlock L s φ j (conj u) = conj (lpBlock L s φ j u) := by
  ext k; simp only [lpBlock_coeff, conj_coeff, freqVec_neg, littlewoodPaley_neg, map_mul,
    Complex.conj_ofReal]

theorem lpLowFreq_conj (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    lpLowFreq L s φ j (conj u) = conj (lpLowFreq L s φ j u) := by
  ext k; simp only [lpLowFreq_coeff, conj_coeff, freqVec_neg, smul_neg, φ.neg, map_mul,
    Complex.conj_ofReal]

theorem IsReal.lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) : IsReal (lpBlock L s φ j u) := by
  rw [isReal_def, ← lpBlock_conj, hu]

theorem isReal_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) : IsReal (lpBlock L s φ j u) :=
  IsReal.lpBlock L s φ j hu

theorem IsReal.lpLowFreq (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) : IsReal (lpLowFreq L s φ j u) := by
  rw [isReal_def, ← lpLowFreq_conj, hu]

theorem isReal_lpLowFreq (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) : IsReal (lpLowFreq L s φ j u) :=
  IsReal.lpLowFreq L s φ j hu

theorem lpBlock_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    inclusion h (lpBlock L s φ j u) = lpBlock L t φ j (inclusion h u) := by ext k; simp

theorem lpLowFreq_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    inclusion h (lpLowFreq L s φ j u) = lpLowFreq L t φ j (inclusion h u) := by ext k; simp

theorem lpBlock_comm_fracLaplacian (L : Fin d → ℝ) (s σ : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    fracLaplacian L s σ (lpBlock L s φ j u) =
      lpBlock L (s - σ) φ j (fracLaplacian L s σ u) := by ext k; simp [mul_left_comm]

theorem lpLowFreq_comm_fracLaplacian (L : Fin d → ℝ) (s σ : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    fracLaplacian L s σ (lpLowFreq L s φ j u) =
      lpLowFreq L (s - σ) φ j (fracLaplacian L s σ u) := by ext k; simp [mul_left_comm]

theorem lpBlock_comm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (lpBlock L s φ j u) =
      lpBlock L 0 φ j (fracLaplacianL2 L σ hσ u) := by ext k; simp [mul_left_comm]

theorem lpLowFreq_comm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (lpLowFreq L s φ j u) =
      lpLowFreq L 0 φ j (fracLaplacianL2 L σ hσ u) := by ext k; simp [mul_left_comm]

theorem lpBlock_comm_negLaplacian (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L (s + 2)) :
    negLaplacian L s (lpBlock L (s + 2) φ j u) =
      lpBlock L s φ j (negLaplacian L s u) := by ext k; simp [mul_left_comm]

theorem lpLowFreq_comm_negLaplacian (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L (s + 2)) :
    negLaplacian L s (lpLowFreq L (s + 2) φ j u) =
      lpLowFreq L s φ j (negLaplacian L s u) := by ext k; simp [mul_left_comm]

theorem lpBlock_comm_spectralProj (L : Fin d → ℝ) (s κ : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ (lpBlock L s φ j u) = lpBlock L s φ j (spectralProj L s κ u) := by
  ext k; simp only [spectralProj_coeff, lpBlock_coeff]; split_ifs <;> simp

theorem lpLowFreq_comm_spectralProj (L : Fin d → ℝ) (s κ : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ (lpLowFreq L s φ j u) = lpLowFreq L s φ j (spectralProj L s κ u) := by
  ext k; simp only [spectralProj_coeff, lpLowFreq_coeff]; split_ifs <;> simp

theorem lpBlock_comm (L : Fin d → ℝ) (s : ℝ)
    (φ₁ φ₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    lpBlock L s φ₁ i (lpBlock L s φ₂ j u) = lpBlock L s φ₂ j (lpBlock L s φ₁ i u) := by
  ext k; simp [mul_left_comm]

theorem lpLowFreq_comm (L : Fin d → ℝ) (s : ℝ)
    (φ₁ φ₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    lpLowFreq L s φ₁ i (lpLowFreq L s φ₂ j u) = lpLowFreq L s φ₂ j (lpLowFreq L s φ₁ i u) := by
  ext k; simp [mul_left_comm]

theorem lpBlock_comm_lpLowFreq (L : Fin d → ℝ) (s : ℝ)
    (φ₁ φ₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    lpBlock L s φ₁ i (lpLowFreq L s φ₂ j u) = lpLowFreq L s φ₂ j (lpBlock L s φ₁ i u) := by
  ext k; simp [mul_left_comm]

@[simp] theorem fracLaplacianL2_zero_lpBlock (L : Fin d → ℝ) {s : ℝ} (h0 : 0 ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L 0 h0 (lpBlock L s φ j u) = inclusion h0 (lpBlock L s φ j u) :=
  fracLaplacianL2_zero_of_isZeroMean L h0 (isZeroMean_lpBlock L s φ j u)

/-- Self-adjointness of `lpBlock L s φ j` in the complex inner product on `Hˢ`. -/
theorem inner_lpBlock_left (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u v : PeriodicBoxSobolev L s) :
    ⟪lpBlock L s φ j u, v⟫_ℂ = ⟪u, lpBlock L s φ j v⟫_ℂ := by
  refine (hasSum_inner (lpBlock L s φ j u) v).unique ?_
  convert hasSum_inner u (lpBlock L s φ j v) using 2 with k
  simp only [lpBlock_coeff, map_mul, Complex.conj_ofReal]; ring

/-- Self-adjointness of `lpBlock L s φ j` in the real inner product on `Hˢ`. -/
theorem realInner_lpBlock_left (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u v : PeriodicBoxSobolev L s) :
    realInner (lpBlock L s φ j u) v = realInner u (lpBlock L s φ j v) := by
  simp only [realInner_def, inner_lpBlock_left]

/-- Self-adjointness of `lpLowFreq L s φ j` in the complex inner product on `Hˢ`. -/
theorem inner_lpLowFreq_left (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u v : PeriodicBoxSobolev L s) :
    ⟪lpLowFreq L s φ j u, v⟫_ℂ = ⟪u, lpLowFreq L s φ j v⟫_ℂ := by
  refine (hasSum_inner (lpLowFreq L s φ j u) v).unique ?_
  convert hasSum_inner u (lpLowFreq L s φ j v) using 2 with k
  simp only [lpLowFreq_coeff, map_mul, Complex.conj_ofReal]; ring

/-- Self-adjointness of `lpLowFreq L s φ j` in the real inner product on `Hˢ`. -/
theorem realInner_lpLowFreq_left (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u v : PeriodicBoxSobolev L s) :
    realInner (lpLowFreq L s φ j u) v = realInner u (lpLowFreq L s φ j v) := by
  simp only [realInner_def, inner_lpLowFreq_left]

end LittlewoodPaleyOperators

/-! ### 3. Frequency Support, Overlap Orthogonality, and Spectral Bernstein–Poincaré -/

section SupportOverlapAndBernstein

variable {d : ℕ}

/-- Any dyadic block strictly below the fundamental frequency vanishes identically. -/
theorem lpBlock_eq_zero_of_le_minFreq (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {j : ℤ}
    (hj : (2 : ℝ) ^ j * φ.rOut ≤ minFreq L) (u : PeriodicBoxSobolev L s) :
    lpBlock L s φ j u = 0 := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · rw [lpBlock_coeff, zero_coeff,
      φ.littlewoodPaley_eq_zero_of_le_norm (hj.trans (minFreq_le_norm_freqVec hk)),
      Complex.ofReal_zero, MulZeroClass.zero_mul]

theorem lpBlock_coeff_eq_zero_of_norm_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {j : ℤ} {k : Fin d → ℤ}
    (hk : ‖freqVec L k‖ ≤ (2 : ℝ) ^ (j - 1) * φ.rIn) (u : PeriodicBoxSobolev L s) :
    (lpBlock L s φ j u).coeff k = 0 := by
  rw [lpBlock_coeff, φ.littlewoodPaley_eq_zero_of_norm_le hk,
    Complex.ofReal_zero, MulZeroClass.zero_mul]

theorem lpBlock_coeff_eq_zero_of_le_norm (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {j : ℤ} {k : Fin d → ℤ}
    (hk : (2 : ℝ) ^ j * φ.rOut ≤ ‖freqVec L k‖) (u : PeriodicBoxSobolev L s) :
    (lpBlock L s φ j u).coeff k = 0 := by
  rw [lpBlock_coeff, φ.littlewoodPaley_eq_zero_of_le_norm hk,
    Complex.ofReal_zero, MulZeroClass.zero_mul]

/-- Fourier coefficients of `lpBlock L s φ j u` vanish outside the open annulus
`2^(j - 1) * φ.rIn < ‖freqVec L k‖ < 2^j * φ.rOut`. -/
theorem lpBlock_coeff_eq_zero_of_not_mem_annulus (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {j : ℤ} {k : Fin d → ℤ}
    (hk : ¬((2 : ℝ) ^ (j - 1) * φ.rIn < ‖freqVec L k‖ ∧
      ‖freqVec L k‖ < (2 : ℝ) ^ j * φ.rOut))
    (u : PeriodicBoxSobolev L s) : (lpBlock L s φ j u).coeff k = 0 := by
  rw [not_and_or, not_lt, not_lt] at hk
  rcases hk with hle | hge
  · exact lpBlock_coeff_eq_zero_of_norm_le L s φ hle u
  · exact lpBlock_coeff_eq_zero_of_le_norm L s φ hge u

theorem lpLowFreq_coeff_eq_zero_of_le_norm (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {j : ℤ} {k : Fin d → ℤ}
    (hk : (2 : ℝ) ^ j * φ.rOut ≤ ‖freqVec L k‖) (u : PeriodicBoxSobolev L s) :
    (lpLowFreq L s φ j u).coeff k = 0 := by
  have hdist : φ.rOut ≤ dist (((2 : ℝ) ^ j)⁻¹ • freqVec L k) 0 := by
    rw [dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)), inv_mul_eq_div,
      le_div_iff₀ (zpow_pos two_pos _), _root_.mul_comm]
    exact hk
  rw [lpLowFreq_coeff, φ.zero_of_le_dist hdist, Complex.ofReal_zero, MulZeroClass.zero_mul]

theorem lpLowFreq_coeff_eq_self_of_norm_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {j : ℤ} {k : Fin d → ℤ}
    (hk : ‖freqVec L k‖ ≤ (2 : ℝ) ^ j * φ.rIn) (u : PeriodicBoxSobolev L s) :
    (lpLowFreq L s φ j u).coeff k = u.coeff k := by
  have hmem : ((2 : ℝ) ^ j)⁻¹ • freqVec L k ∈ Metric.closedBall 0 φ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)), inv_mul_eq_div,
      div_le_iff₀ (zpow_pos two_pos _), _root_.mul_comm]
    exact hk
  rw [lpLowFreq_coeff, φ.one_of_mem_closedBall hmem, Complex.ofReal_one, one_mul]

/-- **General finite-overlap composition vanishing**: if `φ.rOut / φ.rIn ≤ 2^(L_ov - 1)` and
`|i - j| ≥ L_ov`, then `lpBlock L s φ i (lpBlock L s φ j u) = 0`. -/
theorem lpBlock_comp_lpBlock_eq_zero_of_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) {i j : ℤ} (hij : (L_ov : ℤ) ≤ |i - j|)
    (u : PeriodicBoxSobolev L s) : lpBlock L s φ i (lpBlock L s φ j u) = 0 := by
  ext k
  rw [lpBlock_coeff, lpBlock_coeff, zero_coeff, ← _root_.mul_assoc, ← Complex.ofReal_mul]
  rcases le_total i j with hij' | hji'
  · have h : i + L_ov ≤ j := by rw [abs_of_nonpos (sub_nonpos.2 hij'), neg_sub] at hij; linarith
    rw [littlewoodPaley_mul_eq_zero_of_le φ hL h _, Complex.ofReal_zero, MulZeroClass.zero_mul]
  · have h : j + L_ov ≤ i := by rw [abs_of_nonneg (sub_nonneg.2 hji')] at hij; linarith
    rw [_root_.mul_comm (φ.littlewoodPaley i _), littlewoodPaley_mul_eq_zero_of_le φ hL h _,
      Complex.ofReal_zero, MulZeroClass.zero_mul]

/-- **Standard dyadic disjointness**: for `stdLPBump d`, whenever `2 ≤ |i - j|`,
`lpBlock L s (stdLPBump d) i (lpBlock L s (stdLPBump d) j u) = 0`. -/
theorem lpBlock_comp_lpBlock_eq_zero (L : Fin d → ℝ) (s : ℝ) {i j : ℤ} (hij : 2 ≤ |i - j|)
    (u : PeriodicBoxSobolev L s) :
    lpBlock L s (stdLPBump d) i (lpBlock L s (stdLPBump d) j u) = 0 :=
  lpBlock_comp_lpBlock_eq_zero_of_le L s (stdLPBump d) (L_ov := 2) (by norm_num) hij u

theorem inner_lpBlock_lpBlock_eq_zero_of_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) {i j : ℤ} (hij : (L_ov : ℤ) ≤ |i - j|)
    (u v : PeriodicBoxSobolev L s) : ⟪lpBlock L s φ i u, lpBlock L s φ j v⟫_ℂ = 0 := by
  rw [inner_lpBlock_left, lpBlock_comp_lpBlock_eq_zero_of_le L s φ hL hij v, inner_zero_right]

theorem realInner_lpBlock_lpBlock_eq_zero_of_le (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1)) {i j : ℤ} (hij : (L_ov : ℤ) ≤ |i - j|)
    (u v : PeriodicBoxSobolev L s) :
    realInner (lpBlock L s φ i u) (lpBlock L s φ j v) = 0 := by
  rw [realInner_def, inner_lpBlock_lpBlock_eq_zero_of_le L s φ hL hij u v, Complex.zero_re]

/-- **Standard dyadic orthogonality**: for `stdLPBump d`, whenever `2 ≤ |i - j|`,
`⟪lpBlock L s (stdLPBump d) i u, lpBlock L s (stdLPBump d) j v⟫_ℂ = 0`. -/
theorem inner_lpBlock_lpBlock_eq_zero (L : Fin d → ℝ) (s : ℝ) {i j : ℤ} (hij : 2 ≤ |i - j|)
    (u v : PeriodicBoxSobolev L s) :
    ⟪lpBlock L s (stdLPBump d) i u, lpBlock L s (stdLPBump d) j v⟫_ℂ = 0 :=
  inner_lpBlock_lpBlock_eq_zero_of_le L s (stdLPBump d) (L_ov := 2) (by norm_num) hij u v

/-- Real inner-product orthogonality for `stdLPBump d` whenever `2 ≤ |i - j|`. -/
theorem realInner_lpBlock_lpBlock_eq_zero (L : Fin d → ℝ) (s : ℝ) {i j : ℤ} (hij : 2 ≤ |i - j|)
    (u v : PeriodicBoxSobolev L s) :
    realInner (lpBlock L s (stdLPBump d) i u) (lpBlock L s (stdLPBump d) j v) = 0 :=
  realInner_lpBlock_lpBlock_eq_zero_of_le L s (stdLPBump d) (L_ov := 2) (by norm_num) hij u v

theorem spectralProj_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s ((2 : ℝ) ^ j * φ.rOut) (lpBlock L s φ j u) = lpBlock L s φ j u := by
  have hκ : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
  refine spectralProj_eq_self_of_coeff_eq_zero L s _ fun k hk ↦ ?_
  have hlt : ((2 : ℝ) ^ j * φ.rOut) ^ 2 < freqSq L k := lt_of_not_ge fun hle ↦ hk ⟨hκ, hle⟩
  exact lpBlock_coeff_eq_zero_of_le_norm L s φ
    (by rw [norm_freqVec, ← Real.sqrt_sq hκ]; exact Real.sqrt_le_sqrt hlt.le) u

theorem spectralProjCompl_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    spectralProjCompl L s ((2 : ℝ) ^ (j - 1) * φ.rIn) (lpBlock L s φ j u) =
      lpBlock L s φ j u := by
  ext k; rw [spectralProjCompl_coeff]; split_ifs with hk
  · exact (lpBlock_coeff_eq_zero_of_norm_le L s φ
      (by rw [norm_freqVec, ← Real.sqrt_sq hk.1]; exact Real.sqrt_le_sqrt hk.2) u).symm
  · rfl

/-- Every dyadic block `lpBlock L s φ j u` lies in the spectral band
`(2^(j - 1) * φ.rIn, 2^j * φ.rOut]`. -/
theorem lpBlock_eq_spectralBand_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    spectralBand L s ((2 : ℝ) ^ (j - 1) * φ.rIn) ((2 : ℝ) ^ j * φ.rOut)
      (lpBlock L s φ j u) = lpBlock L s φ j u := by
  have hκ₁ : 0 ≤ (2 : ℝ) ^ (j - 1) * φ.rIn :=
    mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le
  have hκ₁₂ : (2 : ℝ) ^ (j - 1) * φ.rIn ≤ (2 : ℝ) ^ j * φ.rOut :=
    mul_le_mul (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_lt_rOut.le
      φ.rIn_pos.le (zpow_nonneg zero_le_two _)
  ext k; rw [spectralBand_coeff_of_le L s hκ₁ hκ₁₂]; split_ifs with hk
  · rfl
  · rw [not_and_or, not_lt, not_le] at hk
    rcases hk with hle | hgt
    · exact (lpBlock_coeff_eq_zero_of_norm_le L s φ
        (by rw [norm_freqVec, ← Real.sqrt_sq hκ₁]; exact Real.sqrt_le_sqrt hle) u).symm
    · exact (lpBlock_coeff_eq_zero_of_le_norm L s φ (by
        rw [norm_freqVec, ← Real.sqrt_sq (mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le)]
        exact Real.sqrt_le_sqrt hgt.le) u).symm

theorem spectralProj_lpLowFreq (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s ((2 : ℝ) ^ j * φ.rOut) (lpLowFreq L s φ j u) = lpLowFreq L s φ j u := by
  have hκ : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
  refine spectralProj_eq_self_of_coeff_eq_zero L s _ fun k hk ↦ ?_
  have hlt : ((2 : ℝ) ^ j * φ.rOut) ^ 2 < freqSq L k := lt_of_not_ge fun hle ↦ hk ⟨hκ, hle⟩
  exact lpLowFreq_coeff_eq_zero_of_le_norm L s φ
    (by rw [norm_freqVec, ← Real.sqrt_sq hκ]; exact Real.sqrt_le_sqrt hlt.le) u

theorem lpLowFreq_spectralProj_eq_self (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    lpLowFreq L s φ j (spectralProj L s ((2 : ℝ) ^ j * φ.rIn) u) =
      spectralProj L s ((2 : ℝ) ^ j * φ.rIn) u := by
  ext k; simp only [lpLowFreq_coeff, spectralProj_coeff]; split_ifs with hk
  · have hmem : ((2 : ℝ) ^ j)⁻¹ • freqVec L k ∈ Metric.closedBall 0 φ.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)), inv_mul_eq_div,
        div_le_iff₀ (zpow_pos two_pos _), _root_.mul_comm]
      rw [norm_freqVec, ← Real.sqrt_sq hk.1]; exact Real.sqrt_le_sqrt hk.2
    rw [φ.one_of_mem_closedBall hmem, Complex.ofReal_one, one_mul]
  · simp

/-- Every dyadic block `lpBlock L s φ j u` has `ℓ¹`-summable Fourier coefficients. -/
theorem summable_norm_coeff_of_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    Summable fun k : Fin d → ℤ ↦ ‖(lpBlock L s φ j u).coeff k‖ := by
  rw [← spectralProj_lpBlock L s φ j u]
  exact summable_norm_coeff_of_spectralProj L s _ (lpBlock L s φ j u)

/-- Every low-frequency cutoff `lpLowFreq L s φ j u` has `ℓ¹`-summable Fourier coefficients. -/
theorem summable_norm_coeff_of_lpLowFreq (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    Summable fun k : Fin d → ℤ ↦ ‖(lpLowFreq L s φ j u).coeff k‖ := by
  rw [← spectralProj_lpLowFreq L s φ j u]
  exact summable_norm_coeff_of_spectralProj L s _ (lpLowFreq L s φ j u)

/-- Dyadic Bernstein inequality for `lpBlock`: for `τ ≤ σ ≤ s`,
`‖(-Δ)^{σ/2} (Δ_j u)‖₀ ≤ (2^j * φ.rOut) ^ (σ - τ) * ‖(-Δ)^{τ/2} (Δ_j u)‖₀`. -/
theorem norm_fracLaplacianL2_lpBlock_le_of_le {L : Fin d → ℝ} {s τ σ : ℝ} (hτσ : τ ≤ σ)
    (hτ : τ ≤ s) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ ≤
      ((2 : ℝ) ^ j * φ.rOut) ^ (σ - τ) * ‖fracLaplacianL2 L τ hτ (lpBlock L s φ j u)‖ := by
  have hκ : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
  conv_lhs => rw [← spectralProj_lpBlock L s φ j u]
  conv_rhs => rw [← spectralProj_lpBlock L s φ j u]
  exact norm_fracLaplacianL2_spectralProj_le_of_le hτσ hτ hσ hκ (lpBlock L s φ j u)

/-- Dyadic Poincaré inequality for `lpBlock`: for `τ ≤ σ ≤ s`,
`(2^(j - 1) * φ.rIn) ^ (σ - τ) * ‖(-Δ)^{τ/2} (Δ_j u)‖₀ ≤ ‖(-Δ)^{σ/2} (Δ_j u)‖₀`. -/
theorem mul_norm_fracLaplacianL2_lpBlock_le_of_le {L : Fin d → ℝ} {s τ σ : ℝ} (hτσ : τ ≤ σ)
    (hτ : τ ≤ s) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    ((2 : ℝ) ^ (j - 1) * φ.rIn) ^ (σ - τ) *
        ‖fracLaplacianL2 L τ hτ (lpBlock L s φ j u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ := by
  have hκ : 0 ≤ (2 : ℝ) ^ (j - 1) * φ.rIn := mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le
  conv_lhs => rw [← spectralProjCompl_lpBlock L s φ j u]
  conv_rhs => rw [← spectralProjCompl_lpBlock L s φ j u]
  exact mul_norm_fracLaplacianL2_spectralProjCompl_le hτσ hτ hσ hκ (lpBlock L s φ j u)

/-- `L²` dyadic Bernstein inequality for `lpBlock` when `0 ≤ σ ≤ s`. -/
theorem norm_fracLaplacianL2_lpBlock_le {L : Fin d → ℝ} {s σ : ℝ} (h0σ : 0 ≤ σ) (h0 : 0 ≤ s)
    (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ ≤
      φ.rOut ^ σ * ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ := by
  have h := norm_fracLaplacianL2_lpBlock_le_of_le h0σ h0 hσ φ j u
  rw [sub_zero, fracLaplacianL2_zero_lpBlock,
    Real.mul_rpow (zpow_nonneg zero_le_two _) φ.rOut_pos.le] at h
  linarith

/-- `L²` dyadic reverse Bernstein (Poincaré) inequality for `lpBlock` when `0 ≤ σ ≤ s`. -/
theorem mul_norm_inclusion_lpBlock_le {L : Fin d → ℝ} {s σ : ℝ} (h0σ : 0 ≤ σ) (h0 : 0 ≤ s)
    (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    (φ.rIn / 2) ^ σ * ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ := by
  have h := mul_norm_fracLaplacianL2_lpBlock_le_of_le h0σ h0 hσ φ j u
  have heq : (2 : ℝ) ^ (j - 1) * φ.rIn = (2 : ℝ) ^ j * (φ.rIn / 2) := by
    rw [zpow_sub_one₀ two_ne_zero]; ring
  rw [sub_zero, fracLaplacianL2_zero_lpBlock, heq,
    Real.mul_rpow (zpow_nonneg zero_le_two _) (half_pos φ.rIn_pos).le] at h
  linarith

/-- `L²` dyadic Bernstein inequality for negative orders `σ ≤ 0` (`0 ≤ s`). -/
theorem norm_fracLaplacianL2_lpBlock_le_of_nonpos {L : Fin d → ℝ} {s σ : ℝ} (hσ0 : σ ≤ 0)
    (h0 : 0 ≤ s) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ ≤
      (φ.rIn / 2) ^ σ * ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ := by
  have h := mul_norm_fracLaplacianL2_lpBlock_le_of_le hσ0 hσ h0 φ j u
  have heq : (2 : ℝ) ^ (j - 1) * φ.rIn = (2 : ℝ) ^ j * (φ.rIn / 2) := by
    rw [zpow_sub_one₀ two_ne_zero]; ring
  have hpos : 0 < ((2 : ℝ) ^ j * (φ.rIn / 2)) ^ (0 - σ) :=
    Real.rpow_pos_of_pos (mul_pos (zpow_pos two_pos _) (half_pos φ.rIn_pos)) _
  rw [fracLaplacianL2_zero_lpBlock, heq] at h
  have hdiv : ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ ≤
      (((2 : ℝ) ^ j * (φ.rIn / 2)) ^ (0 - σ))⁻¹ * ‖inclusion h0 (lpBlock L s φ j u)‖ := by
    rwa [le_inv_mul_iff₀ hpos]
  refine hdiv.trans_eq ?_
  rw [← Real.rpow_neg (mul_nonneg (zpow_nonneg zero_le_two _) (half_pos φ.rIn_pos).le),
    show -(0 - σ) = σ by ring,
    Real.mul_rpow (zpow_nonneg zero_le_two _) (half_pos φ.rIn_pos).le]
  ring

/-- `L²` dyadic reverse Bernstein inequality for negative orders `σ ≤ 0` (`0 ≤ s`). -/
theorem mul_norm_inclusion_lpBlock_le_of_nonpos {L : Fin d → ℝ} {s σ : ℝ} (hσ0 : σ ≤ 0)
    (h0 : 0 ≤ s) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    φ.rOut ^ σ * ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ := by
  have h := norm_fracLaplacianL2_lpBlock_le_of_le hσ0 hσ h0 φ j u
  have hpos : 0 < ((2 : ℝ) ^ j * φ.rOut) ^ (0 - σ) :=
    Real.rpow_pos_of_pos (mul_pos (zpow_pos two_pos _) φ.rOut_pos) _
  rw [fracLaplacianL2_zero_lpBlock] at h
  have hdiv : (((2 : ℝ) ^ j * φ.rOut) ^ (0 - σ))⁻¹ * ‖inclusion h0 (lpBlock L s φ j u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ := by rwa [inv_mul_le_iff₀ hpos]
  refine le_trans (le_of_eq ?_) hdiv
  rw [← Real.rpow_neg (mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le),
    show -(0 - σ) = σ by ring, Real.mul_rpow (zpow_nonneg zero_le_two _) φ.rOut_pos.le]
  ring

/-- **Two-sided `L²` dyadic Bernstein equivalence** for arbitrary `σ : ℝ` (`σ ≤ s`, `0 ≤ s`):
with `C = max (φ.rOut ^ |σ|) ((φ.rIn / 2) ^ (-|σ|)) > 0`,
`C⁻¹ * (2^j)^σ * ‖inclusion h0 (Δ_j u)‖ ≤ ‖(-Δ)^{σ/2} (Δ_j u)‖₀ ≤`
`C * (2^j)^σ * ‖inclusion h0 (Δ_j u)‖`. -/
theorem two_sided_norm_fracLaplacianL2_lpBlock {L : Fin d → ℝ} {s : ℝ} (σ : ℝ) (h0 : 0 ≤ s)
    (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    let C := max (φ.rOut ^ |σ|) ((φ.rIn / 2) ^ (-|σ|))
    C⁻¹ * ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ ∧
    ‖fracLaplacianL2 L σ hσ (lpBlock L s φ j u)‖ ≤
      C * ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ := by
  intro C
  have h2j : 0 ≤ ((2 : ℝ) ^ j) ^ σ := Real.rpow_nonneg (zpow_nonneg zero_le_two _) _
  have hnn : 0 ≤ ((2 : ℝ) ^ j) ^ σ * ‖inclusion h0 (lpBlock L s φ j u)‖ :=
    mul_nonneg h2j (norm_nonneg _)
  rcases le_total 0 σ with hσ_nn | hσ_np
  · have habs : |σ| = σ := abs_of_nonneg hσ_nn
    have hC_inv : C⁻¹ ≤ (φ.rIn / 2) ^ σ := by
      have h1 : (φ.rIn / 2) ^ (-σ) ≤ C := by rw [← habs]; exact le_max_right _ _
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos (half_pos φ.rIn_pos) _) h1
      rwa [← Real.rpow_neg (half_pos φ.rIn_pos).le, neg_neg] at h2
    have hC_ge : φ.rOut ^ σ ≤ C := by rw [← habs]; exact le_max_left _ _
    exact ⟨le_trans (by simpa only [_root_.mul_assoc] using mul_le_mul_of_nonneg_right hC_inv hnn)
        (mul_norm_inclusion_lpBlock_le hσ_nn h0 hσ φ j u),
      (norm_fracLaplacianL2_lpBlock_le hσ_nn h0 hσ φ j u).trans
        (by simpa only [_root_.mul_assoc] using mul_le_mul_of_nonneg_right hC_ge hnn)⟩
  · have habs : |σ| = -σ := abs_of_nonpos hσ_np
    have hC_inv : C⁻¹ ≤ φ.rOut ^ σ := by
      have h1 : φ.rOut ^ (-σ) ≤ C := by rw [← habs]; exact le_max_left _ _
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos φ.rOut_pos _) h1
      rwa [← Real.rpow_neg φ.rOut_pos.le, neg_neg] at h2
    have hC_ge : (φ.rIn / 2) ^ σ ≤ C := by
      have h1 : (φ.rIn / 2) ^ (-|σ|) ≤ C := le_max_right _ _
      rwa [habs, neg_neg] at h1
    exact ⟨le_trans (by simpa only [_root_.mul_assoc] using mul_le_mul_of_nonneg_right hC_inv hnn)
        (mul_norm_inclusion_lpBlock_le_of_nonpos hσ_np h0 hσ φ j u),
      (norm_fracLaplacianL2_lpBlock_le_of_nonpos hσ_np h0 hσ φ j u).trans
        (by simpa only [_root_.mul_assoc] using mul_le_mul_of_nonneg_right hC_ge hnn)⟩

theorem norm_fracLaplacian_lpBlock_le {L : Fin d → ℝ} {s σ : ℝ} (h0σ : 0 ≤ σ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacian L s σ (lpBlock L s φ j u)‖ ≤
      ((2 : ℝ) ^ j * φ.rOut) ^ σ * ‖lpBlock L s φ j u‖ := by
  have hκ : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
  conv_lhs => rw [← spectralProj_lpBlock L s φ j u]
  conv_rhs => rw [← spectralProj_lpBlock L s φ j u]
  exact norm_fracLaplacian_spectralProj_le h0σ hκ (lpBlock L s φ j u)

theorem norm_fracLaplacianL2_lpLowFreq_le_of_le {L : Fin d → ℝ} {s τ σ : ℝ} (hτσ : τ ≤ σ)
    (hτ : τ ≤ s) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (lpLowFreq L s φ j u)‖ ≤
      ((2 : ℝ) ^ j * φ.rOut) ^ (σ - τ) *
        ‖fracLaplacianL2 L τ hτ (lpLowFreq L s φ j u)‖ := by
  have hκ : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
  conv_lhs => rw [← spectralProj_lpLowFreq L s φ j u]
  conv_rhs => rw [← spectralProj_lpLowFreq L s φ j u]
  exact norm_fracLaplacianL2_spectralProj_le_of_le hτσ hτ hσ hκ (lpLowFreq L s φ j u)

theorem norm_fracLaplacianL2_lpLowFreq_le {L : Fin d → ℝ} {s σ : ℝ} (h0σ : 0 ≤ σ) (h0 : 0 ≤ s)
    (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (lpLowFreq L s φ j u)‖ ≤
      ((2 : ℝ) ^ j * φ.rOut) ^ σ * ‖inclusion h0 (lpLowFreq L s φ j u)‖ := by
  have hκ : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
  conv_lhs => rw [← spectralProj_lpLowFreq L s φ j u]
  conv_rhs => rw [← spectralProj_lpLowFreq L s φ j u]
  exact norm_fracLaplacianL2_spectralProj_le h0σ h0 hσ hκ (lpLowFreq L s φ j u)

end SupportOverlapAndBernstein

/-! ### 4. Partition of Unity, Reconstruction, and `L²` Square-Function Characterization -/

section ReconstructionAndSquareFunction

variable {d : ℕ}

/-- Telescoping partial sum of dyadic blocks:
`∑ j ∈ Finset.Ioc a b, Δ_j u = S_b u - S_a u` for `a ≤ b`. -/
theorem sum_lpBlock_Ioc (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {a b : ℤ} (hab : a ≤ b)
    (u : PeriodicBoxSobolev L s) :
    ∑ j ∈ Finset.Ioc a b, lpBlock L s φ j u = lpLowFreq L s φ b u - lpLowFreq L s φ a u := by
  ext k; rw [sum_coeff, sub_coeff]; simp_rw [lpBlock_coeff, lpLowFreq_coeff]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, φ.sum_littlewoodPaley_Ioc hab,
    Complex.ofReal_sub, _root_.sub_mul]

/-- A zero-mean field has `lpLowFreq L s φ a u = 0` once `2^a * φ.rOut ≤ minFreq L`. -/
theorem lpLowFreq_eq_zero_of_isZeroMean (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {a : ℤ} {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (ha : (2 : ℝ) ^ a * φ.rOut ≤ minFreq L) :
    lpLowFreq L s φ a u = 0 := by
  ext k; by_cases hk : k = 0
  · subst hk; simp [(isZeroMean_iff u).1 hu]
  · exact lpLowFreq_coeff_eq_zero_of_le_norm L s φ (ha.trans (minFreq_le_norm_freqVec hk)) u

/-- Strong high-frequency approximation: `lpLowFreq L s φ b u → u` in `Hˢ` as `b → ∞`. -/
theorem tendsto_lpLowFreq_atTop (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (u : PeriodicBoxSobolev L s) :
    Tendsto (fun b : ℤ ↦ lpLowFreq L s φ b u) atTop (𝓝 u) := by
  have hbound : Summable fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2 := by
    convert (hasSum_norm_sq u).summable using 1; ext k; rw [mul_pow, normWeight_sq]
  refine tendsto_of_tendsto_coeff hbound (fun k ↦ ?_) (Eventually.of_forall fun b k ↦ ?_)
  · have hpos : 0 < ‖freqVec L k‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    obtain ⟨b₀, -, hb₀⟩ := exists_mem_Ioc_zpow (div_pos hpos φ.rIn_pos) one_lt_two
    have hb₀' : ‖freqVec L k‖ ≤ (2 : ℝ) ^ (b₀ + 1) * φ.rIn :=
      (lt_add_one _).le.trans ((div_le_iff₀ φ.rIn_pos).1 hb₀)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (b₀ + 1)] with b hb
    exact (lpLowFreq_coeff_eq_self_of_norm_le L s φ (hb₀'.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hb) φ.rIn_pos.le)) u).symm
  · have hcoeff : ‖(lpLowFreq L s φ b u).coeff k - u.coeff k‖ ≤ ‖u.coeff k‖ := by
      rw [lpLowFreq_coeff, ← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_bump_sub_one_le_one φ _)
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcoeff 2) (sq_nonneg _)

/-- Every zero-mean field `u` satisfies `lpLowFreq L s φ a u = 0` for `a ≪ 0` and hence
`lpLowFreq L s φ a u → 0` as `a → -∞`. -/
theorem tendsto_lpLowFreq_atBot_of_isZeroMean (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) : Tendsto (fun a : ℤ ↦ lpLowFreq L s φ a u) atBot (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hu0 : u = 0 := by ext k; rw [Subsingleton.elim k 0, (isZeroMean_iff u).1 hu, zero_coeff]
    subst hu0; simp
  · obtain ⟨a₀, ha₀, -⟩ := exists_mem_Ioc_zpow (div_pos (minFreq_pos L hd) φ.rOut_pos) one_lt_two
    have ha₀' : (2 : ℝ) ^ a₀ * φ.rOut ≤ minFreq L := ((lt_div_iff₀ φ.rOut_pos).1 ha₀).le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot a₀] with a ha
    exact (lpLowFreq_eq_zero_of_isZeroMean L s φ hu
      ((mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two ha) φ.rOut_pos.le).trans
        ha₀')).symm

/-- General Littlewood–Paley series reconstruction in `Hˢ`: for every `u`,
`∑' j : ℤ, lpBlock L s φ j u = u - single L s 0 (u.coeff 0)`. -/
theorem hasSum_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (u : PeriodicBoxSobolev L s) :
    HasSum (fun j : ℤ ↦ lpBlock L s φ j u) (u - single L s 0 (u.coeff 0)) := by
  obtain ⟨L_ov, _, hL⟩ := exists_overlap_littlewoodPaley φ
  let v := u - single L s 0 (u.coeff 0)
  have hbound : Summable fun k ↦ (((L_ov : ℝ) + 1) * normWeight L s k * ‖u.coeff k‖) ^ 2 := by
    have hs : Summable fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2 := by
      convert (hasSum_norm_sq u).summable using 1; ext k; rw [mul_pow, normWeight_sq]
    convert hs.mul_left (((L_ov : ℝ) + 1) ^ 2) using 1; ext k; ring
  change Tendsto (fun S : Finset ℤ ↦ ∑ j ∈ S, lpBlock L s φ j u) atTop (𝓝 v)
  refine tendsto_of_tendsto_coeff hbound (fun k ↦ ?_) (Eventually.of_forall fun S k ↦ ?_)
  · by_cases hk : k = 0
    · subst hk
      have h0 : ∀ S : Finset ℤ, (∑ j ∈ S, lpBlock L s φ j u).coeff 0 = 0 := fun S ↦ by
        simp [sum_coeff]
      simp only [h0, v, sub_coeff, single_coeff, ↓reduceIte, sub_self, tendsto_const_nhds]
    · have hsum := φ.hasSum_littlewoodPaley (freqVec_ne_zero (L := L) hk)
      have hlim : Tendsto (fun S : Finset ℤ ↦
          ((∑ j ∈ S, φ.littlewoodPaley j (freqVec L k) : ℝ) : ℂ) * u.coeff k)
          atTop (𝓝 ((1 : ℂ) * u.coeff k)) :=
        ((Complex.continuous_ofReal.tendsto 1).comp hsum).mul_const (u.coeff k)
      have hvk : v.coeff k = u.coeff k := by simp [v, hk]
      rw [one_mul, ← hvk] at hlim
      refine hlim.congr' (Eventually.of_forall fun S ↦ ?_)
      dsimp only; rw [sum_coeff, Complex.ofReal_sum, Finset.sum_mul, hvk]
      simp_rw [lpBlock_coeff]
  · by_cases hk : k = 0
    · subst hk
      have h0 : (∑ j ∈ S, lpBlock L s φ j u).coeff 0 = 0 := by simp [sum_coeff]
      have hv0 : v.coeff 0 = 0 := by simp [v]
      rw [h0, hv0, sub_self, norm_zero, MulZeroClass.mul_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hv_k : v.coeff k = u.coeff k := by simp [v, hk]
      have hcoeff : ‖(∑ j ∈ S, lpBlock L s φ j u).coeff k - v.coeff k‖ ≤
          ((L_ov : ℝ) + 1) * ‖u.coeff k‖ := by
        rw [hv_k, sum_coeff]; simp_rw [lpBlock_coeff]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← sub_one_mul, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans <| by
          simpa using add_le_add_right (abs_sum_littlewoodPaley_le φ hL S (freqVec L k)) 1)
          (norm_nonneg _)
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcoeff 2)
        (sq_nonneg _)).trans_eq (by ring)

/-- **Littlewood–Paley partition of unity in `Hˢ`**: for every zero-mean field `u`,
`HasSum (fun j : ℤ ↦ lpBlock L s φ j u) u`. -/
theorem hasSum_lpBlock_of_isZeroMean (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) : HasSum (fun j : ℤ ↦ lpBlock L s φ j u) u := by
  simpa [(isZeroMean_iff u).1 hu] using hasSum_lpBlock L s φ u

/-- Series reconstruction `∑' j : ℤ, lpBlock L s φ j u = u` for zero-mean fields `u`. -/
theorem tsum_lpBlock_of_isZeroMean (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) : ∑' j : ℤ, lpBlock L s φ j u = u :=
  (hasSum_lpBlock_of_isZeroMean L s φ hu).tsum_eq

/-- Complex inner-product Littlewood–Paley expansion when `IsZeroMean u`. -/
theorem hasSum_inner_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    HasSum (fun j : ℤ ↦ ⟪lpBlock L s φ j u, v⟫_ℂ) ⟪u, v⟫_ℂ := by
  have hcont : Continuous (fun w : PeriodicBoxSobolev L s ↦ ⟪w, v⟫_ℂ) :=
    continuous_id.inner continuous_const
  refine ((hcont.tendsto u).comp (hasSum_lpBlock_of_isZeroMean L s φ hu)).congr' ?_
  exact Eventually.of_forall fun S ↦ by simp only [Function.comp_def, sum_inner]

theorem inner_eq_tsum_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    ⟪u, v⟫_ℂ = ∑' j : ℤ, ⟪lpBlock L s φ j u, v⟫_ℂ :=
  (hasSum_inner_lpBlock L s φ hu v).tsum_eq.symm

/-- Real inner-product Littlewood–Paley expansion when `IsZeroMean u`. -/
theorem hasSum_realInner_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    HasSum (fun j : ℤ ↦ realInner (lpBlock L s φ j u) v) (realInner u v) := by
  simp_rw [realInner_def]; exact Complex.reCLM.hasSum (hasSum_inner_lpBlock L s φ hu v)

theorem realInner_eq_tsum_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    realInner u v = ∑' j : ℤ, realInner (lpBlock L s φ j u) v :=
  (hasSum_realInner_lpBlock L s φ hu v).tsum_eq.symm

/-- Nearly-diagonal Littlewood–Paley complex inner-product identity for `stdLPBump d`. -/
theorem hasSum_inner_lpBlock_std (L : Fin d → ℝ) (s : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    HasSum (fun j : ℤ ↦ ∑ k ∈ Finset.Icc (j - 1) (j + 1),
        ⟪lpBlock L s (stdLPBump d) j u, lpBlock L s (stdLPBump d) k v⟫_ℂ) ⟪u, v⟫_ℂ := by
  refine (hasSum_inner_lpBlock L s (stdLPBump d) hu v).congr_fun fun j ↦ ?_
  have hsingle : ⟪lpBlock L s (stdLPBump d) j u, single L s 0 (v.coeff 0)⟫_ℂ = 0 := by
    refine (hasSum_inner (lpBlock L s (stdLPBump d) j u) (single L s 0 (v.coeff 0))).unique ?_
    convert hasSum_zero using 1; ext m; by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  have hsum_v :
      HasSum (fun k : ℤ ↦ ⟪lpBlock L s (stdLPBump d) j u, lpBlock L s (stdLPBump d) k v⟫_ℂ)
        ⟪lpBlock L s (stdLPBump d) j u, v⟫_ℂ := by
    have hcont : Continuous (fun w : PeriodicBoxSobolev L s ↦
        ⟪lpBlock L s (stdLPBump d) j u, w⟫_ℂ) := continuous_const.inner continuous_id
    have heq : ⟪lpBlock L s (stdLPBump d) j u, v - single L s 0 (v.coeff 0)⟫_ℂ =
        ⟪lpBlock L s (stdLPBump d) j u, v⟫_ℂ := by rw [inner_sub_right, hsingle, sub_zero]
    rw [← heq]
    refine ((hcont.tendsto _).comp (hasSum_lpBlock L s (stdLPBump d) v)).congr' ?_
    exact Eventually.of_forall fun S ↦ by simp only [Function.comp_def, inner_sum]
  have hzero : ∀ k ∉ Finset.Icc (j - 1) (j + 1),
      ⟪lpBlock L s (stdLPBump d) j u, lpBlock L s (stdLPBump d) k v⟫_ℂ = 0 := by
    intro k hk; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    have hge : 2 ≤ |j - k| := by
      rcases hk with hlt | hgt
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega), neg_sub]; omega
    exact inner_lpBlock_lpBlock_eq_zero L s hge u v
  exact (hasSum_sum_of_ne_finset_zero hzero).unique hsum_v

theorem inner_eq_tsum_lpBlock_std (L : Fin d → ℝ) (s : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    ⟪u, v⟫_ℂ = ∑' j : ℤ, ∑ k ∈ Finset.Icc (j - 1) (j + 1),
      ⟪lpBlock L s (stdLPBump d) j u, lpBlock L s (stdLPBump d) k v⟫_ℂ :=
  (hasSum_inner_lpBlock_std L s hu v).tsum_eq.symm

/-- Nearly-diagonal Littlewood–Paley real inner-product identity for `stdLPBump d`. -/
theorem hasSum_realInner_lpBlock_std (L : Fin d → ℝ) (s : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    HasSum (fun j : ℤ ↦ ∑ k ∈ Finset.Icc (j - 1) (j + 1),
        realInner (lpBlock L s (stdLPBump d) j u) (lpBlock L s (stdLPBump d) k v))
      (realInner u v) := by
  simp_rw [realInner_def]
  refine (Complex.reCLM.hasSum (hasSum_inner_lpBlock_std L s hu v)).congr_fun fun j ↦ ?_
  simp only [Complex.reCLM_apply, Complex.re_sum]

theorem realInner_eq_tsum_lpBlock_std (L : Fin d → ℝ) (s : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) (v : PeriodicBoxSobolev L s) :
    realInner u v = ∑' j : ℤ, ∑ k ∈ Finset.Icc (j - 1) (j + 1),
      realInner (lpBlock L s (stdLPBump d) j u) (lpBlock L s (stdLPBump d) k v) :=
  (hasSum_realInner_lpBlock_std L s hu v).tsum_eq.symm

private theorem hasSum_norm_sq_inclusion_lpBlock {L : Fin d → ℝ} {s : ℝ} (h0 : 0 ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ boxVol L * φ.littlewoodPaley j (freqVec L k) ^ 2 * ‖u.coeff k‖ ^ 2)
      (‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) := by
  convert hasSum_norm_sq (inclusion h0 (lpBlock L s φ j u)) using 2 with k
  simp only [Real.rpow_zero, mul_one, inclusion_coeff, lpBlock_coeff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

private theorem hasSum_norm_sq_fracLaplacianL2 {L : Fin d → ℝ} {s σ : ℝ} (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)
      (‖fracLaplacianL2 L σ hσ u‖ ^ 2) := by
  convert hasSum_norm_sq (fracLaplacianL2 L σ hσ u) using 2 with k
  simp only [Real.rpow_zero, mul_one, fracLaplacianL2_coeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (fracLaplacianWeight_nonneg L σ k), mul_pow]
  ring

private theorem norm_freqVec_rpow_two_mul {L : Fin d → ℝ} {k : Fin d → ℤ} (hk : k ≠ 0) (σ : ℝ) :
    ‖freqVec L k‖ ^ (2 * σ) = fracLaplacianWeight L σ k ^ 2 := by
  have hfk : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
  rw [norm_freqVec, Real.sqrt_eq_rpow, ← Real.rpow_mul hfk.le,
    fracLaplacianWeight_of_ne_zero L σ hk, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hfk.le]
  congr 1; push_cast; ring

private theorem two_sided_lpBlock_square_function_of_overlap {L : Fin d → ℝ} {s σ : ℝ}
    (h0 : 0 ≤ s) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {L_ov : ℕ}
    (hL1 : 1 ≤ L_ov) (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ (L_ov - 1))
    (u : PeriodicBoxSobolev L s) :
    let a := min (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ))
    let b := max (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ))
    Summable (fun j : ℤ ↦ ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) ∧
    (L_ov : ℝ)⁻¹ * a * ‖fracLaplacianL2 L σ hσ u‖ ^ 2 ≤
      ∑' j : ℤ, ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ∧
    ∑' j : ℤ, ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ≤
      (L_ov : ℝ) * b * ‖fracLaplacianL2 L σ hσ u‖ ^ 2 := by
  intro a b
  have ha_nn : 0 ≤ a := le_min (Real.rpow_nonneg φ.rOut_pos.le _)
    (Real.rpow_nonneg (half_pos φ.rIn_pos).le _)
  have hb_nn : 0 ≤ b := le_trans ha_nn min_le_max
  have hV_nn : 0 ≤ boxVol L := (boxVol_pos L).le
  let F : ℤ → (Fin d → ℤ) → ℝ≥0∞ := fun j k ↦
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * σ) *
      (boxVol L * φ.littlewoodPaley j (freqVec L k) ^ 2 * ‖u.coeff k‖ ^ 2))
  have hF_row (j : ℤ) : ∑' k, F j k = ENNReal.ofReal
      (((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) := by
    have hs := (hasSum_norm_sq_inclusion_lpBlock h0 φ j u).mul_left (((2 : ℝ) ^ j) ^ (2 * σ))
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs.summable]
  have hF_col_le (k : Fin d → ℤ) : ∑' j, F j k ≤ ENNReal.ofReal
      ((L_ov : ℝ) * b * (boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)) := by
    have hw_nn : 0 ≤ fracLaplacianWeight L σ k := fracLaplacianWeight_nonneg L σ k
    by_cases hk : k = 0
    · subst hk; have h0j : ∀ j : ℤ, F j 0 = 0 := fun j ↦ by simp [F]
      simp [h0j]
    · let c := boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2
      have hterm (j : ℤ) :
          F j k ≤ ENNReal.ofReal (b * c * φ.littlewoodPaley j (freqVec L k) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd := (zpow_mul_littlewoodPaley_sq_bounds φ σ j (freqVec L k)).2
        rw [norm_freqVec_rpow_two_mul hk σ] at hbd
        have h1 := mul_le_mul_of_nonneg_right hbd (mul_nonneg hV_nn (sq_nonneg ‖u.coeff k‖))
        exact le_of_le_of_eq (le_of_eq_of_le (by ring) h1) (by dsimp only [b, c]; ring)
      have hsum : Summable fun j : ℤ ↦ b * c * φ.littlewoodPaley j (freqVec L k) ^ 2 :=
        (summable_littlewoodPaley_sq φ (freqVec L k)).mul_left _
      have hle_sum : ∑' j, F j k ≤
          ENNReal.ofReal (b * c * ∑' j : ℤ, φ.littlewoodPaley j (freqVec L k) ^ 2) := calc
        ∑' j, F j k ≤ ∑' j, ENNReal.ofReal (b * c * φ.littlewoodPaley j (freqVec L k) ^ 2) :=
          tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' j : ℤ, b * c * φ.littlewoodPaley j (freqVec L k) ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum).symm
        _ = ENNReal.ofReal (b * c * ∑' j : ℤ, φ.littlewoodPaley j (freqVec L k) ^ 2) := by
          rw [tsum_mul_left]
      exact hle_sum.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (tsum_littlewoodPaley_sq_le_of_overlap φ hL _)
          (by positivity)).trans_eq (by dsimp only [c]; ring)))
  have hle_col_tsum (k : Fin d → ℤ) : ENNReal.ofReal
      ((L_ov : ℝ)⁻¹ * a * (boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)) ≤
      ∑' j, F j k := by
    have hw_nn : 0 ≤ fracLaplacianWeight L σ k := fracLaplacianWeight_nonneg L σ k
    by_cases hk : k = 0
    · subst hk; simp
    · let c := boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2
      have hterm (j : ℤ) :
          ENNReal.ofReal (a * c * φ.littlewoodPaley j (freqVec L k) ^ 2) ≤ F j k := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd := (zpow_mul_littlewoodPaley_sq_bounds φ σ j (freqVec L k)).1
        rw [norm_freqVec_rpow_two_mul hk σ] at hbd
        have h1 := mul_le_mul_of_nonneg_right hbd (mul_nonneg hV_nn (sq_nonneg ‖u.coeff k‖))
        exact le_of_le_of_eq (le_of_eq_of_le (by dsimp only [a, c]; ring) h1) (by ring)
      have hsum : Summable fun j : ℤ ↦ a * c * φ.littlewoodPaley j (freqVec L k) ^ 2 :=
        (summable_littlewoodPaley_sq φ (freqVec L k)).mul_left _
      have hle_sum : ENNReal.ofReal
          (a * c * ∑' j : ℤ, φ.littlewoodPaley j (freqVec L k) ^ 2) ≤ ∑' j, F j k := calc
        ENNReal.ofReal (a * c * ∑' j : ℤ, φ.littlewoodPaley j (freqVec L k) ^ 2)
            = ENNReal.ofReal (∑' j : ℤ, a * c * φ.littlewoodPaley j (freqVec L k) ^ 2) := by
              rw [tsum_mul_left]
        _ = ∑' j, ENNReal.ofReal (a * c * φ.littlewoodPaley j (freqVec L k) ^ 2) :=
          ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum
        _ ≤ ∑' j, F j k := tsum_le_tsum hterm
      exact le_trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (inv_le_tsum_littlewoodPaley_sq_of_overlap φ hL1 hL (freqVec_ne_zero hk))
        (by positivity)).trans_eq' (by dsimp only [c]; ring))) hle_sum
  have hupper_enn : ∑' j : ℤ, ENNReal.ofReal
      (((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) ≤
      ENNReal.ofReal ((L_ov : ℝ) * b * ‖fracLaplacianL2 L σ hσ u‖ ^ 2) := by
    have hhs := (hasSum_norm_sq_fracLaplacianL2 hσ u).mul_left ((L_ov : ℝ) * b)
    calc
      ∑' j, ENNReal.ofReal
          (((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2)
          = ∑' j, ∑' k, F j k := tsum_congr fun j ↦ (hF_row j).symm
      _ = ∑' k, ∑' j, F j k := tsum_comm
      _ ≤ ∑' k, ENNReal.ofReal ((L_ov : ℝ) * b *
            (boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)) :=
          tsum_le_tsum hF_col_le
      _ = ENNReal.ofReal (∑' k, (L_ov : ℝ) * b *
            (boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
            have := fracLaplacianWeight_nonneg L σ k; positivity) hhs.summable).symm
      _ = ENNReal.ofReal ((L_ov : ℝ) * b * ‖fracLaplacianL2 L σ hσ u‖ ^ 2) := by rw [hhs.tsum_eq]
  have hsumm : Summable fun j : ℤ ↦
      ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper_enn)).congr
      fun j ↦ ENNReal.toReal_ofReal (by positivity)
  refine ⟨hsumm, ?_, ?_⟩
  · have hhs := (hasSum_norm_sq_fracLaplacianL2 hσ u).mul_left ((L_ov : ℝ)⁻¹ * a)
    have hlower_enn : ENNReal.ofReal ((L_ov : ℝ)⁻¹ * a * ‖fracLaplacianL2 L σ hσ u‖ ^ 2) ≤
        ENNReal.ofReal (∑' j : ℤ,
          ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) := calc
      ENNReal.ofReal ((L_ov : ℝ)⁻¹ * a * ‖fracLaplacianL2 L σ hσ u‖ ^ 2)
          = ENNReal.ofReal (∑' k, (L_ov : ℝ)⁻¹ * a *
              (boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)) := by
            rw [hhs.tsum_eq]
      _ = ∑' k, ENNReal.ofReal ((L_ov : ℝ)⁻¹ * a *
            (boxVol L * fracLaplacianWeight L σ k ^ 2 * ‖u.coeff k‖ ^ 2)) :=
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
            have := fracLaplacianWeight_nonneg L σ k; positivity) hhs.summable
      _ ≤ ∑' k, ∑' j, F j k := tsum_le_tsum hle_col_tsum
      _ = ∑' j, ∑' k, F j k := tsum_comm
      _ = ∑' j, ENNReal.ofReal
            (((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) :=
          tsum_congr hF_row
      _ = ENNReal.ofReal (∑' j : ℤ,
            ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm).symm
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun j ↦ by positivity)).1 hlower_enn
  · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <| by
      rwa [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm]

/-- **General `L²` Littlewood–Paley upper bound**: for any bump `φ`, there exists `c_ov > 0`
depending only on `φ` such that `∑' j, ‖inclusion h0 (Δ_j u)‖² ≤ c_ov * ‖inclusion h0 u‖²`
for all `L`, `s ≥ 0`, and `u : PeriodicBoxSobolev L s`. -/
theorem exists_tsum_norm_inclusion_lpBlock_sq_le
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ c_ov : ℝ, 0 < c_ov ∧ ∀ {L : Fin d → ℝ} {s : ℝ} (h0 : 0 ≤ s) (u : PeriodicBoxSobolev L s),
      Summable (fun j : ℤ ↦ ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) ∧
      ∑' j : ℤ, ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ≤ c_ov * ‖inclusion h0 u‖ ^ 2 := by
  obtain ⟨L_ov, hL1, hL⟩ := exists_overlap_littlewoodPaley φ
  refine ⟨(L_ov : ℝ), Nat.cast_pos.2 hL1, fun {L} {s} h0 u ↦ ?_⟩
  have h := two_sided_lpBlock_square_function_of_overlap (σ := 0) h0 h0 φ hL1 hL u
  dsimp only at h
  simp_rw [MulZeroClass.mul_zero, Real.rpow_zero, max_self, one_mul, mul_one] at h
  have hle_norm : ‖fracLaplacianL2 L 0 h0 u‖ ≤ ‖inclusion h0 u‖ := by
    refine (norm_le_of_forall_coeff_le_lp zero_le_one fun k ↦ ?_).trans_eq (one_mul _)
    rw [one_mul, fracLaplacianL2_coeff, inclusion_coeff]
    by_cases hk : k = 0
    · subst hk; simp [mul_nonneg (normWeight_nonneg _ _ _) (norm_nonneg _)]
    · simp [fracLaplacianWeight_zero_left_of_ne_zero L hk]
  exact ⟨h.1, h.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hle_norm 2) (Nat.cast_nonneg L_ov))⟩

/-- **Two-sided `L²` Littlewood–Paley square-function bound for zero-mean fields**:
`c₁ * ‖inclusion h0 u‖² ≤ ∑' j, ‖inclusion h0 (Δ_j u)‖² ≤ c₂ * ‖inclusion h0 u‖²`. -/
theorem two_sided_lpBlock_inclusion_sq_of_isZeroMean
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {L : Fin d → ℝ} {s : ℝ} (h0 : 0 ≤ s)
      {u : PeriodicBoxSobolev L s}, IsZeroMean u →
      Summable (fun j : ℤ ↦ ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) ∧
      c₁ * ‖inclusion h0 u‖ ^ 2 ≤ ∑' j : ℤ, ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ∧
      ∑' j : ℤ, ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ≤ c₂ * ‖inclusion h0 u‖ ^ 2 := by
  obtain ⟨L_ov, hL1, hL⟩ := exists_overlap_littlewoodPaley φ
  refine ⟨(L_ov : ℝ)⁻¹, (L_ov : ℝ), inv_pos.2 (Nat.cast_pos.2 hL1), Nat.cast_pos.2 hL1,
    fun {L} {s} h0 {u} hu ↦ ?_⟩
  have h := two_sided_lpBlock_square_function_of_overlap (σ := 0) h0 h0 φ hL1 hL u
  dsimp only at h
  simp_rw [MulZeroClass.mul_zero, Real.rpow_zero, min_self, max_self, one_mul, mul_one,
    fracLaplacianL2_zero_of_isZeroMean L h0 hu] at h
  exact h

/-- **Two-sided homogeneous Sobolev Littlewood–Paley square-function equivalence**:
for any bump `φ` and order `σ : ℝ`, there exist `c₁, c₂ > 0` depending only on `φ` and `σ`
such that for all `L`, `s ≥ 0`, `σ ≤ s`, and `u : PeriodicBoxSobolev L s`,
`c₁ * ‖(-Δ)^{σ/2} u‖₀² ≤ ∑' j, (2^j)^(2σ) * ‖inclusion h0 (Δ_j u)‖² ≤`
`c₂ * ‖(-Δ)^{σ/2} u‖₀²`. -/
theorem two_sided_lpBlock_square_function
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {L : Fin d → ℝ} {s : ℝ} (h0 : 0 ≤ s) (hσ : σ ≤ s)
      (u : PeriodicBoxSobolev L s),
      Summable (fun j : ℤ ↦ ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2) ∧
      c₁ * ‖fracLaplacianL2 L σ hσ u‖ ^ 2 ≤
        ∑' j : ℤ, ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ∧
      ∑' j : ℤ, ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s φ j u)‖ ^ 2 ≤
        c₂ * ‖fracLaplacianL2 L σ hσ u‖ ^ 2 := by
  obtain ⟨L_ov, hL1, hL⟩ := exists_overlap_littlewoodPaley φ
  let a := min (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ))
  let b := max (φ.rOut ^ (-2 * σ)) ((φ.rIn / 2) ^ (-2 * σ))
  have ha_pos : 0 < a := lt_min (Real.rpow_pos_of_pos φ.rOut_pos _)
    (Real.rpow_pos_of_pos (half_pos φ.rIn_pos) _)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos min_le_max
  have hL_pos : (0 : ℝ) < L_ov := Nat.cast_pos.2 hL1
  refine ⟨(L_ov : ℝ)⁻¹ * a, (L_ov : ℝ) * b, mul_pos (inv_pos.2 hL_pos) ha_pos,
    mul_pos hL_pos hb_pos, fun {L} {s} h0 hσ u ↦ ?_⟩
  exact two_sided_lpBlock_square_function_of_overlap h0 hσ φ hL1 hL u

/-- Explicit-constant square-function equivalence for the standard dyadic bump `stdLPBump d`:
`2^(-1 - 2|σ|) * ‖(-Δ)^{σ/2} u‖₀² ≤ ∑' j, (2^j)^(2σ) * ‖inclusion h0 (Δ_j u)‖² ≤`
`2^(1 + 2|σ|) * ‖(-Δ)^{σ/2} u‖₀²`. -/
theorem two_sided_lpBlock_stdLPBump_square_function {L : Fin d → ℝ} {s : ℝ} (σ : ℝ)
    (h0 : 0 ≤ s) (hσ : σ ≤ s) (u : PeriodicBoxSobolev L s) :
    Summable (fun j : ℤ ↦
        ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s (stdLPBump d) j u)‖ ^ 2) ∧
    (2 : ℝ) ^ (-1 - 2 * |σ|) * ‖fracLaplacianL2 L σ hσ u‖ ^ 2 ≤
      ∑' j : ℤ, ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s (stdLPBump d) j u)‖ ^ 2 ∧
    ∑' j : ℤ, ((2 : ℝ) ^ j) ^ (2 * σ) * ‖inclusion h0 (lpBlock L s (stdLPBump d) j u)‖ ^ 2 ≤
      (2 : ℝ) ^ (1 + 2 * |σ|) * ‖fracLaplacianL2 L σ hσ u‖ ^ 2 := by
  have h := two_sided_lpBlock_square_function_of_overlap h0 hσ (stdLPBump d)
    (L_ov := 2) (by norm_num) (by norm_num) u
  have hhalf : ((stdLPBump d).rIn / 2) ^ (-2 * σ) = (2 : ℝ) ^ (2 * σ) := by
    rw [stdLPBump_rIn, one_div, Real.inv_rpow zero_le_two,
      show (-2 * σ : ℝ) = -(2 * σ) by ring, ← Real.rpow_neg zero_le_two, neg_neg]
  have hout : (stdLPBump d).rOut ^ (-2 * σ) = (2 : ℝ) ^ (-2 * σ) := by rw [stdLPBump_rOut]
  have ha_eq : min ((stdLPBump d).rOut ^ (-2 * σ)) (((stdLPBump d).rIn / 2) ^ (-2 * σ)) =
      (2 : ℝ) ^ (-2 * |σ|) := by
    rw [hout, hhalf]
    rcases le_total 0 σ with hσ_nn | hσ_np
    · rw [abs_of_nonneg hσ_nn, min_eq_left]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · rw [abs_of_nonpos hσ_np, show -2 * -σ = 2 * σ by ring, min_eq_right]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hb_eq : max ((stdLPBump d).rOut ^ (-2 * σ)) (((stdLPBump d).rIn / 2) ^ (-2 * σ)) =
      (2 : ℝ) ^ (2 * |σ|) := by
    rw [hout, hhalf]
    rcases le_total 0 σ with hσ_nn | hσ_np
    · rw [abs_of_nonneg hσ_nn, max_eq_right]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · rw [abs_of_nonpos hσ_np, show 2 * -σ = -2 * σ by ring, max_eq_left]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hlow_eq : ((2 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-2 * |σ|) = (2 : ℝ) ^ (-1 - 2 * |σ|) := by
    rw [Nat.cast_ofNat, ← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]; congr 1; ring
  have hhigh_eq : ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * |σ|) = (2 : ℝ) ^ (1 + 2 * |σ|) := by
    rw [Nat.cast_ofNat, show (2 : ℝ) * (2 : ℝ) ^ (2 * |σ|) =
      (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * |σ|) by norm_num, ← Real.rpow_add two_pos]
  dsimp only at h; rw [ha_eq, hb_eq, hlow_eq, hhigh_eq] at h; exact h

end ReconstructionAndSquareFunction

end PeriodicBox
