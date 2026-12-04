module

public import PaperLib.Analysis.HigherOrderSelfAdjoint.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

/-!
# Spectral Localization, Cayley Transform, and Helton Order Reduction

Foundational spectral and semigroup theory for `m`-self-adjoint, skew `m`-self-adjoint, and
`m`-isometric bounded linear operators on a complex Hilbert space `H`:
* Quadratic-form limits along approximate eigenvectors and topological boundary points of the
  spectrum (`frontier (spectrum ℂ T) ⊆ T.approximatePointSpectrum`), yielding real spectra
  `∀ z ∈ spectrum ℂ T, z.im = 0` for `m`-self-adjoint operators, purely imaginary spectra
  `∀ z ∈ spectrum ℂ T, z.re = 0` for skew `m`-self-adjoint operators, and unit-disc / unit-circle
  spectral localization for `m`-isometries.
* The operator Cayley transform defect identity and equivalence between skew `m`-self-adjointness
  and invertible `m`-isometricity of `cayleyTransform T`.
* Helton's exponential power-series expansion `exp (-I * t • star T) * exp (I * t • T)`,
  polynomial truncation for `m`-self-adjoint operators, even-to-odd order reduction
  (`IsMSelfAdjoint.of_two_mul`, `IsSkewMSelfAdjoint.of_two_mul`), and the exponential bridge
  sending `m`-self-adjoint and skew `m`-self-adjoint operators to `m`-isometries.

## Main declarations

* `ContinuousLinearMap.tendsto_inner_mSelfAdjointDefect_of_approximatePointSpectrum`,
  `ContinuousLinearMap.tendsto_inner_mIsometryDefect_of_approximatePointSpectrum`.
* `ContinuousLinearMap.IsMSelfAdjoint.spectrum_subset_real`,
  `ContinuousLinearMap.IsSkewMSelfAdjoint.spectrum_subset_imag`,
  `ContinuousLinearMap.IsMIsometry.approximatePointSpectrum_subset_sphere`,
  `ContinuousLinearMap.IsMIsometry.frontier_spectrum_subset_sphere`,
  `ContinuousLinearMap.IsMIsometry.spectrum_subset_closedBall`,
  `ContinuousLinearMap.mIsometryDefect_unit_inv`,
  `ContinuousLinearMap.IsMIsometry.unit_inv`,
  `ContinuousLinearMap.IsMIsometry.spectrum_subset_sphere`.
* `ContinuousLinearMap.mIsometryDefect_cayleyTransform`,
  `ContinuousLinearMap.isSkewMSelfAdjoint_iff_isUnit_cayleyTransform`,
  `ContinuousLinearMap.isUnit_and_isMIsometry_iff_cayleyTransform`.
* `ContinuousLinearMap.exp_neg_I_smul_star_mul_exp_I_smul_eq_tsum`,
  `ContinuousLinearMap.exp_neg_I_smul_star_mul_exp_I_smul_eq_sum`,
  `ContinuousLinearMap.IsMSelfAdjoint.of_two_mul`,
  `ContinuousLinearMap.IsSkewMSelfAdjoint.of_two_mul`,
  `ContinuousLinearMap.IsMSelfAdjoint.exp_I_smul_isMIsometry`,
  `ContinuousLinearMap.IsSkewMSelfAdjoint.exp_real_smul_isMIsometry`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology NormedSpace Polynomial
open PaperLib.ContinuousLinearMap
open scoped InnerProductSpace Real

namespace ContinuousLinearMap
/-! ## Approximate point spectrum and spectral localization -/

section SpectralLocalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_range_sum {α : Type*} {f : ℕ → α → ℂ} {g : ℕ → ℂ}
    {l : Filter α} (hf : ∀ k, Tendsto (f k) l (𝓝 (g k))) (n : ℕ) :
    Tendsto (fun a ↦ ∑ k ∈ Finset.range n, f k a) l (𝓝 (∑ k ∈ Finset.range n, g k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf n)

omit [CompleteSpace H] in
private lemma tendsto_pow_apply_sub_smul_of_approximatePointSpectrum
    {T : H →L[ℂ] H} {z : ℂ} {x : ℕ → H}
    (hlim : Tendsto (fun n ↦ T (x n) - z • x n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ (T ^ k) (x n) - z ^ k • x n) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Tendsto (fun n ↦ T ((T ^ k) (x n) - z ^ k • x n)) atTop (𝓝 0) := by
      have h0 : T 0 = 0 := map_zero T
      have hc : Tendsto (fun n ↦ T ((T ^ k) (x n) - z ^ k • x n)) atTop (𝓝 (T 0)) :=
        (T.continuous.tendsto 0).comp ih
      rwa [h0] at hc
    have h2 : Tendsto (fun n ↦ z ^ k • (T (x n) - z • x n)) atTop (𝓝 0) := by
      have h0 : (z ^ k) • (0 : H) = 0 := smul_zero _
      have hc : Tendsto (fun n ↦ z ^ k • (T (x n) - z • x n)) atTop (𝓝 ((z ^ k) • (0 : H))) :=
        (tendsto_const_nhds (x := z ^ k)).smul hlim
      rwa [h0] at hc
    have h12 : Tendsto (fun n ↦ T ((T ^ k) (x n) - z ^ k • x n) +
        z ^ k • (T (x n) - z • x n)) atTop (𝓝 0) := by
      have hadd := h1.add h2
      rwa [add_zero] at hadd
    refine h12.congr fun n ↦ ?_
    rw [pow_succ', pow_succ, mul_def, comp_apply, map_sub, map_smul, smul_sub, smul_smul]
    abel

private lemma tendsto_inner_star_pow_mul_pow_of_approximatePointSpectrum
    {T : H →L[ℂ] H} {z : ℂ} {x : ℕ → H} (hx : ∀ n, ‖x n‖ = 1)
    (hlim : Tendsto (fun n ↦ T (x n) - z • x n) atTop (𝓝 0)) (k l : ℕ) :
    Tendsto (fun n ↦ ⟪x n, ((star T) ^ k * T ^ l) (x n)⟫_ℂ) atTop
      (𝓝 (star z ^ k * z ^ l)) := by
  have hk := tendsto_pow_apply_sub_smul_of_approximatePointSpectrum hlim k
  have hl := tendsto_pow_apply_sub_smul_of_approximatePointSpectrum hlim l
  have hinner : Tendsto (fun n ↦ ⟪(T ^ k) (x n), (T ^ l) (x n)⟫_ℂ) atTop
      (𝓝 (star z ^ k * z ^ l)) := by
    have hdiff : Tendsto (fun n ↦
        ⟪(T ^ k) (x n) - z ^ k • x n, (T ^ l) (x n)⟫_ℂ +
          ⟪z ^ k • x n, (T ^ l) (x n) - z ^ l • x n⟫_ℂ) atTop (𝓝 0) := by
      have hb₁ : IsBoundedUnder (· ≤ ·) atTop ((fun r : ℝ ↦ ‖r‖) ∘ fun n ↦ ‖(T ^ l) (x n)‖) := by
        refine ⟨‖T ^ l‖, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
        simp only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖(T ^ l) (x n)‖ ≤ ‖T ^ l‖ * ‖x n‖ := le_opNorm _ _
          _ = ‖T ^ l‖ := by rw [hx n, mul_one]
      have hb₂ : IsBoundedUnder (· ≤ ·) atTop ((fun r : ℝ ↦ ‖r‖) ∘ fun n ↦ ‖z ^ k • x n‖) := by
        refine ⟨‖z ^ k‖, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
        simp only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)]
        rw [norm_smul, hx n, mul_one]
      have hkn : Tendsto (fun n ↦ ‖(T ^ k) (x n) - z ^ k • x n‖) atTop (𝓝 0) := by
        simpa using hk.norm
      have hln : Tendsto (fun n ↦ ‖(T ^ l) (x n) - z ^ l • x n‖) atTop (𝓝 0) := by
        simpa using hl.norm
      have ha : Tendsto (fun n ↦ ⟪(T ^ k) (x n) - z ^ k • x n, (T ^ l) (x n)⟫_ℂ) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ norm_inner_le_norm _ _) (hkn.zero_mul_isBoundedUnder_le hb₁))
      have hb : Tendsto (fun n ↦ ⟪z ^ k • x n, (T ^ l) (x n) - z ^ l • x n⟫_ℂ) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ norm_inner_le_norm _ _) ?_)
        have hmul := hln.zero_mul_isBoundedUnder_le hb₂
        simpa [mul_comm] using hmul
      simpa using ha.add hb
    have hconst : ∀ n, ⟪z ^ k • x n, z ^ l • x n⟫_ℂ = star z ^ k * z ^ l := fun n ↦ by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx n]
      simp
    have hrew : (fun n ↦ ⟪(T ^ k) (x n), (T ^ l) (x n)⟫_ℂ) =
        fun n ↦ (⟪(T ^ k) (x n) - z ^ k • x n, (T ^ l) (x n)⟫_ℂ +
          ⟪z ^ k • x n, (T ^ l) (x n) - z ^ l • x n⟫_ℂ) + star z ^ k * z ^ l := by
      ext n; rw [← hconst n, inner_sub_left, inner_sub_right]; ring
    rw [hrew]; simpa using hdiff.add_const (star z ^ k * z ^ l)
  refine hinner.congr fun n ↦ ?_
  rw [mul_def, comp_apply, ← star_pow, star_eq_adjoint, adjoint_inner_right]

/-- Along a unit approximate-eigenvector sequence `(x n)` for `z`, the quadratic form of
`T.mSelfAdjointDefect m` converges to `(star z - z) ^ m`. -/
theorem tendsto_inner_mSelfAdjointDefect_of_approximatePointSpectrum
    {T : H →L[ℂ] H} {z : ℂ} {x : ℕ → H} (hx : ∀ n, ‖x n‖ = 1)
    (hlim : Tendsto (fun n ↦ T (x n) - z • x n) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n ↦ ⟪x n, T.mSelfAdjointDefect m (x n)⟫_ℂ) atTop (𝓝 ((star z - z) ^ m)) := by
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) *
        ⟪x n, ((star T) ^ k * T ^ (m - k)) (x n)⟫_ℂ) atTop
      (𝓝 (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (star z ^ k * z ^ (m - k)))) :=
    tendsto_range_sum (fun k ↦
      tendsto_const_nhds.mul
        (tendsto_inner_star_pow_mul_pow_of_approximatePointSpectrum hx hlim k _)) (m + 1)
  have hbin : ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (star z ^ k * z ^ (m - k)) =
      (star z - z) ^ m := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hbin] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [mSelfAdjointDefect_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_right]
  push_cast
  ring

/-- Along a unit approximate-eigenvector sequence `(x n)` for `z`, the quadratic form of
`T.mIsometryDefect m` converges to `((‖z‖ : ℂ) ^ 2 - 1) ^ m`. -/
theorem tendsto_inner_mIsometryDefect_of_approximatePointSpectrum
    {T : H →L[ℂ] H} {z : ℂ} {x : ℕ → H} (hx : ∀ n, ‖x n‖ = 1)
    (hlim : Tendsto (fun n ↦ T (x n) - z • x n) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n ↦ ⟪x n, T.mIsometryDefect m (x n)⟫_ℂ) atTop
      (𝓝 (((‖z‖ : ℂ) ^ 2 - 1) ^ m)) := by
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) *
        ⟪x n, ((star T) ^ k * T ^ k) (x n)⟫_ℂ) atTop
      (𝓝 (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (star z ^ k * z ^ k))) :=
    tendsto_range_sum (fun k ↦
      tendsto_const_nhds.mul
        (tendsto_inner_star_pow_mul_pow_of_approximatePointSpectrum hx hlim k k)) (m + 1)
  have hzz : star z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']
  have hbin : ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (star z ^ k * z ^ k) =
      ((‖z‖ : ℂ) ^ 2 - 1) ^ m := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_pow, hzz]; ring
  rw [hbin] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [mIsometryDefect_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_right]
  push_cast
  ring

/-- Every approximate eigenvalue of an `m`-self-adjoint operator is real. -/
theorem IsMSelfAdjoint.approximatePointSpectrum_subset_real {m : ℕ}
    {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m) {z : ℂ}
    (hz : z ∈ T.approximatePointSpectrum) : z.im = 0 := by
  obtain ⟨x, hx, hlim⟩ := (T.mem_approximatePointSpectrum_iff z).mp hz
  have h0 : Tendsto (fun n ↦ ⟪x n, T.mSelfAdjointDefect m (x n)⟫_ℂ) atTop (𝓝 0) := by
    rw [isMSelfAdjoint_iff] at hT; simp [hT]
  have hpow : (star z - z) ^ m = 0 :=
    tendsto_nhds_unique (tendsto_inner_mSelfAdjointDefect_of_approximatePointSpectrum hx hlim m) h0
  have hconj : star z = z := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Every spectral value of an `m`-self-adjoint operator on a complex Hilbert space is real. -/
theorem IsMSelfAdjoint.spectrum_subset_real {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMSelfAdjoint m) {z : ℂ} (hz : z ∈ spectrum ℂ T) : z.im = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton H := isMSelfAdjoint_zero_iff.mp hT
    simp [spectrum.of_subsingleton] at hz
  · by_contra hne
    obtain ⟨w, hw, hmax⟩ := (spectrum.isCompact T).exists_isMaxOn ⟨z, hz⟩
      (continuous_abs.comp Complex.continuous_im).continuousOn
    have hw_pos : 0 < |w.im| := lt_of_lt_of_le (abs_pos.mpr hne) (hmax hz)
    let σ : ℝ := if 0 < w.im then 1 else -1
    have hσ_im : |w.im| = σ * w.im := by
      dsimp [σ]; split_ifs with hp
      · rw [one_mul, abs_of_pos hp]
      · rw [neg_one_mul, abs_of_nonpos (le_of_not_gt hp)]
    let wn : ℕ → ℂ := fun n ↦ w + (((1 / ((n : ℝ) + 1)) * σ : ℝ) : ℂ) * Complex.I
    have hwn_notMem : ∀ n, wn n ∈ (spectrum ℂ T)ᶜ := fun n hmem ↦ by
      have hle := hmax hmem
      dsimp [Function.comp] at hle
      have him_wn : (wn n).im = w.im + (1 / ((n : ℝ) + 1)) * σ := by
        change (w + (((1 / ((n : ℝ) + 1)) * σ : ℝ) : ℂ) * Complex.I).im = _
        rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have hpos : 0 < |w.im| + 1 / ((n : ℝ) + 1) := by positivity
      have habs : |(wn n).im| = |w.im| + 1 / ((n : ℝ) + 1) := by
        have heq : σ * (wn n).im = |w.im| + 1 / ((n : ℝ) + 1) := by
          rw [him_wn, mul_add, ← hσ_im]
          dsimp [σ]; split_ifs <;> ring
        have hσabs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
        calc |(wn n).im| = |σ| * |(wn n).im| := by rw [hσabs, one_mul]
          _ = |σ * (wn n).im| := (abs_mul σ _).symm
          _ = |w.im| + 1 / ((n : ℝ) + 1) := by rw [heq, abs_of_pos hpos]
      have hstep : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hwn_lim : Tendsto wn atTop (𝓝 w) := by
      have h0R : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * σ) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const σ
      have h0 : Tendsto (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1)) * σ : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp h0R).mul_const Complex.I
      simpa [wn] using tendsto_const_nhds.add h0
    have hw_front : w ∈ frontier (spectrum ℂ T) := by
      refine ⟨subset_closure hw, fun hint ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hwn_lim.eventually (isOpen_interior.eventually_mem hint)).exists
      exact hwn_notMem n (interior_subset hn)
    exact absurd (hT.approximatePointSpectrum_subset_real
      (T.frontier_spectrum_subset_approximatePointSpectrum hw_front)) (abs_pos.mp hw_pos)

/-- Every spectral value of a skew `m`-self-adjoint operator is purely imaginary. -/
theorem IsSkewMSelfAdjoint.spectrum_subset_imag {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsSkewMSelfAdjoint m) {z : ℂ} (hz : z ∈ spectrum ℂ T) : z.re = 0 := by
  have hIz : Complex.I * z ∈ spectrum ℂ (Complex.I • T) := by
    rw [spectrum.mem_iff] at hz ⊢
    intro hu
    apply hz
    have h1 : algebraMap ℂ (H →L[ℂ] H) (-Complex.I) *
        (algebraMap ℂ (H →L[ℂ] H) (Complex.I * z) - Complex.I • T) =
        algebraMap ℂ (H →L[ℂ] H) z - T := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      ext x
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_def, id_apply, smul_sub, ← mul_smul]
      have hIz : -Complex.I * (Complex.I * z) = z := by
        calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
          _ = z := by rw [Complex.I_mul_I]; ring
      have hII : -Complex.I * Complex.I = 1 := by
        calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I]; ring
      rw [hIz, hII, one_smul]
    rw [← h1]
    exact ((Ne.isUnit (neg_ne_zero.mpr Complex.I_ne_zero)).map
      (algebraMap ℂ (H →L[ℂ] H))).mul hu
  have him := (isSkewMSelfAdjoint_iff.mp hT).spectrum_subset_real hIz
  simpa using him

/-- Every approximate eigenvalue of an `m`-isometry lies on the unit circle. -/
theorem IsMIsometry.approximatePointSpectrum_subset_sphere {m : ℕ}
    {T : H →L[ℂ] H} (hT : T.IsMIsometry m) :
    T.approximatePointSpectrum ⊆ Metric.sphere (0 : ℂ) 1 := by
  rw [Set.subset_def]
  intro z hz
  obtain ⟨x, hx, hlim⟩ := (T.mem_approximatePointSpectrum_iff z).mp hz
  have h0 : Tendsto (fun n ↦ ⟪x n, T.mIsometryDefect m (x n)⟫_ℂ) atTop (𝓝 0) := by
    rw [isMIsometry_iff_mIsometryDefect] at hT; simp [hT]
  have hpow : ((‖z‖ : ℂ) ^ 2 - 1) ^ m = 0 :=
    tendsto_nhds_unique (tendsto_inner_mIsometryDefect_of_approximatePointSpectrum hx hlim m) h0
  have hsq : ((‖z‖ : ℂ) ^ 2 - 1) = 0 := eq_zero_of_pow_eq_zero hpow
  have hre : ‖z‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (sub_eq_zero.mp hsq)
    simpa [sq] using h
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg z]

/-- The topological boundary of the spectrum of an `m`-isometry lies on the unit circle. -/
theorem IsMIsometry.frontier_spectrum_subset_sphere {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMIsometry m) : frontier (spectrum ℂ T) ⊆ Metric.sphere (0 : ℂ) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · have : Subsingleton H := isMIsometry_zero_iff.mp hT
    simp [spectrum.of_subsingleton]
  · exact T.frontier_spectrum_subset_approximatePointSpectrum.trans
      hT.approximatePointSpectrum_subset_sphere

/-- The spectrum of an `m`-isometry is contained in the closed unit disc `{z : ℂ | ‖z‖ ≤ 1}`. -/
theorem IsMIsometry.spectrum_subset_closedBall {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMIsometry m) : spectrum ℂ T ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  obtain ⟨w, hw, hmax⟩ := (spectrum.isCompact T).exists_isMaxOn ⟨z, hz⟩
    continuous_norm.continuousOn
  have hw_gt : 1 < ‖w‖ := lt_of_lt_of_le hgt (hmax hz)
  let wn : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * w
  have hwn_notMem : ∀ n, wn n ∈ (spectrum ℂ T)ᶜ := fun n hmem ↦ by
    have hle : ‖wn n‖ ≤ ‖w‖ := hmax hmem
    have hpos : 0 < 1 + 1 / ((n : ℝ) + 1) := by positivity
    have hstep : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hnorm : ‖wn n‖ = (1 + 1 / ((n : ℝ) + 1)) * ‖w‖ := by
      dsimp [wn]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    nlinarith
  have hwn_lim : Tendsto wn atTop (𝓝 w) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1C : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have hc : Tendsto (fun n : ℕ ↦ Complex.ofReal (1 + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (Complex.ofReal 1)) :=
        (Complex.continuous_ofReal.tendsto 1).comp h1
      simpa using hc
    have hlim : Tendsto wn atTop (𝓝 (1 * w)) := h1C.mul tendsto_const_nhds
    rwa [one_mul] at hlim
  have hw_front : w ∈ frontier (spectrum ℂ T) := by
    refine ⟨subset_closure hw, fun hint ↦ ?_⟩
    obtain ⟨n, hn⟩ := (hwn_lim.eventually (isOpen_interior.eventually_mem hint)).exists
    exact hwn_notMem n (interior_subset hn)
  have hsph := hT.frontier_spectrum_subset_sphere hw_front
  rw [mem_sphere_zero_iff_norm] at hsph
  linarith

/-- The inverse of an invertible `m`-isometry is an `m`-isometry, with defect
`(-1) ^ m • ((star T⁻¹) ^ m * T.mIsometryDefect m * T⁻¹ ^ m)`. -/
theorem mIsometryDefect_unit_inv {T : H →L[ℂ] H} (hT : IsUnit T) (m : ℕ) :
    (↑hT.unit⁻¹ : H →L[ℂ] H).mIsometryDefect m =
      (-1 : ℤ) ^ m • ((star (↑hT.unit⁻¹ : H →L[ℂ] H)) ^ m * T.mIsometryDefect m *
        (↑hT.unit⁻¹ : H →L[ℂ] H) ^ m) := by
  let V : H →L[ℂ] H := ↑hT.unit⁻¹
  have hTV : T * V = 1 := by simp [V]
  have hVT : V * T = 1 := by simp [V]
  have hsTV : star V * star T = 1 := by rw [← star_mul, hTV, star_one]
  let M : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul (star T) T
  let Minv : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul (star V) V
  have hcomm : Commute Minv (M - 1) := by
    have hMMinv : Commute Minv M := by
      apply commute_elementaryMul
      · rw [commute_iff_eq, hsTV, ← star_mul, hVT, star_one]
      · rw [commute_iff_eq, hVT, hTV]
    exact hMMinv.sub_right (Commute.one_right _)
  have hstep : Minv - 1 = (-Minv) * (M - 1) := by
    have h1 : Minv * M = 1 := by
      ext X x
      simp only [Minv, M, mul_apply_eq_comp, elementaryMul_apply_apply, one_def, id_apply]
      change star V (star T (X ((T * V) x))) = X x
      rw [hTV, one_def, id_apply, ← mul_apply_eq_comp, hsTV]; rfl
    calc Minv - 1 = Minv - Minv * M := by rw [h1]
      _ = (-Minv) * (M - 1) := by noncomm_ring
  have hneg1 : ∀ (k : ℕ) (Y : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)),
      (-1 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) ^ k * Y = ((-1 : ℤ) ^ k) • Y := by
    intro k Y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, neg_one_mul, ih, ← neg_smul, ← neg_one_mul ((-1 : ℤ) ^ k),
        ← pow_succ']
  have hneg : ((-Minv) * (M - 1)) ^ m = (-1 : ℤ) ^ m • (Minv ^ m * (M - 1) ^ m) := by
    rw [hcomm.neg_left.mul_pow, neg_pow, mul_assoc, hneg1]
  rw [mIsometryDefect_eq_elementaryMul_sub_one_pow, mIsometryDefect_eq_elementaryMul_sub_one_pow]
  change ((Minv - 1) ^ m) 1 = _
  rw [hstep, hneg, smul_apply, mul_def, comp_apply, elementaryMul_pow,
    elementaryMul_apply_eq_mul]

/-- If `T` is an invertible `m`-isometry, then `T⁻¹` is an `m`-isometry. -/
theorem IsMIsometry.unit_inv {T : H →L[ℂ] H} (hT : IsUnit T) {m : ℕ}
    (hiso : T.IsMIsometry m) : (↑hT.unit⁻¹ : H →L[ℂ] H).IsMIsometry m := by
  rw [isMIsometry_iff_mIsometryDefect] at hiso ⊢
  rw [mIsometryDefect_unit_inv hT m, hiso, mul_zero, zero_mul, smul_zero]

/-- The spectrum of an invertible `m`-isometry lies on the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
theorem IsMIsometry.spectrum_subset_sphere {m : ℕ} {T : H →L[ℂ] H} (hT : IsUnit T)
    (hiso : T.IsMIsometry m) : spectrum ℂ T ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro z hz
  have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hiso.spectrum_subset_closedBall hz)
  have hz0 : z ≠ 0 := fun h0 ↦ by
    subst h0; exact spectrum.zero_notMem ℂ hT hz
  have hinv_mem : z⁻¹ ∈ spectrum ℂ (↑hT.unit⁻¹ : H →L[ℂ] H) := by
    rw [spectrum.mem_iff] at hz ⊢
    intro hu
    apply hz
    let V : H →L[ℂ] H := ↑hT.unit⁻¹
    have hTV : T * V = 1 := by simp [V]
    have hid : algebraMap ℂ (H →L[ℂ] H) z - T =
        (algebraMap ℂ (H →L[ℂ] H) (-z) * T) * (algebraMap ℂ (H →L[ℂ] H) z⁻¹ - V) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      ext x
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_def, id_apply, map_sub, map_smul]
      rw [← mul_apply_eq_comp, hTV, one_def, id_apply, ← mul_smul, mul_comm z⁻¹ (-z), neg_mul,
        mul_inv_cancel₀ hz0, neg_one_smul]
      module
    rw [hid]
    exact (((Ne.isUnit (neg_ne_zero.mpr hz0)).map (algebraMap ℂ (H →L[ℂ] H))).mul hT).mul hu
  have hinv_le : ‖z⁻¹‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp ((hiso.unit_inv hT).spectrum_subset_closedBall hinv_mem)
  rw [norm_inv] at hinv_le
  have hge : 1 ≤ ‖z‖ := by
    by_contra hlt
    push Not at hlt
    linarith [(one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hlt]
  rw [mem_sphere_zero_iff_norm]
  linarith

end SpectralLocalization

/-! ## Cayley transform equivalence -/

section CayleyEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When `T - 1` is invertible, the `m`-isometry defect of `T.cayleyTransform` satisfies
`B_m(Φ(T)) = 2 ^ m • ((star T - 1)⁻¹ ^ m * T.mSkewSelfAdjointDefect m * (T - 1)⁻¹ ^ m)`. -/
theorem mIsometryDefect_cayleyTransform {T : H →L[ℂ] H} (h : IsUnit (T - 1)) (m : ℕ) :
    T.cayleyTransform.mIsometryDefect m =
      (2 : ℂ) ^ m • ((star (↑h.unit⁻¹ : H →L[ℂ] H)) ^ m * T.mSkewSelfAdjointDefect m *
        (↑h.unit⁻¹ : H →L[ℂ] H) ^ m) := by
  let U : H →L[ℂ] H := ↑h.unit⁻¹
  have hTU : (T - 1) * U = 1 := by simp [U]
  have hUT : U * (T - 1) = 1 := by simp [U]
  have hsTU : star U * (star T - 1) = 1 := by
    have := congrArg star hTU; simpa [star_sub, star_one] using this
  have hsUT : (star T - 1) * star U = 1 := by
    have := congrArg star hUT; simpa [star_sub, star_one] using this
  have hTU_comm : Commute T U := by
    have h1 : (T - 1) * U = U * (T - 1) := hTU.trans hUT.symm
    rw [sub_mul, one_mul, mul_sub, mul_one] at h1
    exact sub_left_inj.mp h1
  have hsTU_comm : Commute (star T) (star U) := by
    rw [commute_iff_eq, ← star_mul, ← star_mul, hTU_comm.symm.eq]
  have hV : T.cayleyTransform = (T + 1) * U := by
    rw [cayleyTransform_def, Ring.inverse_of_isUnit h]
  let A : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul (star U) U
  let B : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := genDerivation (star T) (-T)
  have hAB : Commute A B := by
    dsimp only [A, B]
    rw [genDerivation_def]
    exact (commute_elementaryMul hsTU_comm.symm (Commute.one_right U)).sub_right
      (commute_elementaryMul (Commute.one_right (star U)) hTU_comm.symm.neg_right)
  have hstep : elementaryMul (star T.cayleyTransform) T.cayleyTransform - 1 =
      (2 : ℂ) • (A * B) := by
    ext X x
    rw [hV, star_mul, star_add, star_one]
    simp only [A, B, sub_apply, smul_apply, mul_apply_eq_comp, elementaryMul_apply_apply,
      genDerivation_apply_apply, one_def, id_apply]
    change (star U) ((star T + 1) (X (((T + 1) * U) x))) - X x =
      (2 : ℂ) • (star U ((star T (X (U x)) - X ((-T) (U x)))))
    have hX1 : X x = (star U * (star T - 1)) (X (((T - 1) * U) x)) := by
      rw [hTU, hsTU, one_def, id_apply]; rfl
    conv_lhs => rw [hX1]
    simp only [mul_apply_eq_comp, add_apply, sub_apply, one_def, id_apply, neg_apply,
      map_add, map_sub, map_neg, sub_neg_eq_add, smul_add, two_smul]
    abel
  rw [mIsometryDefect_eq_elementaryMul_sub_one_pow, mSkewSelfAdjointDefect_eq_genDerivation_pow,
    hstep, smul_pow, hAB.mul_pow, smul_apply, mul_def, comp_apply, elementaryMul_pow,
    elementaryMul_apply_eq_mul]

/-- An operator `T` is skew `m`-self-adjoint if and only if `T - 1` is invertible and its Cayley
transform `T.cayleyTransform` is an invertible `m`-isometry. -/
theorem isSkewMSelfAdjoint_iff_isUnit_cayleyTransform {T : H →L[ℂ] H} {m : ℕ} :
    T.IsSkewMSelfAdjoint m ↔
      IsUnit (T - 1) ∧ IsUnit T.cayleyTransform ∧ T.cayleyTransform.IsMIsometry m := by
  have isUnit_neg_iff' : ∀ {a : H →L[ℂ] H}, IsUnit (-a) ↔ IsUnit a :=
    fun {a} ↦ ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  constructor
  · intro hT
    have hnot1 : (1 : ℂ) ∉ spectrum ℂ T := fun hmem ↦ by
      have hre := hT.spectrum_subset_imag hmem
      norm_num at hre
    have hnotm1 : (-1 : ℂ) ∉ spectrum ℂ T := fun hmem ↦ by
      have hre := hT.spectrum_subset_imag hmem
      norm_num at hre
    have hu1 : IsUnit (T - 1) := by
      have h := spectrum.notMem_iff.mp hnot1
      have heq : (algebraMap ℂ (H →L[ℂ] H)) 1 - T = -(T - 1) := by
        rw [Algebra.algebraMap_eq_smul_one]
        ext x; simp
      rw [heq] at h
      exact isUnit_neg_iff'.mp h
    have hum1 : IsUnit (T + 1) := by
      have h := spectrum.notMem_iff.mp hnotm1
      have heq : (algebraMap ℂ (H →L[ℂ] H)) (-1) - T = -(T + 1) := by
        rw [Algebra.algebraMap_eq_smul_one]
        ext x; simp; abel
      rw [heq] at h
      exact isUnit_neg_iff'.mp h
    have huV : IsUnit T.cayleyTransform := by
      rw [cayleyTransform_def, Ring.inverse_of_isUnit hu1]
      exact hum1.mul hu1.unit⁻¹.isUnit
    refine ⟨hu1, huV, ?_⟩
    rw [isMIsometry_iff_mIsometryDefect, mIsometryDefect_cayleyTransform hu1 m,
      isSkewMSelfAdjoint_iff_defect.mp hT, mul_zero, zero_mul, smul_zero]
  · rintro ⟨hu1, -, hiso⟩
    rw [isMIsometry_iff_mIsometryDefect, mIsometryDefect_cayleyTransform hu1 m,
      smul_eq_zero] at hiso
    have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    have hprod := hiso.resolve_left h2
    let U : H →L[ℂ] H := ↑hu1.unit⁻¹
    have hTU : (T - 1) * U = 1 := by simp [U]
    have hUT : U * (T - 1) = 1 := by simp [U]
    have hsUT : (star T - 1) * star U = 1 := by
      have := congrArg star hUT
      simpa [star_sub, star_one] using this
    have pow_mul_eq_one : ∀ {a b : H →L[ℂ] H}, a * b = 1 → ∀ n : ℕ, a ^ n * b ^ n = 1 := by
      intro a b hab n
      induction n with
      | zero => simp
      | succ n ih =>
        calc a ^ (n + 1) * b ^ (n + 1)
            = a ^ n * (a * b) * b ^ n := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
          _ = a ^ n * b ^ n := by rw [hab, mul_one]
          _ = 1 := ih
    have hdef : T.mSkewSelfAdjointDefect m = 0 := by
      calc T.mSkewSelfAdjointDefect m
          = ((star T - 1) ^ m * (star U) ^ m) * T.mSkewSelfAdjointDefect m *
              (U ^ m * (T - 1) ^ m) := by
            rw [pow_mul_eq_one hsUT m, pow_mul_eq_one hUT m, one_mul, mul_one]
        _ = (star T - 1) ^ m * ((star U) ^ m * T.mSkewSelfAdjointDefect m * U ^ m) *
              (T - 1) ^ m := by simp only [mul_assoc]
        _ = 0 := by rw [hprod, mul_zero, zero_mul]
    exact isSkewMSelfAdjoint_iff_defect.mpr hdef

/-- When `T - 1` is invertible, `T` is an invertible `m`-isometry if and only if its Cayley
transform `T.cayleyTransform` is skew `m`-self-adjoint. -/
theorem isUnit_and_isMIsometry_iff_cayleyTransform {T : H →L[ℂ] H} (hu1 : IsUnit (T - 1))
    (m : ℕ) : IsUnit T ∧ T.IsMIsometry m ↔ T.cayleyTransform.IsSkewMSelfAdjoint m := by
  let V := T.cayleyTransform
  let U : H →L[ℂ] H := ↑hu1.unit⁻¹
  have hTU : (T - 1) * U = 1 := by simp [U]
  have hUT : U * (T - 1) = 1 := by simp [U]
  have hV_eq : V = (T + 1) * U := by
    rw [show V = T.cayleyTransform from rfl, cayleyTransform_def, Ring.inverse_of_isUnit hu1]
  have hVm1 : V - 1 = (2 : ℂ) • U := by
    calc V - 1 = (T + 1) * U - (T - 1) * U := by rw [hV_eq, hTU]
      _ = ((T + 1) - (T - 1)) * U := (sub_mul _ _ _).symm
      _ = ((2 : ℂ) • (1 : H →L[ℂ] H)) * U := by
          congr 1; ext x; simp [two_smul]
      _ = (2 : ℂ) • U := by rw [smul_mul_assoc, one_mul]
  have huVm1 : IsUnit (V - 1) := by
    have h2u : IsUnit ((2 : ℂ) • (1 : H →L[ℂ] H)) :=
      ((Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0)).map (algebraMap ℂ (H →L[ℂ] H)))
    rw [hVm1, ← one_mul U, ← smul_mul_assoc]
    exact h2u.mul hu1.unit⁻¹.isUnit
  have hinv_Vm1 : (↑huVm1.unit⁻¹ : H →L[ℂ] H) = ((2 : ℂ)⁻¹) • (T - 1) := by
    apply huVm1.unit.isUnit.mul_left_cancel
    rw [Units.mul_inv, huVm1.unit_spec, hVm1, smul_mul_smul_comm,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    exact hUT.symm
  have hVV : V.cayleyTransform = T := by
    rw [cayleyTransform_def, Ring.inverse_of_isUnit huVm1]
    change (V + 1) * (↑huVm1.unit⁻¹ : H →L[ℂ] H) = T
    rw [hinv_Vm1, hV_eq]
    have hVplus : (T + 1) * U + 1 = ((2 : ℂ) • T) * U := by
      calc (T + 1) * U + 1 = (T + 1) * U + (T - 1) * U := by rw [hTU]
        _ = ((T + 1) + (T - 1)) * U := (add_mul _ _ _).symm
        _ = ((2 : ℂ) • T) * U := by
            congr 1; ext x; simp [two_smul]
    rw [hVplus, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, mul_assoc, hUT, mul_one]
  constructor
  · rintro ⟨huT, hiso⟩
    have huVV : IsUnit V.cayleyTransform := hVV.symm ▸ huT
    have hisoVV : V.cayleyTransform.IsMIsometry m := hVV.symm ▸ hiso
    exact isSkewMSelfAdjoint_iff_isUnit_cayleyTransform.mpr ⟨huVm1, huVV, hisoVV⟩
  · intro hskew
    obtain ⟨-, huVV, hisoVV⟩ := isSkewMSelfAdjoint_iff_isUnit_cayleyTransform.mp hskew
    rw [hVV] at huVV hisoVV
    exact ⟨huVV, hisoVV⟩

end CayleyEquivalence

/-! ## Helton exponential expansion, even-to-odd reduction, and exponential bridge -/

section HeltonExponential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def sigmaAntidiagonalEquivProd :
    (Σ j : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal j}) ≃ ℕ × ℕ where
  toFun x := x.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨j, ⟨p, hp⟩⟩
    obtain rfl := Finset.mem_antidiagonal.mp hp
    rfl
  right_inv _ := rfl

private lemma star_exp_I_smul (T : H →L[ℂ] H) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * t) • T)) =
      NormedSpace.exp ((-Complex.I * t) • star T) := by
  let adjEquiv : (H →L[ℂ] H) ≃SL[starRingEnd ℂ] (H →L[ℂ] H) :=
    (adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).toContinuousLinearEquiv
  have hadj_eq : ∀ X : H →L[ℂ] H, star X = adjEquiv X := fun X ↦ star_eq_adjoint X
  rw [hadj_eq, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [adjEquiv.map_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [← hadj_eq, star_smul, star_pow, star_smul, Complex.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal, smul_pow]
  simp

omit [CompleteSpace H] in
private lemma summable_norm_inv_factorial_smul_pow (A : H →L[ℂ] H) :
    Summable fun p : ℕ ↦ ‖(p.factorial : ℝ)⁻¹ • A ^ p‖ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((Real.summable_pow_div_factorial ‖A‖).comp_injective (add_left_injective 1))
  dsimp
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_pow_le' A (Nat.succ_pos p)) (Nat.cast_nonneg _)

/-- Helton's exponential power-series expansion: for every `T : H →L[ℂ] H` and `t : ℝ`,
`exp (-I * t • star T) * exp (I * t • T) = ∑' j, ((-I * t) ^ j / j!) • T.mSelfAdjointDefect j`. -/
theorem exp_neg_I_smul_star_mul_exp_I_smul_eq_tsum (T : H →L[ℂ] H) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • star T) * NormedSpace.exp ((Complex.I * t) • T) =
      ∑' j : ℕ, (((-Complex.I * t) ^ j / (j.factorial : ℂ)) • T.mSelfAdjointDefect j) := by
  let A : H →L[ℂ] H := (-Complex.I * t) • star T
  let B : H →L[ℂ] H := (Complex.I * t) • T
  have hsumA := summable_norm_inv_factorial_smul_pow A
  have hsumB := summable_norm_inv_factorial_smul_pow B
  have hprod_sum : Summable fun p : ℕ × ℕ ↦
      ((p.1.factorial : ℝ)⁻¹ • A ^ p.1) * ((p.2.factorial : ℝ)⁻¹ • B ^ p.2) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le _ _)
      (hsumA.mul_of_nonneg hsumB (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_mul_tsum_of_summable_norm hsumA hsumB, ← Equiv.tsum_eq sigmaAntidiagonalEquivProd]
  refine (Summable.tsum_sigma (sigmaAntidiagonalEquivProd.summable_iff.mpr hprod_sum)).trans ?_
  refine tsum_congr fun j ↦ ?_
  simp only [sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk, Function.comp_apply]
  rw [tsum_fintype, mSelfAdjointDefect_def, Finset.smul_sum,
    Finset.sum_coe_sort (Finset.antidiagonal j) (fun p ↦ ((p.1.factorial : ℝ)⁻¹ • A ^ p.1) *
      ((p.2.factorial : ℝ)⁻¹ • B ^ p.2)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
      ((k.factorial : ℝ)⁻¹ • A ^ k) * ((l.factorial : ℝ)⁻¹ • B ^ l)) j]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [A, B, smul_pow, ← Complex.coe_smul, smul_mul_smul_comm, smul_smul,
    ← Int.cast_smul_eq_zsmul ℂ]
  congr 1
  have hchoose : ((j.factorial : ℂ))⁻¹ * (j.choose k : ℂ) =
      ((k.factorial : ℂ))⁻¹ * (((j - k).factorial : ℂ))⁻¹ := by
    have hnat : (j.choose k * k.factorial * (j - k).factorial : ℂ) = (j.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hjk0 : ((j - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hj0, hk0, hjk0]
    linear_combination hnat
  have hpow : (-Complex.I * (t : ℂ)) ^ k * (Complex.I * (t : ℂ)) ^ (j - k) =
      (-Complex.I * (t : ℂ)) ^ j * (-1 : ℂ) ^ (j - k) := by
    have hI : (Complex.I * (t : ℂ)) ^ (j - k) =
        (-1 : ℂ) ^ (j - k) * (-Complex.I * (t : ℂ)) ^ (j - k) := by
      rw [← mul_pow]; congr 1; ring
    calc (-Complex.I * (t : ℂ)) ^ k * (Complex.I * (t : ℂ)) ^ (j - k)
        = ((-Complex.I * (t : ℂ)) ^ k * (-Complex.I * (t : ℂ)) ^ (j - k)) * (-1 : ℂ) ^ (j - k) := by
          rw [hI]; ring
      _ = (-Complex.I * (t : ℂ)) ^ j * (-1 : ℂ) ^ (j - k) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  push_cast
  calc (((k.factorial : ℂ))⁻¹ * (-Complex.I * (t : ℂ)) ^ k) *
        ((((j - k).factorial : ℂ))⁻¹ * (Complex.I * (t : ℂ)) ^ (j - k))
      = (((k.factorial : ℂ))⁻¹ * (((j - k).factorial : ℂ))⁻¹) *
          ((-Complex.I * (t : ℂ)) ^ k * (Complex.I * (t : ℂ)) ^ (j - k)) := by ring
    _ = (((j.factorial : ℂ))⁻¹ * (j.choose k : ℂ)) *
          ((-Complex.I * (t : ℂ)) ^ j * (-1 : ℂ) ^ (j - k)) := by rw [hchoose, hpow]
    _ = (-Complex.I * (t : ℂ)) ^ j / (j.factorial : ℂ) *
          ((-1 : ℂ) ^ (j - k) * (j.choose k : ℂ)) := by ring

/-- If `T` is `m`-self-adjoint then `exp (-I * t • star T) * exp (I * t • T)` truncates to the
polynomial `∑ j ∈ Finset.range m, ((-I * t) ^ j / j!) • T.mSelfAdjointDefect j`. -/
theorem exp_neg_I_smul_star_mul_exp_I_smul_eq_sum {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMSelfAdjoint m) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • star T) * NormedSpace.exp ((Complex.I * t) • T) =
      ∑ j ∈ Finset.range m,
        (((-Complex.I * t) ^ j / (j.factorial : ℂ)) • T.mSelfAdjointDefect j) := by
  rw [exp_neg_I_smul_star_mul_exp_I_smul_eq_tsum]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hmj : m ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
  rw [isMSelfAdjoint_iff.mp (hT.mono hmj), smul_zero]

/-- For `1 ≤ k`, every `2 * k`-self-adjoint operator is `(2 * k - 1)`-self-adjoint. -/
theorem IsMSelfAdjoint.of_two_mul {k : ℕ} (hk : 1 ≤ k) {T : H →L[ℂ] H}
    (hT : T.IsMSelfAdjoint (2 * k)) : T.IsMSelfAdjoint (2 * k - 1) := by
  have hexp := exp_neg_I_smul_star_mul_exp_I_smul_eq_sum hT
  have hquad : ∀ x : H, ⟪x, T.mSelfAdjointDefect (2 * k - 1) x⟫_ℂ = 0 := by
    intro x
    let d := 2 * k - 1
    let c : ℕ → ℝ := fun j ↦ (((-Complex.I) ^ j / (j.factorial : ℂ)) *
      ⟪x, T.mSelfAdjointDefect j x⟫_ℂ).re
    let P : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range (2 * k), c j * t ^ j
    have hP_eval : ∀ t : ℝ, P t = ‖NormedSpace.exp ((Complex.I * t) • T) x‖ ^ 2 := by
      intro t
      have h1 : (⟪x, (NormedSpace.exp ((-Complex.I * t) • star T) *
          NormedSpace.exp ((Complex.I * t) • T)) x⟫_ℂ).re =
          ‖NormedSpace.exp ((Complex.I * t) • T) x‖ ^ 2 := by
        rw [← star_exp_I_smul, mul_def, comp_apply, star_eq_adjoint, adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        simp [sq]
      rw [← h1, hexp t, sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, inner_smul_right]
      have heq : ((-Complex.I * (t : ℂ)) ^ j / (j.factorial : ℂ)) *
          ⟪x, T.mSelfAdjointDefect j x⟫_ℂ =
          ((t : ℂ) ^ j) * (((-Complex.I) ^ j / (j.factorial : ℂ)) *
            ⟪x, T.mSelfAdjointDefect j x⟫_ℂ) := by
        rw [mul_pow]; ring
      rw [heq, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]
    have hP_nonneg : ∀ t : ℝ, 0 ≤ P t := fun t ↦ by rw [hP_eval]; positivity
    have hodd_d : Odd d := ⟨k - 1, by omega⟩
    have hdiv : ∀ t : ℝ, t ≠ 0 →
        P t / t ^ d = c d + ∑ j ∈ Finset.range d, c j * (t⁻¹) ^ (d - j) := by
      intro t ht
      have hsplit : P t = (∑ j ∈ Finset.range d, c j * t ^ j) + c d * t ^ d := by
        have h2k : 2 * k = d + 1 := by omega
        dsimp [P]; rw [h2k, Finset.sum_range_succ]
      have htd0 : t ^ d ≠ 0 := pow_ne_zero d ht
      rw [hsplit, add_div, mul_div_cancel_right₀ _ htd0, add_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hpow_eq : t ^ d = t ^ j * t ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjd]
      rw [hpow_eq, inv_pow, div_eq_mul_inv, mul_inv, mul_comm (t ^ j)⁻¹]
      have htpow0 : t ^ j ≠ 0 := pow_ne_zero j ht
      field_simp [htpow0]
    have htend : ∀ l : Filter ℝ, Filter.Tendsto (fun t : ℝ ↦ t⁻¹) l (nhds 0) →
        Filter.Tendsto (fun t : ℝ ↦ c d + ∑ j ∈ Finset.range d, c j * (t⁻¹) ^ (d - j))
          l (nhds (c d)) := by
      intro l hinv
      have hsum_s : ∀ s : Finset ℕ, (∀ j ∈ s, j < d) →
          Filter.Tendsto (fun t : ℝ ↦ ∑ j ∈ s, c j * (t⁻¹) ^ (d - j)) l (nhds 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using tendsto_const_nhds
        | @insert j s hj ih =>
          intro hlt
          simp only [Finset.sum_insert hj]
          have hpos : 0 < d - j := Nat.sub_pos_of_lt (hlt j (Finset.mem_insert_self j s))
          have hp : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (d - j)) l (nhds (0 ^ (d - j))) :=
            hinv.pow (d - j)
          rw [zero_pow (Nat.ne_of_gt hpos)] at hp
          simpa using (hp.const_mul (c j)).add (ih fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
      simpa using tendsto_const_nhds.add (hsum_s (Finset.range d) fun j hj ↦ Finset.mem_range.mp hj)
    have hcd : c d = 0 := by
      have hlim_top : Filter.Tendsto (fun t : ℝ ↦ P t / t ^ d) Filter.atTop (nhds (c d)) :=
        (htend Filter.atTop tendsto_inv_atTop_zero).congr'
          ((Filter.eventually_ne_atTop 0).mono fun t ht ↦ (hdiv t ht).symm)
      have hlim_bot : Filter.Tendsto (fun t : ℝ ↦ P t / t ^ d) Filter.atBot (nhds (c d)) :=
        (htend Filter.atBot tendsto_inv_atBot_zero).congr'
          ((Filter.eventually_ne_atBot 0).mono fun t ht ↦ (hdiv t ht).symm)
      have hge0 : 0 ≤ c d := ge_of_tendsto hlim_top
        ((Filter.eventually_gt_atTop 0).mono fun t ht ↦
          div_nonneg (hP_nonneg t) (pow_nonneg ht.le d))
      have hle0 : c d ≤ 0 := le_of_tendsto hlim_bot
        ((Filter.eventually_lt_atBot 0).mono fun t ht ↦
          div_nonpos_of_nonneg_of_nonpos (hP_nonneg t) (hodd_d.pow_nonpos_iff.mpr ht.le))
      exact le_antisymm hle0 hge0
    have hstar_d : star ⟪x, T.mSelfAdjointDefect d x⟫_ℂ = -⟪x, T.mSelfAdjointDefect d x⟫_ℂ := by
      change (starRingEnd ℂ) ⟪x, T.mSelfAdjointDefect d x⟫_ℂ = -⟪x, T.mSelfAdjointDefect d x⟫_ℂ
      rw [inner_conj_symm, ← adjoint_inner_left, ← star_eq_adjoint, star_mSelfAdjointDefect,
        hodd_d.neg_one_pow, neg_one_smul, neg_apply, inner_neg_left, neg_neg]
    have hre_q : (⟪x, T.mSelfAdjointDefect d x⟫_ℂ).re = 0 := by
      have h := congrArg Complex.re hstar_d
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hId : (-Complex.I) ^ d = (-1 : ℂ) ^ k * Complex.I := by
      have hd_eq : d = 2 * (k - 1) + 1 := by omega
      rw [hd_eq, pow_add, pow_one, pow_mul, neg_sq, Complex.I_sq]
      have hk1 : (-1 : ℂ) ^ (k - 1) * (-Complex.I) = (-1 : ℂ) ^ k * Complex.I := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, pow_succ]
        ring
      exact hk1
    have hval : ((-Complex.I) ^ d / (d.factorial : ℂ)) * ⟪x, T.mSelfAdjointDefect d x⟫_ℂ =
        (((-1 : ℝ) ^ k * (-(⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im) / (d.factorial : ℝ) : ℝ) : ℂ) := by
      have hq_eq : ⟪x, T.mSelfAdjointDefect d x⟫_ℂ =
          (((⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre_q]
      conv_lhs => rw [hId, hq_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_one]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (-1 : ℂ) ^ k * Complex.I / (d.factorial : ℂ) *
            ((((⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im : ℝ) : ℂ) * Complex.I)
          = (-1 : ℂ) ^ k * (((⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im : ℝ) : ℂ) *
              (Complex.I * Complex.I) / (d.factorial : ℂ) := by ring
        _ = (-1 : ℂ) ^ k * (-(((⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im : ℝ) : ℂ)) /
              (d.factorial : ℂ) := by rw [hI2]; ring
    have hre_c : c d =
        (-1 : ℝ) ^ k * (-(⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im) / (d.factorial : ℝ) := by
      have hcd_def : c d = (((-Complex.I) ^ d / (d.factorial : ℂ)) *
        ⟪x, T.mSelfAdjointDefect d x⟫_ℂ).re := rfl
      rw [hcd_def, hval, Complex.ofReal_re]
    rw [hcd] at hre_c
    have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hpow0 : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have him_q : (⟪x, T.mSelfAdjointDefect d x⟫_ℂ).im = 0 := by
      have hmul0 := (div_eq_zero_iff.mp hre_c.symm).resolve_right hfac0
      linarith [(mul_eq_zero.mp hmul0).resolve_left hpow0]
    exact Complex.ext hre_q him_q
  have hquad' : ∀ z : H, ⟪T.mSelfAdjointDefect (2 * k - 1) z, z⟫_ℂ = 0 := fun z ↦ by
    rw [← inner_conj_symm, hquad z, map_zero]
  rw [isMSelfAdjoint_iff]
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [zero_apply, inner_zero_left]
  have hpol := inner_map_polarization (T.mSelfAdjointDefect (2 * k - 1)).toLinearMap y x
  simp only [coe_coe, hquad', zero_add, sub_zero, mul_zero, zero_div] at hpol
  exact hpol

/-- For `1 ≤ k`, every skew `2 * k`-self-adjoint operator is skew `(2 * k - 1)`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.of_two_mul {k : ℕ} (hk : 1 ≤ k) {T : H →L[ℂ] H}
    (hT : T.IsSkewMSelfAdjoint (2 * k)) : T.IsSkewMSelfAdjoint (2 * k - 1) :=
  IsMSelfAdjoint.of_two_mul hk hT

private lemma exp_add_of_commute_clm {A B : H →L[ℂ] H} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have hsumA := summable_norm_inv_factorial_smul_pow A
  have hsumB := summable_norm_inv_factorial_smul_pow B
  have hprod_sum : Summable fun p : ℕ × ℕ ↦
      ((p.1.factorial : ℝ)⁻¹ • A ^ p.1) * ((p.2.factorial : ℝ)⁻¹ • B ^ p.2) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le _ _)
      (hsumA.mul_of_nonneg hsumB (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_mul_tsum_of_summable_norm hsumA hsumB, ← Equiv.tsum_eq sigmaAntidiagonalEquivProd]
  refine (tsum_congr fun j ↦ ?_).trans
    (Summable.tsum_sigma (sigmaAntidiagonalEquivProd.summable_iff.mpr hprod_sum)).symm
  simp only [sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk, Function.comp_apply]
  rw [tsum_fintype,
    Finset.sum_coe_sort (Finset.antidiagonal j) (fun p ↦ ((p.1.factorial : ℝ)⁻¹ • A ^ p.1) *
      ((p.2.factorial : ℝ)⁻¹ • B ^ p.2)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
      ((k.factorial : ℝ)⁻¹ • A ^ k) * ((l.factorial : ℝ)⁻¹ • B ^ l)) j,
    hAB.add_pow j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [smul_mul_smul_comm]
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hnat : (j.choose k * k.factorial * (j - k).factorial : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hjk0 : ((j - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (j.choose k : ℝ) =
      (j.factorial : ℝ) * (((k.factorial : ℝ))⁻¹ * (((j - k).factorial : ℝ))⁻¹) := by
    rw [← hnat]
    field_simp [hk0, hjk0]
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hj0, one_mul]

/-- **Exponential bridge**: if `T` is `m`-self-adjoint and `s : ℝ`, then `exp ((I * s) • T)` is
an `m`-isometry. -/
theorem IsMSelfAdjoint.exp_I_smul_isMIsometry {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMSelfAdjoint m) (s : ℝ) :
    (NormedSpace.exp ((Complex.I * s) • T)).IsMIsometry m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton H := isMSelfAdjoint_zero_iff.mp hT
    exact isMIsometry_zero_iff.mpr inferInstance
  · let V : H →L[ℂ] H := NormedSpace.exp ((Complex.I * s) • T)
    have hVpow : ∀ k : ℕ, V ^ k = NormedSpace.exp ((Complex.I * ((k : ℝ) * s : ℝ)) • T) := by
      intro k
      induction k with
      | zero => simp [V]
      | succ k ih =>
        have hcomm : Commute ((Complex.I * ((k : ℝ) * s : ℝ)) • T) ((Complex.I * s) • T) :=
          ((Commute.refl T).smul_left _).smul_right _
        rw [pow_succ, ih, ← exp_add_of_commute_clm hcomm]
        congr 1; push_cast; module
    have hVstar_pow : ∀ k : ℕ, (star V) ^ k =
        NormedSpace.exp ((-Complex.I * ((k : ℝ) * s : ℝ)) • star T) := fun k ↦ by
      rw [← star_pow, hVpow k, star_exp_I_smul T ((k : ℝ) * s)]
    have hexp := exp_neg_I_smul_star_mul_exp_I_smul_eq_sum hT
    simp only [isMIsometry_iff_mIsometryDefect]
    have hsum : V.mIsometryDefect m = ∑ j ∈ Finset.range m,
        ((((-Complex.I * (s : ℂ)) ^ j / (j.factorial : ℂ)) *
          (∑ k ∈ Finset.range (m + 1),
            ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (k : ℂ) ^ j)) •
          T.mSelfAdjointDefect j) := by
      rw [mIsometryDefect_def]
      calc ∑ k ∈ Finset.range (m + 1),
              ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • ((star V) ^ k * V ^ k)
          = ∑ k ∈ Finset.range (m + 1),
              ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) •
                (∑ j ∈ Finset.range m,
                  (((-Complex.I * (((k : ℝ) * s : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) •
                    T.mSelfAdjointDefect j)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hVstar_pow k, hVpow k, hexp ((k : ℝ) * s)]
        _ = ∑ j ∈ Finset.range m,
              ((((-Complex.I * (s : ℂ)) ^ j / (j.factorial : ℂ)) *
                (∑ k ∈ Finset.range (m + 1),
                  ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (k : ℂ) ^ j)) •
                T.mSelfAdjointDefect j) := by
            simp only [Finset.smul_sum, smul_smul, ← Int.cast_smul_eq_zsmul ℂ]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_smul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast
            have hpow : (-Complex.I * ((k : ℂ) * (s : ℂ))) ^ j =
                (-Complex.I * (s : ℂ)) ^ j * (k : ℂ) ^ j := by
              rw [← mul_pow]; congr 1; ring
            rw [hpow]; ring
    have hbin_zero : ∀ j < m, ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (k : ℂ) ^ j = 0 := by
      have hfall : ∀ r < m, ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) *
            ((Nat.descFactorial k r : ℕ) : ℂ) = 0 := by
        intro r hr
        have hterm : ∀ k ∈ Finset.range (m + 1),
            ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * ((Nat.descFactorial k r : ℕ) : ℂ) =
              if r ≤ k then
                ((Nat.descFactorial m r : ℕ) : ℂ) *
                  ((-1 : ℂ) ^ ((m - r) - (k - r)) * ((m - r).choose (k - r) : ℂ))
              else 0 := by
          intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          split_ifs with hrk
          · have hsub : m - k = (m - r) - (k - r) := by omega
            have hch : m.choose k * Nat.descFactorial k r =
                Nat.descFactorial m r * (m - r).choose (k - r) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose,
                Nat.descFactorial_eq_factorial_mul_choose]
              have h1 : m.choose k * k.choose r = m.choose r * (m - r).choose (k - r) :=
                Nat.choose_mul hrk
              calc m.choose k * (r.factorial * k.choose r)
                  = r.factorial * (m.choose k * k.choose r) := by ring
                _ = r.factorial * (m.choose r * (m - r).choose (k - r)) := by rw [h1]
                _ = r.factorial * m.choose r * (m - r).choose (k - r) := by ring
            have hchC : (m.choose k : ℂ) * ((Nat.descFactorial k r : ℕ) : ℂ) =
                ((Nat.descFactorial m r : ℕ) : ℂ) * ((m - r).choose (k - r) : ℂ) := by
              exact_mod_cast hch
            rw [hsub, mul_assoc, hchC]; ring
          · rw [Nat.descFactorial_of_lt (not_le.mp hrk), Nat.cast_zero, mul_zero]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hfilt : (Finset.range (m + 1)).filter (fun k ↦ r ≤ k) =
            (Finset.range (m - r + 1)).image (fun i ↦ i + r) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hkm, hrk⟩; exact ⟨k - r, by omega, Nat.sub_add_cancel hrk⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, Nat.le_add_left r i⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ by omega), ← Finset.mul_sum]
        have hzero_alt : ∑ i ∈ Finset.range (m - r + 1),
            ((-1 : ℂ) ^ ((m - r) - i) * ((m - r).choose i : ℂ)) = 0 := by
          have hb := add_pow (1 : ℂ) (-1 : ℂ) (m - r)
          rw [add_neg_cancel, zero_pow (by omega)] at hb
          rw [hb]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [one_pow, one_mul]
        simp only [Nat.add_sub_cancel, hzero_alt, mul_zero]
      have hpoly_fall : ∀ j : ℕ, ∃ a : ℕ → ℂ, ∀ k : ℕ,
          (k : ℂ) ^ j = ∑ r ∈ Finset.range (j + 1), a r * ((Nat.descFactorial k r : ℕ) : ℂ) := by
        intro j
        induction j with
        | zero => exact ⟨fun _ ↦ 1, fun k ↦ by simp⟩
        | succ j ih =>
          obtain ⟨a, ha⟩ := ih
          refine ⟨fun r ↦ (if r = 0 then 0 else a (r - 1)) + (if r ≤ j then (r : ℂ) * a r else 0),
            fun k ↦ ?_⟩
          have hstep : ∀ r ∈ Finset.range (j + 1),
              (k : ℂ) * ((Nat.descFactorial k r : ℕ) : ℂ) =
                ((Nat.descFactorial k (r + 1) : ℕ) : ℂ) +
                  (r : ℂ) * ((Nat.descFactorial k r : ℕ) : ℂ) := by
            intro r _
            by_cases hrk : r ≤ k
            · have hnat : k * Nat.descFactorial k r =
                  Nat.descFactorial k (r + 1) + r * Nat.descFactorial k r := by
                rw [Nat.descFactorial_succ]
                have h1 : k - r + r = k := Nat.sub_add_cancel hrk
                calc k * Nat.descFactorial k r
                    = ((k - r) + r) * Nat.descFactorial k r := by rw [h1]
                  _ = (k - r) * Nat.descFactorial k r + r * Nat.descFactorial k r := add_mul _ _ _
              exact_mod_cast hnat
            · have h1 : Nat.descFactorial k r = 0 := Nat.descFactorial_of_lt (not_le.mp hrk)
              have h2 : Nat.descFactorial k (r + 1) = 0 := Nat.descFactorial_of_lt (by omega)
              simp [h1]
          rw [pow_succ', ha k, Finset.mul_sum]
          calc ∑ r ∈ Finset.range (j + 1), (k : ℂ) * (a r * ((Nat.descFactorial k r : ℕ) : ℂ))
              = (∑ r ∈ Finset.range (j + 1), a r * ((Nat.descFactorial k (r + 1) : ℕ) : ℂ)) +
                  (∑ r ∈ Finset.range (j + 1),
                    ((r : ℂ) * a r) * ((Nat.descFactorial k r : ℕ) : ℂ)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                rw [← mul_assoc, mul_comm (k : ℂ) (a r), mul_assoc, hstep r hr]; ring
            _ = ∑ r ∈ Finset.range (j + 2),
                  ((if r = 0 then 0 else a (r - 1)) + (if r ≤ j then (r : ℂ) * a r else 0)) *
                    ((Nat.descFactorial k r : ℕ) : ℂ) := by
                simp only [add_mul, Finset.sum_add_distrib]
                congr 1
                · symm; rw [Finset.sum_range_succ']; simp
                · symm; rw [Finset.sum_range_succ]
                  have hzero_last : (if j + 1 ≤ j then ((j + 1 : ℕ) : ℂ) * a (j + 1) else 0) *
                      ((Nat.descFactorial k (j + 1) : ℕ) : ℂ) = 0 := by simp
                  rw [hzero_last, add_zero]
                  refine Finset.sum_congr rfl fun r hr ↦ ?_
                  simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
      intro j hj
      obtain ⟨a, ha⟩ := hpoly_fall j
      simp_rw [ha]
      rw [Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmul : ∀ k ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (a r * ((Nat.descFactorial k r : ℕ) : ℂ)) =
            a r * (((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * ((Nat.descFactorial k r : ℕ) : ℂ)) :=
        fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, hfall r (lt_of_le_of_lt hrj hj), mul_zero]
    rw [hsum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hbin_zero j (Finset.mem_range.mp hj), mul_zero, zero_smul]

/-- **Exponential bridge (skew case)**: if `S` is skew `m`-self-adjoint and `s : ℝ`, then
`exp ((s : ℂ) • S)` is an `m`-isometry. -/
theorem IsSkewMSelfAdjoint.exp_real_smul_isMIsometry {m : ℕ} {S : H →L[ℂ] H}
    (hS : S.IsSkewMSelfAdjoint m) (s : ℝ) :
    (NormedSpace.exp ((s : ℂ) • S)).IsMIsometry m := by
  have hT : ((-Complex.I) • S).IsMSelfAdjoint m := isMSelfAdjoint_neg_I_smul_iff.mpr hS
  have heq : (s : ℂ) • S = (Complex.I * s) • ((-Complex.I) • S) := by
    rw [smul_smul]; ring_nf; rw [Complex.I_sq]; ring_nf
  rw [heq]
  exact hT.exp_I_smul_isMIsometry s

end HeltonExponential

end ContinuousLinearMap

end
