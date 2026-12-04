module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Regularity

/-!
# Periodic Sobolev Spaces on Scaled Tori: One-Dimensional Trigonometric Modes

This module defines the canonical 1D cosine and sine Fourier modes `periodicCosMode` and
`periodicSinMode` in `UnitAddTorus.PeriodicSobolev 1 L m` ($H^m_{\mathrm{per}}([0, L])$), computes
their continuous representatives, $L^2$ norms, periodic derivatives, and actions under even and odd
spectral multipliers, and gives a concrete non-$L^2$ reciprocal witness.

## Main declarations

* `UnitAddTorus.PeriodicSobolev.periodicCosMode`,
  `UnitAddTorus.PeriodicSobolev.periodicSinMode`:
  1D cosine and sine Fourier modes in $H^m_{\mathrm{per}}([0, L])$.
* `UnitAddTorus.PeriodicSobolev.continuousRepOneCLM_periodicCosMode`,
  `UnitAddTorus.PeriodicSobolev.continuousRepOneCLM_periodicSinMode`,
  `UnitAddTorus.PeriodicSobolev.periodicPartialDeriv_periodicCosMode`,
  `UnitAddTorus.PeriodicSobolev.periodicPartialDeriv_periodicSinMode`,
  `UnitAddTorus.PeriodicSobolev.periodicSpectralCLM_periodicCosMode`,
  `UnitAddTorus.PeriodicSobolev.periodicSpectralCLM_periodicSinMode`,
  `UnitAddTorus.PeriodicSobolev.periodicOddSpectralCLM_periodicCosMode`,
  `UnitAddTorus.PeriodicSobolev.periodicOddSpectralCLM_periodicSinMode`,
  `UnitAddTorus.PeriodicSobolev.norm_sq_toL2_periodicCosMode`,
  `UnitAddTorus.PeriodicSobolev.norm_sq_toL2_periodicSinMode`:
  pointwise evaluation, derivatives, spectral multiplier actions, and exact $L^2$ norms.
* `UnitAddTorus.PeriodicSobolev.exists_zero_continuousRepOne_and_non_l2_reciprocal_witness`:
  concrete non-$L^2$ reciprocal witness on `periodicSinMode L 2 1`.
-/

public section

noncomputable section

open MeasureTheory

namespace UnitAddTorus.PeriodicSobolev

private theorem ne_neg_of_ne_zero_mode {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem tsum_eq_sum_mode_pair {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (n : ℤ) (f : (Fin 1 → ℤ) → E)
    (hzero : ∀ k : Fin 1 → ℤ, k 0 ≠ n → k 0 ≠ -n → f k = 0) :
    let kn : Fin 1 → ℤ := fun _ ↦ n
    ∑' k : Fin 1 → ℤ, f k = ∑ k ∈ ({kn, -kn} : Finset (Fin 1 → ℤ)), f k := by
  intro kn
  refine tsum_eq_sum (s := {kn, -kn}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hzero k (fun h ↦ hk.1 (funext fun i ↦ by fin_cases i; exact h))
    (fun h ↦ hk.2 (funext fun i ↦ by fin_cases i; exact h))

private theorem mode_pair_summable {L : ℝ} (m : ℕ) (n : ℤ)
    (c s : (Fin 1 → ℤ) → ℝ)
    (hsupp : ∀ k : Fin 1 → ℤ, k 0 ≠ n → k 0 ≠ -n → c k = 0 ∧ s k = 0) :
    Summable fun k : Fin 1 → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * (c k ^ 2 + s k ^ 2) := by
  let kn : Fin 1 → ℤ := fun _ ↦ n
  refine summable_of_ne_finset_zero (s := {kn, -kn}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk1 : k 0 ≠ n := fun h ↦ hk.1 (funext fun i ↦ by fin_cases i; exact h)
  have hk2 : k 0 ≠ -n := fun h ↦ hk.2 (funext fun i ↦ by fin_cases i; exact h)
  obtain ⟨hc0, hs0⟩ := hsupp k hk1 hk2
  simp [hc0, hs0]

private def cosModeCoeff (n : ℤ) (k : Fin 1 → ℤ) : ℝ :=
  if k 0 = n ∨ k 0 = -n then (if n = 0 then (1 : ℝ) else 1 / 2) else 0

private def sinModeCoeff (n : ℤ) (k : Fin 1 → ℤ) : ℝ :=
  if n = 0 then 0 else if k 0 = n then -(1 / 2 : ℝ) else if k 0 = -n then 1 / 2 else 0

private theorem cosModeCoeff_zero_eq {k : Fin 1 → ℤ} :
    cosModeCoeff 0 k = if k 0 = 0 then 1 else 0 := by
  simp [cosModeCoeff]

private theorem cosModeCoeff_of_eq {n : ℤ} (hn : n ≠ 0) {k : Fin 1 → ℤ} (hk : k 0 = n) :
    cosModeCoeff n k = 1 / 2 := by
  simp only [cosModeCoeff, hn, hk, true_or, ↓reduceIte]

private theorem cosModeCoeff_of_neg_eq {n : ℤ} (hn : n ≠ 0) {k : Fin 1 → ℤ} (hk : k 0 = -n) :
    cosModeCoeff n k = 1 / 2 := by
  simp only [cosModeCoeff, hn, hk, or_true, ↓reduceIte]

private theorem cosModeCoeff_of_ne {n : ℤ} {k : Fin 1 → ℤ} (h1 : k 0 ≠ n) (h2 : k 0 ≠ -n) :
    cosModeCoeff n k = 0 := by
  simp only [cosModeCoeff, not_or.2 ⟨h1, h2⟩, ↓reduceIte]

private theorem sinModeCoeff_zero_eq {k : Fin 1 → ℤ} : sinModeCoeff 0 k = 0 := by
  simp [sinModeCoeff]

private theorem sinModeCoeff_of_eq {n : ℤ} (hn : n ≠ 0) {k : Fin 1 → ℤ} (hk : k 0 = n) :
    sinModeCoeff n k = -(1 / 2) := by
  simp only [sinModeCoeff, hn, hk, ↓reduceIte]

private theorem sinModeCoeff_of_neg_eq {n : ℤ} (hn : n ≠ 0) {k : Fin 1 → ℤ} (hk : k 0 = -n) :
    sinModeCoeff n k = 1 / 2 := by
  have hne : -n ≠ n := by omega
  simp only [sinModeCoeff, hn, hk, hne, ↓reduceIte]

private theorem sinModeCoeff_of_ne {n : ℤ} {k : Fin 1 → ℤ} (h1 : k 0 ≠ n) (h2 : k 0 ≠ -n) :
    sinModeCoeff n k = 0 := by
  by_cases hn : n = 0
  · subst hn; exact sinModeCoeff_zero_eq
  · simp only [sinModeCoeff, hn, h1, h2, ↓reduceIte]

private theorem cosModeCoeff_neg (n : ℤ) (k : Fin 1 → ℤ) :
    cosModeCoeff n (-k) = cosModeCoeff n k := by
  have heq : (-k) 0 = n ∨ (-k) 0 = -n ↔ k 0 = n ∨ k 0 = -n := by
    simp only [Pi.neg_apply]; omega
  simp only [cosModeCoeff, heq]

private theorem sinModeCoeff_neg (n : ℤ) (k : Fin 1 → ℤ) :
    sinModeCoeff n (-k) = -sinModeCoeff n k := by
  by_cases hn : n = 0
  · subst hn; simp [sinModeCoeff_zero_eq]
  · by_cases h1 : k 0 = n
    · have hk : (-k) 0 = -n := by simp only [Pi.neg_apply, h1]
      rw [sinModeCoeff_of_neg_eq hn hk, sinModeCoeff_of_eq hn h1]
      ring
    · by_cases h2 : k 0 = -n
      · have hk : (-k) 0 = n := by simp only [Pi.neg_apply, h2, neg_neg]
        rw [sinModeCoeff_of_eq hn hk, sinModeCoeff_of_neg_eq hn h2]
      · have hne1 : (-k) 0 ≠ n := by simp only [Pi.neg_apply]; omega
        have hne2 : (-k) 0 ≠ -n := by simp only [Pi.neg_apply]; omega
        rw [sinModeCoeff_of_ne hne1 hne2, sinModeCoeff_of_ne h1 h2, neg_zero]

/-- Canonical 1D cosine Fourier mode in `PeriodicSobolev 1 L m` whose continuous representative
on `torusLift1D L x` is `Real.cos (2 * Real.pi * (n : ℝ) * x / L)`. -/
def periodicCosMode (L : ℝ) [Fact (0 < L)] (m : ℕ) (n : ℤ) : PeriodicSobolev 1 L m :=
  ofRealFourierCoeffs (cosModeCoeff n) (fun _ ↦ 0)
    (cosModeCoeff_neg n) (fun _ ↦ by simp)
    (mode_pair_summable m n (cosModeCoeff n) (fun _ ↦ 0) fun k h1 h2 ↦
      ⟨cosModeCoeff_of_ne h1 h2, rfl⟩)

/-- Canonical 1D sine Fourier mode in `PeriodicSobolev 1 L m` whose continuous representative
on `torusLift1D L x` is `Real.sin (2 * Real.pi * (n : ℝ) * x / L)`. -/
def periodicSinMode (L : ℝ) [Fact (0 < L)] (m : ℕ) (n : ℤ) : PeriodicSobolev 1 L m :=
  ofRealFourierCoeffs (fun _ ↦ 0) (sinModeCoeff n)
    (fun _ ↦ rfl) (sinModeCoeff_neg n)
    (mode_pair_summable m n (fun _ ↦ 0) (sinModeCoeff n) fun _ h1 h2 ↦
      ⟨rfl, sinModeCoeff_of_ne h1 h2⟩)

/-- Cosine Fourier coefficients of `periodicCosMode L m n`. -/
@[simp]
theorem torusCosCoeff_periodicCosMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ) (k : Fin 1 → ℤ) :
    torusCosCoeff (periodicCosMode L m n).val k =
      if k 0 = n ∨ k 0 = -n then (if n = 0 then (1 : ℝ) else 1 / 2) else 0 := by
  unfold periodicCosMode
  exact torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `periodicCosMode L m n`. -/
@[simp]
theorem torusSinCoeff_periodicCosMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ) (k : Fin 1 → ℤ) :
    torusSinCoeff (periodicCosMode L m n).val k = 0 := by
  unfold periodicCosMode
  exact torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Cosine Fourier coefficients of `periodicSinMode L m n`. -/
@[simp]
theorem torusCosCoeff_periodicSinMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ) (k : Fin 1 → ℤ) :
    torusCosCoeff (periodicSinMode L m n).val k = 0 := by
  unfold periodicSinMode
  exact torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `periodicSinMode L m n`. -/
@[simp]
theorem torusSinCoeff_periodicSinMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ) (k : Fin 1 → ℤ) :
    torusSinCoeff (periodicSinMode L m n).val k =
      if n = 0 then 0 else if k 0 = n then -(1 / 2 : ℝ) else if k 0 = -n then 1 / 2 else 0 := by
  unfold periodicSinMode
  exact torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusCosCoeff_periodicCosMode_eq {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (periodicCosMode L m n).val k = cosModeCoeff n k :=
  torusCosCoeff_periodicCosMode m n k

private theorem torusSinCoeff_periodicSinMode_eq {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ)
    (k : Fin 1 → ℤ) :
    torusSinCoeff (periodicSinMode L m n).val k = sinModeCoeff n k :=
  torusSinCoeff_periodicSinMode m n k

/-- `toLower` preserves `periodicCosMode`. -/
@[simp]
theorem toLower_periodicCosMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (n : ℤ) :
    toLower h (periodicCosMode L m₂ n) = periodicCosMode L m₁ n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_) <;> simp

/-- `toLower` preserves `periodicSinMode`. -/
@[simp]
theorem toLower_periodicSinMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (n : ℤ) :
    toLower h (periodicSinMode L m₂ n) = periodicSinMode L m₁ n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_) <;> simp

/-- `periodicCosMode L m n` has zero mean whenever `n ≠ 0`. -/
theorem isPeriodicZeroMean_periodicCosMode {L : ℝ} [Fact (0 < L)] (m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    IsPeriodicZeroMean (toL2 (periodicCosMode L m n)) := by
  rw [isPeriodicZeroMean_iff, toL2_apply, torusCosCoeff_periodicCosMode]
  simp [hn, Ne.symm hn]

/-- `periodicSinMode L m n` always has zero mean. -/
theorem isPeriodicZeroMean_periodicSinMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (n : ℤ) :
    IsPeriodicZeroMean (toL2 (periodicSinMode L m n)) := by
  rw [isPeriodicZeroMean_iff, toL2_apply, torusCosCoeff_periodicSinMode]

/-- Evaluation of `continuousRepOneCLM L (periodicCosMode L 1 n)` on `torusLift1D L x`. -/
@[simp]
theorem continuousRepOneCLM_periodicCosMode {L : ℝ} [Fact (0 < L)] (n : ℤ) (x : ℝ) :
    continuousRepOneCLM L (periodicCosMode L 1 n) (torusLift1D L x) =
      Real.cos (2 * Real.pi * (n : ℝ) * x / L) := by
  rw [continuousRepOneCLM_apply_eq_tsum,
    tsum_eq_sum_mode_pair n _ fun k h1 h2 ↦ by simp [h1, h2]]
  by_cases hn : n = 0
  · subst hn
    have hk0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
    rw [hk0, neg_zero, Finset.pair_eq_singleton, Finset.sum_singleton]
    have hcos0 : torusCosCoeff (periodicCosMode L 1 0).val 0 = 1 := by
      rw [torusCosCoeff_periodicCosMode]; simp
    have hsin0 : torusSinCoeff (periodicCosMode L 1 0).val 0 = 0 :=
      torusSinCoeff_periodicCosMode 1 0 0
    rw [hcos0, hsin0, (mFourier_torusLift1D_re_im L 0 x).1]
    simp
  · let kn : Fin 1 → ℤ := fun _ ↦ n
    have hne : kn ≠ -kn := ne_neg_of_ne_zero_mode fun h ↦ hn (congrFun h 0)
    rw [Finset.sum_pair hne, torusCosCoeff_periodicCosMode_eq, torusSinCoeff_periodicCosMode,
      torusCosCoeff_periodicCosMode_eq, torusSinCoeff_periodicCosMode,
      cosModeCoeff_of_eq hn rfl, cosModeCoeff_of_neg_eq hn rfl,
      (mFourier_torusLift1D_re_im L kn x).1, (mFourier_torusLift1D_re_im L (-kn) x).1]
    simp only [kn, Pi.neg_apply, Int.cast_neg, zero_mul, sub_zero]
    have hcos_neg : Real.cos (2 * Real.pi * -(n : ℝ) * x / L) =
        Real.cos (2 * Real.pi * (n : ℝ) * x / L) := by
      rw [show 2 * Real.pi * -(n : ℝ) * x / L = -(2 * Real.pi * (n : ℝ) * x / L) by ring,
        Real.cos_neg]
    rw [hcos_neg]
    ring

/-- Evaluation of `continuousRepOneCLM L (periodicSinMode L 1 n)` on `torusLift1D L x`. -/
@[simp]
theorem continuousRepOneCLM_periodicSinMode {L : ℝ} [Fact (0 < L)] (n : ℤ) (x : ℝ) :
    continuousRepOneCLM L (periodicSinMode L 1 n) (torusLift1D L x) =
      Real.sin (2 * Real.pi * (n : ℝ) * x / L) := by
  rw [continuousRepOneCLM_apply_eq_tsum,
    tsum_eq_sum_mode_pair n _ fun k h1 h2 ↦ by simp [h1, h2]]
  by_cases hn : n = 0
  · subst hn
    have hk0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
    rw [hk0, neg_zero, Finset.pair_eq_singleton, Finset.sum_singleton]
    have hcos0 : torusCosCoeff (periodicSinMode L 1 0).val 0 = 0 :=
      torusCosCoeff_periodicSinMode 1 0 0
    have hsin0 : torusSinCoeff (periodicSinMode L 1 0).val 0 = 0 := by
      rw [torusSinCoeff_periodicSinMode_eq, sinModeCoeff_zero_eq]
    rw [hcos0, hsin0]
    simp
  · let kn : Fin 1 → ℤ := fun _ ↦ n
    have hne : kn ≠ -kn := ne_neg_of_ne_zero_mode fun h ↦ hn (congrFun h 0)
    rw [Finset.sum_pair hne, torusCosCoeff_periodicSinMode, torusSinCoeff_periodicSinMode_eq,
      torusCosCoeff_periodicSinMode, torusSinCoeff_periodicSinMode_eq,
      sinModeCoeff_of_eq hn rfl, sinModeCoeff_of_neg_eq hn rfl,
      (mFourier_torusLift1D_re_im L kn x).2, (mFourier_torusLift1D_re_im L (-kn) x).2]
    simp only [kn, Pi.neg_apply, Int.cast_neg, zero_mul, zero_sub]
    have hsin_neg : Real.sin (2 * Real.pi * -(n : ℝ) * x / L) =
        -Real.sin (2 * Real.pi * (n : ℝ) * x / L) := by
      rw [show 2 * Real.pi * -(n : ℝ) * x / L = -(2 * Real.pi * (n : ℝ) * x / L) by ring,
        Real.sin_neg]
    rw [hsin_neg]
    ring

/-- Derivative of `periodicCosMode L (m + 1) n` is `-(2 * Real.pi * (n : ℝ) / L) • sin`. -/
@[simp]
theorem periodicPartialDeriv_periodicCosMode {L : ℝ} [hL : Fact (0 < L)] (m : ℕ) (n : ℤ) :
    periodicPartialDeriv 1 L m 0 (periodicCosMode L (m + 1) n) =
      -(2 * Real.pi * (n : ℝ) / L) • periodicSinMode L m n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicCosMode, val_smul,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_periodicSinMode]
    ring
  · rw [torusSinCoeff_periodicPartialDeriv, torusCosCoeff_periodicCosMode_eq, val_smul,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_periodicSinMode_eq]
    by_cases hn : n = 0
    · subst hn
      by_cases hk : k 0 = 0 <;> simp [hk, cosModeCoeff_zero_eq, sinModeCoeff_zero_eq]
    · by_cases h1 : k 0 = n
      · rw [cosModeCoeff_of_eq hn h1, sinModeCoeff_of_eq hn h1, h1]
        ring
      · by_cases h2 : k 0 = -n
        · rw [cosModeCoeff_of_neg_eq hn h2, sinModeCoeff_of_neg_eq hn h2, h2]
          push_cast; ring
        · rw [cosModeCoeff_of_ne h1 h2, sinModeCoeff_of_ne h1 h2]
          ring

/-- Derivative of `periodicSinMode L (m + 1) n` is `(2 * Real.pi * (n : ℝ) / L) • cos`. -/
@[simp]
theorem periodicPartialDeriv_periodicSinMode {L : ℝ} [hL : Fact (0 < L)] (m : ℕ) (n : ℤ) :
    periodicPartialDeriv 1 L m 0 (periodicSinMode L (m + 1) n) =
      (2 * Real.pi * (n : ℝ) / L) • periodicCosMode L m n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicSinMode_eq, val_smul,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_periodicCosMode_eq]
    by_cases hn : n = 0
    · subst hn; simp [sinModeCoeff_zero_eq]
    · by_cases h1 : k 0 = n
      · rw [sinModeCoeff_of_eq hn h1, cosModeCoeff_of_eq hn h1, h1]
        ring
      · by_cases h2 : k 0 = -n
        · rw [sinModeCoeff_of_neg_eq hn h2, cosModeCoeff_of_neg_eq hn h2, h2]
          push_cast; ring
        · rw [sinModeCoeff_of_ne h1 h2, cosModeCoeff_of_ne h1 h2]
          ring
  · rw [torusSinCoeff_periodicPartialDeriv, torusCosCoeff_periodicSinMode, val_smul,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_periodicCosMode]
    ring

/-- Action of an even spectral operator `periodicSpectralCLM` on `periodicCosMode`. -/
@[simp]
theorem periodicSpectralCLM_periodicCosMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (σ : (Fin 1 → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (n : ℤ) :
    periodicSpectralCLM (d := 1) (L := L) σ hEven hC0 hBound (periodicCosMode L m₁ n) =
      σ (fun _ ↦ n) • periodicCosMode L m₂ n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicSpectralCLM, torusCosCoeff_periodicCosMode_eq, val_smul,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_periodicCosMode_eq]
    by_cases h1 : k 0 = n
    · have hk : k = fun _ ↦ n := funext fun i ↦ by fin_cases i; exact h1
      subst hk; ring
    · by_cases h2 : k 0 = -n
      · have hk : k = -(fun _ : Fin 1 ↦ n) := funext fun i ↦ by fin_cases i; exact h2
        rw [hk, hEven]
      · rw [cosModeCoeff_of_ne h1 h2]; ring
  · rw [torusSinCoeff_periodicSpectralCLM, torusSinCoeff_periodicCosMode, val_smul,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_periodicCosMode]
    ring

/-- Action of an even spectral operator `periodicSpectralCLM` on `periodicSinMode`. -/
@[simp]
theorem periodicSpectralCLM_periodicSinMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (σ : (Fin 1 → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (n : ℤ) :
    periodicSpectralCLM (d := 1) (L := L) σ hEven hC0 hBound (periodicSinMode L m₁ n) =
      σ (fun _ ↦ n) • periodicSinMode L m₂ n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicSpectralCLM, torusCosCoeff_periodicSinMode, val_smul,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_periodicSinMode]
    ring
  · rw [torusSinCoeff_periodicSpectralCLM, torusSinCoeff_periodicSinMode_eq, val_smul,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_periodicSinMode_eq]
    by_cases h1 : k 0 = n
    · have hk : k = fun _ ↦ n := funext fun i ↦ by fin_cases i; exact h1
      subst hk; ring
    · by_cases h2 : k 0 = -n
      · have hk : k = -(fun _ : Fin 1 ↦ n) := funext fun i ↦ by fin_cases i; exact h2
        rw [hk, hEven]
      · rw [sinModeCoeff_of_ne h1 h2]; ring

/-- Action of an odd spectral operator `periodicOddSpectralCLM` on `periodicCosMode`. -/
@[simp]
theorem periodicOddSpectralCLM_periodicCosMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (β : (Fin 1 → ℤ) → ℝ) (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (n : ℤ) :
    periodicOddSpectralCLM (d := 1) (L := L) β hOdd hC0 hBound (periodicCosMode L m₁ n) =
      -(β (fun _ ↦ n)) • periodicSinMode L m₂ n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicOddSpectralCLM, torusSinCoeff_periodicCosMode, val_smul,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_periodicSinMode]
    ring
  · rw [torusSinCoeff_periodicOddSpectralCLM, torusCosCoeff_periodicCosMode_eq, val_smul,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_periodicSinMode_eq]
    by_cases hn : n = 0
    · subst hn
      have hβ0 : β 0 = 0 := by have h := hOdd 0; rw [neg_zero] at h; linarith
      have hk0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
      rw [sinModeCoeff_zero_eq, cosModeCoeff_zero_eq, hk0, hβ0]
      by_cases h1 : k 0 = 0
      · have hk : k = 0 := funext fun i ↦ by fin_cases i; exact h1
        subst hk; simp [hβ0]
      · simp [h1]
    · by_cases h1 : k 0 = n
      · have hk : k = fun _ ↦ n := funext fun i ↦ by fin_cases i; exact h1
        subst hk
        rw [cosModeCoeff_of_eq hn rfl, sinModeCoeff_of_eq hn rfl]
        ring
      · by_cases h2 : k 0 = -n
        · have hk : k = -(fun _ : Fin 1 ↦ n) := funext fun i ↦ by fin_cases i; exact h2
          rw [hk, hOdd, cosModeCoeff_of_neg_eq hn (by simp [Pi.neg_apply]),
            sinModeCoeff_of_neg_eq hn (by simp [Pi.neg_apply])]
        · rw [cosModeCoeff_of_ne h1 h2, sinModeCoeff_of_ne h1 h2]
          ring

/-- Action of an odd spectral operator `periodicOddSpectralCLM` on `periodicSinMode`. -/
@[simp]
theorem periodicOddSpectralCLM_periodicSinMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (β : (Fin 1 → ℤ) → ℝ) (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (n : ℤ) :
    periodicOddSpectralCLM (d := 1) (L := L) β hOdd hC0 hBound (periodicSinMode L m₁ n) =
      β (fun _ ↦ n) • periodicCosMode L m₂ n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicOddSpectralCLM, torusSinCoeff_periodicSinMode_eq, val_smul,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_periodicCosMode_eq]
    by_cases hn : n = 0
    · subst hn
      have hβ0 : β 0 = 0 := by have h := hOdd 0; rw [neg_zero] at h; linarith
      have hk0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
      rw [sinModeCoeff_zero_eq, hk0, hβ0]
      ring
    · by_cases h1 : k 0 = n
      · have hk : k = fun _ ↦ n := funext fun i ↦ by fin_cases i; exact h1
        subst hk
        rw [sinModeCoeff_of_eq hn rfl, cosModeCoeff_of_eq hn rfl]
        ring
      · by_cases h2 : k 0 = -n
        · have hk : k = -(fun _ : Fin 1 ↦ n) := funext fun i ↦ by fin_cases i; exact h2
          rw [hk, hOdd, sinModeCoeff_of_neg_eq hn (by simp [Pi.neg_apply]),
            cosModeCoeff_of_neg_eq hn (by simp [Pi.neg_apply])]
          ring
        · rw [sinModeCoeff_of_ne h1 h2, cosModeCoeff_of_ne h1 h2]
          ring
  · rw [torusSinCoeff_periodicOddSpectralCLM, torusCosCoeff_periodicSinMode, val_smul,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_periodicCosMode]
    ring

/-- Squared $L^2$ norm of `periodicCosMode L m n` when `n ≠ 0` is `L / 2`. -/
theorem norm_sq_toL2_periodicCosMode {L : ℝ} [hL : Fact (0 < L)] (m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ‖toL2 (periodicCosMode L m n)‖ ^ 2 = L / 2 := by
  have hts := hasSum_norm_sq_periodicBoxMeasure hL.out (periodicCosMode L m n).val
  rw [toL2_apply, ← hts.tsum_eq,
    tsum_eq_sum_mode_pair n _ fun k h1 h2 ↦ by simp [h1, h2]]
  let kn : Fin 1 → ℤ := fun _ ↦ n
  have hne : kn ≠ -kn := ne_neg_of_ne_zero_mode fun h ↦ hn (congrFun h 0)
  rw [Finset.sum_pair hne, torusCosCoeff_periodicCosMode_eq, torusSinCoeff_periodicCosMode,
    torusCosCoeff_periodicCosMode_eq, torusSinCoeff_periodicCosMode,
    cosModeCoeff_of_eq hn rfl, cosModeCoeff_of_neg_eq hn rfl]
  ring

/-- Squared $L^2$ norm of `periodicSinMode L m n` when `n ≠ 0` is `L / 2`. -/
theorem norm_sq_toL2_periodicSinMode {L : ℝ} [hL : Fact (0 < L)] (m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ‖toL2 (periodicSinMode L m n)‖ ^ 2 = L / 2 := by
  have hts := hasSum_norm_sq_periodicBoxMeasure hL.out (periodicSinMode L m n).val
  rw [toL2_apply, ← hts.tsum_eq,
    tsum_eq_sum_mode_pair n _ fun k h1 h2 ↦ by simp [h1, h2]]
  let kn : Fin 1 → ℤ := fun _ ↦ n
  have hne : kn ≠ -kn := ne_neg_of_ne_zero_mode fun h ↦ hn (congrFun h 0)
  rw [Finset.sum_pair hne, torusCosCoeff_periodicSinMode, torusSinCoeff_periodicSinMode_eq,
    torusCosCoeff_periodicSinMode, torusSinCoeff_periodicSinMode_eq,
    sinModeCoeff_of_eq hn rfl, sinModeCoeff_of_neg_eq hn rfl]
  ring

/-- Concrete witness for the zero-crossing and non-$L^2$ reciprocal criterion:
the first sine mode `periodicSinMode L 2 1` is nonzero, vanishes at `torusLift1D L 0`, and admits
no `f : Lp ℝ 2 (periodicBoxMeasure 1 L)` with `∀ᵐ z, 1 ≤ |continuousRepOneCLM L ... z * f z|`. -/
theorem exists_zero_continuousRepOne_and_non_l2_reciprocal_witness (L : ℝ) [hL : Fact (0 < L)] :
    ∃ u : PeriodicSobolev 1 L 2,
      u ≠ 0 ∧
      continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) (torusLift1D L 0) = 0 ∧
      ¬ ∃ f : Lp ℝ 2 (periodicBoxMeasure 1 L),
          ∀ᵐ z ∂(periodicBoxMeasure 1 L),
            1 ≤ |continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) z * f z| := by
  let u := periodicSinMode L 2 1
  have hu_ne : u ≠ 0 := by
    intro h0
    have hsq := norm_sq_toL2_periodicSinMode (L := L) 2 (n := 1) one_ne_zero
    have h0' : toL2 u = 0 := by rw [h0, map_zero]
    rw [h0', norm_zero, sq, mul_zero] at hsq
    linarith [hL.out]
  have hu_zero : continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) (torusLift1D L 0) = 0 := by
    rw [toLower_periodicSinMode, continuousRepOneCLM_periodicSinMode]
    simp
  refine ⟨u, hu_ne, hu_zero, ?_⟩
  rintro ⟨f, hf⟩
  exact not_memLp_two_of_continuousRepOne_zero_and_mul_ae_ge u 0 1 one_ne_zero hu_zero f
    (by simpa only [abs_one] using hf)

end UnitAddTorus.PeriodicSobolev
