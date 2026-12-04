module

public import PaperLib.Analysis.MellinTransform.MultivariatePlancherel
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Continuous

/-!
# Multidimensional Mellin Band-Limited Spaces and Reproducing Kernels

Multidimensional Mellin band-limited spaces on `MeasureTheory.mellinPosOrthant n = (0, ∞)^n` with
respect to `MeasureTheory.mellinMeasurePi c` and `MeasureTheory.mellinVerticalPiMeasure n`:

1. **Normalized sinc and Mellin sampling kernels**: `MeasureTheory.mellinSincPi`,
   `MeasureTheory.mellinLin`, and shifted cardinal kernels `MeasureTheory.mellinLinShift`.
2. **Band-limited subspaces**: `MeasureTheory.Lp.IsMellinBandLimitedPi`, closed Hilbert submodule
   `MeasureTheory.Lp.mellinBandLimitedSubspace`, and `MeasureTheory.IsMellinBandLimitedPi`.
3. **Continuous representative, sharp bound, and `RKHS` instance**:
   `MeasureTheory.Lp.mellinBandLimitedRep`, continuous representatives on `mellinPosOrthant n`,
   sharp bound `(T / π)^(n / 2) (∏ i, x_i^(-c_i)) ‖f‖`, Mathlib's `RKHS` instance, and the
   closed-form reproducing kernel.
4. **Witnesses**: `MeasureTheory.exists_nonzero_isMellinBandLimitedPi` and
   `MeasureTheory.not_isMellinBandLimitedPi_logGaussian`.

## Main declarations

- `MeasureTheory.mellinSincPi`, `MeasureTheory.mellinLin`, `MeasureTheory.mellinLinShift`,
  `MeasureTheory.mellinSincPi_int`, `MeasureTheory.mellinLinShift_eq_of_mem_mellinPosOrthant`,
  `MeasureTheory.mellinLinShift_exp`
- `MeasureTheory.Lp.IsMellinBandLimitedPi`, `MeasureTheory.Lp.mellinBandLimitedSubspace`,
  `MeasureTheory.Lp.isClosed_mellinBandLimitedSubspace`,
  `MeasureTheory.Lp.instCompleteSpaceMellinBandLimitedSubspace`,
  `MeasureTheory.IsMellinBandLimitedPi`, `MeasureTheory.isMellinBandLimitedPi_iff_mellinPi`
- `MeasureTheory.Lp.mellinBandLimitedRep`, `MeasureTheory.Lp.continuousOn_mellinBandLimitedRep`,
  `MeasureTheory.Lp.IsMellinBandLimitedPi.coeFn_ae_eq_mellinBandLimitedRep`,
  `MeasureTheory.IsMellinBandLimitedPi.eq_mellinBandLimitedRep_of_continuousOn`,
  `MeasureTheory.Lp.IsMellinBandLimitedPi.norm_mellinBandLimitedRep_le`,
  `MeasureTheory.IsMellinBandLimitedPi.norm_apply_le`,
  `MeasureTheory.IsMellinBandLimitedPi.exists_continuousOn_ae_eq`,
  `MeasureTheory.eqOn_posOrthant_of_xWeightedNormPi_eq_zero`,
  `MeasureTheory.instRKHSMellinBandLimitedSubspace`,
  `MeasureTheory.kernel_mellinBandLimitedSubspace`
- `MeasureTheory.exists_nonzero_isMellinBandLimitedPi`,
  `MeasureTheory.not_isMellinBandLimitedPi_logGaussian`
-/

public section
noncomputable section

open Filter Set Real Complex MeasureTheory
open scoped Topology ENNReal InnerProductSpace FourierTransform

namespace MeasureTheory

/-! ### Normalized sinc and Mellin sampling kernels -/

section Kernels

/-- Multidimensional normalized sinc kernel `∏ i, Real.sinc (Real.pi * u i)` on `Fin n → ℝ`. -/
def mellinSincPi {n : ℕ} (u : Fin n → ℝ) : ℝ := ∏ i, Real.sinc (Real.pi * u i)

/-- Definitional unfolding of `MeasureTheory.mellinSincPi`. -/
theorem mellinSincPi_def {n : ℕ} (u : Fin n → ℝ) :
    mellinSincPi u = ∏ i, Real.sinc (Real.pi * u i) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinSincPi`. -/
@[grind =]
theorem mellinSincPi_apply {n : ℕ} (u : Fin n → ℝ) :
    mellinSincPi u = ∏ i, Real.sinc (Real.pi * u i) := by rfl

/-- Evaluation of `MeasureTheory.mellinSincPi` at `0`. -/
@[simp]
theorem mellinSincPi_zero {n : ℕ} : mellinSincPi (0 : Fin n → ℝ) = 1 := by
  simp [mellinSincPi_apply]

/-- Evenness of `MeasureTheory.mellinSincPi`. -/
@[simp]
theorem mellinSincPi_neg {n : ℕ} (u : Fin n → ℝ) : mellinSincPi (-u) = mellinSincPi u := by
  simp [mellinSincPi_apply]

/-- Uniform bound `|mellinSincPi u| ≤ 1` for all `u : Fin n → ℝ`. -/
theorem abs_mellinSincPi_le_one {n : ℕ} (u : Fin n → ℝ) : |mellinSincPi u| ≤ 1 := by
  rw [mellinSincPi_apply, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ Real.abs_sinc_le_one _

/-- Continuity of `MeasureTheory.mellinSincPi` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_mellinSincPi {n : ℕ} : Continuous (mellinSincPi (n := n)) := by
  rw [show (mellinSincPi (n := n)) = fun u ↦ ∏ i, Real.sinc (Real.pi * u i) from rfl]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    Real.continuous_sinc.comp (continuous_const.mul (continuous_apply i))

/-- Cardinal evaluation of `MeasureTheory.mellinSincPi` on integer lattice points `Fin n → ℤ`. -/
theorem mellinSincPi_int {n : ℕ} (k : Fin n → ℤ) :
    mellinSincPi (fun i ↦ (k i : ℝ)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [mellinSincPi_apply]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, k i ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    rw [mellinSincPi_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hi)),
      mul_comm Real.pi (k i : ℝ), Real.sin_int_mul_pi (k i), zero_div]

/-- Weighted multidimensional Mellin `lin` kernel
`(∏ i, x i ^ (-c i)) * mellinSincPi (fun i ↦ Real.log (x i))`. -/
def mellinLin {n : ℕ} (c : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, x i ^ (-c i)) * mellinSincPi (fun i ↦ Real.log (x i))

/-- Definitional unfolding of `MeasureTheory.mellinLin`. -/
theorem mellinLin_def {n : ℕ} (c : Fin n → ℝ) (x : Fin n → ℝ) :
    mellinLin c x = (∏ i, x i ^ (-c i)) * mellinSincPi (fun i ↦ Real.log (x i)) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinLin`. -/
@[grind =]
theorem mellinLin_apply {n : ℕ} (c : Fin n → ℝ) (x : Fin n → ℝ) :
    mellinLin c x = (∏ i, x i ^ (-c i)) * mellinSincPi (fun i ↦ Real.log (x i)) := by rfl

/-- Continuity of `MeasureTheory.mellinLin c` on `MeasureTheory.mellinPosOrthant n`. -/
theorem continuousOn_mellinLin {n : ℕ} (c : Fin n → ℝ) :
    ContinuousOn (mellinLin c) (mellinPosOrthant n) := by
  refine (continuousOn_finsetProd Finset.univ fun i _ ↦ ?_).mul
    (continuous_mellinSincPi.comp_continuousOn <| continuousOn_pi.2 fun i ↦ ?_)
  · exact (continuous_apply i).continuousOn.rpow_const fun x hx ↦
      Or.inl (mem_mellinPosOrthant.1 hx i).ne'
  · exact (continuous_apply i).continuousOn.log fun x hx ↦ (mem_mellinPosOrthant.1 hx i).ne'

/-- Evaluation of `MeasureTheory.mellinLin c` at `1 : Fin n → ℝ`. -/
@[simp]
theorem mellinLin_one {n : ℕ} (c : Fin n → ℝ) : mellinLin c (1 : Fin n → ℝ) = 1 := by
  rw [mellinLin_apply]; simp [show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl]

/-- Shifted and rescaled multidimensional Mellin `lin` kernel at bandwidth `T` and integer lattice
shift `k : Fin n → ℤ`. -/
def mellinLinShift {n : ℕ} (c : Fin n → ℝ) (T : ℝ) (k : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  mellinLin (fun i ↦ c i / T) (fun i ↦ Real.exp (-(k i : ℝ)) * x i ^ T)

/-- Definitional unfolding of `MeasureTheory.mellinLinShift`. -/
theorem mellinLinShift_def {n : ℕ} (c : Fin n → ℝ) (T : ℝ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    mellinLinShift c T k x =
      mellinLin (fun i ↦ c i / T) (fun i ↦ Real.exp (-(k i : ℝ)) * x i ^ T) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinLinShift`. -/
@[simp, grind =]
theorem mellinLinShift_apply {n : ℕ} (c : Fin n → ℝ) (T : ℝ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    mellinLinShift c T k x =
      mellinLin (fun i ↦ c i / T) (fun i ↦ Real.exp (-(k i : ℝ)) * x i ^ T) := by rfl

/-- Continuity of `MeasureTheory.mellinLinShift c T k` on `MeasureTheory.mellinPosOrthant n`. -/
theorem continuousOn_mellinLinShift {n : ℕ} (c : Fin n → ℝ) (T : ℝ) (k : Fin n → ℤ) :
    ContinuousOn (mellinLinShift c T k) (mellinPosOrthant n) := by
  refine (continuousOn_mellinLin _).comp (continuousOn_pi.2 fun i ↦ continuousOn_const.mul ?_)
    fun x hx ↦ mem_mellinPosOrthant.2 fun i ↦
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mem_mellinPosOrthant.1 hx i) T)
  exact (continuous_apply i).continuousOn.rpow_const fun x hx ↦
    Or.inl (mem_mellinPosOrthant.1 hx i).ne'

/-- Closed-form expansion of `MeasureTheory.mellinLinShift c T k x` on
`MeasureTheory.mellinPosOrthant n` for `T ≠ 0`. -/
theorem mellinLinShift_eq_of_mem_mellinPosOrthant {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : T ≠ 0)
    (k : Fin n → ℤ) {x : Fin n → ℝ} (hx : x ∈ mellinPosOrthant n) :
    mellinLinShift c T k x =
      (∏ i, x i ^ (-c i)) * Real.exp (∑ i, c i * (k i : ℝ) / T) *
        mellinSincPi (fun i ↦ T * Real.log (x i) - k i) := by
  have hpos : ∀ i : Fin n, 0 < x i := mem_mellinPosOrthant.1 hx
  rw [mellinLinShift_apply, mellinLin_apply]
  have hpow : (∏ i : Fin n, (Real.exp (-(k i : ℝ)) * x i ^ T) ^ (-(c i / T))) =
      (∏ i : Fin n, x i ^ (-c i)) * Real.exp (∑ i, c i * (k i : ℝ) / T) := by
    have hfac : ∀ i : Fin n, (Real.exp (-(k i : ℝ)) * x i ^ T) ^ (-(c i / T)) =
        x i ^ (-c i) * Real.exp (c i * (k i : ℝ) / T) := fun i ↦ by
      rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos (hpos i) T).le,
        ← Real.exp_mul, ← Real.rpow_mul (hpos i).le,
        show -(k i : ℝ) * -(c i / T) = c i * (k i : ℝ) / T by ring,
        show T * -(c i / T) = -c i by field_simp [hT], mul_comm]
    simp_rw [hfac, Finset.prod_mul_distrib, Real.exp_sum]
  have hlog : (fun i : Fin n ↦ Real.log (Real.exp (-(k i : ℝ)) * x i ^ T)) =
      fun i : Fin n ↦ T * Real.log (x i) - k i := funext fun i ↦ by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hpos i) T).ne',
      Real.log_exp, Real.log_rpow (hpos i)]; ring
  rw [hpow, hlog]

/-- Cardinal interpolation identity for `MeasureTheory.mellinLinShift` at exponential grid points
`fun i ↦ Real.exp ((j i : ℝ) / T)` when `T ≠ 0`. -/
theorem mellinLinShift_exp {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : T ≠ 0) (j k : Fin n → ℤ) :
    mellinLinShift c T k (fun i ↦ Real.exp ((j i : ℝ) / T)) = if j = k then 1 else 0 := by
  rw [mellinLinShift_eq_of_mem_mellinPosOrthant c hT k
    (mem_mellinPosOrthant.2 fun _ ↦ Real.exp_pos _)]
  have harg : (fun i : Fin n ↦ T * Real.log (Real.exp ((j i : ℝ) / T)) - k i) =
      fun i ↦ ((j - k) i : ℝ) := funext fun i ↦ by
    rw [Real.log_exp, Pi.sub_apply, Int.cast_sub]; field_simp [hT]
  rw [harg, mellinSincPi_int (j - k)]
  simp only [sub_eq_zero]
  split_ifs with hjk
  · subst hjk
    have hterm : ∀ i : Fin n, (Real.exp ((j i : ℝ) / T)) ^ (-c i) =
        Real.exp (-(c i * (j i : ℝ) / T)) := fun i ↦ by rw [← Real.exp_mul]; congr 1; ring
    simp_rw [hterm, ← Real.exp_sum, Finset.sum_neg_distrib, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  · simp

end Kernels

/-! ### Multidimensional Mellin band-limited spaces -/

section BoxHelpers

private def bandBox (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-T) T

private lemma measurableSet_bandBox (n : ℕ) (T : ℝ) : MeasurableSet (bandBox n T) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma isCompact_bandBox (n : ℕ) (T : ℝ) : IsCompact (bandBox n T) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma notMem_bandBox_iff {n : ℕ} {T : ℝ} {t : Fin n → ℝ} :
    t ∉ bandBox n T ↔ ∃ i : Fin n, T < |t i| := by
  simp only [bandBox, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, ← abs_le]
  push Not; rfl

private lemma volume_bandBox_lt_top (n : ℕ) (T : ℝ) : volume (bandBox n T) < ∞ :=
  (isCompact_bandBox n T).measure_lt_top

private lemma mellinVerticalPiMeasure_bandBox_lt_top (n : ℕ) (T : ℝ) :
    mellinVerticalPiMeasure n (bandBox n T) < ∞ := by
  rw [mellinVerticalPiMeasure_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_bandBox_lt_top n T)

private lemma mellinVerticalPiMeasure_bandBox_of_nonneg (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    mellinVerticalPiMeasure n (bandBox n T) = ENNReal.ofReal ((T / Real.pi) ^ n) := by
  rw [mellinVerticalPiMeasure_apply, bandBox, volume_pi_pi]
  have hfac : (fun _ : Fin n ↦ (volume : Measure ℝ) (Set.Icc (-T) T)) =
      fun _ ↦ ENNReal.ofReal (2 * T) := funext fun _ ↦ by
    rw [Real.volume_Icc, sub_neg_eq_add, two_mul]
  rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * T),
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n), ← mul_pow]
  congr 2; field_simp [Real.two_pi_pos.ne']

private lemma boxIndicator_integrable_and_memLp {n : ℕ} (T : ℝ)
    (g : Lp ℂ 2 (mellinVerticalPiMeasure n)) :
    Integrable ((bandBox n T).indicator (g : (Fin n → ℝ) → ℂ)) volume ∧
      MemLp ((bandBox n T).indicator (g : (Fin n → ℝ) → ℂ)) 2 (mellinVerticalPiMeasure n) := by
  have _ : Fact (volume (bandBox n T) < ∞) := ⟨volume_bandBox_lt_top n T⟩
  have hint_box : IntegrableOn (g : (Fin n → ℝ) → ℂ) (bandBox n T) volume :=
    ((memLp_two_mellinVerticalPiMeasure_iff.1 (Lp.memLp g)).restrict (bandBox n T)).integrable
      one_le_two
  exact ⟨IntegrableOn.integrable_indicator hint_box (measurableSet_bandBox n T),
    (Lp.memLp g).indicator (measurableSet_bandBox n T).nullMeasurableSet⟩

private lemma setIntegral_bandBox_mellinVerticalPiMeasure {n : ℕ} (T : ℝ) (F : (Fin n → ℝ) → ℂ) :
    ∫ t in bandBox n T, F t ∂(mellinVerticalPiMeasure n) =
      ((2 * Real.pi : ℂ)⁻¹ ^ n) • ∫ t in bandBox n T, F t := by
  rw [mellinVerticalPiMeasure_eq_smul, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n), Complex.real_smul]
  push_cast; rfl

end BoxHelpers

namespace Lp

section LpBandLimited

variable {n : ℕ}

/-- An `L²` function `f : Lp ℂ 2 (mellinMeasurePi c)` is `T`-Mellin band-limited if its
multidimensional Mellin–Plancherel transform vanishes `mellinVerticalPiMeasure n`-a.e. outside
`[-T, T]^n`. -/
def IsMellinBandLimitedPi (c : Fin n → ℝ) (T : ℝ) (f : Lp ℂ 2 (mellinMeasurePi c)) : Prop :=
  ∀ᵐ t ∂mellinVerticalPiMeasure n, (∃ i, T < |t i|) → (mellinPlancherelPiₗᵢ c f) t = 0

/-- Definitional unfolding of `MeasureTheory.Lp.IsMellinBandLimitedPi`. -/
theorem isMellinBandLimitedPi_def (c : Fin n → ℝ) (T : ℝ) (f : Lp ℂ 2 (mellinMeasurePi c)) :
    IsMellinBandLimitedPi c T f =
      (∀ᵐ t ∂mellinVerticalPiMeasure n, (∃ i, T < |t i|) → (mellinPlancherelPiₗᵢ c f) t = 0) :=
  by rfl

/-- Characterization of `MeasureTheory.Lp.IsMellinBandLimitedPi`. -/
theorem isMellinBandLimitedPi_iff {c : Fin n → ℝ} {T : ℝ} {f : Lp ℂ 2 (mellinMeasurePi c)} :
    IsMellinBandLimitedPi c T f ↔
      ∀ᵐ t ∂mellinVerticalPiMeasure n, (∃ i, T < |t i|) → (mellinPlancherelPiₗᵢ c f) t = 0 :=
  Iff.rfl

/-- Monotonicity of `MeasureTheory.Lp.IsMellinBandLimitedPi` in the bandwidth `T`. -/
theorem IsMellinBandLimitedPi.mono {c : Fin n → ℝ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : IsMellinBandLimitedPi c T₁ f) :
    IsMellinBandLimitedPi c T₂ f :=
  Filter.Eventually.mono hf fun _ ht ⟨i, hi⟩ ↦ ht ⟨i, lt_of_le_of_lt hT hi⟩

/-- The zero `L²` function is `T`-Mellin band-limited for every `T`. -/
@[simp]
theorem isMellinBandLimitedPi_zero (c : Fin n → ℝ) (T : ℝ) :
    IsMellinBandLimitedPi c T (0 : Lp ℂ 2 (mellinMeasurePi c)) := by
  rw [isMellinBandLimitedPi_iff, map_zero]
  exact (Lp.coeFn_zero ℂ 2 (mellinVerticalPiMeasure n)).mono fun _ ht _ ↦ ht

/-- `MeasureTheory.Lp.IsMellinBandLimitedPi` is closed under addition. -/
theorem IsMellinBandLimitedPi.add {c : Fin n → ℝ} {T : ℝ} {f g : Lp ℂ 2 (mellinMeasurePi c)}
    (hf : IsMellinBandLimitedPi c T f) (hg : IsMellinBandLimitedPi c T g) :
    IsMellinBandLimitedPi c T (f + g) := by
  rw [isMellinBandLimitedPi_iff, map_add]
  filter_upwards [hf, hg, Lp.coeFn_add (mellinPlancherelPiₗᵢ c f)
    (mellinPlancherelPiₗᵢ c g)] with t htf htg htadd hlt
  rw [htadd, Pi.add_apply, htf hlt, htg hlt, add_zero]

/-- `MeasureTheory.Lp.IsMellinBandLimitedPi` is closed under negation. -/
theorem IsMellinBandLimitedPi.neg {c : Fin n → ℝ} {T : ℝ} {f : Lp ℂ 2 (mellinMeasurePi c)}
    (hf : IsMellinBandLimitedPi c T f) : IsMellinBandLimitedPi c T (-f) := by
  rw [isMellinBandLimitedPi_iff, map_neg]
  filter_upwards [hf, Lp.coeFn_neg (mellinPlancherelPiₗᵢ c f)] with t htf htneg hlt
  rw [htneg, Pi.neg_apply, htf hlt, neg_zero]

/-- `MeasureTheory.Lp.IsMellinBandLimitedPi` is closed under subtraction. -/
theorem IsMellinBandLimitedPi.sub {c : Fin n → ℝ} {T : ℝ} {f g : Lp ℂ 2 (mellinMeasurePi c)}
    (hf : IsMellinBandLimitedPi c T f) (hg : IsMellinBandLimitedPi c T g) :
    IsMellinBandLimitedPi c T (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- `MeasureTheory.Lp.IsMellinBandLimitedPi` is closed under complex scalar multiplication. -/
theorem IsMellinBandLimitedPi.smul {c : Fin n → ℝ} {T : ℝ} (a : ℂ)
    {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : IsMellinBandLimitedPi c T f) :
    IsMellinBandLimitedPi c T (a • f) := by
  rw [isMellinBandLimitedPi_iff, map_smul]
  filter_upwards [hf, Lp.coeFn_smul a (mellinPlancherelPiₗᵢ c f)] with t htf htsmul hlt
  rw [htsmul, Pi.smul_apply, htf hlt, smul_zero]

/-- When `0 < n`, any `T`-Mellin band-limited `L²` function with negative bandwidth `T < 0`
vanishes in `Lp`. -/
theorem IsMellinBandLimitedPi.eq_zero_of_lt_zero [NeZero n] {c : Fin n → ℝ} {T : ℝ}
    (hT : T < 0) {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : IsMellinBandLimitedPi c T f) :
    f = 0 := by
  apply (mellinPlancherelPiₗᵢ c).injective
  rw [map_zero]; refine Lp.ext ?_
  filter_upwards [hf, Lp.coeFn_zero ℂ 2 (mellinVerticalPiMeasure n)] with t ht h0
  exact (ht ⟨0, lt_of_lt_of_le hT (abs_nonneg _)⟩).trans h0.symm

/-- The `ℂ`-linear subspace of `T`-Mellin band-limited functions in `Lp ℂ 2 (mellinMeasurePi c)`. -/
def mellinBandLimitedSubspace (c : Fin n → ℝ) (T : ℝ) :
    Submodule ℂ (Lp ℂ 2 (mellinMeasurePi c)) where
  carrier := {f | IsMellinBandLimitedPi c T f}
  add_mem' := IsMellinBandLimitedPi.add
  zero_mem' := isMellinBandLimitedPi_zero c T
  smul_mem' a _ h := h.smul a

/-- Membership characterization for `MeasureTheory.Lp.mellinBandLimitedSubspace`. -/
@[simp, grind =]
theorem mem_mellinBandLimitedSubspace {c : Fin n → ℝ} {T : ℝ} {f : Lp ℂ 2 (mellinMeasurePi c)} :
    f ∈ mellinBandLimitedSubspace c T ↔ IsMellinBandLimitedPi c T f := Iff.rfl

private theorem isMellinBandLimitedPi_iff_restrict_compl_eq_zero {c : Fin n → ℝ} {T : ℝ}
    {f : Lp ℂ 2 (mellinMeasurePi c)} :
    IsMellinBandLimitedPi c T f ↔
      LpToLpRestrictCLM (Fin n → ℝ) ℂ ℂ (mellinVerticalPiMeasure n) 2 (bandBox n T)ᶜ
        (mellinPlancherelPiₗᵢ c f) = 0 := by
  set fHat : Lp ℂ 2 (mellinVerticalPiMeasure n) := mellinPlancherelPiₗᵢ c f
  have hm : MeasurableSet {t : Fin n → ℝ | fHat t = 0} :=
    (Lp.stronglyMeasurable fHat).measurableSet_eq_fun stronglyMeasurable_const
  rw [isMellinBandLimitedPi_iff, Lp.ext_iff]
  have hzero := Lp.coeFn_zero ℂ 2 ((mellinVerticalPiMeasure n).restrict (bandBox n T)ᶜ)
  have hcoe := LpToLpRestrictCLM_coeFn ℂ (bandBox n T)ᶜ fHat
  have hiff : (∀ᵐ t ∂mellinVerticalPiMeasure n, (∃ i, T < |t i|) → fHat t = 0) ↔
      ∀ᵐ t ∂mellinVerticalPiMeasure n, t ∈ (bandBox n T)ᶜ → fHat t = 0 :=
    ⟨fun h ↦ h.mono fun _ ht hm ↦ ht (notMem_bandBox_iff.1 hm),
      fun h ↦ h.mono fun _ ht hx ↦ ht (notMem_bandBox_iff.2 hx)⟩
  rw [hiff]
  refine ⟨fun hf ↦ ?_, fun h ↦ (ae_restrict_iff (s := (bandBox n T)ᶜ) hm).mp ?_⟩
  · filter_upwards [hcoe, (ae_restrict_iff hm).mpr hf, hzero] with t h1 h2 h3
    exact (h1.trans h2).trans h3.symm
  · filter_upwards [hcoe, h, hzero] with t h1 h2 h3; exact h1.symm.trans (h2.trans h3)

/-- The `T`-Mellin band-limited subspace `Lp.mellinBandLimitedSubspace c T` is closed in
`Lp ℂ 2 (mellinMeasurePi c)`. -/
theorem isClosed_mellinBandLimitedSubspace (c : Fin n → ℝ) (T : ℝ) :
    IsClosed (mellinBandLimitedSubspace c T : Set (Lp ℂ 2 (mellinMeasurePi c))) := by
  have hker : mellinBandLimitedSubspace c T = LinearMap.ker
      (((LpToLpRestrictCLM (Fin n → ℝ) ℂ ℂ (mellinVerticalPiMeasure n) 2 (bandBox n T)ᶜ).comp
        (mellinPlancherelPiₗᵢ c).toLinearIsometry.toContinuousLinearMap) :
          Lp ℂ 2 (mellinMeasurePi c) →ₗ[ℂ]
            Lp ℂ 2 ((mellinVerticalPiMeasure n).restrict (bandBox n T)ᶜ)) := by
    ext f; exact isMellinBandLimitedPi_iff_restrict_compl_eq_zero
  rw [hker]; exact ContinuousLinearMap.isClosed_ker _

/-- Hilbert-space completeness of `MeasureTheory.Lp.mellinBandLimitedSubspace`. -/
instance instCompleteSpaceMellinBandLimitedSubspace (c : Fin n → ℝ) (T : ℝ) :
    CompleteSpace (mellinBandLimitedSubspace c T) :=
  (isClosed_mellinBandLimitedSubspace c T).completeSpace_coe

end LpBandLimited

end Lp

section FunctionBandLimited

variable {n : ℕ}

/-- A function `f : (Fin n → ℝ) → ℂ` is `T`-Mellin band-limited at weight `c` if it belongs to
`MemLp · 2 (mellinMeasurePi c)` and its `Lp` equivalence class satisfies
`Lp.IsMellinBandLimitedPi c T`. -/
def IsMellinBandLimitedPi (c : Fin n → ℝ) (T : ℝ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ hf : MemLp f 2 (mellinMeasurePi c), Lp.IsMellinBandLimitedPi c T (hf.toLp f)

/-- Definitional unfolding of `MeasureTheory.IsMellinBandLimitedPi`. -/
theorem isMellinBandLimitedPi_def (c : Fin n → ℝ) (T : ℝ) (f : (Fin n → ℝ) → ℂ) :
    IsMellinBandLimitedPi c T f =
      (∃ hf : MemLp f 2 (mellinMeasurePi c), Lp.IsMellinBandLimitedPi c T (hf.toLp f)) := by rfl

/-- Every `T`-Mellin band-limited function belongs to `MemLp · 2 (mellinMeasurePi c)`. -/
theorem IsMellinBandLimitedPi.memLp_two {c : Fin n → ℝ} {T : ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c T f) : MemLp f 2 (mellinMeasurePi c) := hf.choose

/-- Equivalence between function-level and `Lp`-level Mellin band-limitedness given `MemLp`. -/
theorem isMellinBandLimitedPi_iff_lp {c : Fin n → ℝ} {T : ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf : MemLp f 2 (mellinMeasurePi c)) :
    IsMellinBandLimitedPi c T f ↔ Lp.IsMellinBandLimitedPi c T (hf.toLp f) := by
  refine ⟨fun ⟨hf', h'⟩ ↦ ?_, fun h ↦ ⟨hf, h⟩⟩
  rwa [show hf.toLp f = hf'.toLp f from Lp.ext (hf.coeFn_toLp.trans hf'.coeFn_toLp.symm)]

/-- Characterization of `MeasureTheory.IsMellinBandLimitedPi` via `mellinPi` for functions in
$L^1 \cap L^2$ at weight `c`. -/
theorem isMellinBandLimitedPi_iff_mellinPi {c : Fin n → ℝ} {T : ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemLp f 2 (mellinMeasurePi c)) :
    IsMellinBandLimitedPi c T f ↔
      ∀ᵐ t : Fin n → ℝ ∂volume, (∃ i, T < |t i|) →
        mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) = 0 := by
  rw [isMellinBandLimitedPi_iff_lp hf₂, Lp.isMellinBandLimitedPi_iff,
    ae_mellinVerticalPiMeasure_iff]
  have hcoe := coeFn_mellinPlancherelPiₗᵢ_toLp hf₁ hf₂
  exact ⟨fun h ↦ by filter_upwards [h, hcoe] with t h1 h2 hlt; exact h2 ▸ h1 hlt,
    fun h ↦ by filter_upwards [h, hcoe] with t h1 h2 hlt; exact h2.symm ▸ h1 hlt⟩

/-- Congruence of `MeasureTheory.IsMellinBandLimitedPi` under `mellinMeasurePi c`-a.e.
equality. -/
theorem IsMellinBandLimitedPi.of_ae_eq {c : Fin n → ℝ} {T : ℝ} {f g : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c T f) (hfg : f =ᵐ[mellinMeasurePi c] g) :
    IsMellinBandLimitedPi c T g := by
  have hf₂ := hf.memLp_two; have hg₂ := hf₂.ae_eq hfg
  refine (isMellinBandLimitedPi_iff_lp hg₂).mpr ?_
  rw [show hg₂.toLp g = hf₂.toLp f from
    Lp.ext (hg₂.coeFn_toLp.trans (hfg.symm.trans hf₂.coeFn_toLp.symm))]
  exact (isMellinBandLimitedPi_iff_lp hf₂).mp hf

/-- Monotonicity of `MeasureTheory.IsMellinBandLimitedPi` in the bandwidth `T`. -/
theorem IsMellinBandLimitedPi.mono {c : Fin n → ℝ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c T₁ f) :
    IsMellinBandLimitedPi c T₂ f := ⟨hf.memLp_two, hf.choose_spec.mono hT⟩

/-- The zero function is `T`-Mellin band-limited for every `c` and `T`. -/
@[simp]
theorem isMellinBandLimitedPi_zero (c : Fin n → ℝ) (T : ℝ) :
    IsMellinBandLimitedPi c T (0 : (Fin n → ℝ) → ℂ) := by
  rw [isMellinBandLimitedPi_iff_lp (MemLp.zero (p := 2) (μ := mellinMeasurePi c)),
    MemLp.toLp_zero]
  exact Lp.isMellinBandLimitedPi_zero c T

/-- `MeasureTheory.IsMellinBandLimitedPi` is closed under addition. -/
theorem IsMellinBandLimitedPi.add {c : Fin n → ℝ} {T : ℝ} {f g : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c T f) (hg : IsMellinBandLimitedPi c T g) :
    IsMellinBandLimitedPi c T (f + g) := by
  refine (isMellinBandLimitedPi_iff_lp (hf.memLp_two.add hg.memLp_two)).mpr ?_
  rw [MemLp.toLp_add hf.memLp_two hg.memLp_two]; exact hf.choose_spec.add hg.choose_spec

/-- `MeasureTheory.IsMellinBandLimitedPi` is closed under negation. -/
theorem IsMellinBandLimitedPi.neg {c : Fin n → ℝ} {T : ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c T f) : IsMellinBandLimitedPi c T (-f) := by
  refine (isMellinBandLimitedPi_iff_lp hf.memLp_two.neg).mpr ?_
  rw [MemLp.toLp_neg]; exact hf.choose_spec.neg

/-- `MeasureTheory.IsMellinBandLimitedPi` is closed under subtraction. -/
theorem IsMellinBandLimitedPi.sub {c : Fin n → ℝ} {T : ℝ} {f g : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c T f) (hg : IsMellinBandLimitedPi c T g) :
    IsMellinBandLimitedPi c T (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- `MeasureTheory.IsMellinBandLimitedPi` is closed under complex scalar multiplication. -/
theorem IsMellinBandLimitedPi.smul {c : Fin n → ℝ} {T : ℝ} (a : ℂ) {f : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c T f) : IsMellinBandLimitedPi c T (a • f) := by
  refine (isMellinBandLimitedPi_iff_lp (hf.memLp_two.const_smul a)).mpr ?_
  rw [MemLp.toLp_const_smul]; exact hf.choose_spec.smul a

/-- When `0 < n`, any `T`-Mellin band-limited function with negative bandwidth `T < 0` vanishes
`mellinMeasurePi c`-almost everywhere. -/
theorem IsMellinBandLimitedPi.ae_eq_zero_of_lt_zero [NeZero n] {c : Fin n → ℝ} {T : ℝ}
    (hT : T < 0) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c T f) :
    f =ᵐ[mellinMeasurePi c] 0 := by
  have hlp : hf.memLp_two.toLp f = 0 := hf.choose_spec.eq_zero_of_lt_zero hT
  filter_upwards [hf.memLp_two.coeFn_toLp, Lp.coeFn_zero ℂ 2 (mellinMeasurePi c)] with x hx1 hx0
  rw [← hx1, hlp, hx0]

end FunctionBandLimited

/-! ### Continuous representative, sharp RKHS bound, and `RKHS` instance -/

section RepresentativeAndRKHS

variable {n : ℕ}

namespace Lp

/-- Canonical inverse Mellin integral representative on `[-T, T]^n` for
`f : Lp ℂ 2 (mellinMeasurePi c)`. -/
def mellinBandLimitedRep (c : Fin n → ℝ) (T : ℝ) (f : Lp ℂ 2 (mellinMeasurePi c))
    (x : Fin n → ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ ^ n) •
    ∫ t in Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-T) T,
      (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * Complex.I))) *
        (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ) t

/-- Definitional unfolding of `MeasureTheory.Lp.mellinBandLimitedRep`. -/
theorem mellinBandLimitedRep_def (c : Fin n → ℝ) (T : ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T f x =
      ((2 * Real.pi : ℂ)⁻¹ ^ n) •
        ∫ t in Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-T) T,
          (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * Complex.I))) *
            (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ) t := by rfl

private lemma mellinBandLimitedRep_eq_mellinInvPi (c : Fin n → ℝ) (T : ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T f x =
      mellinInvPi c
        (fun s ↦ (bandBox n T).indicator (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ)
          (fun i ↦ (s i).im)) x := by
  rw [mellinBandLimitedRep_def, mellinInvPi_def]; congr 1
  change ∫ t in bandBox n T, _ = _
  rw [← integral_indicator (measurableSet_bandBox n T)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have him : (fun i : Fin n ↦ ((c i : ℂ) + (t i : ℂ) * I).im) = t := by ext i; simp
  by_cases hm : t ∈ bandBox n T <;> simp [hm, smul_eq_mul]

private lemma integrableOn_mellinKernel_mul (c : Fin n → ℝ) (T : ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    IntegrableOn
      (fun t : Fin n → ℝ ↦
        (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) *
          (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ) t)
      (bandBox n T) volume := by
  have _ : Fact (volume (bandBox n T) < ∞) := ⟨volume_bandBox_lt_top n T⟩
  have hfHat_int : IntegrableOn (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ) (bandBox n T)
      volume :=
    ((memLp_two_mellinVerticalPiMeasure_iff.1
      (Lp.memLp (mellinPlancherelPiₗᵢ c f))).restrict (bandBox n T)).integrable one_le_two
  have hmeas : ∀ i : Fin n,
      Measurable (fun t : Fin n → ℝ ↦ (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) := fun i ↦ by
    by_cases hxi : (x i : ℂ) = 0
    · rw [show (fun t : Fin n → ℝ ↦ (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) =
          fun t ↦ if -((c i : ℂ) + (t i : ℂ) * I) = 0 then 1 else 0 from funext fun t ↦ by
        rw [hxi]; split_ifs with hz <;> [simp [hz]; exact Complex.zero_cpow hz]]
      have hm_arg : Measurable (fun t : Fin n → ℝ ↦ -((c i : ℂ) + (t i : ℂ) * I)) :=
        (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_apply i)).mul
          continuous_const)).neg.measurable
      exact Measurable.ite (hm_arg (measurableSet_singleton 0)) measurable_const measurable_const
    · have hcont : Continuous (fun t : Fin n → ℝ ↦
          Complex.exp (Complex.log (x i) * -((c i : ℂ) + (t i : ℂ) * I))) := by fun_prop
      rw [show (fun t : Fin n → ℝ ↦ (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) =
          fun t ↦ Complex.exp (Complex.log (x i) * -((c i : ℂ) + (t i : ℂ) * I)) from
        funext fun t ↦ Complex.cpow_def_of_ne_zero hxi _]
      exact hcont.measurable
  let M : Fin n → ℝ := fun i ↦ max 1 (Real.exp (‖Complex.log (x i)‖ * (|c i| + |T|)))
  have hM : ∀ i t, t ∈ bandBox n T →
      ‖(x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))‖ ≤ M i := fun i t ht ↦ by
    by_cases hxi : (x i : ℂ) = 0
    · rw [hxi]; by_cases hz : -((c i : ℂ) + (t i : ℂ) * I) = 0
      · simp [hz, M]
      · rw [Complex.zero_cpow hz]; simp [M]
    · rw [Complex.cpow_def_of_ne_zero hxi, Complex.norm_exp]
      refine le_trans (Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) ?_)) (le_max_right _ _)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have ht_le : |t i| ≤ |T| := (abs_le.2 (ht i (Set.mem_univ i))).trans (le_abs_self T)
      calc ‖-((c i : ℂ) + (t i : ℂ) * I)‖
          = ‖(c i : ℂ) + (t i : ℂ) * I‖ := _root_.norm_neg _
        _ ≤ ‖(c i : ℂ)‖ + ‖(t i : ℂ) * I‖ := norm_add_le _ _
        _ = |c i| + |t i| := by simp [Complex.norm_real]
        _ ≤ |c i| + |T| := by gcongr
  refine Integrable.bdd_mul hfHat_int
    (Finset.measurable_prod Finset.univ fun i _ ↦ hmeas i).aestronglyMeasurable
    (c := ∏ i, M i) ?_
  filter_upwards [ae_restrict_mem (measurableSet_bandBox n T)] with t ht
  rw [Complex.norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hM i t ht

/-- `MeasureTheory.Lp.mellinBandLimitedRep` vanishes on the zero `Lp` element. -/
@[simp]
theorem mellinBandLimitedRep_zero (c : Fin n → ℝ) (T : ℝ) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T 0 x = 0 := by
  rw [mellinBandLimitedRep_def, map_zero]
  have h0 : (fun t : Fin n → ℝ ↦
      (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) *
        ((0 : Lp ℂ 2 (mellinVerticalPiMeasure n)) : (Fin n → ℝ) → ℂ) t) =ᵐ[
          volume.restrict (bandBox n T)] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_of_ae (ae_mellinVerticalPiMeasure_iff.1
      (Lp.coeFn_zero ℂ 2 (mellinVerticalPiMeasure n)))] with t ht
    rw [ht, Pi.zero_apply, mul_zero]
  change ((2 * Real.pi : ℂ)⁻¹ ^ n) • ∫ t in bandBox n T, _ = 0
  rw [setIntegral_congr_ae (measurableSet_bandBox n T) (ae_imp_of_ae_restrict h0),
    integral_zero, smul_zero]

/-- Additivity of `MeasureTheory.Lp.mellinBandLimitedRep`. -/
theorem mellinBandLimitedRep_add (c : Fin n → ℝ) (T : ℝ)
    (f g : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T (f + g) x =
      mellinBandLimitedRep c T f x + mellinBandLimitedRep c T g x := by
  rw [mellinBandLimitedRep_def, mellinBandLimitedRep_def, mellinBandLimitedRep_def, ← smul_add]
  congr 1
  change (∫ t in bandBox n T, _) = (∫ t in bandBox n T, _) + (∫ t in bandBox n T, _)
  rw [← integral_add (integrableOn_mellinKernel_mul c T f x)
    (integrableOn_mellinKernel_mul c T g x)]
  refine setIntegral_congr_ae (measurableSet_bandBox n T) ?_
  filter_upwards [ae_mellinVerticalPiMeasure_iff.1
    (Lp.coeFn_add (mellinPlancherelPiₗᵢ c f) (mellinPlancherelPiₗᵢ c g))] with t ht _
  rw [map_add, ht, Pi.add_apply, mul_add]

/-- Negation equivariance of `MeasureTheory.Lp.mellinBandLimitedRep`. -/
theorem mellinBandLimitedRep_neg (c : Fin n → ℝ) (T : ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T (-f) x = -mellinBandLimitedRep c T f x := by
  rw [mellinBandLimitedRep_def, mellinBandLimitedRep_def, ← smul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_ae (measurableSet_bandBox n T) ?_
  filter_upwards [ae_mellinVerticalPiMeasure_iff.1
    (Lp.coeFn_neg (mellinPlancherelPiₗᵢ c f))] with t ht _
  rw [map_neg, ht, Pi.neg_apply, mul_neg]

/-- Subtraction equivariance of `MeasureTheory.Lp.mellinBandLimitedRep`. -/
theorem mellinBandLimitedRep_sub (c : Fin n → ℝ) (T : ℝ)
    (f g : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T (f - g) x =
      mellinBandLimitedRep c T f x - mellinBandLimitedRep c T g x := by
  rw [sub_eq_add_neg, mellinBandLimitedRep_add, mellinBandLimitedRep_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `MeasureTheory.Lp.mellinBandLimitedRep`. -/
theorem mellinBandLimitedRep_smul (c : Fin n → ℝ) (T : ℝ) (a : ℂ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) (x : Fin n → ℝ) :
    mellinBandLimitedRep c T (a • f) x = a * mellinBandLimitedRep c T f x := by
  simp only [mellinBandLimitedRep_def, smul_eq_mul]
  rw [mul_left_comm a ((2 * Real.pi : ℂ)⁻¹ ^ n)]
  congr 1
  change (∫ t in bandBox n T, _) = a * ∫ t in bandBox n T, _
  rw [← integral_const_mul (μ := volume.restrict (bandBox n T)) a]
  refine setIntegral_congr_ae (measurableSet_bandBox n T) ?_
  filter_upwards [ae_mellinVerticalPiMeasure_iff.1
    (Lp.coeFn_smul a (mellinPlancherelPiₗᵢ c f))] with t ht _
  rw [map_smul, ht, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuity of `Lp.mellinBandLimitedRep c T f` on `MeasureTheory.mellinPosOrthant n`. -/
theorem continuousOn_mellinBandLimitedRep (c : Fin n → ℝ) (T : ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) :
    ContinuousOn (mellinBandLimitedRep c T f) (mellinPosOrthant n) := by
  let g : (Fin n → ℝ) → ℂ :=
    (bandBox n T).indicator (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ)
  let φ : (Fin n → ℂ) → ℂ := fun s ↦ g (fun i ↦ (s i).im)
  have hg_int : Integrable g volume := (boxIndicator_integrable_and_memLp T _).1
  let Ψ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ φ (fun i ↦ (c i : ℂ) + (2 * Real.pi * ξ i : ℂ) * I)
  have hΨ_eq : Ψ = fun ξ ↦ g (fun i ↦ 2 * Real.pi * ξ i) := by
    ext ξ; dsimp [Ψ, φ]; congr 1; ext i; simp
  have hΨ_int : Integrable Ψ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hΨ_eq]
    have hg_mv : Integrable g (mellinVerticalPiMeasure n) := by
      rw [mellinVerticalPiMeasure_eq_smul]; exact hg_int.smul_measure ENNReal.ofReal_lt_top.ne
    exact ((measurePreserving_two_pi_mul_mellinVerticalPiMeasure n).integrable_comp_emb
      (measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure n)).2 hg_mv
  have hcont_log : ContinuousOn (fun x : Fin n → ℝ ↦ WithLp.toLp 2 fun i ↦ -Real.log (x i))
      (mellinPosOrthant n) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn <|
      continuousOn_pi.2 fun i ↦ ContinuousOn.neg <|
        (continuous_apply i).continuousOn.log fun x hx ↦ (mem_mellinPosOrthant.1 hx i).ne'
  have hcont_pow : ContinuousOn (fun x : Fin n → ℝ ↦ ((∏ i, x i ^ (-c i) : ℝ) : ℂ))
      (mellinPosOrthant n) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).continuousOn.rpow_const fun x hx ↦
          Or.inl (mem_mellinPosOrthant.1 hx i).ne'
  have hcont_rhs : ContinuousOn
      (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (-c i)) • 𝓕⁻ Ψ (WithLp.toLp 2 fun i ↦ -Real.log (x i)))
      (mellinPosOrthant n) := by
    simp_rw [← Complex.coe_smul, smul_eq_mul]
    exact hcont_pow.mul (hΨ_int.continuous_fourierInv.comp_continuousOn hcont_log)
  refine hcont_rhs.congr fun x hx ↦ ?_
  rw [mellinBandLimitedRep_eq_mellinInvPi, mellinInvPi_eq_fourierInv c φ hx]

/-- Every `T`-Mellin band-limited `L²` function agrees `mellinMeasurePi c`-almost everywhere with
its integral representative `Lp.mellinBandLimitedRep c T f`. -/
theorem IsMellinBandLimitedPi.coeFn_ae_eq_mellinBandLimitedRep {c : Fin n → ℝ} {T : ℝ}
    {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : IsMellinBandLimitedPi c T f) :
    (f : (Fin n → ℝ) → ℂ) =ᵐ[mellinMeasurePi c] mellinBandLimitedRep c T f := by
  let fHat := mellinPlancherelPiₗᵢ c f
  let g : (Fin n → ℝ) → ℂ := (bandBox n T).indicator (fHat : (Fin n → ℝ) → ℂ)
  let φ : (Fin n → ℂ) → ℂ := fun s ↦ g (fun i ↦ (s i).im)
  obtain ⟨hg₁, hg₂⟩ := boxIndicator_integrable_and_memLp T fHat
  have hφ_eq : (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) = g := by
    ext t; dsimp [φ]; congr 1; ext i; simp
  have hφ₁ : Integrable (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) volume :=
    hφ_eq.symm ▸ hg₁
  have hφ₂ : MemLp (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) 2
      (mellinVerticalPiMeasure n) := hφ_eq.symm ▸ hg₂
  have hfHat_eq : fHat = hφ₂.toLp (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) := by
    refine Lp.ext ?_
    filter_upwards [hf, hφ₂.coeFn_toLp] with t ht1 ht2
    rw [ht2, congrFun hφ_eq t]
    by_cases hm : t ∈ bandBox n T
    · exact (Set.indicator_of_mem hm _).symm
    · simp only [g, Set.indicator_of_notMem hm]; exact ht1 (notMem_bandBox_iff.1 hm)
  have hsymm := coeFn_mellinPlancherelPiₗᵢ_symm_toLp_mellinMeasurePi (c := c) hφ₁ hφ₂
  rw [← hfHat_eq, LinearIsometryEquiv.symm_apply_apply] at hsymm
  filter_upwards [hsymm] with x hx
  rw [hx, mellinBandLimitedRep_eq_mellinInvPi]

end Lp

/-- Any continuous function on `mellinPosOrthant n` satisfying `IsMellinBandLimitedPi c T f` agrees
everywhere on `mellinPosOrthant n` with `Lp.mellinBandLimitedRep c T (hf.memLp_two.toLp f)`. -/
theorem IsMellinBandLimitedPi.eq_mellinBandLimitedRep_of_continuousOn {n : ℕ} {c : Fin n → ℝ}
    {T : ℝ} {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c T f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) :
    ∀ x ∈ mellinPosOrthant n, f x = Lp.mellinBandLimitedRep c T (hf.memLp_two.toLp f) x :=
  Measure.eqOn_open_of_ae_eq (ae_mellinMeasurePi_iff.1 (hf.memLp_two.coeFn_toLp.symm.trans
    (hf.choose_spec.coeFn_ae_eq_mellinBandLimitedRep))) (isOpen_mellinPosOrthant n) hf_cont
    (Lp.continuousOn_mellinBandLimitedRep c T (hf.memLp_two.toLp f))

/-- Every `T`-Mellin band-limited function agrees `mellinMeasurePi c`-almost everywhere with a
function that is continuous on `MeasureTheory.mellinPosOrthant n`. -/
theorem IsMellinBandLimitedPi.exists_continuousOn_ae_eq {n : ℕ} {c : Fin n → ℝ} {T : ℝ}
    {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c T f) :
    ∃ g : (Fin n → ℝ) → ℂ, ContinuousOn g (mellinPosOrthant n) ∧ f =ᵐ[mellinMeasurePi c] g :=
  ⟨Lp.mellinBandLimitedRep c T (hf.memLp_two.toLp f),
    Lp.continuousOn_mellinBandLimitedRep c T (hf.memLp_two.toLp f),
    hf.memLp_two.coeFn_toLp.symm.trans (hf.choose_spec.coeFn_ae_eq_mellinBandLimitedRep)⟩

/-- Any function in `MemXWeightedLpPi c 2` that is continuous on `mellinPosOrthant n` and has
`xWeightedNormPi c 2 f = 0` vanishes identically on `mellinPosOrthant n`. -/
theorem eqOn_posOrthant_of_xWeightedNormPi_eq_zero {n : ℕ} {c : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℂ} (hf_cont : ContinuousOn f (mellinPosOrthant n))
    (hf : MemXWeightedLpPi c 2 f) (h0 : xWeightedNormPi c 2 f = 0) :
    Set.EqOn f 0 (mellinPosOrthant n) := by
  have hf₂ : MemLp f 2 (mellinMeasurePi c) := memXWeightedLpPi_two_iff.1 hf
  have hzero : hf₂.toLp f = 0 := norm_eq_zero.1 (by rwa [← xWeightedNormPi_two_toLp_eq hf₂])
  have hae_m : f =ᵐ[mellinMeasurePi c] 0 := by
    filter_upwards [hf₂.coeFn_toLp, Lp.coeFn_zero ℂ 2 (mellinMeasurePi c)] with x hx1 hx0
    rw [← hx1, hzero, hx0]
  exact Measure.eqOn_open_of_ae_eq (ae_mellinMeasurePi_iff.1 hae_m)
    (isOpen_mellinPosOrthant n) hf_cont continuousOn_const

section PointwiseBounds

private lemma norm_mellinBandLimitedRep_le_aux {n : ℕ} (c : Fin n → ℝ) (T : ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) {x : Fin n → ℝ} (hx : x ∈ mellinPosOrthant n) :
    ‖Lp.mellinBandLimitedRep c T f x‖ ≤
      Real.sqrt ((mellinVerticalPiMeasure n).real (bandBox n T)) * (∏ i, x i ^ (-c i)) * ‖f‖ := by
  let fHat : Lp ℂ 2 (mellinVerticalPiMeasure n) := mellinPlancherelPiₗᵢ c f
  have hpos : ∀ i : Fin n, 0 < x i := mem_mellinPosOrthant.1 hx
  have hprod_nn : 0 ≤ ∏ i : Fin n, x i ^ (-c i) :=
    Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hpos i) _).le
  have hnorm_ker : ∀ t : Fin n → ℝ,
      ‖∏ i : Fin n, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))‖ = ∏ i, x i ^ (-c i) := fun t ↦ by
    rw [Complex.norm_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos i)]; simp
  have hint_eq : Lp.mellinBandLimitedRep c T f x =
      ∫ t in bandBox n T,
        (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) * (fHat : (Fin n → ℝ) → ℂ) t
        ∂(mellinVerticalPiMeasure n) := by
    rw [Lp.mellinBandLimitedRep_def]; exact (setIntegral_bandBox_mellinVerticalPiMeasure T _).symm
  have _ : IsFiniteMeasure ((mellinVerticalPiMeasure n).restrict (bandBox n T)) :=
    isFiniteMeasure_restrict.2 (mellinVerticalPiMeasure_bandBox_lt_top n T).ne
  have h1_mem : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2
      ((mellinVerticalPiMeasure n).restrict (bandBox n T)) := memLp_const 1
  have h2_mem : MemLp (fun t : Fin n → ℝ ↦ ‖(fHat : (Fin n → ℝ) → ℂ) t‖) 2
      ((mellinVerticalPiMeasure n).restrict (bandBox n T)) :=
    ((Lp.memLp fHat).restrict (bandBox n T)).norm
  have hinner_eq : ⟪h1_mem.toLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)),
      h2_mem.toLp (fun t ↦ ‖(fHat : (Fin n → ℝ) → ℂ) t‖)⟫_ℝ =
      ∫ t in bandBox n T, ‖(fHat : (Fin n → ℝ) → ℂ) t‖ ∂(mellinVerticalPiMeasure n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1_mem.coeFn_toLp, h2_mem.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_one]
  have hn1 : ‖h1_mem.toLp (fun _ : Fin n → ℝ ↦ (1 : ℝ))‖ =
      Real.sqrt ((mellinVerticalPiMeasure n).real (bandBox n T)) := by
    have hsq : ‖h1_mem.toLp (fun _ : Fin n → ℝ ↦ (1 : ℝ))‖ ^ 2 =
        (mellinVerticalPiMeasure n).real (bandBox n T) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hc : (fun t : Fin n → ℝ ↦ ⟪(h1_mem.toLp (fun _ ↦ (1 : ℝ))) t,
          (h1_mem.toLp (fun _ ↦ (1 : ℝ))) t⟫_ℝ) =ᵐ[
            (mellinVerticalPiMeasure n).restrict (bandBox n T)] fun _ ↦ (1 : ℝ) :=
        h1_mem.coeFn_toLp.mono fun _ ht ↦ by
          dsimp only; rw [ht, RCLike.inner_apply, conj_trivial, mul_one]
      rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hn2 : ‖h2_mem.toLp (fun t : Fin n → ℝ ↦ ‖(fHat : (Fin n → ℝ) → ℂ) t‖)‖ ≤ ‖f‖ := by
    rw [Lp.norm_toLp, ← norm_mellinPlancherelPiₗᵢ c f, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top fHat) ?_
    calc eLpNorm (fun t : Fin n → ℝ ↦ ‖(fHat : (Fin n → ℝ) → ℂ) t‖) 2
          ((mellinVerticalPiMeasure n).restrict (bandBox n T))
        ≤ eLpNorm (fun t : Fin n → ℝ ↦ ‖(fHat : (Fin n → ℝ) → ℂ) t‖) 2
            (mellinVerticalPiMeasure n) := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fHat : (Fin n → ℝ) → ℂ) 2 (mellinVerticalPiMeasure n) :=
          eLpNorm_norm (fHat : (Fin n → ℝ) → ℂ) (Lp.aestronglyMeasurable fHat)
  rw [hint_eq]
  calc ‖∫ t in bandBox n T,
        (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) * (fHat : (Fin n → ℝ) → ℂ) t
        ∂(mellinVerticalPiMeasure n)‖
      ≤ ∫ t in bandBox n T,
          ‖(∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) * (fHat : (Fin n → ℝ) → ℂ) t‖
          ∂(mellinVerticalPiMeasure n) := norm_integral_le_integral_norm _
    _ = ∫ t in bandBox n T, (∏ i, x i ^ (-c i)) * ‖(fHat : (Fin n → ℝ) → ℂ) t‖
          ∂(mellinVerticalPiMeasure n) :=
        integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [norm_mul, hnorm_ker])
    _ = (∏ i, x i ^ (-c i)) *
          ∫ t in bandBox n T, ‖(fHat : (Fin n → ℝ) → ℂ) t‖ ∂(mellinVerticalPiMeasure n) :=
        integral_const_mul _ _
    _ ≤ (∏ i, x i ^ (-c i)) *
          (Real.sqrt ((mellinVerticalPiMeasure n).real (bandBox n T)) * ‖f‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hprod_nn
        have hnonneg : 0 ≤ ⟪h1_mem.toLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)),
            h2_mem.toLp (fun t ↦ ‖(fHat : (Fin n → ℝ) → ℂ) t‖)⟫_ℝ :=
          hinner_eq.symm ▸ integral_nonneg fun _ ↦ norm_nonneg _
        rw [← hinner_eq, ← Real.norm_of_nonneg hnonneg]
        exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
          (by rw [hn1]; exact mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg _))
    _ = Real.sqrt ((mellinVerticalPiMeasure n).real (bandBox n T)) * (∏ i, x i ^ (-c i)) * ‖f‖ :=
        by ring

/-- **Sharp reproducing kernel pointwise bound** for `Lp.mellinBandLimitedRep`: when `0 ≤ T` and
`x ∈ mellinPosOrthant n`,
`‖Lp.mellinBandLimitedRep c T f x‖ ≤ (T / Real.pi) ^ ((n : ℝ) / 2) * (∏ i, x i ^ (-c i)) * ‖f‖`. -/
theorem Lp.IsMellinBandLimitedPi.norm_mellinBandLimitedRep_le {n : ℕ} {c : Fin n → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {f : Lp ℂ 2 (mellinMeasurePi c)} (_hf : Lp.IsMellinBandLimitedPi c T f)
    {x : Fin n → ℝ} (hx : x ∈ mellinPosOrthant n) :
    ‖Lp.mellinBandLimitedRep c T f x‖ ≤
      (T / Real.pi) ^ ((n : ℝ) / 2) * (∏ i, x i ^ (-c i)) * ‖f‖ := by
  have hbd := norm_mellinBandLimitedRep_le_aux c T f hx
  have hmeas : (mellinVerticalPiMeasure n).real (bandBox n T) = (T / Real.pi) ^ n := by
    rw [Measure.real_def, mellinVerticalPiMeasure_bandBox_of_nonneg n hT,
      ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hT Real.pi_pos.le) n)]
  rwa [hmeas, Real.sqrt_eq_rpow, ← Real.rpow_natCast (T / Real.pi) n,
    ← Real.rpow_mul (div_nonneg hT Real.pi_pos.le), mul_one_div] at hbd

/-- **Sharp reproducing kernel pointwise bound** for continuous `T`-Mellin band-limited functions:
when `0 ≤ T`, `x ∈ mellinPosOrthant n`, and `ContinuousOn f (mellinPosOrthant n)`,
`‖f x‖ ≤ (T / Real.pi) ^ ((n : ℝ) / 2) * (∏ i, x i ^ (-c i)) * xWeightedNormPi c 2 f`. -/
theorem IsMellinBandLimitedPi.norm_apply_le {n : ℕ} {c : Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c T f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) :
    ‖f x‖ ≤ (T / Real.pi) ^ ((n : ℝ) / 2) * (∏ i, x i ^ (-c i)) * xWeightedNormPi c 2 f := by
  rw [hf.eq_mellinBandLimitedRep_of_continuousOn hf_cont x hx,
    xWeightedNormPi_two_toLp_eq hf.memLp_two]
  exact hf.choose_spec.norm_mellinBandLimitedRep_le hT hx

end PointwiseBounds

section RKHSInstance

variable {n : ℕ}

/-- Continuous point evaluation functional on `MeasureTheory.Lp.mellinBandLimitedSubspace c T`
given by `MeasureTheory.Lp.mellinBandLimitedRep`. -/
def mellinBandLimitedEvalCLM (c : Fin n → ℝ) (T : ℝ) (x : mellinPosOrthant n) :
    Lp.mellinBandLimitedSubspace c T →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Lp.mellinBandLimitedRep c T f.1 x.1
      map_add' := fun f g ↦ Lp.mellinBandLimitedRep_add c T f.1 g.1 x.1
      map_smul' := fun a f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact Lp.mellinBandLimitedRep_smul c T a f.1 x.1 }
    (Real.sqrt ((mellinVerticalPiMeasure n).real (bandBox n T)) *
      ∏ i, (x : Fin n → ℝ) i ^ (-c i))
    fun f ↦ by
      simpa only [Submodule.norm_coe, LinearMap.coe_mk, AddHom.coe_mk] using
        norm_mellinBandLimitedRep_le_aux c T f.1 x.2

/-- Canonical Mathlib `RKHS` instance on `MeasureTheory.Lp.mellinBandLimitedSubspace c T` over
`MeasureTheory.mellinPosOrthant n`. -/
instance instRKHSMellinBandLimitedSubspace (c : Fin n → ℝ) (T : ℝ) :
    RKHS ℂ (Lp.mellinBandLimitedSubspace c T) (mellinPosOrthant n) ℂ where
  coeCLM := ContinuousLinearMap.pi (mellinBandLimitedEvalCLM c T)
  coeCLM_injective := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
    have hrep : ∀ x ∈ mellinPosOrthant n, Lp.mellinBandLimitedRep c T f.1 x = 0 := fun x hx ↦ by
      simpa [ContinuousLinearMap.pi_apply, mellinBandLimitedEvalCLM] using congrFun hf ⟨x, hx⟩
    have hae : (f.1 : (Fin n → ℝ) → ℂ) =ᵐ[mellinMeasurePi c] 0 := by
      filter_upwards [f.2.coeFn_ae_eq_mellinBandLimitedRep,
        ae_mellinMeasurePi_iff.2 (ae_restrict_mem (measurableSet_mellinPosOrthant n))] with
        x hx1 hx2
      rw [hx1, hrep x hx2]; rfl
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (mellinMeasurePi c)] with x hx1 hx0
    exact hx1.trans hx0.symm

@[simp, grind =]
theorem mellinBandLimitedSubspace_coe_apply (c : Fin n → ℝ) (T : ℝ)
    (f : Lp.mellinBandLimitedSubspace c T) (x : mellinPosOrthant n) :
    f x = Lp.mellinBandLimitedRep c T f.1 x.1 := by
  change (ContinuousLinearMap.pi (mellinBandLimitedEvalCLM c T) f) x = _
  simp [mellinBandLimitedEvalCLM]

private lemma mellin_kernel_cpow_conj {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    star ((x : ℂ) ^ (-(c : ℂ) + (t : ℂ) * I)) = (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) := by
  have hlog : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hlog, Complex.cpow_def_of_ne_zero hlog,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal, map_add, map_neg,
    Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma mellin_kernel_cpow_pair_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c t : ℝ) :
    (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ (-(c : ℂ) + (t : ℂ) * I) =
      ((x ^ (-c) * y ^ (-c) : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * (Real.log (x / y) : ℂ)) * I) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero hxc, Complex.cpow_def_of_ne_zero hyc, ← Complex.exp_add,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le, Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos hy, Real.log_div hx.ne' hy.ne', ← Real.exp_add, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma integral_Icc_cexp_neg_mul_I {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    (∫ u in Set.Icc (-T) T, Complex.exp (-((u : ℂ) * (a : ℂ)) * I)) =
      ((2 * T * Real.sinc (T * a) : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · by_cases ha : a = 0
    · subst ha; simp [Real.sinc_zero]; ring
    · have haC : -((a : ℂ) * I) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero)
      have hderiv : ∀ u ∈ Set.uIcc (-T) T,
          HasDerivAt
            (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (a : ℂ)) * I) / (-((a : ℂ) * I)))
            (Complex.exp (-((u : ℂ) * (a : ℂ)) * I)) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * (a : ℂ)) * I) (-((a : ℂ) * I)) u := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (a : ℂ)) (a : ℂ) u := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const (a : ℂ)
          simpa using h1.neg.mul_const I
        convert ((Complex.hasDerivAt_exp _).comp u hlin).div_const (-((a : ℂ) * I)) using 1
        · rfl
        · rw [mul_div_cancel_right₀ _ haC]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (-T) T)]
      have harg₁ : -((T : ℂ) * (a : ℂ)) * I = ((-(T * a) : ℝ) : ℂ) * I := by push_cast; ring
      have harg₂ : -(((-T : ℝ) : ℂ) * (a : ℂ)) * I = ((T * a : ℝ) : ℂ) * I := by push_cast; ring
      rw [← sub_div, harg₁, harg₂, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      set z : ℂ := ((T * a : ℝ) : ℂ)
      rw [show (Complex.cos z + -Complex.sin z * I) - (Complex.cos z + Complex.sin z * I) =
          -((2 : ℂ) * I * Complex.sin z) by ring,
        Real.sinc_of_ne_zero (mul_ne_zero hT_pos.ne' ha)]
      dsimp [z]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne', Complex.ofReal_ne_zero.mpr ha,
        Complex.I_ne_zero]

private lemma box_integral_cexp_neg_mul_I {T : ℝ} (hT : 0 ≤ T) (a : Fin n → ℝ) :
    ((2 * Real.pi : ℂ)⁻¹ ^ n) *
        ∫ t in bandBox n T, ∏ i, Complex.exp (-((t i : ℂ) * (a i : ℂ)) * I) =
      (((T / Real.pi) ^ n * mellinSincPi (fun i ↦ (T / Real.pi) * a i) : ℝ) : ℂ) := by
  rw [← integral_indicator (measurableSet_bandBox n T)]
  have hind : (bandBox n T).indicator (fun t : Fin n → ℝ ↦
      ∏ i, Complex.exp (-((t i : ℂ) * (a i : ℂ)) * I)) =
      fun t : Fin n → ℝ ↦
        ∏ i, (Set.Icc (-T) T).indicator
          (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (a i : ℂ)) * I)) (t i) := by
    ext t; by_cases ht : t ∈ bandBox n T
    · rw [Set.indicator_of_mem ht]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (ht i (Set.mem_univ i))
        (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (a i : ℂ)) * I))).symm
    · rw [Set.indicator_of_notMem ht]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, t i ∉ Set.Icc (-T) T := by
        by_contra hall; push Not at hall; exact ht fun i _ ↦ hall i
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi
          (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (a i : ℂ)) * I)))).symm
  rw [hind, integral_fintype_prod_volume_eq_prod (fun i (u : ℝ) ↦
    (Set.Icc (-T) T).indicator (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (a i : ℂ)) * I)) u)]
  have h1d : ∀ i : Fin n,
      (∫ u : ℝ, (Set.Icc (-T) T).indicator
        (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (a i : ℂ)) * I)) u) =
        ((2 * T * Real.sinc (T * a i) : ℝ) : ℂ) := fun i ↦ by
    rw [integral_indicator measurableSet_Icc, integral_Icc_cexp_neg_mul_I hT (a i)]
  have hc : ((2 * Real.pi : ℂ)⁻¹ ^ n) = (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [h1d]; rw [hc, ← Complex.ofReal_prod, ← Complex.ofReal_mul]; congr 1
  have hprod : ∏ i : Fin n, (2 * T * Real.sinc (T * a i)) =
      (2 * T) ^ n * mellinSincPi (fun i ↦ (T / Real.pi) * a i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mellinSincPi_apply]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [show Real.pi * ((T / Real.pi) * a i) = T * a i by field_simp [Real.pi_ne_zero]]
  rw [hprod, ← mul_assoc, ← mul_pow]; congr 2; field_simp [Real.two_pi_pos.ne']

/-- Explicit reproducing kernel formula for `MeasureTheory.Lp.mellinBandLimitedSubspace c T`
when `0 ≤ T`. -/
theorem kernel_mellinBandLimitedSubspace (c : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x y : mellinPosOrthant n) :
    RKHS.kernel (Lp.mellinBandLimitedSubspace c T) x y 1 =
      ((T / Real.pi : ℝ) ^ n : ℂ) *
        (((∏ i, (x : Fin n → ℝ) i ^ (-c i)) * (∏ i, (y : Fin n → ℝ) i ^ (-c i)) *
          mellinSincPi (fun i ↦ (T / Real.pi) * Real.log ((x : Fin n → ℝ) i /
            (y : Fin n → ℝ) i)) : ℝ) : ℂ) := by
  have hx : ∀ i : Fin n, 0 < (x : Fin n → ℝ) i := mem_mellinPosOrthant.1 x.2
  have hy : ∀ i : Fin n, 0 < (y : Fin n → ℝ) i := mem_mellinPosOrthant.1 y.2
  let ψ₀ : (Fin n → ℝ) → ℂ :=
    fun t ↦ ∏ i, ((y : Fin n → ℝ) i : ℂ) ^ (-(c i : ℂ) + (t i : ℂ) * I)
  let ψ : (Fin n → ℝ) → ℂ := (bandBox n T).indicator ψ₀
  have hψ₀_cont : Continuous ψ₀ := by
    refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
    have hce : (fun t : Fin n → ℝ ↦ ((y : Fin n → ℝ) i : ℂ) ^ (-(c i : ℂ) + (t i : ℂ) * I)) =
        fun t ↦ Complex.exp (Complex.log ((y : Fin n → ℝ) i) * (-(c i : ℂ) + (t i : ℂ) * I)) :=
      funext fun _ ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hy i).ne') _
    rw [hce]; fun_prop
  have hψ_mem : MemLp ψ 2 (mellinVerticalPiMeasure n) := by
    have _ : IsFiniteMeasure ((mellinVerticalPiMeasure n).restrict (bandBox n T)) :=
      isFiniteMeasure_restrict.2 (mellinVerticalPiMeasure_bandBox_lt_top n T).ne
    refine (memLp_indicator_iff_restrict (measurableSet_bandBox n T).nullMeasurableSet).2 ?_
    refine MemLp.of_bound hψ₀_cont.aestronglyMeasurable (∏ i, (y : Fin n → ℝ) i ^ (-c i))
      (.of_forall fun t ↦ ?_)
    dsimp [ψ₀]; rw [Complex.norm_prod]
    exact le_of_eq <| Finset.prod_congr rfl fun i _ ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy i)]; simp
  let kyLp : Lp ℂ 2 (mellinMeasurePi c) := (mellinPlancherelPiₗᵢ c).symm (hψ_mem.toLp ψ)
  have hky_mem : kyLp ∈ Lp.mellinBandLimitedSubspace c T := by
    rw [Lp.mem_mellinBandLimitedSubspace, Lp.isMellinBandLimitedPi_iff,
      (mellinPlancherelPiₗᵢ c).apply_symm_apply]
    filter_upwards [hψ_mem.coeFn_toLp] with t ht hlt
    rw [ht]; exact Set.indicator_of_notMem (notMem_bandBox_iff.2 hlt) _
  let ky : Lp.mellinBandLimitedSubspace c T := ⟨kyLp, hky_mem⟩
  have hker_eq : RKHS.kerFun (Lp.mellinBandLimitedSubspace c T) y 1 = ky := by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one,
      mellinBandLimitedSubspace_coe_apply, Submodule.coe_inner, eq_comm]
    change ⟪kyLp, f.1⟫_ℂ = Lp.mellinBandLimitedRep c T f.1 y.1
    rw [← inner_mellinPlancherelPiₗᵢ c kyLp f.1,
      (mellinPlancherelPiₗᵢ c).apply_symm_apply, L2.inner_def]
    have hinner :
        (fun t : Fin n → ℝ ↦ ⟪(hψ_mem.toLp ψ) t, (mellinPlancherelPiₗᵢ c f.1) t⟫_ℂ) =ᵐ[
          mellinVerticalPiMeasure n]
          (bandBox n T).indicator (fun t ↦
            (∏ i, ((y : Fin n → ℝ) i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) *
              (mellinPlancherelPiₗᵢ c f.1) t) := by
      filter_upwards [hψ_mem.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, mul_comm]
      by_cases hm : t ∈ bandBox n T
      · simp only [ψ, ψ₀, Set.indicator_of_mem hm, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ mellin_kernel_cpow_conj (hy i) (c i) (t i)
      · simp [ψ, hm]
    rw [integral_congr_ae hinner, integral_indicator (measurableSet_bandBox n T),
      Lp.mellinBandLimitedRep_def]
    exact setIntegral_bandBox_mellinVerticalPiMeasure T _
  rw [← RKHS.kerFun_apply, hker_eq, mellinBandLimitedSubspace_coe_apply,
    Lp.mellinBandLimitedRep_def]
  have hfHat_ky : (mellinPlancherelPiₗᵢ c ky.1 : (Fin n → ℝ) → ℂ) =ᵐ[volume] ψ := by
    have h : mellinPlancherelPiₗᵢ c kyLp = hψ_mem.toLp ψ :=
      (mellinPlancherelPiₗᵢ c).apply_symm_apply _
    exact ae_mellinVerticalPiMeasure_iff.1 (by
      filter_upwards [hψ_mem.coeFn_toLp] with t ht
      change (mellinPlancherelPiₗᵢ c kyLp : (Fin n → ℝ) → ℂ) t = ψ t
      rw [h, ht])
  change ((2 * Real.pi : ℂ)⁻¹ ^ n) • ∫ t in bandBox n T, _ = _
  have hint_eq : (∫ t in bandBox n T,
      (∏ i, ((x : Fin n → ℝ) i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) *
        (mellinPlancherelPiₗᵢ c ky.1 : (Fin n → ℝ) → ℂ) t) =
      (((∏ i, (x : Fin n → ℝ) i ^ (-c i)) * (∏ i, (y : Fin n → ℝ) i ^ (-c i)) : ℝ) : ℂ) *
        ∫ t in bandBox n T,
          ∏ i, Complex.exp (-((t i : ℂ) * (Real.log ((x : Fin n → ℝ) i /
            (y : Fin n → ℝ) i) : ℂ)) * I) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae (measurableSet_bandBox n T) ?_
    filter_upwards [hfHat_ky] with t ht htb
    rw [ht]; simp only [ψ, ψ₀, Set.indicator_of_mem htb, ← Finset.prod_mul_distrib]
    have hfac : (∏ i : Fin n,
        ((x : Fin n → ℝ) i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I)) *
          ((y : Fin n → ℝ) i : ℂ) ^ (-(c i : ℂ) + (t i : ℂ) * I)) =
        ∏ i : Fin n, (((x : Fin n → ℝ) i ^ (-c i) * (y : Fin n → ℝ) i ^ (-c i) : ℝ) : ℂ) *
          Complex.exp (-((t i : ℂ) * (Real.log ((x : Fin n → ℝ) i /
            (y : Fin n → ℝ) i) : ℂ)) * I) :=
      Finset.prod_congr rfl fun i _ ↦ mellin_kernel_cpow_pair_mul (hx i) (hy i) (c i) (t i)
    rw [hfac, Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_mul_distrib]
  rw [hint_eq, smul_eq_mul, mul_left_comm, box_integral_cexp_neg_mul_I hT]
  push_cast; ring

end RKHSInstance

end RepresentativeAndRKHS

/-! ### Non-vacuity, sharpness, and log-Gaussian witnesses -/

section Witnesses

private theorem integrable_cexp_neg_pi_mul_norm_sq (n : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
    MemLp (fun u : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let g1 : ℝ → ℂ := fun t ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)
  have hg1_eq : g1 = fun t : ℝ ↦ (Real.exp (-Real.pi * t ^ 2) : ℂ) := funext fun t ↦ by
    dsimp [g1]
    rw [show (-(Real.pi : ℂ) * (t : ℂ) ^ 2) = ((-Real.pi * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  have hg1_int : Integrable g1 volume := hg1_eq ▸ (integrable_exp_neg_mul_sq Real.pi_pos).ofReal
  have hg_prod : Integrable (fun u : Fin n → ℝ ↦ ∏ i : Fin n, g1 (u i)) volume :=
    Integrable.fintype_prod fun _ ↦ hg1_int
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin n),
      (‖u‖ : ℂ) ^ 2 = ∑ i : Fin n, (WithLp.ofLp u i : ℂ) ^ 2 := fun u ↦ by
    have hr : ‖u‖ ^ 2 = ∑ i : Fin n, WithLp.ofLp u i ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    exact_mod_cast hr
  have hcomp : (fun u : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2)) =
      (fun u : Fin n → ℝ ↦ ∏ i : Fin n, g1 (u i)) ∘ WithLp.ofLp := by
    ext u; dsimp [g1, Function.comp_apply]
    rw [← Complex.exp_sum, ← Finset.mul_sum, hnorm_sq u]
  have hint : Integrable
      (fun u : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hcomp ▸ (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable hg_prod
  have hsq_prod : Integrable (fun u : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(2 * Real.pi) * u i ^ 2))
      volume :=
    Integrable.fintype_prod fun _ ↦
      integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hnorm_re : ∀ u : EuclideanSpace ℝ (Fin n),
      (-(Real.pi : ℂ) * (‖u‖ : ℂ) ^ 2).re = -Real.pi * ∑ i : Fin n, WithLp.ofLp u i ^ 2 :=
    fun u ↦ by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
        PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hsq_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2)‖ ^ 2) =
      (fun u : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(2 * Real.pi) * u i ^ 2)) ∘ WithLp.ofLp := by
    ext u; dsimp [Function.comp_apply]
    rw [← Real.exp_sum, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; rw [hnorm_re u, Nat.cast_ofNat, Finset.mul_sum]
    exact (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsq_int : Integrable
      (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2)‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hsq_eq ▸ (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable hsq_prod
  exact ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr hsq_int⟩

/-- **Non-vacuity and sharpness witness**: for every `n : ℕ`, `c : Fin n → ℝ`, and `0 < T`, the
cardinal sinc-power kernel `f x = (T / π)^n (∏ i, x_i^(-c_i)) mellinSincPi (i ↦ (T / π) log (x_i))`
is continuous on `mellinPosOrthant n`, satisfies `IsMellinBandLimitedPi c T f`, has nonzero
weighted `L²` norm, and saturates the reproducing-kernel pointwise bound at `x = fun _ ↦ 1`. -/
theorem exists_nonzero_isMellinBandLimitedPi {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ f : (Fin n → ℝ) → ℂ, ContinuousOn f (mellinPosOrthant n) ∧
      IsMellinBandLimitedPi c T f ∧ xWeightedNormPi c 2 f ≠ 0 ∧
      ‖f (fun _ ↦ 1)‖ =
        (T / Real.pi) ^ ((n : ℝ) / 2) * (∏ i, (1 : ℝ) ^ (-c i)) * xWeightedNormPi c 2 f := by
  let f : (Fin n → ℝ) → ℂ := fun x ↦
    (((T / Real.pi) ^ n * (∏ i, x i ^ (-c i)) *
      mellinSincPi (fun i ↦ (T / Real.pi) * Real.log (x i)) : ℝ) : ℂ)
  have hf_cont : ContinuousOn f (mellinPosOrthant n) := by
    refine Complex.continuous_ofReal.comp_continuousOn <| (continuousOn_const.mul ?_).mul ?_
    · exact continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).continuousOn.rpow_const fun x hx ↦
          Or.inl (mem_mellinPosOrthant.1 hx i).ne'
    · exact continuous_mellinSincPi.comp_continuousOn <|
        continuousOn_pi.2 fun i ↦ continuousOn_const.mul <|
          (continuous_apply i).continuousOn.log fun x hx ↦ (mem_mellinPosOrthant.1 hx i).ne'
  let onePt : mellinPosOrthant n := ⟨1, mem_mellinPosOrthant.2 fun _ ↦ zero_lt_one⟩
  let k₁ : Lp.mellinBandLimitedSubspace c T :=
    RKHS.kerFun (Lp.mellinBandLimitedSubspace c T) onePt 1
  have hker_eval : ∀ x ∈ mellinPosOrthant n,
      Lp.mellinBandLimitedRep c T k₁.1 x = f x := fun x hx ↦ by
    have hk := kernel_mellinBandLimitedSubspace c hT.le ⟨x, hx⟩ onePt
    rw [← RKHS.kerFun_apply] at hk
    change k₁ ⟨x, hx⟩ = _ at hk
    rw [mellinBandLimitedSubspace_coe_apply] at hk
    refine hk.trans ?_
    dsimp [f, onePt]; simp; ring
  have hae_f : (k₁.1 : (Fin n → ℝ) → ℂ) =ᵐ[mellinMeasurePi c] f := by
    filter_upwards [k₁.2.coeFn_ae_eq_mellinBandLimitedRep,
      ae_mellinMeasurePi_iff.2 (ae_restrict_mem (measurableSet_mellinPosOrthant n))] with x hx1 hx2
    rw [hx1, hker_eval x hx2]
  have hf_mem : MemLp f 2 (mellinMeasurePi c) := (Lp.memLp k₁.1).ae_eq hae_f
  have hto_eq : hf_mem.toLp f = k₁.1 := Lp.ext (hf_mem.coeFn_toLp.trans hae_f.symm)
  have hf_bl : IsMellinBandLimitedPi c T f :=
    (isMellinBandLimitedPi_iff_lp hf_mem).2 (hto_eq ▸ k₁.2)
  have hnorm_sq : xWeightedNormPi c 2 f ^ 2 = (T / Real.pi) ^ n := by
    rw [xWeightedNormPi_two_toLp_eq hf_mem, hto_eq]
    change ‖k₁‖ ^ 2 = (T / Real.pi) ^ n
    have hre : ‖k₁‖ ^ 2 = RCLike.re ⟪k₁, k₁⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) k₁).symm
    rw [hre, RKHS.inner_kerFun, RCLike.inner_apply, one_mul]
    change ((starRingEnd ℂ) (k₁ onePt)).re = (T / Real.pi) ^ n
    rw [Complex.conj_re, mellinBandLimitedSubspace_coe_apply, hker_eval 1 onePt.2]
    dsimp [f]; simp [show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl]
  have hnorm_f : xWeightedNormPi c 2 f = (T / Real.pi) ^ ((n : ℝ) / 2) := by
    rw [← Real.sqrt_sq (xWeightedNormPi_nonneg c 2 f), hnorm_sq, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (T / Real.pi) n, ← Real.rpow_mul (div_nonneg hT.le Real.pi_pos.le),
      mul_one_div]
  have hTpi : 0 < T / Real.pi := div_pos hT Real.pi_pos
  refine ⟨f, hf_cont, hf_bl, ?_, ?_⟩
  · rw [hnorm_f]; exact (Real.rpow_pos_of_pos hTpi _).ne'
  · have hf1 : f (fun _ ↦ 1) = (((T / Real.pi) ^ n : ℝ) : ℂ) := by
      dsimp [f]; simp [show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl]
    rw [hf1, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hTpi.le n), hnorm_f]
    simp only [Real.one_rpow, Finset.prod_const_one, mul_one]
    rw [← Real.rpow_add hTpi, add_halves, Real.rpow_natCast]

/-- **Negative witness**: for every `n` with `[NeZero n]`, every weight `c : Fin n → ℝ`, and every
bandwidth `T : ℝ`, the log-Gaussian `x ↦ (∏ i, x i ^ (-c i)) * exp (-π ∑ i, (log (x i))^2)`
belongs to `MemXWeightedLpPi c 2` and is NOT `T`-Mellin band-limited. -/
theorem not_isMellinBandLimitedPi_logGaussian {n : ℕ} [NeZero n] (c : Fin n → ℝ) (T : ℝ) :
    let f : (Fin n → ℝ) → ℂ := fun x ↦
      (((∏ i, x i ^ (-c i)) * Real.exp (-(Real.pi * ∑ i, Real.log (x i) ^ 2)) : ℝ) : ℂ)
    MemXWeightedLpPi c 2 f ∧ ¬ IsMellinBandLimitedPi c T f := by
  intro f
  have hpull : (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) =
      fun u ↦ Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2) := by
    ext u
    rw [mellinLogPullbackPi_apply, Complex.real_smul]
    dsimp [f]
    have hprod : Real.exp (-∑ i, c i * WithLp.ofLp u i) *
        ∏ i, (Real.exp (-WithLp.ofLp u i)) ^ (-c i) = 1 := by
      have hterm : ∀ i : Fin n, (Real.exp (-WithLp.ofLp u i)) ^ (-c i) =
          Real.exp (c i * WithLp.ofLp u i) := fun i ↦ by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
      simp_rw [hterm, ← Real.exp_sum, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← Complex.ofReal_mul, ← mul_assoc, hprod, one_mul]
    simp only [Real.log_exp, neg_sq]
    rw [Complex.ofReal_exp]; congr 1
    rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]; push_cast; ring
  obtain ⟨hint_euc, hmem_euc⟩ := integrable_cexp_neg_pi_mul_norm_sq n
  have hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ)) :=
    mellinConvergentPi_iff_integrable_euclideanSpace.2 (by
      simpa only [Complex.ofReal_re, hpull] using hint_euc)
  have hf₂ : MemLp f 2 (mellinMeasurePi c) :=
    memLp_two_mellinMeasurePi_iff_euclideanSpace.2 (hpull ▸ hmem_euc)
  refine ⟨memXWeightedLpPi_two_iff.2 hf₂, fun hbl ↦ ?_⟩
  have hae := (isMellinBandLimitedPi_iff_mellinPi hf₁ hf₂).1 hbl
  have hmellin_ne : ∀ t : Fin n → ℝ,
      mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) ≠ 0 := fun t ↦ by
    rw [mellinPi_eq_fourier_mellinLogPullbackPi]
    have hre : (fun i : Fin n ↦ ((c i : ℂ) + (t i : ℂ) * I).re) = c := by ext i; simp
    have him : (fun i : Fin n ↦ ((c i : ℂ) + (t i : ℂ) * I).im / (2 * Real.pi)) =
        fun i ↦ t i / (2 * Real.pi) := by ext i; simp
    rw [hre, him, hpull, fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos),
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul]
    exact Complex.exp_ne_zero _
  let U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioi (max T 0)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hU_ne : U.Nonempty := ⟨fun _ ↦ max T 0 + 1, fun _ _ ↦ by simp⟩
  rw [ae_iff] at hae
  have hU_null : volume U = 0 := by
    refine measure_mono_null ?_ hae
    intro t ht h
    have ht0 : T < |t 0| := by
      have hgt : max T 0 < t 0 := ht 0 (Set.mem_univ 0)
      rw [abs_of_pos (lt_of_le_of_lt (le_max_right T 0) hgt)]
      exact lt_of_le_of_lt (le_max_left T 0) hgt
    exact hmellin_ne t (h ⟨0, ht0⟩)
  exact (hU_open.measure_pos volume hU_ne).ne' hU_null

end Witnesses

end MeasureTheory
