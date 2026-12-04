module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Analysis.Bochner.LevyInversion
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.CharFun.PosDef
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Characteristic Functions: Bochner Positivity, Moment Taylor, Lévy Inversion, and Pólya's Criterion

Unified analytic foundation for characteristic functions of real Borel measures under standard
Lean axioms, building on `Mathlib`, `TauCeti`, and `PaperLib.Analysis.Bochner.LevyInversion`.

## Main definitions

* `expTaylorPoly`: the `k`-term complex exponential Taylor polynomial `∑ j < k, z^j / j!`.
* `tentFunction`: the normalized triangular Fejér/Pólya tent kernel `t ↦ max (1 - |t| / a) 0`.

## Main results

1. **Analytic, symmetry, and Hermitian/Bochner positive-definiteness API**:
   `charFun_zero_eq_one`, `norm_charFun_le_one`, `charFun_uniformContinuous`, `charFun_conv_mul`,
   `charFun_affine`, `charFun_im_eq_zero_of_symmetric`, `charFun_real_of_symmetric`,
   `measure_eq_of_charFun_eq`, `charFun_quadForm_eq_integral_norm_sq`,
   `charFun_quadForm_re_nonneg`, `charFun_positiveDefinite_hermitian`.
2. **Sharp `k`-th moment Taylor expansion and second-order cumulant expansion**:
   `norm_exp_mul_I_sub_taylor_le_pow`, `norm_exp_mul_I_sub_taylor_le_min`,
   `norm_charFun_sub_taylorSum_le`, `charFun_sub_taylorSum_isBigO`,
   `charFun_sub_taylorSum_isLittleO`, `charFun_secondOrder_isLittleO`,
   `cumulant_secondOrder_isLittleO`.
3. **Lévy Fourier–Stieltjes inversion and continuity-interval recovery**:
   `levyFourierInversion_general`, `levyFourierInversion_explicit_quotient`,
   `levyFourierInversion_continuityInterval`, `levyFourierInversion_continuityInterval_Ioo`,
   `levyFourierInversion_continuityInterval_Icc`,
   `levyFourierInversion_density_of_integrable_charFun`.
4. **Lévy's tail truncation inequality**:
   `truncationTailBound_via_charFun`, `truncationTailBound_lt_via_charFun`,
   `truncationTailBound_radius_via_charFun`.
5. **Pólya's criterion via triangular tent kernels and corollaries**:
   `tentFunction_autocorrelation`, `tentFunction_positiveDefinite`,
   `polyaEvenConvex_positiveDefinite`, `polyaEvenConvex_isCharacteristicFunction`,
   `polyaEvenConvex_tendsto_zero_isCharacteristicFunction`,
   `tentFunction_isCharacteristicFunction`, `laplace_expNegAbs_isCharacteristicFunction`.

## References

* G. Pólya, *Remarks on Characteristic Functions*, Proceedings of the Berkeley Symposium on
  Mathematical Statistics and Probability, University of California Press, 1949, 115–123.
* N. G. Ushakov, *Selected Topics in Characteristic Functions*, De Gruyter, 1999,
  DOI `10.1515/9783110935981`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* S. Bochner, *Harmonic Analysis and the Theory of Probability*, University of California Press,
  1955, DOI `10.1525/9780520345294`.
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics ComplexConjugate ComplexOrder Topology

namespace PaperLib.Probability.CharacteristicFunction

private theorem integrable_finsetSum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩

/-! ### Section 1: Analytic, Symmetry, and Hermitian / Bochner API -/

/-- The characteristic function of a probability measure on `ℝ` equals `1` at the origin. -/
theorem charFun_zero_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    charFun μ 0 = 1 := by
  simp [MeasureTheory.charFun_zero]

/-- The characteristic function of a probability measure on `ℝ` has modulus at most `1`. -/
theorem norm_charFun_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖charFun μ t‖ ≤ 1 :=
  MeasureTheory.norm_charFun_le_one t

/-- The characteristic function of any finite Borel measure on `ℝ` is uniformly continuous. -/
theorem charFun_uniformContinuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    UniformContinuous (charFun μ) :=
  (TauCeti.isPositiveDefiniteSub_charFun (μ := μ)).uniformContinuous_of_continuousAt_zero
    MeasureTheory.continuous_charFun.continuousAt

/-- The characteristic function of the convolution of two finite Borel measures on `ℝ`
equals the pointwise product of their characteristic functions. -/
theorem charFun_conv_mul (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ ∗ ν) t = charFun μ t * charFun ν t :=
  MeasureTheory.charFun_conv t

/-- Affine transformation law for characteristic functions of real Borel measures:
pushing `μ` forward by `x ↦ a * x + b` multiplies `charFun μ (a * t)` by `exp (i b t)`. -/
theorem charFun_affine (μ : Measure ℝ) (a b t : ℝ) :
    charFun (μ.map (fun x : ℝ ↦ a * x + b)) t =
      Complex.exp ((b * t : ℝ) * Complex.I) * charFun μ (a * t) := by
  have hcomp : (fun x : ℝ ↦ a * x + b) = (fun y : ℝ ↦ y + b) ∘ (fun x : ℝ ↦ a * x) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    MeasureTheory.charFun_map_add_const, MeasureTheory.charFun_map_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  ring_nf

/-- If a Borel measure `μ` on `ℝ` is symmetric (`μ.map (-·) = μ`), then `charFun μ` is
real-valued everywhere. -/
theorem charFun_im_eq_zero_of_symmetric (μ : Measure ℝ)
    (hsym : μ.map (fun x : ℝ ↦ -x) = μ) (t : ℝ) :
    (charFun μ t).im = 0 := by
  have hneg_eq : charFun μ (-t) = charFun μ t := by
    have hmul : (fun x : ℝ ↦ -x) = (fun x : ℝ ↦ (-1 : ℝ) * x) := funext fun x ↦ by ring
    have h1 := MeasureTheory.charFun_map_mul (μ := μ) (-1 : ℝ) t
    rw [← hmul, hsym] at h1
    simpa [neg_one_mul] using h1.symm
  have hconj : starRingEnd ℂ (charFun μ t) = charFun μ t := by
    rw [← MeasureTheory.charFun_neg, hneg_eq]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- If a finite Borel measure `μ` on `ℝ` is symmetric (`μ.map (-·) = μ`), then `charFun μ`
has vanishing imaginary part and is given by the cosine integral `∫ x, cos (t * x) ∂μ`. -/
theorem charFun_real_of_symmetric (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsym : μ.map (fun x : ℝ ↦ -x) = μ) (t : ℝ) :
    (charFun μ t).im = 0 ∧ charFun μ t = ((∫ x : ℝ, Real.cos (t * x) ∂μ : ℝ) : ℂ) := by
  have him : (charFun μ t).im = 0 := charFun_im_eq_zero_of_symmetric μ hsym t
  refine ⟨him, ?_⟩
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le
  have hre : (charFun μ t).re = ∫ x : ℝ, Real.cos (t * x) ∂μ := by
    rw [MeasureTheory.charFun_apply_real]
    have hcomm := Complex.reCLM.integral_comp_comm hint
    have hre_pt : ∀ x : ℝ,
        Complex.reCLM (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) = Real.cos (t * x) := by
      intro x
      change (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).re = Real.cos (t * x)
      rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simpa [hre_pt] using hcomm.symm
  apply Complex.ext <;> simp [hre, him]

/-- Uniqueness theorem: two finite Borel measures on `ℝ` with identical characteristic functions
are equal. -/
theorem measure_eq_of_charFun_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : ℝ, charFun μ t = charFun ν t) : μ = ν :=
  Measure.ext_of_charFun (funext h)

/-- Integral square identity for the Bochner quadratic form of a characteristic function on `ℝ`. -/
theorem charFun_quadForm_eq_integral_norm_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * charFun μ (t i - t j) =
      ((∫ x : ℝ, ‖∑ i ∈ s, c i * Complex.exp ((t i * x : ℝ) * Complex.I)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simpa [RCLike.inner_apply, Complex.ofReal_mul] using
    TauCeti.charFun_sum_mul_conj_eq_integral (μ := μ) s c t

/-- Nonnegativity of the real part of the Bochner quadratic form for a characteristic function. -/
theorem charFun_quadForm_re_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → ℝ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * charFun μ (t i - t j)).re := by
  rw [charFun_quadForm_eq_integral_norm_sq, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Hermitian symmetry and Bochner positive-definiteness of the characteristic function of any
Borel measure on `ℝ`. -/
theorem charFun_positiveDefinite_hermitian (μ : Measure ℝ) :
    (∀ t : ℝ, charFun μ (-t) = starRingEnd ℂ (charFun μ t)) ∧
    (∀ {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * charFun μ (t i - t j)) :=
  ⟨fun t ↦ MeasureTheory.charFun_neg t,
    fun s c t ↦ TauCeti.charFun_sum_mul_conj_nonneg (μ := μ) s c t⟩

/-! ### Section 2: Sharp `k`-th Moment Taylor Expansion and Cumulant Expansion -/

/-- The `k`-term complex exponential Taylor polynomial `∑_{j < k} z^j / j!`. -/
noncomputable def expTaylorPoly (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, z ^ j / (j.factorial : ℂ)

/-- Unfolding identity for `expTaylorPoly`. -/
theorem expTaylorPoly_def (k : ℕ) (z : ℂ) :
    expTaylorPoly k z = ∑ j ∈ Finset.range k, z ^ j / (j.factorial : ℂ) := by
  rfl

/-- At `k = 0`, `expTaylorPoly` vanishes identically. -/
@[simp]
theorem expTaylorPoly_zero (z : ℂ) : expTaylorPoly 0 z = 0 := by
  simp [expTaylorPoly_def]

/-- Recurrence relation for `expTaylorPoly`. -/
@[simp]
theorem expTaylorPoly_succ (k : ℕ) (z : ℂ) :
    expTaylorPoly (k + 1) z = expTaylorPoly k z + z ^ k / (k.factorial : ℂ) := by
  simp [expTaylorPoly_def, Finset.sum_range_succ]

private noncomputable def expRem (k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.I) -
    ∑ j ∈ Finset.range k, ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)

private theorem expRem_neg (k : ℕ) (u : ℝ) :
    expRem k (-u) = starRingEnd ℂ (expRem k u) := by
  unfold expRem
  simp only [map_sub, map_sum, map_div₀, map_pow, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_natCast, Complex.ofReal_neg]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  · congr 1; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring

private theorem expRem_succ_zero (k : ℕ) : expRem (k + 1) 0 = 0 := by
  unfold expRem
  rw [Finset.sum_range_succ']
  simp

private theorem hasDerivAt_expRem_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (expRem (k + 1)) (Complex.I * expRem k u) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((u : ℂ) * Complex.I)) u := by
    simpa [mul_comm] using hlin.cexp
  have hpoly : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
      (Complex.I * ∑ j ∈ Finset.range k, ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) u := by
    refine (HasDerivAt.fun_sum fun j _ ↦ (hlin.pow j).div_const (j.factorial : ℂ)).congr_deriv ?_
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero j
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp only [Nat.add_sub_cancel]
    field_simp [hj]
  refine (hexp.sub hpoly).congr_deriv ?_
  unfold expRem
  ring

private theorem norm_expRem_le_of_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖expRem k x‖ ≤ x ^ k / (k.factorial : ℝ) := by
  induction k generalizing x with
  | zero =>
    unfold expRem
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact (Complex.norm_exp_ofReal_mul_I x).le
  | succ k ih =>
    have hftc : ∫ u in (0 : ℝ)..x, Complex.I * expRem k u = expRem (k + 1) x := by
      have hcont : Continuous (fun u : ℝ ↦ Complex.I * expRem k u) := by
        unfold expRem; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_expRem_succ k u) (hcont.intervalIntegrable 0 x),
        expRem_succ_zero, sub_zero]
    rw [← hftc]
    have hpow_cont : Continuous (fun u : ℝ ↦ u ^ k / (k.factorial : ℝ)) := by fun_prop
    have hle := intervalIntegral.norm_integral_le_of_norm_le hx
      (Filter.Eventually.of_forall fun u hu ↦ by
        change ‖Complex.I * expRem k u‖ ≤ u ^ k / (k.factorial : ℝ)
        rw [norm_mul, Complex.norm_I, one_mul]
        exact ih hu.1.le)
      (hpow_cont.intervalIntegrable (μ := volume) 0 x)
    have hpow_int : ∫ u in (0 : ℝ)..x, u ^ k / (k.factorial : ℝ) =
        x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / ((k + 1).factorial : ℝ))
            (u ^ k / (k.factorial : ℝ)) u := by
        intro u _
        refine ((hasDerivAt_pow (k + 1) u).div_const _).congr_deriv ?_
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        field_simp [hk1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hpow_cont.intervalIntegrable 0 x)]
      simp [zero_pow (Nat.succ_ne_zero k)]
    exact hle.trans hpow_int.le

/-- Sharp elementary Taylor remainder bound for `exp (i x)`:
`‖exp (x * I) - ∑_{j < k} (x * I)^j / j!‖ ≤ |x|^k / k!` for all `k : ℕ` and `x : ℝ`. -/
theorem norm_exp_mul_I_sub_taylor_le_pow (k : ℕ) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range k, ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤
      |x| ^ k / (k.factorial : ℝ) := by
  change ‖expRem k x‖ ≤ |x| ^ k / (k.factorial : ℝ)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact norm_expRem_le_of_nonneg k hx
  · rw [abs_of_nonpos hx, show ‖expRem k x‖ = ‖expRem k (-x)‖ by rw [expRem_neg, Complex.norm_conj]]
    exact norm_expRem_le_of_nonneg k (neg_nonneg.mpr hx)

/-- Sharp two-branch Taylor remainder bound for `exp (i x)` (`1 ≤ k`):
`‖exp (x * I) - ∑_{j < k} (x * I)^j / j!‖ ≤ min (|x|^k / k!) (2 * |x|^{k-1} / (k-1)!)`. -/
theorem norm_exp_mul_I_sub_taylor_le_min {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range k, ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤
      min (|x| ^ k / (k.factorial : ℝ))
        (2 * |x| ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
  refine le_min (norm_exp_mul_I_sub_taylor_le_pow k x) ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  change ‖Complex.exp ((x : ℂ) * Complex.I) -
      ∑ j ∈ Finset.range (m + 1), ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤
    2 * |x| ^ m / (m.factorial : ℝ)
  rw [Finset.sum_range_succ, ← sub_sub]
  have h2 := norm_exp_mul_I_sub_taylor_le_pow m x
  have h3 : ‖((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ = |x| ^ m / (m.factorial : ℝ) := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_natCast]
  calc
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range m, ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) -
        ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖
      ≤ ‖Complex.exp ((x : ℂ) * Complex.I) -
          ∑ j ∈ Finset.range m, ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ +
        ‖((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ := norm_sub_le _ _
    _ ≤ |x| ^ m / (m.factorial : ℝ) + |x| ^ m / (m.factorial : ℝ) := add_le_add h2 h3.le
    _ = 2 * |x| ^ m / (m.factorial : ℝ) := by ring

private theorem integrable_abs_pow_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {j k : ℕ}
    (hjk : j ≤ k) (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ j) μ := by
  refine ((integrable_const (1 : ℝ)).add hmom).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) j)]
  dsimp only [Pi.add_apply]
  rcases le_total |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, pow_nonneg (abs_nonneg x) k]
  · linarith [pow_le_pow_right₀ hx hjk]

private theorem integrable_pow_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {j k : ℕ} (hjk : j ≤ k) (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) μ) :
    Integrable (fun x : ℝ ↦ x ^ j) μ :=
  (integrable_abs_pow_of_le hjk hmom).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_pow])

private theorem charFun_sub_taylorSum_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {n k : ℕ} (hnk : ∀ j < n, j ≤ k) (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (t : ℝ) :
    charFun μ t -
        ∑ j ∈ Finset.range n,
          ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ) =
      ∫ x : ℝ, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range n, ((t : ℂ) * (x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) ∂μ := by
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le
  have hint_term : ∀ j ∈ Finset.range n,
      Integrable (fun x : ℝ ↦ ((t : ℂ) * (x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) μ := by
    intro j hj
    have hpow := integrable_pow_of_integrable_abs_pow (hnk j (Finset.mem_range.mp hj)) hmom
    refine ((Complex.ofRealCLM.integrable_comp hpow).const_mul
      (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) * ((x ^ j : ℝ) : ℂ) = _
    push_cast
    ring
  have hsum_eq :
      ∑ j ∈ Finset.range n,
        ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ) =
      ∫ x : ℝ, ∑ j ∈ Finset.range n,
        ((t : ℂ) * (x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) ∂μ := by
    rw [MeasureTheory.integral_finsetSum _ hint_term]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpow := integrable_pow_of_integrable_abs_pow (hnk j (Finset.mem_range.mp hj)) hmom
    have hcast : ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ) = ∫ x : ℝ, ((x ^ j : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hpow).symm
    rw [hcast, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by push_cast; ring)
  rw [MeasureTheory.charFun_apply_real, hsum_eq,
    ← integral_sub hint_exp (integrable_finsetSum _ hint_term)]

/-- Exact remainder bound for the `k`-term characteristic function Taylor expansion under a finite
`k`-th absolute moment (`k : ℕ`). -/
theorem norm_charFun_sub_taylorSum_le (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ}
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (t : ℝ) :
    ‖charFun μ t -
        ∑ j ∈ Finset.range k,
          ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ)‖ ≤
      (|t| ^ k / (k.factorial : ℝ)) * ∫ x : ℝ, |x| ^ k ∂μ := by
  rw [charFun_sub_taylorSum_eq_integral μ (fun _ hj ↦ hj.le) hmom t]
  have hnorm_le :
      ‖∫ x : ℝ, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) -
          ∑ j ∈ Finset.range k, ((t : ℂ) * (x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) ∂μ‖ ≤
      ∫ x : ℝ, (|t| ^ k / (k.factorial : ℝ)) * |x| ^ k ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hmom.const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpt := norm_exp_mul_I_sub_taylor_le_pow k (t * x)
    have hmul : |t * x| ^ k / (k.factorial : ℝ) = (|t| ^ k / (k.factorial : ℝ)) * |x| ^ k := by
      rw [abs_mul, mul_pow, mul_div_right_comm]
    rw [Complex.ofReal_mul, hmul] at hpt
    exact hpt
  simpa [integral_const_mul] using hnorm_le

/-- `O(|t|^k)` asymptotic remainder estimate for the `k`-term characteristic function Taylor
expansion under a finite `k`-th absolute moment (`k : ℕ`). -/
theorem charFun_sub_taylorSum_isBigO (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ}
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) μ) :
    (fun t : ℝ ↦ charFun μ t -
        ∑ j ∈ Finset.range k,
          ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ))
      =O[𝓝 0] (fun t : ℝ ↦ t ^ k) := by
  refine Asymptotics.IsBigO.of_bound ((∫ x : ℝ, |x| ^ k ∂μ) / (k.factorial : ℝ))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h := norm_charFun_sub_taylorSum_le μ hmom t
  rw [Real.norm_eq_abs, abs_pow]
  linarith [show (|t| ^ k / (k.factorial : ℝ)) * ∫ x : ℝ, |x| ^ k ∂μ =
      ((∫ x : ℝ, |x| ^ k ∂μ) / (k.factorial : ℝ)) * |t| ^ k by ring]

/-- Classical `o(|t|^k)` Taylor expansion of the characteristic function under only a finite
`k`-th absolute moment (`k : ℕ`). -/
theorem charFun_sub_taylorSum_isLittleO (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) μ) :
    (fun t : ℝ ↦ charFun μ t -
        ∑ j ∈ Finset.range (k + 1),
          ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ k) := by
  let g : ℝ → ℝ → ℝ := fun t x ↦
    min (|t| * |x| ^ (k + 1) / ((k + 1).factorial : ℝ))
      (2 * |x| ^ k / (k.factorial : ℝ))
  have hbound : ∀ t : ℝ,
      ‖charFun μ t -
          ∑ j ∈ Finset.range (k + 1),
            ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ)‖ ≤
        |t| ^ k * ∫ x : ℝ, g t x ∂μ := by
    intro t
    rw [charFun_sub_taylorSum_eq_integral μ (fun _ hj ↦ Nat.lt_succ_iff.mp hj) hmom t,
      ← integral_const_mul]
    have hg_int : Integrable (fun x : ℝ ↦ g t x) μ :=
      ((hmom.const_mul 2).div_const (k.factorial : ℝ)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
          exact min_le_right _ _)
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hg_int.const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_))
    have hpt := norm_exp_mul_I_sub_taylor_le_min (k := k + 1) (Nat.le_add_left 1 k) (t * x)
    simp only [Nat.add_sub_cancel] at hpt
    have hmin :
        min (|t * x| ^ (k + 1) / ((k + 1).factorial : ℝ)) (2 * |t * x| ^ k / (k.factorial : ℝ)) =
        |t| ^ k * g t x := by
      dsimp only [g]
      rw [mul_min_of_nonneg _ _ (pow_nonneg (abs_nonneg t) k)]
      congr 1
      · rw [abs_mul, mul_pow, pow_succ]; ring
      · rw [abs_mul, mul_pow]; ring
    rw [Complex.ofReal_mul, hmin] at hpt
    exact hpt
  have htend : Tendsto (fun t : ℝ ↦ ∫ x : ℝ, g t x ∂μ) (𝓝 0) (𝓝 0) := by
    suffices h : Tendsto (fun t : ℝ ↦ ∫ x : ℝ, g t x ∂μ) (𝓝 0) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by
      simpa using h
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ 2 * |x| ^ k / (k.factorial : ℝ))
      (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (g t)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_right _ _)
      ((hmom.const_mul 2).div_const (k.factorial : ℝ))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcont : Continuous (fun t : ℝ ↦ |t| * |x| ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      fun_prop
    exact squeeze_zero (fun t ↦ le_min (by positivity) (by positivity))
      (fun t ↦ min_le_left _ _) (by simpa using hcont.tendsto 0)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(Metric.tendsto_nhds.mp htend) c hc] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun x ↦ le_min (by positivity) (by positivity))] at ht
  calc
    ‖charFun μ t -
        ∑ j ∈ Finset.range (k + 1),
          ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) * ((∫ x : ℝ, x ^ j ∂μ : ℝ) : ℂ)‖
      ≤ |t| ^ k * ∫ x : ℝ, g t x ∂μ := hbound t
    _ ≤ |t| ^ k * c := mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg t) k)
    _ = c * ‖t ^ k‖ := by rw [Real.norm_eq_abs, abs_pow, mul_comm]

/-- Second-order Taylor expansion of the characteristic function of a probability measure with
finite second moment, expressed in terms of mean `m = ∫ x ∂μ` and variance
`v = ∫ (x - m)^2 ∂μ`. -/
theorem charFun_secondOrder_isLittleO (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ 2) μ) :
    let m : ℝ := ∫ x : ℝ, x ∂μ
    let v : ℝ := ∫ x : ℝ, (x - m) ^ 2 ∂μ
    (fun t : ℝ ↦ charFun μ t -
        (1 + (m : ℂ) * (t : ℂ) * Complex.I - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  intro m v
  have hx1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa using integrable_pow_of_integrable_abs_pow (j := 1) (k := 2) (by decide) hmom
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_pow_of_integrable_abs_pow (j := 2) (k := 2) le_rfl hmom
  have hvar : v + m ^ 2 = ∫ x : ℝ, x ^ 2 ∂μ := by
    have hsub : (fun x : ℝ ↦ (x - m) ^ 2) = fun x : ℝ ↦ (x ^ 2 - 2 * m * x) + m ^ 2 :=
      funext fun x ↦ by ring
    have hv : v = (∫ x : ℝ, x ^ 2 ∂μ) - 2 * m * (∫ x : ℝ, x ∂μ) + m ^ 2 := by
      dsimp only [v]
      rw [hsub,
        integral_add (f := fun x : ℝ ↦ x ^ 2 - 2 * m * x) (g := fun _ ↦ m ^ 2)
          (hx2.sub (hx1.const_mul (2 * m))) (integrable_const (m ^ 2)),
        integral_sub hx2 (hx1.const_mul (2 * m)), integral_const_mul, integral_const]
      simp [Measure.real, measure_univ]
    dsimp only [m] at hv ⊢
    linarith
  refine (charFun_sub_taylorSum_isLittleO μ 2 hmom).congr'
    (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat, mul_pow, Complex.I_sq,
    Complex.ofReal_one]
  rw [hvar]
  dsimp only [m]
  ring

/-- Second-order cumulant expansion `log (charFun μ t) = i m t - (v / 2) t^2 + o(t^2)` as
`t → 0` for any probability measure `μ` on `ℝ` with finite second moment, where `m = ∫ x ∂μ`
and `v = ∫ (x - m)^2 ∂μ`. -/
theorem cumulant_secondOrder_isLittleO (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ 2) μ) :
    let m : ℝ := ∫ x : ℝ, x ∂μ
    let v : ℝ := ∫ x : ℝ, (x - m) ^ 2 ∂μ
    (fun t : ℝ ↦ Complex.log (charFun μ t) -
        ((m : ℂ) * (t : ℂ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  intro m v
  let w : ℝ → ℂ := fun t ↦ charFun μ t - 1
  have hw_cont : Tendsto w (𝓝 0) (𝓝 0) := by
    have hc : Continuous w := MeasureTheory.continuous_charFun.sub continuous_const
    have h0 : w 0 = 0 := by simp [w]
    simpa [h0] using hc.tendsto 0
  have hcf2 : (fun t : ℝ ↦ w t -
      ((m : ℂ) * (t : ℂ) * Complex.I - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
    (charFun_secondOrder_isLittleO μ hmom).congr'
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [w, m, v]; ring) EventuallyEq.rfl
  have hw_bigO : w =O[𝓝 0] (fun t : ℝ ↦ t) :=
    (charFun_sub_taylorSum_isBigO μ (k := 1)
      (integrable_abs_pow_of_le (by decide) hmom)).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [w, Measure.real, measure_univ])
      (Filter.Eventually.of_forall fun t ↦ by simp)
  have hpow_o : ∀ n : ℕ, (fun t : ℝ ↦ t ^ (n + 1)) =o[𝓝 0] (fun t : ℝ ↦ t ^ n) := by
    intro n
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow, pow_succ]
    linarith [mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg t) n)]
  have hw_quad : (fun t : ℝ ↦ w t ^ 2 - (-(m : ℂ) ^ 2 * (t : ℂ) ^ 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    have ht2_o_t : (fun t : ℝ ↦ t ^ 2) =o[𝓝 0] (fun t : ℝ ↦ t) := by
      simpa using hpow_o 1
    have hlin_o : (fun t : ℝ ↦ w t - (m : ℂ) * (t : ℂ) * Complex.I) =o[𝓝 0] (fun t : ℝ ↦ t) := by
      have hquad_o : (fun t : ℝ ↦ ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
          =o[𝓝 0] (fun t : ℝ ↦ t) := by
        have hconst : (fun t : ℝ ↦ ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
            =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
          Asymptotics.IsBigO.of_bound (‖((v + m ^ 2 : ℝ) : ℂ) / 2‖)
            (Filter.Eventually.of_forall fun t ↦ by
              rw [show ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
                  (((v + m ^ 2 : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2 by ring,
                norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow])
        exact hconst.trans_isLittleO ht2_o_t
      exact ((hcf2.trans ht2_o_t).sub hquad_o).congr'
        (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring) EventuallyEq.rfl
    have hsum_bigO : (fun t : ℝ ↦ w t + (m : ℂ) * (t : ℂ) * Complex.I)
        =O[𝓝 0] (fun t : ℝ ↦ t) :=
      hw_bigO.add (Asymptotics.IsBigO.of_bound ‖(m : ℂ) * Complex.I‖
        (Filter.Eventually.of_forall fun t ↦ by
          rw [show (m : ℂ) * (t : ℂ) * Complex.I = ((m : ℂ) * Complex.I) * (t : ℂ) by ring,
            norm_mul, Complex.norm_real]))
    refine (hlin_o.mul_isBigO hsum_bigO).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun t ↦ by ring)
    dsimp only
    calc
      (w t - (m : ℂ) * (t : ℂ) * Complex.I) * (w t + (m : ℂ) * (t : ℂ) * Complex.I)
        = w t ^ 2 - (m : ℂ) ^ 2 * (t : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = w t ^ 2 - -(m : ℂ) ^ 2 * (t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hlog_rem : (fun t : ℝ ↦ Complex.log (1 + w t) - (w t - w t ^ 2 / 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    have hcomp := (Complex.log_sub_logTaylor_isBigO 2).comp_tendsto hw_cont
    have hpow3 : (fun t : ℝ ↦ w t ^ 3) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
      simpa using hw_bigO.pow 3
    refine ((hcomp.trans hpow3).trans_isLittleO (hpow_o 2)).congr'
      (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    have hlt3 : Complex.logTaylor 3 (w t) = w t - w t ^ 2 / 2 := by
      rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_succ,
        Complex.logTaylor_zero]
      simp only [Pi.add_apply, Nat.cast_zero, div_zero, zero_add, pow_one, Nat.cast_one,
        div_one, Nat.cast_ofNat]
      ring
    simp only [Function.comp_apply, hlt3]
  have hquad_half : (fun t : ℝ ↦ (w t ^ 2 - (-(m : ℂ) ^ 2 * (t : ℂ) ^ 2)) / 2)
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    simpa [div_eq_mul_inv, mul_comm] using hw_quad.const_mul_left ((2 : ℂ)⁻¹)
  refine ((hlog_rem.add hcf2).sub hquad_half).congr'
    (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  have h1w : 1 + w t = charFun μ t := by dsimp only [w]; ring
  rw [h1w]
  push_cast
  ring

/-! ### Section 3: Lévy Fourier–Stieltjes Inversion and Uniqueness -/

private theorem levyInversionIntegral_eq_explicit (μ : Measure ℝ) (a b T : ℝ) :
    MeasureTheory.levyInversionIntegral μ a b T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, (∫ u in a..b, Complex.exp (-(t * u * Complex.I))) * charFun μ t := by
  rw [MeasureTheory.levyInversionIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [MeasureTheory.levyFreqMultiplier_def]

/-- Paul Lévy's general Fourier–Stieltjes inversion theorem on `ℝ`: for any finite Borel measure
`μ` and `a < b`, the truncated inversion integral converges to
`μ.real (Ioo a b) + 2⁻¹ * (μ.real {a} + μ.real {b})`. -/
theorem levyFourierInversion_general (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T, (∫ u in a..b, Complex.exp (-(t * u * Complex.I))) * charFun μ t)
      atTop
      (𝓝 ((μ.real (Set.Ioo a b) + 2⁻¹ * (μ.real {a} + μ.real {b}) : ℝ) : ℂ)) := by
  have h := MeasureTheory.tendsto_levyInversionIntegral_atTop μ hab
  have hlim : μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} =
      μ.real (Set.Ioo a b) + 2⁻¹ * (μ.real {a} + μ.real {b}) := by ring
  rw [hlim] at h
  exact h.congr (levyInversionIntegral_eq_explicit μ a b)

/-- Explicit quotient form of Lévy's Fourier–Stieltjes inversion theorem using the kernel
`(exp (-i t a) - exp (-i t b)) / (i t)` (which agrees almost everywhere with the interval
multiplier). -/
theorem levyFourierInversion_explicit_quotient (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T,
            ((Complex.exp (-(t * a * Complex.I)) - Complex.exp (-(t * b * Complex.I))) /
              (Complex.I * t)) * charFun μ t)
      atTop
      (𝓝 ((μ.real (Set.Ioo a b) + 2⁻¹ * (μ.real {a} + μ.real {b}) : ℝ) : ℂ)) := by
  refine (levyFourierInversion_general μ hab).congr fun T ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht _
  rw [← MeasureTheory.levyFreqMultiplier_def, MeasureTheory.levyFreqMultiplier_of_ne_zero a b ht]

/-- Lévy Fourier inversion on a continuity interval `(a, b]` (`μ {a} = 0` and `μ {b} = 0`). -/
theorem levyFourierInversion_continuityInterval (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T, (∫ u in a..b, Complex.exp (-(t * u * Complex.I))) * charFun μ t)
      atTop
      (𝓝 ((μ.real (Set.Ioc a b) : ℝ) : ℂ)) :=
  (MeasureTheory.tendsto_levyInversionIntegral_of_null_endpoints μ hab ha hb).congr
    (levyInversionIntegral_eq_explicit μ a b)

/-- Open-interval variant of Lévy Fourier inversion on a continuity interval. -/
theorem levyFourierInversion_continuityInterval_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T, (∫ u in a..b, Complex.exp (-(t * u * Complex.I))) * charFun μ t)
      atTop
      (𝓝 ((μ.real (Set.Ioo a b) : ℝ) : ℂ)) := by
  rw [MeasureTheory.measureReal_Ioo_eq_Ioc_of_null_endpoints μ hab.le hb]
  exact levyFourierInversion_continuityInterval μ hab ha hb

/-- Closed-interval variant of Lévy Fourier inversion on a continuity interval. -/
theorem levyFourierInversion_continuityInterval_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T, (∫ u in a..b, Complex.exp (-(t * u * Complex.I))) * charFun μ t)
      atTop
      (𝓝 ((μ.real (Set.Icc a b) : ℝ) : ℂ)) := by
  rw [← MeasureTheory.measureReal_Ioc_eq_Icc_of_null_endpoints μ hab.le ha]
  exact levyFourierInversion_continuityInterval μ hab ha hb

/-- Fourier density inversion: when `charFun μ` is Lebesgue-integrable on `ℝ`, the measure of
every interval `(a, b]` (`a ≤ b`) is obtained by integrating the continuous Fourier inversion
density `(2 * π)⁻¹ * (∫ t, exp (-i t x) * charFun μ t).re`. -/
theorem levyFourierInversion_density_of_integrable_charFun (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hint : Integrable (charFun μ)) :
    μ.real (Set.Ioc a b) =
      ∫ x in a..b, (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) * charFun μ t).re := by
  rw [MeasureTheory.measureReal_Ioc_eq_intervalIntegral_charFunDensity μ hab hint]
  exact intervalIntegral.integral_congr fun x _ ↦ Measure.charFunDensity_def μ x

/-! ### Section 4: Lévy's Tail Truncation Inequality -/

/-- Lévy's tail truncation inequality: for any probability measure `μ` on `ℝ` and any `u > 0`,
`μ.real {x | 2 / u ≤ |x|} ≤ u⁻¹ * ∫ t in -u..u, (1 - (charFun μ t).re)`. -/
theorem truncationTailBound_via_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 < u) :
    μ.real {x : ℝ | 2 / u ≤ |x|} ≤ u⁻¹ * ∫ t in -u..u, (1 - (charFun μ t).re) := by
  have hint_cf : IntervalIntegrable (charFun μ) volume (-u) u :=
    MeasureTheory.intervalIntegrable_charFun
  have hre_int : ∫ t in -u..u, (charFun μ t).re =
      2 * u * ∫ x : ℝ, Real.sinc (u * x) ∂μ := by
    have hcc := MeasureTheory.integral_charFun_Icc (μ := μ) hu
    have hre_eq : ∫ t in -u..u, (charFun μ t).re = (∫ t in -u..u, charFun μ t).re := by
      simpa using Complex.reCLM.intervalIntegral_comp_comm hint_cf
    rw [hre_eq, hcc]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hint_re_cf : IntervalIntegrable (fun t : ℝ ↦ (charFun μ t).re) volume (-u) u :=
    (Complex.continuous_re.comp MeasureTheory.continuous_charFun).intervalIntegrable (-u) u
  have hsinc_int : Integrable (fun x : ℝ ↦ Real.sinc (u * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one (u * x))
  have h_one_sub_cf : ∫ t in -u..u, (1 - (charFun μ t).re) =
      2 * u * ∫ x : ℝ, (1 - Real.sinc (u * x)) ∂μ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re_cf,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, hre_int,
      integral_sub (integrable_const (1 : ℝ)) hsinc_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    ring
  rw [show u⁻¹ * ∫ t in -u..u, (1 - (charFun μ t).re) =
      2 * ∫ x : ℝ, (1 - Real.sinc (u * x)) ∂μ by rw [h_one_sub_cf]; field_simp [hu.ne']]
  let S : Set ℝ := {x : ℝ | 2 / u ≤ |x|}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have h_pt : ∀ x : ℝ, (2⁻¹ : ℝ) * S.indicator (1 : ℝ → ℝ) x ≤ 1 - Real.sinc (u * x) := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have hux : 2 ≤ |u * x| := by
        rw [abs_mul, abs_of_pos hu]
        have h2 := mul_le_mul_of_nonneg_left hx hu.le
        rwa [mul_div_cancel₀ 2 hu.ne'] at h2
      have hux_ne : u * x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hux; linarith
      linarith [(Real.sinc_le_inv_abs hux_ne).trans (inv_anti₀ (by positivity) hux)]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      linarith [Real.sinc_le_one (u * x)]
  have hint_le := integral_mono
    (((integrable_const (1 : ℝ)).indicator hS_meas).const_mul (2⁻¹ : ℝ))
    ((integrable_const (1 : ℝ)).sub hsinc_int) h_pt
  rw [integral_const_mul] at hint_le
  change (2⁻¹ : ℝ) * ∫ a : ℝ, S.indicator (1 : ℝ → ℝ) a ∂μ ≤
      ∫ x : ℝ, (1 - Real.sinc (u * x)) ∂μ at hint_le
  rw [integral_indicator_one hS_meas] at hint_le
  linarith

/-- Strict-tail corollary of Lévy's truncation inequality. -/
theorem truncationTailBound_lt_via_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 < u) :
    μ.real {x : ℝ | 2 / u < |x|} ≤ u⁻¹ * ∫ t in -u..u, (1 - (charFun μ t).re) :=
  (measureReal_mono (show {x : ℝ | 2 / u < |x|} ⊆ {x : ℝ | 2 / u ≤ |x|} from
    fun x (hx : 2 / u < |x|) ↦ le_of_lt hx) (measure_ne_top μ _)).trans
    (truncationTailBound_via_charFun μ hu)

/-- Radius-parameterized form of Lévy's tail truncation inequality (`r > 0`). -/
theorem truncationTailBound_radius_via_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    μ.real {x : ℝ | r ≤ |x|} ≤ (r / 2) * ∫ t in -(2 / r)..(2 / r), (1 - (charFun μ t).re) := by
  have hu : 0 < 2 / r := by positivity
  have h := truncationTailBound_via_charFun μ hu
  have h2u : 2 / (2 / r) = r := by field_simp [hr.ne']
  have hinv : (2 / r)⁻¹ = r / 2 := by field_simp [hr.ne']
  simpa [h2u, hinv] using h

/-! ### Section 5: Pólya's Criterion via Triangular Tent Kernels -/

/-- The normalized triangular tent kernel `Λ_a(t) = max (1 - |t| / a) 0` of half-width `a`. -/
noncomputable def tentFunction (a t : ℝ) : ℝ :=
  max (1 - |t| / a) 0

/-- Explicit formula for `tentFunction`. -/
theorem tentFunction_def (a t : ℝ) : tentFunction a t = max (1 - |t| / a) 0 := by
  rfl

/-- At `t = 0`, `tentFunction a 0 = 1`. -/
@[simp]
theorem tentFunction_zero_right (a : ℝ) : tentFunction a 0 = 1 := by
  simp [tentFunction_def]

/-- `tentFunction a` is even. -/
@[simp]
theorem tentFunction_neg (a t : ℝ) : tentFunction a (-t) = tentFunction a t := by
  simp [tentFunction_def]

/-- `tentFunction a` is everywhere nonnegative. -/
theorem tentFunction_nonneg (a t : ℝ) : 0 ≤ tentFunction a t :=
  le_max_right _ _

/-- `tentFunction a` is everywhere bounded above by `1` for `0 < a`. -/
theorem tentFunction_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) : tentFunction a t ≤ 1 := by
  rw [tentFunction_def]
  exact max_le (by linarith [div_nonneg (abs_nonneg t) ha.le]) zero_le_one

/-- Outside `(-a, a)` (i.e., when `a ≤ |t|` and `0 < a`), `tentFunction a t = 0`. -/
theorem tentFunction_eq_zero_of_le {a t : ℝ} (ha : 0 < a) (ht : a ≤ |t|) :
    tentFunction a t = 0 := by
  rw [tentFunction_def, max_eq_right_iff]
  linarith [(one_le_div ha).mpr ht]

/-- Inside `[-a, a]` (when `|t| ≤ a` and `0 < a`), `tentFunction a t = 1 - |t| / a`. -/
theorem tentFunction_eq_sub_of_le {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a) :
    tentFunction a t = 1 - |t| / a := by
  rw [tentFunction_def, max_eq_left_iff]
  linarith [(div_le_one ha).mpr ht]

/-- Continuity of `tentFunction a`. -/
@[fun_prop]
theorem continuous_tentFunction (a : ℝ) : Continuous (tentFunction a) := by
  rw [show tentFunction a = fun t : ℝ ↦ max (1 - |t| / a) 0 from funext (tentFunction_def a)]
  fun_prop

/-- Exact box-indicator autocorrelation representation of the triangular tent kernel for `a > 0`:
`tentFunction a t = a⁻¹ * ∫ s, 1_{[-a/2, a/2]}(s) * 1_{[-a/2, a/2]}(s - t) ds`. -/
theorem tentFunction_autocorrelation {a : ℝ} (ha : 0 < a) (t : ℝ) :
    tentFunction a t =
      a⁻¹ * ∫ s : ℝ,
        (Set.Icc (-a / 2) (a / 2)).indicator (1 : ℝ → ℝ) s *
        (Set.Icc (-a / 2) (a / 2)).indicator (1 : ℝ → ℝ) (s - t) := by
  let I : Set ℝ := Set.Icc (-a / 2) (a / 2)
  let J : Set ℝ := Set.Icc (max (-a / 2) (t - a / 2)) (min (a / 2) (t + a / 2))
  have hprod : (fun s : ℝ ↦ I.indicator (1 : ℝ → ℝ) s * I.indicator (1 : ℝ → ℝ) (s - t)) =
      J.indicator (1 : ℝ → ℝ) := by
    funext s
    by_cases hs : s ∈ J
    · have hs1 : s ∈ I := ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
      have hs2 : s - t ∈ I :=
        ⟨by linarith [(le_max_right (-a / 2) (t - a / 2)).trans hs.1],
         by linarith [hs.2.trans (min_le_right (a / 2) (t + a / 2))]⟩
      simp [hs, hs1, hs2]
    · rw [Set.indicator_of_notMem hs]
      by_cases hs1 : s ∈ I
      · have hs2 : s - t ∉ I := fun hmem ↦ hs
          ⟨max_le hs1.1 (by linarith [hmem.1]), le_min hs1.2 (by linarith [hmem.2])⟩
        simp [hs2]
      · simp [hs1]
  rw [hprod, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc]
  have hdiff : min (a / 2) (t + a / 2) - max (-a / 2) (t - a / 2) = a - |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos ht, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [hdiff, mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero, tentFunction_def]
  congr 1
  field_simp [ha.ne']

/-- Every triangular tent kernel `tentFunction a` (`a > 0`) is positive definite. -/
theorem tentFunction_positiveDefinite {a : ℝ} (ha : 0 < a) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (t : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ((tentFunction a (t i - t j) : ℝ) : ℂ) := by
  let I : Set ℝ := Set.Icc (-a / 2) (a / 2)
  let g : ℝ → ℂ := fun x ↦ ((I.indicator (1 : ℝ → ℝ) x : ℝ) : ℂ)
  have hint_ind : ∀ u : ℝ, Integrable (fun w : ℝ ↦ I.indicator (1 : ℝ → ℝ) (w - u)) volume := by
    intro u
    have h0 : Integrable (I.indicator (1 : ℝ → ℝ)) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    exact h0.comp_sub_right u
  have hint_g : ∀ u : ℝ, Integrable (fun w : ℝ ↦ g (w - u)) volume := fun u ↦
    Complex.ofRealCLM.integrable_comp (hint_ind u)
  have hint_pair : ∀ i j : ι,
      Integrable (fun w : ℝ ↦ (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j))) volume := by
    intro i j
    refine (((hint_g (t i)).norm).const_mul (‖c i‖ * ‖c j‖)).mono'
      (((hint_g (t i)).const_mul (c i)).aestronglyMeasurable.mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (((hint_g (t j)).const_mul (c j)).aestronglyMeasurable)))
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hg_le : ‖g (w - t j)‖ ≤ 1 := by
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hw : w - t j ∈ I <;> simp [hw]
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul]
    calc
      ‖c i‖ * ‖g (w - t i)‖ * (‖c j‖ * ‖g (w - t j)‖)
        ≤ ‖c i‖ * ‖g (w - t i)‖ * (‖c j‖ * 1) := by gcongr
      _ = ‖c i‖ * ‖c j‖ * ‖g (w - t i)‖ := by ring
  have hterm : ∀ i j : ι,
      c i * starRingEnd ℂ (c j) * ((tentFunction a (t i - t j) : ℝ) : ℂ) =
      ((a⁻¹ : ℝ) : ℂ) *
        ∫ w : ℝ, (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j)) := by
    intro i j
    rw [tentFunction_autocorrelation ha (t i - t j)]
    have hshift :
        ∫ u : ℝ, I.indicator (1 : ℝ → ℝ) u * I.indicator (1 : ℝ → ℝ) (u - (t i - t j)) =
        ∫ w : ℝ, I.indicator (1 : ℝ → ℝ) (w - t i) * I.indicator (1 : ℝ → ℝ) (w - t j) := by
      rw [← MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ I.indicator (1 : ℝ → ℝ) u * I.indicator (1 : ℝ → ℝ) (u - (t i - t j))) (t j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [show w - t j - (t i - t j) = w - t i by ring, mul_comm]
    rw [hshift]
    have hreal_int : Integrable
        (fun w : ℝ ↦ I.indicator (1 : ℝ → ℝ) (w - t i) * I.indicator (1 : ℝ → ℝ) (w - t j))
        volume := by
      refine (hint_ind (t i)).mono'
        ((hint_ind (t i)).aestronglyMeasurable.mul (hint_ind (t j)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |I.indicator (1 : ℝ → ℝ) (w - t j)| ≤ 1 := by
        by_cases hw : w - t j ∈ I <;> simp [hw]
      have h2 : |I.indicator (1 : ℝ → ℝ) (w - t i)| = I.indicator (1 : ℝ → ℝ) (w - t i) := by
        by_cases hw : w - t i ∈ I <;> simp [hw]
      rw [h2]
      exact mul_le_of_le_one_right
        (Set.indicator_nonneg (s := I) (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (w - t i)) h1
    have hcast :
        ((∫ w : ℝ, I.indicator (1 : ℝ → ℝ) (w - t i) * I.indicator (1 : ℝ → ℝ) (w - t j) : ℝ) : ℂ) =
        ∫ w : ℝ, g (w - t i) * starRingEnd ℂ (g (w - t j)) :=
      (Complex.ofRealCLM.integral_comp_comm hreal_int).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by simp [g]))
    rw [Complex.ofReal_mul, hcast, mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by simp only [map_mul]; ring)
  have hprod_sum : ∀ w : ℝ,
      (∑ i ∈ s, c i * g (w - t i)) * starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j)) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j)) := fun w ↦ by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h1 :
      ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ((tentFunction a (t i - t j) : ℝ) : ℂ) =
      ((a⁻¹ : ℝ) : ℂ) *
        ∫ w : ℝ, (∑ i ∈ s, c i * g (w - t i)) *
          starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j)) := by
    calc
      ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ((tentFunction a (t i - t j) : ℝ) : ℂ)
        = ∑ i ∈ s, ∑ j ∈ s, ((a⁻¹ : ℝ) : ℂ) *
            ∫ w : ℝ, (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = ((a⁻¹ : ℝ) : ℂ) * ∑ i ∈ s, ∑ j ∈ s,
            ∫ w : ℝ, (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j)) := by
          simp only [Finset.mul_sum]
      _ = ((a⁻¹ : ℝ) : ℂ) * ∫ w : ℝ, ∑ i ∈ s, ∑ j ∈ s,
            (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j)) := by
          congr 1
          rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦
            integrable_finsetSum _ (fun j _ ↦ hint_pair i j))]
          exact Finset.sum_congr rfl fun i _ ↦
            (MeasureTheory.integral_finsetSum _ (fun j _ ↦ hint_pair i j)).symm
      _ = ((a⁻¹ : ℝ) : ℂ) * ∫ w : ℝ, (∑ i ∈ s, c i * g (w - t i)) *
            starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j)) := by
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ (hprod_sum w).symm)
  have hnorm_int : Integrable (fun w : ℝ ↦ ‖∑ i ∈ s, c i * g (w - t i)‖ ^ 2) volume := by
    have hint_c : Integrable
        (fun w : ℝ ↦ (∑ i ∈ s, c i * g (w - t i)) *
          starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j))) volume := by
      rw [show (fun w : ℝ ↦ (∑ i ∈ s, c i * g (w - t i)) *
            starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j))) =
          fun w : ℝ ↦ ∑ i ∈ s, ∑ j ∈ s,
            (c i * g (w - t i)) * starRingEnd ℂ (c j * g (w - t j)) from funext hprod_sum]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair i j
    refine (Complex.reCLM.integrable_comp hint_c).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    change ((∑ i ∈ s, c i * g (w - t i)) *
      starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j))).re = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcast :
      ((∫ w : ℝ, ‖∑ i ∈ s, c i * g (w - t i)‖ ^ 2 : ℝ) : ℂ) =
      ∫ w : ℝ, (∑ i ∈ s, c i * g (w - t i)) * starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j)) := by
    refine (Complex.ofRealCLM.integral_comp_comm hnorm_int).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_))
    change ((‖∑ i ∈ s, c i * g (w - t i)‖ ^ 2 : ℝ) : ℂ) =
      (∑ i ∈ s, c i * g (w - t i)) * starRingEnd ℂ (∑ j ∈ s, c j * g (w - t j))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, ← hcast, ← Complex.ofReal_mul]
  exact ofReal_nonneg_complex
    (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ ↦ sq_nonneg _))

private theorem sum_Ico_succ_sub (f : ℕ → ℝ) {r m : ℕ} (hr : r ≤ m) :
    ∑ k ∈ Finset.Ico r m, (f (k + 1) - f k) = f m - f r := by
  induction m, hr using Nat.le_induction with
  | base => simp
  | succ m hrm ih => rw [Finset.sum_Ico_succ_top hrm, ih]; ring

/-- Private Abel-summation lemma: on any strictly increasing finite grid
`0 = b 0 < b 1 < ... < b m`, an antitone convex function `φ` on `[0, ∞)` agrees identically on
`{b 0, ..., b m}` with a nonnegative combination of `φ (b m)` and tent functions
`tentFunction (b (k + 1))`. -/
private theorem polya_grid_tent_decomposition {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) φ) (hanti : AntitoneOn φ (Set.Ici 0))
    {m : ℕ} (b : ℕ → ℝ) (hb0 : b 0 = 0)
    (hb_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ m → b i < b j) :
    ∃ w : ℕ → ℝ,
      (∀ k < m, 0 ≤ w k) ∧
      (∀ r ≤ m,
        φ (b r) = φ (b m) + ∑ k ∈ Finset.range m, w k * tentFunction (b (k + 1)) (b r)) := by
  let σ : ℕ → ℝ := fun k ↦
    if k < m then (φ (b (k + 1)) - φ (b k)) / (b (k + 1) - b k) else 0
  let w : ℕ → ℝ := fun k ↦ b (k + 1) * (σ (k + 1) - σ k)
  have hb_nonneg : ∀ r ≤ m, 0 ≤ b r := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp [hb0]
    · exact (hb0 ▸ hb_mono hpos hr).le
  have hb_pos : ∀ k < m, 0 < b (k + 1) := fun k hk ↦ by
    simpa [hb0] using hb_mono (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
  have hw_nonneg : ∀ k < m, 0 ≤ w k := by
    intro k hk
    refine mul_nonneg (hb_pos k hk).le (sub_nonneg.mpr ?_)
    by_cases hk1 : k + 1 < m
    · simp only [σ, hk, hk1, ↓reduceIte]
      exact hconv.slope_mono_adjacent
        (hb_nonneg k hk.le) (hb_nonneg (k + 2) (Nat.succ_le_of_lt hk1))
        (hb_mono (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk))
        (hb_mono (Nat.lt_succ_self (k + 1)) (Nat.succ_le_of_lt hk1))
    · simp only [σ, hk, hk1, ↓reduceIte]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hanti (hb_nonneg k hk.le) (hb_nonneg (k + 1) (Nat.succ_le_of_lt hk))
          (hb_mono (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk)).le))
        (sub_pos.mpr (hb_mono (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk))).le
  refine ⟨w, hw_nonneg, fun r hr ↦ ?_⟩
  have hsplit :
      ∑ k ∈ Finset.range m, w k * tentFunction (b (k + 1)) (b r) =
      ∑ k ∈ Finset.Ico r m, w k * tentFunction (b (k + 1)) (b r) := by
    have hsub : Finset.range m = Finset.range r ∪ Finset.Ico r m := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsub, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega)]
    have hzero : ∑ k ∈ Finset.range r, w k * tentFunction (b (k + 1)) (b r) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkr : k + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) hr
        have hle : b (k + 1) ≤ |b r| := by
          rw [abs_of_nonneg (hb_nonneg r hr)]
          rcases eq_or_lt_of_le hkr with rfl | hlt
          · exact le_rfl
          · exact (hb_mono hlt hr).le
        rw [tentFunction_eq_zero_of_le (hb_pos k hkm) hle, mul_zero]
    rw [hzero, zero_add]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Ico r m,
      w k * tentFunction (b (k + 1)) (b r) =
      ((b (k + 1) - b r) * σ (k + 1) - (b k - b r) * σ k) - (φ (b (k + 1)) - φ (b k)) := by
    intro k hk
    have hrk : r ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm : k < m := (Finset.mem_Ico.mp hk).2
    have hbr_le : |b r| ≤ b (k + 1) := by
      rw [abs_of_nonneg (hb_nonneg r hr)]
      exact (hb_mono (Nat.lt_succ_of_le hrk) (Nat.succ_le_of_lt hkm)).le
    have hbp : 0 < b (k + 1) := hb_pos k hkm
    rw [tentFunction_eq_sub_of_le hbp hbr_le, abs_of_nonneg (hb_nonneg r hr)]
    have hw_simp : w k * (1 - b r / b (k + 1)) = (b (k + 1) - b r) * (σ (k + 1) - σ k) := by
      dsimp only [w]; field_simp [hbp.ne']
    have hstep : (b (k + 1) - b k) * σ k = φ (b (k + 1)) - φ (b k) := by
      simp only [σ, hkm, ↓reduceIte]
      have hden : b (k + 1) - b k ≠ 0 :=
        (sub_pos.mpr (hb_mono (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkm))).ne'
      field_simp [hden]
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_Ico_succ_sub (fun k ↦ (b k - b r) * σ k) hr,
    sum_Ico_succ_sub (fun k ↦ φ (b k)) hr]
  have hσm : σ m = 0 := by simp [σ]
  rw [hσm]
  ring

/-- Positive-definiteness of any even, antitone, convex, nonnegative function on `[0, ∞)`
(the core finite-grid step of Pólya's criterion, requiring zero limiting approximations). -/
theorem polyaEvenConvex_positiveDefinite {φ : ℝ → ℝ}
    (heven : ∀ t : ℝ, φ (-t) = φ t)
    (hconv : ConvexOn ℝ (Set.Ici 0) φ)
    (hanti : AntitoneOn φ (Set.Ici 0))
    (hnonneg : ∀ t : ℝ, 0 ≤ φ t)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ((φ (t i - t j) : ℝ) : ℂ) := by
  classical
  let A : Finset ℝ := ((s ×ˢ s).image fun p : ι × ι ↦ |t p.1 - t p.2|).erase 0
  let m : ℕ := A.card
  let emb : Fin m ↪o ℝ := A.orderEmbOfFin rfl
  let b : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if hkm : k - 1 < m then emb ⟨k - 1, hkm⟩ else 0
  have hb0 : b 0 = 0 := by simp [b]
  have hemb_pos : ∀ k : Fin m, 0 < emb k := by
    intro k
    have hmem : emb k ∈ A := A.orderEmbOfFin_mem rfl k
    have hnn : 0 ≤ emb k := by
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hmem).2 with ⟨p, _, hp⟩
      rw [← hp]; exact abs_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm (Finset.mem_erase.mp hmem).1)
  have hb_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ m → b i < b j := by
    intro i j hij hjm
    have hj0 : j ≠ 0 := by omega
    have hj1 : j - 1 < m := by omega
    by_cases hi0 : i = 0
    · simp only [b, hi0, ↓reduceDIte, hj0, hj1]; exact hemb_pos ⟨j - 1, hj1⟩
    · have hi1 : i - 1 < m := by omega
      simp only [b, hi0, hi1, ↓reduceDIte, hj0, hj1]
      exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨w, hw_nn, hdecomp⟩ := polya_grid_tent_decomposition hconv hanti b hb0 hb_mono
  have hphi_eq : ∀ i ∈ s, ∀ j ∈ s,
      φ (t i - t j) =
        φ (b m) + ∑ k ∈ Finset.range m, w k * tentFunction (b (k + 1)) (t i - t j) := by
    intro i hi j hj
    have hev_phi : φ (t i - t j) = φ |t i - t j| := by
      rcases le_total 0 (t i - t j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, heven]
    have hev_tent : ∀ k, tentFunction (b (k + 1)) (t i - t j) =
        tentFunction (b (k + 1)) |t i - t j| := fun k ↦ by
      rcases le_total 0 (t i - t j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, tentFunction_neg]
    rw [hev_phi]
    simp_rw [hev_tent]
    by_cases h0 : |t i - t j| = 0
    · rw [h0, ← hb0]; exact hdecomp 0 (Nat.zero_le m)
    · have hmemA : |t i - t j| ∈ A :=
        Finset.mem_erase.mpr
          ⟨h0, Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩⟩
      obtain ⟨idx, hidx⟩ : |t i - t j| ∈ Set.range emb := by
        rwa [Finset.range_orderEmbOfFin]
      have hbeq : b (idx.1 + 1) = |t i - t j| := by
        simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, idx.2]
        exact hidx
      rw [← hbeq]
      exact hdecomp (idx.1 + 1) (Nat.succ_le_of_lt idx.2)
  have hrew :
      ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ((φ (t i - t j) : ℝ) : ℂ) =
      ((φ (b m) : ℝ) : ℂ) * (∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j)) +
        ∑ k ∈ Finset.range m, ((w k : ℝ) : ℂ) *
          (∑ i ∈ s, ∑ j ∈ s,
            c i * starRingEnd ℂ (c j) * ((tentFunction (b (k + 1)) (t i - t j) : ℝ) : ℂ)) := by
    have h1 :
        ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ((φ (t i - t j) : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) *
          (((φ (b m) : ℝ) : ℂ) + ∑ k ∈ Finset.range m,
            ((w k : ℝ) : ℂ) * ((tentFunction (b (k + 1)) (t i - t j) : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [hphi_eq i hi j hj]; push_cast; rfl
    rw [h1]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  refine add_nonneg ?_ ?_
  · have hconst_pd : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) := by
      have hsq : ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) =
          ((‖∑ i ∈ s, c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsq]
      exact ofReal_nonneg_complex (sq_nonneg _)
    exact mul_nonneg (ofReal_nonneg_complex (hnonneg (b m))) hconst_pd
  · refine Finset.sum_nonneg fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hbp : 0 < b (k + 1) := by
      simpa [hb0] using hb_mono (Nat.succ_pos k) (Nat.succ_le_of_lt hkm)
    exact mul_nonneg (ofReal_nonneg_complex (hw_nn k hkm))
      (tentFunction_positiveDefinite hbp s c t)

/-- Pólya's criterion: every continuous, even, nonnegative function `φ : ℝ → ℝ` with `φ 0 = 1`
that is convex and antitone on `[0, ∞)` is the characteristic function of a unique Borel
probability measure on `ℝ`. -/
theorem polyaEvenConvex_isCharacteristicFunction {φ : ℝ → ℝ}
    (hcont : Continuous φ)
    (heven : ∀ t : ℝ, φ (-t) = φ t)
    (hzero : φ 0 = 1)
    (hconv : ConvexOn ℝ (Set.Ici 0) φ)
    (hanti : AntitoneOn φ (Set.Ici 0))
    (hnonneg : ∀ t : ℝ, 0 ≤ φ t) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ t : ℝ, charFun μ t = (φ t : ℂ) := by
  have hpd : TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ (φ t : ℂ)) := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    exact polyaEvenConvex_positiveDefinite heven hconv hanti hnonneg Finset.univ c v
  obtain ⟨μ, ⟨hprob, hcf⟩, huniq⟩ :=
    (TauCeti.bochner_charFun_probabilityMeasure (fun t : ℝ ↦ (φ t : ℂ))).mp
      ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [hzero]⟩
  exact ⟨μ, ⟨hprob, fun t ↦ congrFun hcf t⟩, fun ν ⟨hνp, hνc⟩ ↦ huniq ν ⟨hνp, funext hνc⟩⟩

/-- Classical form of Pólya's criterion: if `φ : ℝ → ℝ` is continuous, even, `φ 0 = 1`, convex on
`[0, ∞)`, and satisfies `φ(t) → 0` as `t → +∞`, then `φ` is automatically antitone and
nonnegative on `[0, ∞)`, and hence is the characteristic function of a unique Borel probability
measure on `ℝ`. -/
theorem polyaEvenConvex_tendsto_zero_isCharacteristicFunction {φ : ℝ → ℝ}
    (hcont : Continuous φ)
    (heven : ∀ t : ℝ, φ (-t) = φ t)
    (hzero : φ 0 = 1)
    (hconv : ConvexOn ℝ (Set.Ici 0) φ)
    (hlim : Tendsto φ atTop (𝓝 0)) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ t : ℝ, charFun μ t = (φ t : ℂ) := by
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    intro x hx y hy hxy
    by_contra hlt
    push Not at hlt
    have hxy_lt : x < y := lt_of_le_of_ne hxy (by rintro rfl; exact lt_irrefl _ hlt)
    let slope0 : ℝ := (φ y - φ x) / (y - x)
    have hslope_pos : 0 < slope0 := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy_lt)
    have hgrow : ∀ z : ℝ, y < z → φ y + slope0 * (z - y) ≤ φ z := fun z hyz ↦ by
      have hsec := hconv.slope_mono_adjacent hx (le_trans hy hyz.le) hxy_lt hyz
      linarith [(le_div_iff₀ (sub_pos.mpr hyz)).mp hsec]
    have htend_top : Tendsto (fun z : ℝ ↦ φ y + slope0 * (z - y)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (φ y)
        ((tendsto_atTop_add_const_right atTop (-y) tendsto_id).const_mul_atTop hslope_pos)
    have h_ev_gt : ∀ᶠ z in atTop, (1 : ℝ) < φ z := by
      filter_upwards [htend_top.eventually_gt_atTop 1, eventually_gt_atTop y] with z hz1 hzy
      exact lt_of_lt_of_le hz1 (hgrow z hzy)
    obtain ⟨z, hz1, hz2⟩ := (h_ev_gt.and (hlim.eventually (Iio_mem_nhds zero_lt_one))).exists
    linarith
  have hnonneg : ∀ t : ℝ, 0 ≤ φ t := by
    have hnn_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ x := fun x hx ↦
      le_of_tendsto hlim (by
        filter_upwards [eventually_ge_atTop x] with z hxz
        exact hanti hx (le_trans hx hxz) hxz)
    intro t
    rcases le_total 0 t with ht | ht
    · exact hnn_nonneg t ht
    · rw [← heven t]; exact hnn_nonneg (-t) (neg_nonneg.mpr ht)
  exact polyaEvenConvex_isCharacteristicFunction hcont heven hzero hconv hanti hnonneg

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for Section 1: the Dirac probability measure `Measure.dirac x` has
characteristic function `t ↦ exp (i t x)` and satisfies Hermitian positive-definiteness. -/
private theorem dirac_charFun_witness (x : ℝ) :
    IsProbabilityMeasure (Measure.dirac x) ∧
    (∀ t : ℝ, charFun (Measure.dirac x) t = Complex.exp ((t * x : ℝ) * Complex.I)) ∧
    (∀ t : ℝ, charFun (Measure.dirac x) (-t) = starRingEnd ℂ (charFun (Measure.dirac x) t)) := by
  refine ⟨inferInstance, fun t ↦ ?_, fun t ↦ (charFun_positiveDefinite_hermitian.{0} _).1 t⟩
  rw [MeasureTheory.charFun_dirac]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]

/-- Non-vacuity witness for Pólya's criterion: the unit triangular tent function
`t ↦ max (1 - |t|) 0` is the characteristic function of a unique Borel probability measure on
`ℝ`. -/
theorem tentFunction_isCharacteristicFunction :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t : ℝ, charFun μ t = ((max (1 - |t|) 0 : ℝ) : ℂ) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (tentFunction 1) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [tentFunction_def, div_one, smul_eq_mul]
    rw [abs_of_nonneg hx, abs_of_nonneg hy,
      abs_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have h1 : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      calc
        1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
        _ = a * (1 - x) + b * (1 - y) := by ring
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hlim : Tendsto (tentFunction 1) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (tentFunction_eq_zero_of_le zero_lt_one (ht.trans (le_abs_self t))).symm
  simpa [tentFunction_def] using polyaEvenConvex_tendsto_zero_isCharacteristicFunction
    (continuous_tentFunction 1) (tentFunction_neg 1) (tentFunction_zero_right 1) hconv hlim

/-- Non-vacuity witness for Pólya's criterion: the Laplace / Cauchy characteristic function
`t ↦ exp (-|t|)` satisfies all hypotheses of Pólya's criterion and is the characteristic function
of a unique Borel probability measure on `ℝ`. -/
theorem laplace_expNegAbs_isCharacteristicFunction :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t : ℝ, charFun μ t = ((Real.exp (-|t|) : ℝ) : ℂ) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-|t|)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [abs_of_nonneg hx, abs_of_nonneg hy,
      abs_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)),
      show -(a * x + b * y) = a * (-x) + b * (-y) by ring]
    exact convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-|t|)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [abs_of_nonneg ht]
  exact polyaEvenConvex_tendsto_zero_isCharacteristicFunction
    (by fun_prop) (fun t ↦ by simp) (by simp) hconv hlim

/-- Endpoint-jump sharpness witness for Lévy Fourier inversion: for `a < b` and
`μ = Measure.dirac a`, the truncated inversion integral converges to `1 / 2`, whereas
`μ.real (Ioc a b) = 0` and `μ.real (Icc a b) = 1`. -/
private theorem levyFourierInversion_atom_sharpness_witness {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (Measure.dirac a) ∧
    (Measure.dirac a).real (Set.Ioc a b) = 0 ∧
    (Measure.dirac a).real (Set.Icc a b) = 1 ∧
    Tendsto
      (fun T : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T,
            (∫ u in a..b, Complex.exp (-(t * u * Complex.I))) * charFun (Measure.dirac a) t)
      atTop (𝓝 ((2⁻¹ : ℝ) : ℂ)) :=
  ⟨inferInstance,
    MeasureTheory.dirac_left_measureReal_Ioc_eq_zero a b,
    MeasureTheory.dirac_left_measureReal_Icc_eq_one hab.le,
    (MeasureTheory.tendsto_levyInversionIntegral_dirac_left hab).congr
      (levyInversionIntegral_eq_explicit (Measure.dirac a) a b)⟩

/-- Non-vacuity witness for Lévy's tail truncation inequality on `Measure.dirac 2` at `u = 1`:
the left-hand side equals `1` and the right-hand side equals `2 * (1 - sin 2 / 2) ≥ 1`. -/
private theorem truncationTailBound_dirac_witness :
    (Measure.dirac (2 : ℝ)).real {x : ℝ | 2 / (1 : ℝ) ≤ |x|} = 1 ∧
    (Measure.dirac (2 : ℝ)).real {x : ℝ | 2 / (1 : ℝ) ≤ |x|} ≤
      (1 : ℝ)⁻¹ * ∫ t in -(1 : ℝ)..(1 : ℝ), (1 - (charFun (Measure.dirac (2 : ℝ)) t).re) := by
  refine ⟨?_, truncationTailBound_via_charFun (Measure.dirac (2 : ℝ)) zero_lt_one⟩
  have hmem : (2 : ℝ) ∈ {x : ℝ | 2 / (1 : ℝ) ≤ |x|} := by norm_num
  rw [Measure.real, Measure.dirac_apply' _
    (isClosed_le continuous_const continuous_abs).measurableSet,
    Set.indicator_of_mem hmem]
  simp

end PaperLib.Probability.CharacteristicFunction
