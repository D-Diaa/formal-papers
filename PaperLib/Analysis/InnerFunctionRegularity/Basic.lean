module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Inner Function Regularity: Unit-Disc Function Spaces, Blaschke Products, and Carleson Contours

Standard Lean axioms complex-analytic carriers, algebraic and measure-theoretic APIs, and
foundational base
cases on the open unit disc `Metric.ball (0 : ℂ) 1` supporting Garnett–Cohn Carleson level-set
contours, Verbitsky–Ahern–Jevtić–Girela–González–Jevtić analytic Besov rescaling, and
Ahern–Clark / Gröhn–Nicolau Stolz-angle derivative Hardy characterizations.

## Main declarations

- **Circular means, Hardy spaces, and inner functions**:
  `Complex.diskCircleMeanRpow`, `Complex.diskIntegralMeanLp`, `Complex.MemDiskHardySpace`,
  `Complex.IsDiskInnerFunction`, `Complex.isDiskInnerFunction_const`,
  `Complex.isDiskInnerFunction_id`, `Complex.atomicDiskSingularInner`.
- **Möbius maps, pseudohyperbolic metric, and Blaschke products**:
  `Complex.diskMobiusSub`, `Complex.diskPseudoDist`, `Complex.diskBlaschkeFactor`,
  `Complex.SatisfiesDiskBlaschkeCondition`, `Complex.IsDiskBlaschkeProductWithZeros`.
- **Taylor coefficients, fractional derivatives, and analytic Besov spaces**:
  `Complex.diskTaylorCoeff`, `Complex.diskFractionalDeriv`, `Complex.analyticBesovNormRpow`,
  `Complex.MemAnalyticBesovSpace`, `Complex.memAnalyticBesovSpace_const_rescale`,
  `Complex.memAnalyticBesovSpace_id_rescale`.
- **Carleson subarcs, Carleson sequences, and Garnett–Cohn contours**:
  `Complex.DiskCarlesonSubarc`, `Complex.diskCarlesonWindow`, `Complex.IsDiskSeparatedSequence`,
  `Complex.IsDiskCarlesonSequence`, `Complex.IsGarnettCarlesonContour`,
  `Complex.isGarnettCarlesonContour_const`.
- **Stolz regions and Stolz-angle zero-sum integrals**:
  `Complex.diskStolzRegion`, `Complex.stolzAngleZeroSum`, `Complex.stolzAngleZeroSumIntegral`,
  `Complex.isDiskBlaschkeProductWithZeros_const_and_stolz_zero`,
  `Complex.isDiskBlaschkeProductWithZeros_id_and_stolz_lt_top`,
  `Complex.diskStolzRegion_eq_empty_of_lt_one`,
  `Complex.stolzAngleZeroSumIntegral_eq_zero_of_lt_one`.
-/

@[expose] public section

namespace Complex

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate

private noncomputable abbrev diskRay (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_diskRay {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖diskRay r θ‖ = r := by
  rw [diskRay, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma diskRay_mem_ball {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (θ : ℝ) :
    diskRay r θ ∈ Metric.ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_diskRay hr0]; exact hrR

private lemma volume_Ioc_two_pi :
    volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Ioc, sub_zero]

/-! ### 1. Circular Integral Means, Hardy Spaces, and Inner Functions -/

section HardyAndInner

/-- The $p$-th power circular integral mean
$\frac{1}{2\pi}\int_0^{2\pi} \|f(r e^{i\theta})\|^p\,d\theta$ on $|z| = r$, valued in `ℝ≥0∞`. -/
noncomputable def diskCircleMeanRpow (p r : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ *
    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
      ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)

lemma diskCircleMeanRpow_def (p r : ℝ) (f : ℂ → ℂ) :
    diskCircleMeanRpow p r f =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := rfl

@[simp]
lemma diskCircleMeanRpow_const (p r : ℝ) (c : ℂ) :
    diskCircleMeanRpow p r (fun _ ↦ c) = ENNReal.ofReal (‖c‖ ^ p) := by
  rw [diskCircleMeanRpow_def, setLIntegral_const, volume_Ioc_two_pi,
    mul_comm (ENNReal.ofReal (‖c‖ ^ p)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]

/-- For $p > 0$, `diskCircleMeanRpow p r` of the zero function vanishes. -/
lemma diskCircleMeanRpow_zero {p : ℝ} (hp : 0 < p) (r : ℝ) :
    diskCircleMeanRpow p r (fun _ ↦ 0) = 0 := by
  rw [diskCircleMeanRpow_const, norm_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]

/-- Upper bound on `diskCircleMeanRpow` from a uniform modulus bound on the circle $|z| = r$. -/
lemma diskCircleMeanRpow_le_of_norm_le_const {p r M : ℝ} {f : ℂ → ℂ}
    (hp : 0 ≤ p) (hM : 0 ≤ M)
    (h : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M) :
    diskCircleMeanRpow p r f ≤ ENNReal.ofReal (M ^ p) := by
  have h1 : ENNReal.ofReal (M ^ p) = diskCircleMeanRpow p r (fun _ ↦ (M : ℂ)) := by
    rw [diskCircleMeanRpow_const, Complex.norm_real, Real.norm_of_nonneg hM]
  rw [h1, diskCircleMeanRpow_def, diskCircleMeanRpow_def]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ ?_) _
  rw [Complex.norm_real, Real.norm_of_nonneg hM]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (h θ hθ) hp)

/-- The circular $L^p$ integral mean
$M_p(r, f) = \left(\frac{1}{2\pi}\int_0^{2\pi} \|f(r e^{i\theta})\|^p\,d\theta\right)^{1/p}$. -/
noncomputable def diskIntegralMeanLp (p r : ℝ) (f : ℂ → ℂ) : ℝ :=
  ((2 * Real.pi)⁻¹ *
    ∫ θ in Set.Ioc 0 (2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p)

lemma diskIntegralMeanLp_def (p r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMeanLp p r f =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc 0 (2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := rfl

private lemma diskCircleMean_integral_nonneg (p r : ℝ) (f : ℂ → ℂ) :
    0 ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioc 0 (2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
  mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)

/-- The circular $L^p$ integral mean `diskIntegralMeanLp` is always nonnegative. -/
lemma diskIntegralMeanLp_nonneg (p r : ℝ) (f : ℂ → ℂ) : 0 ≤ diskIntegralMeanLp p r f :=
  Real.rpow_nonneg (diskCircleMean_integral_nonneg p r f) _

@[simp]
lemma diskIntegralMeanLp_const {p : ℝ} (hp : 0 < p) (r : ℝ) (c : ℂ) :
    diskIntegralMeanLp p r (fun _ ↦ c) = ‖c‖ := by
  rw [diskIntegralMeanLp_def, setIntegral_const, Measure.real, volume_Ioc_two_pi,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Upper bound on `diskIntegralMeanLp` from a uniform modulus bound on the circle $|z| = r$. -/
lemma diskIntegralMeanLp_le_of_norm_le_const {p r M : ℝ} {f : ℂ → ℂ}
    (hp : 0 < p) (hM : 0 ≤ M)
    (h : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M) :
    diskIntegralMeanLp p r f ≤ M := by
  rw [diskIntegralMeanLp_def]
  by_cases hint : IntegrableOn
      (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
      (Set.Ioc 0 (2 * Real.pi))
  · have h_int := setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun θ hθ ↦ Real.rpow_le_rpow (norm_nonneg _) (h θ hθ) hp.le
    rw [setIntegral_const, Measure.real, volume_Ioc_two_pi,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul] at h_int
    have h_mean := (mul_le_mul_of_nonneg_left h_int (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (inv_mul_cancel_left₀ Real.two_pi_pos.ne' _)
    exact (Real.rpow_le_rpow (diskCircleMean_integral_nonneg p r f) h_mean
      (one_div_pos.mpr hp).le).trans_eq
      (by rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one])
  · rw [integral_undef hint, mul_zero, Real.zero_rpow (one_div_ne_zero hp.ne')]; exact hM

/-- Membership predicate for the **analytic Hardy space** $H^p(\mathbb{D})$ ($0 < p < \infty$) on
the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def MemDiskHardySpace (f : ℂ → ℂ) (p : ℝ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 < p ∧
    ∃ M ≥ 0, ∀ r ∈ Set.Ico 0 1, diskIntegralMeanLp p r f ≤ M

lemma memDiskHardySpace_def (f : ℂ → ℂ) (p : ℝ) :
    MemDiskHardySpace f p ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 < p ∧
        ∃ M ≥ 0, ∀ r ∈ Set.Ico 0 1, diskIntegralMeanLp p r f ≤ M := Iff.rfl

@[simp, grind =]
lemma memDiskHardySpace_iff {f : ℂ → ℂ} {p : ℝ} :
    MemDiskHardySpace f p ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 < p ∧
        ∃ M ≥ 0, ∀ r ∈ Set.Ico 0 1, diskIntegralMeanLp p r f ≤ M := Iff.rfl

/-- Every function in $H^p(\mathbb{D})$ is complex differentiable on `Metric.ball 0 1`. -/
lemma MemDiskHardySpace.differentiableOn {f : ℂ → ℂ} {p : ℝ} (hf : MemDiskHardySpace f p) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

lemma MemDiskHardySpace.pos {f : ℂ → ℂ} {p : ℝ} (hf : MemDiskHardySpace f p) : 0 < p := hf.2.1

/-- Every constant function belongs to $H^p(\mathbb{D})$ for every $p > 0$. -/
lemma memDiskHardySpace_const (c : ℂ) {p : ℝ} (hp : 0 < p) :
    MemDiskHardySpace (fun _ ↦ c) p :=
  ⟨differentiableOn_const c, hp, ‖c‖, norm_nonneg c,
    fun r _ ↦ (diskIntegralMeanLp_const hp r c).le⟩

/-- A function $\Theta : \mathbb{C} \to \mathbb{C}$ is an **inner function** on the open unit disc
`Metric.ball (0 : ℂ) 1` if it is complex differentiable on `Metric.ball 0 1`, satisfies
$\|\Theta(z)\| \le 1$ on `Metric.ball 0 1`, and has radial modulus limit $1$ almost everywhere on
$(0, 2\pi]$. -/
def IsDiskInnerFunction (Θ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Θ (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1) ∧
    ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      Filter.Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1)

lemma isDiskInnerFunction_def (Θ : ℂ → ℂ) :
    IsDiskInnerFunction Θ ↔
      DifferentiableOn ℂ Θ (Metric.ball 0 1) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1) ∧
        ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
          Filter.Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
            (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := Iff.rfl

@[simp, grind =] lemma isDiskInnerFunction_iff {Θ : ℂ → ℂ} :
    IsDiskInnerFunction Θ ↔
      DifferentiableOn ℂ Θ (Metric.ball 0 1) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1) ∧
        ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
          Filter.Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
            (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := Iff.rfl

lemma IsDiskInnerFunction.differentiableOn {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    DifferentiableOn ℂ Θ (Metric.ball 0 1) := hΘ.1

lemma IsDiskInnerFunction.norm_le_one {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖Θ z‖ ≤ 1 := hΘ.2.1 z hz

lemma IsDiskInnerFunction.ae_tendsto_norm_one {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      Filter.Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := hΘ.2.2

lemma IsDiskInnerFunction.memDiskHardySpace {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) {p : ℝ}
    (hp : 0 < p) : MemDiskHardySpace Θ p :=
  ⟨hΘ.differentiableOn, hp, 1, zero_le_one, fun r hr ↦
    diskIntegralMeanLp_le_of_norm_le_const (r := r) hp zero_le_one
      fun θ _ ↦ hΘ.norm_le_one (diskRay_mem_ball hr.1 hr.2 θ)⟩

lemma IsDiskInnerFunction.const_mul {c : ℂ} (hc : ‖c‖ = 1) {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) : IsDiskInnerFunction (fun z ↦ c * Θ z) :=
  ⟨hΘ.differentiableOn.const_mul c,
    fun z hz ↦ by rw [norm_mul, hc, one_mul]; exact hΘ.norm_le_one hz,
    hΘ.ae_tendsto_norm_one.mono fun _ hθ ↦ by simpa [norm_mul, hc] using hθ⟩

/-- Every unimodular constant function $z \mapsto c$ ($\|c\| = 1$) is an inner function on the
open unit disc. -/
theorem isDiskInnerFunction_const {c : ℂ} (hc : ‖c‖ = 1) :
    IsDiskInnerFunction (fun _ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc.le,
    Eventually.of_forall fun _ ↦ by dsimp only; rw [hc]; exact tendsto_const_nhds⟩

/-- The coordinate identity function $\mathrm{id} : \mathbb{C} \to \mathbb{C}$ is an inner function
on the open unit disc. -/
theorem isDiskInnerFunction_id : IsDiskInnerFunction id :=
  ⟨differentiableOn_id, fun _ hz ↦ (mem_ball_zero_iff.mp hz).le,
    Eventually.of_forall fun θ ↦ by
      have hnorm : ∀ r : ℝ, ‖id ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ = |r| := fun r ↦ by
        rw [id_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hnorm]
      simpa using (continuous_abs.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds⟩

/-- The **atomic singular inner function** $S(z) = \exp\left(\frac{z + 1}{z - 1}\right)$ on the
unit disc with unit singular point mass at $z = 1$. -/
noncomputable def atomicDiskSingularInner (z : ℂ) : ℂ :=
  Complex.exp ((z + 1) / (z - 1))

lemma atomicDiskSingularInner_def :
    atomicDiskSingularInner = fun z ↦ Complex.exp ((z + 1) / (z - 1)) := rfl

@[simp, grind =]
lemma atomicDiskSingularInner_apply (z : ℂ) :
    atomicDiskSingularInner z = Complex.exp ((z + 1) / (z - 1)) := rfl

end HardyAndInner

/-! ### 2. Möbius Maps, Pseudohyperbolic Metric, and Blaschke Products -/

section MobiusAndBlaschke

/-- The disc Möbius transformation $\varphi_a(z) = \frac{z - a}{1 - \bar{a} z}$. -/
noncomputable def diskMobiusSub (a z : ℂ) : ℂ := (z - a) / (1 - star a * z)

lemma diskMobiusSub_def (a z : ℂ) : diskMobiusSub a z = (z - a) / (1 - star a * z) := rfl

@[simp, grind =] lemma diskMobiusSub_self (a : ℂ) : diskMobiusSub a a = 0 := by simp [diskMobiusSub]

@[simp, grind =] lemma diskMobiusSub_zero_left (z : ℂ) : diskMobiusSub 0 z = z := by
  simp [diskMobiusSub]

@[simp, grind =] lemma diskMobiusSub_zero_right (a : ℂ) : diskMobiusSub a 0 = -a := by
  simp [diskMobiusSub]

/-- Fundamental Möbius norm identity:
$\|1 - \bar{a} z\|^2 - \|z - a\|^2 = (1 - \|a\|^2)(1 - \|z\|^2)$ for all $a, z \in \mathbb{C}$. -/
lemma norm_one_sub_star_mul_sq_sub_norm_sub_sq (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma one_sub_star_mul_ne_zero_of_mem_ball {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - star a * z ≠ 0 := by
  have h := norm_sub_norm_le (1 : ℂ) (star a * z)
  simp only [norm_one, norm_mul, norm_star] at h
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact norm_pos_iff.mp (by nlinarith [norm_nonneg a, norm_nonneg z])

/-- Whenever $a, z \in \mathbb{D}$, $\|\varphi_a(z)\| < 1$. -/
lemma norm_diskMobiusSub_lt_one {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖diskMobiusSub a z‖ < 1 := by
  have hd : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  have hn : ‖1 - star a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 0 < 1 - ‖diskMobiusSub a z‖ ^ 2 := by
    rw [diskMobiusSub_def, norm_div, div_pow, one_sub_div hn,
      norm_one_sub_star_mul_sq_sub_norm_sub_sq]
    exact div_pos (mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z]))
      (sq_pos_of_pos (norm_pos_iff.mpr hd))
  nlinarith [norm_nonneg (diskMobiusSub a z)]

/-- The **pseudohyperbolic distance** $\rho(z, w) = \|\varphi_w(z)\| =
\left\|\frac{z - w}{1 - \bar{w} z}\right\|$ on $\mathbb{C}$. -/
noncomputable def diskPseudoDist (z w : ℂ) : ℝ := ‖diskMobiusSub w z‖

lemma diskPseudoDist_def (z w : ℂ) : diskPseudoDist z w = ‖diskMobiusSub w z‖ := rfl

lemma diskPseudoDist_nonneg (z w : ℂ) : 0 ≤ diskPseudoDist z w := norm_nonneg _

@[simp, grind =] lemma diskPseudoDist_self (z : ℂ) : diskPseudoDist z z = 0 := by
  simp [diskPseudoDist]

@[simp, grind =] lemma diskPseudoDist_zero_right (z : ℂ) : diskPseudoDist z 0 = ‖z‖ := by
  simp [diskPseudoDist]

@[simp, grind =] lemma diskPseudoDist_zero_left (w : ℂ) : diskPseudoDist 0 w = ‖w‖ := by
  simp [diskPseudoDist]

/-- Symmetry of the pseudohyperbolic distance: $\rho(z, w) = \rho(w, z)$. -/
lemma diskPseudoDist_comm (z w : ℂ) : diskPseudoDist z w = diskPseudoDist w z := by
  simp only [diskPseudoDist_def, diskMobiusSub_def, norm_div]
  rw [norm_sub_rev]
  congr 1
  calc ‖1 - star w * z‖ = ‖star (1 - star w * z)‖ := (norm_star _).symm
    _ = ‖1 - star z * w‖ := by simp [mul_comm]

/-- Rotational invariance of `diskPseudoDist` under multiplication by a unimodular scalar. -/
lemma diskPseudoDist_mul_left_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (z w : ℂ) :
    diskPseudoDist (u * z) (u * w) = diskPseudoDist z w := by
  have huu : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
  have hden : 1 - star (u * w) * (u * z) = 1 - star w * z := by
    calc 1 - star (u * w) * (u * z) = 1 - star w * ((star u * u) * z) := by
          simp [star_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = 1 - star w * z := by rw [huu, one_mul]
  rw [diskPseudoDist_def, diskPseudoDist_def, diskMobiusSub_def, diskMobiusSub_def, hden,
    ← mul_sub, norm_div, norm_div, norm_mul, hu, one_mul]

/-- For $z, w \in \mathbb{D}$, $\rho(z, w) < 1$. -/
lemma diskPseudoDist_lt_one {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    diskPseudoDist z w < 1 :=
  norm_diskMobiusSub_lt_one hw hz

/-- On $\mathbb{D}$, $\rho(z, w) > 0$ whenever $z \ne w$. -/
lemma diskPseudoDist_pos_of_ne {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) (hzw : z ≠ w) :
    0 < diskPseudoDist z w := by
  rw [diskPseudoDist_def, diskMobiusSub_def, norm_div]
  exact div_pos (norm_sub_pos_iff.mpr hzw)
    (norm_pos_iff.mpr (one_sub_star_mul_ne_zero_of_mem_ball hw hz))

/-- The elementary **Blaschke factor** $b_a(z) = \frac{\|a\|}{a}\frac{a - z}{1 - \bar{a} z}$ for
$a \ne 0$, with $b_0(z) = z$. -/
noncomputable def diskBlaschkeFactor (a z : ℂ) : ℂ :=
  if a = 0 then z else ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z))

lemma diskBlaschkeFactor_def (a z : ℂ) :
    diskBlaschkeFactor a z =
      if a = 0 then z else ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) := rfl

@[simp, grind =] lemma diskBlaschkeFactor_zero_left (z : ℂ) : diskBlaschkeFactor 0 z = z := by
  simp [diskBlaschkeFactor]

@[simp, grind =] lemma diskBlaschkeFactor_self (a : ℂ) : diskBlaschkeFactor a a = 0 := by
  by_cases ha : a = 0 <;> simp [diskBlaschkeFactor, ha]

/-- Modulus of a Blaschke factor equals the pseudohyperbolic distance:
$\|b_a(w)\| = \rho(w, a)$. -/
lemma norm_diskBlaschkeFactor (a w : ℂ) : ‖diskBlaschkeFactor a w‖ = diskPseudoDist w a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hu : ‖(‖a‖ : ℂ) / a‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
        div_self (norm_ne_zero_iff.mpr ha)]
    rw [diskBlaschkeFactor_def, ite_eq_right ha, norm_mul, hu, one_mul, diskPseudoDist_def,
      diskMobiusSub_def, norm_div, norm_div, norm_sub_rev]

/-- A family $(z_k)_{k \in \iota}$ in $\mathbb{C}$ satisfies the **Blaschke condition** on the
unit disc if every $z_k \in \mathbb{D}$ and $\sum_k (1 - \|z_k\|) < \infty$. -/
def SatisfiesDiskBlaschkeCondition {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧ Summable (fun k ↦ 1 - ‖z k‖)

lemma satisfiesDiskBlaschkeCondition_def {ι : Type*} (z : ι → ℂ) :
    SatisfiesDiskBlaschkeCondition z ↔
      (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧ Summable (fun k ↦ 1 - ‖z k‖) := Iff.rfl

@[simp, grind =] lemma satisfiesDiskBlaschkeCondition_iff {ι : Type*} {z : ι → ℂ} :
    SatisfiesDiskBlaschkeCondition z ↔
      (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧ Summable (fun k ↦ 1 - ‖z k‖) := Iff.rfl

lemma SatisfiesDiskBlaschkeCondition.mem_ball {ι : Type*} {z : ι → ℂ}
    (hz : SatisfiesDiskBlaschkeCondition z) (k : ι) : z k ∈ Metric.ball (0 : ℂ) 1 := hz.1 k

lemma SatisfiesDiskBlaschkeCondition.summable {ι : Type*} {z : ι → ℂ}
    (hz : SatisfiesDiskBlaschkeCondition z) : Summable (fun k ↦ 1 - ‖z k‖) := hz.2

/-- Every finite family of points in $\mathbb{D}$ satisfies the Blaschke condition. -/
lemma satisfiesDiskBlaschkeCondition_of_finite {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1) : SatisfiesDiskBlaschkeCondition z :=
  ⟨hz, Summable.of_finite⟩

/-- Predicate stating that $B : \mathbb{C} \to \mathbb{C}$ is a **Blaschke product with zero
family** $(z_k)_{k \in \iota}$ on $\mathbb{D}$: $(z_k)$ satisfies the Blaschke condition, $B$ is an
inner function, and $\prod_k b_{z_k}(w) = c^{-1} B(w)$ for all $w \in \mathbb{D}$ for some
unimodular constant $c$. -/
def IsDiskBlaschkeProductWithZeros (B : ℂ → ℂ) {ι : Type*} (z : ι → ℂ) : Prop :=
  SatisfiesDiskBlaschkeCondition z ∧ IsDiskInnerFunction B ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, HasProd (fun k ↦ diskBlaschkeFactor (z k) w) (c⁻¹ * B w)

lemma isDiskBlaschkeProductWithZeros_def (B : ℂ → ℂ) {ι : Type*} (z : ι → ℂ) :
    IsDiskBlaschkeProductWithZeros B z ↔
      SatisfiesDiskBlaschkeCondition z ∧ IsDiskInnerFunction B ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1,
            HasProd (fun k ↦ diskBlaschkeFactor (z k) w) (c⁻¹ * B w) := Iff.rfl

@[simp, grind =]
lemma isDiskBlaschkeProductWithZeros_iff {B : ℂ → ℂ} {ι : Type*} {z : ι → ℂ} :
    IsDiskBlaschkeProductWithZeros B z ↔
      SatisfiesDiskBlaschkeCondition z ∧ IsDiskInnerFunction B ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1,
            HasProd (fun k ↦ diskBlaschkeFactor (z k) w) (c⁻¹ * B w) := Iff.rfl

lemma IsDiskBlaschkeProductWithZeros.satisfiesDiskBlaschkeCondition
    {B : ℂ → ℂ} {ι : Type*} {z : ι → ℂ} (hB : IsDiskBlaschkeProductWithZeros B z) :
    SatisfiesDiskBlaschkeCondition z := hB.1

lemma IsDiskBlaschkeProductWithZeros.isDiskInnerFunction
    {B : ℂ → ℂ} {ι : Type*} {z : ι → ℂ} (hB : IsDiskBlaschkeProductWithZeros B z) :
    IsDiskInnerFunction B := hB.2.1

end MobiusAndBlaschke

/-! ### 3. Taylor Coefficients, Fractional Derivatives, and Analytic Besov Spaces -/

section AnalyticBesov

/-- The $n$-th Taylor coefficient $a_n(f) = \frac{f^{(n)}(0)}{n!}$ of $f : \mathbb{C} \to
\mathbb{C}$ at the origin. -/
noncomputable def diskTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (Nat.factorial n : ℂ)

lemma diskTaylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    diskTaylorCoeff f n = iteratedDeriv n f 0 / (Nat.factorial n : ℂ) := rfl

@[simp, grind =] lemma diskTaylorCoeff_zero (f : ℂ → ℂ) : diskTaylorCoeff f 0 = f 0 := by
  simp [diskTaylorCoeff]

@[simp]
lemma diskTaylorCoeff_const_succ (c : ℂ) (n : ℕ) : diskTaylorCoeff (fun _ ↦ c) (n + 1) = 0 := by
  simp [diskTaylorCoeff, iteratedDeriv_succ']

@[simp, grind =] lemma diskTaylorCoeff_id_one : diskTaylorCoeff id 1 = 1 := by
  simp [diskTaylorCoeff]

@[simp, grind =]
lemma diskTaylorCoeff_id_add_two (n : ℕ) : diskTaylorCoeff id (n + 2) = 0 := by
  rw [diskTaylorCoeff_def, iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
    funext deriv_id]
  simp [iteratedDeriv_succ']

/-- The fractional derivative $D^\alpha f(z) = \sum_{n=0}^\infty (n + 1)^\alpha a_n(f) z^n$ of order
$\alpha \in \mathbb{R}$ on the unit disc. -/
noncomputable def diskFractionalDeriv (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (((n + 1 : ℝ) ^ α : ℝ) : ℂ) * diskTaylorCoeff f n * z ^ n

lemma diskFractionalDeriv_def (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    diskFractionalDeriv α f z =
      ∑' n : ℕ, (((n + 1 : ℝ) ^ α : ℝ) : ℂ) * diskTaylorCoeff f n * z ^ n := rfl

@[simp]
lemma diskFractionalDeriv_const (α : ℝ) (c : ℂ) (z : ℂ) :
    diskFractionalDeriv α (fun _ ↦ c) z = c := by
  rw [diskFractionalDeriv_def, tsum_eq_single 0]
  · simp
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp

@[simp, grind =]
lemma diskFractionalDeriv_id (α : ℝ) (z : ℂ) :
    diskFractionalDeriv α id z = (((2 : ℝ) ^ α : ℝ) : ℂ) * z := by
  rw [diskFractionalDeriv_def, tsum_eq_single 1]
  · norm_num
  · intro n hn
    rcases n with _ | _ | k
    · simp
    · exact absurd rfl hn
    · simp

/-- The $q$-th power **analytic Besov norm functional**
$\|f\|_{B_\alpha^{p,q}}^q = \int_0^1 M_p^q(r, D^{1 + \alpha} f) (1 - r)^{q - 1}\,dr$, valued in
`ℝ≥0∞`. -/
noncomputable def analyticBesovNormRpow (f : ℂ → ℂ) (α p q : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo 0 1,
    (diskCircleMeanRpow p r (diskFractionalDeriv (1 + α) f)) ^ (q / p) *
      ENNReal.ofReal ((1 - r) ^ (q - 1))

lemma analyticBesovNormRpow_def (f : ℂ → ℂ) (α p q : ℝ) :
    analyticBesovNormRpow f α p q =
      ∫⁻ r in Set.Ioo 0 1,
        (diskCircleMeanRpow p r (diskFractionalDeriv (1 + α) f)) ^ (q / p) *
          ENNReal.ofReal ((1 - r) ^ (q - 1)) := rfl

/-- Membership predicate for the **analytic Besov space** $B_\alpha^{p,q}(\mathbb{D})$
($\alpha \ge 0$, $0 < p, q < \infty$) on `Metric.ball (0 : ℂ) 1`. -/
def MemAnalyticBesovSpace (f : ℂ → ℂ) (α p q : ℝ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 ≤ α ∧ 0 < p ∧ 0 < q ∧
    analyticBesovNormRpow f α p q < ⊤

lemma memAnalyticBesovSpace_def (f : ℂ → ℂ) (α p q : ℝ) :
    MemAnalyticBesovSpace f α p q ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 ≤ α ∧ 0 < p ∧ 0 < q ∧
        analyticBesovNormRpow f α p q < ⊤ := Iff.rfl

@[simp, grind =] lemma memAnalyticBesovSpace_iff {f : ℂ → ℂ} {α p q : ℝ} :
    MemAnalyticBesovSpace f α p q ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 ≤ α ∧ 0 < p ∧ 0 < q ∧
        analyticBesovNormRpow f α p q < ⊤ := Iff.rfl

lemma MemAnalyticBesovSpace.differentiableOn {f : ℂ → ℂ} {α p q : ℝ}
    (hf : MemAnalyticBesovSpace f α p q) : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

lemma MemAnalyticBesovSpace.alpha_nonneg {f : ℂ → ℂ} {α p q : ℝ}
    (hf : MemAnalyticBesovSpace f α p q) : 0 ≤ α := hf.2.1

lemma MemAnalyticBesovSpace.p_pos {f : ℂ → ℂ} {α p q : ℝ}
    (hf : MemAnalyticBesovSpace f α p q) : 0 < p := hf.2.2.1

lemma MemAnalyticBesovSpace.q_pos {f : ℂ → ℂ} {α p q : ℝ}
    (hf : MemAnalyticBesovSpace f α p q) : 0 < q := hf.2.2.2.1

lemma MemAnalyticBesovSpace.analyticBesovNormRpow_lt_top {f : ℂ → ℂ} {α p q : ℝ}
    (hf : MemAnalyticBesovSpace f α p q) : analyticBesovNormRpow f α p q < ⊤ := hf.2.2.2.2

private lemma setLIntegral_Ioo_one_sub_rpow_lt_top {s : ℝ} (hs : -1 < s) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ s) < ⊤ := by
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hs
  have hint_sub : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ s) volume 0 1 := by
    simpa using (hint_u.comp_sub_left 1).symm
  have hint_on : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ s) (Set.Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_sub
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
      Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) s)]
  exact ENNReal.ofReal_lt_top

private lemma analyticBesovNormRpow_lt_top_of_norm_fractionalDeriv_le
    {f : ℂ → ℂ} {α p q M : ℝ} (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖diskFractionalDeriv (1 + α) f z‖ ≤ M) :
    analyticBesovNormRpow f α p q < ⊤ := by
  have hqp : 0 < q / p := div_pos hq hp
  rw [analyticBesovNormRpow_def]
  have hle : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (diskCircleMeanRpow p r (diskFractionalDeriv (1 + α) f)) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ (q - 1)) ≤
      ENNReal.ofReal (M ^ q) *
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (q - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    refine mul_le_mul_left ?_ _
    have hcm := diskCircleMeanRpow_le_of_norm_le_const hp.le hM fun θ _ ↦
      hbound _ (diskRay_mem_ball hr.1.le hr.2 θ)
    refine (ENNReal.rpow_le_rpow hcm hqp.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM p) hqp.le, ← Real.rpow_mul hM,
      mul_div_cancel₀ _ hp.ne']
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (setLIntegral_Ioo_one_sub_rpow_lt_top (by linarith)))

/-- Every constant function $z \mapsto c$ belongs to $B_\alpha^{p,q}(\mathbb{D})$ for $\alpha \ge 0$
and $0 < p, q < \infty$. -/
lemma memAnalyticBesovSpace_const (c : ℂ) {α p q : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hq : 0 < q) :
    MemAnalyticBesovSpace (fun _ ↦ c) α p q :=
  ⟨differentiableOn_const c, hα, hp, hq,
    analyticBesovNormRpow_lt_top_of_norm_fractionalDeriv_le hp hq (norm_nonneg c)
      fun z _ ↦ by simp⟩

/-- **Besov rescaling base case (constants)**: for any $c \in \mathbb{C}$, $\alpha \ge 0$, and
$t, p, q > 0$, the constant function $z \mapsto c$ belongs to both $B_\alpha^{p,q}(\mathbb{D})$ and
$B_{\alpha / t}^{p t, q t}(\mathbb{D})$. -/
theorem memAnalyticBesovSpace_const_rescale (c : ℂ) {α t p q : ℝ}
    (hα : 0 ≤ α) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) :
    MemAnalyticBesovSpace (fun _ ↦ c) α p q ∧
      MemAnalyticBesovSpace (fun _ ↦ c) (α / t) (p * t) (q * t) :=
  ⟨memAnalyticBesovSpace_const c hα hp hq,
    memAnalyticBesovSpace_const c (div_nonneg hα ht.le) (mul_pos hp ht) (mul_pos hq ht)⟩

/-- The coordinate inner function $\mathrm{id}$ belongs to $B_\alpha^{p,q}(\mathbb{D})$ for all
$\alpha \ge 0$ and $0 < p, q < \infty$. -/
lemma memAnalyticBesovSpace_id {α p q : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hq : 0 < q) :
    MemAnalyticBesovSpace id α p q :=
  ⟨differentiableOn_id, hα, hp, hq,
    analyticBesovNormRpow_lt_top_of_norm_fractionalDeriv_le hp hq
      (Real.rpow_nonneg zero_le_two (1 + α)) fun z hz ↦ by
        rw [diskFractionalDeriv_id, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (by positivity)).trans_eq
          (mul_one _)⟩

/-- **Besov rescaling base case (coordinate inner function)**: for any $\alpha \ge 0$ and
$t, p, q > 0$, the identity function $\mathrm{id}$ is an inner function belonging simultaneously to
$B_\alpha^{p,q}(\mathbb{D})$ and $B_{\alpha / t}^{p t, q t}(\mathbb{D})$. -/
theorem memAnalyticBesovSpace_id_rescale {α t p q : ℝ}
    (hα : 0 ≤ α) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) :
    IsDiskInnerFunction id ∧
      MemAnalyticBesovSpace id α p q ∧
      MemAnalyticBesovSpace id (α / t) (p * t) (q * t) :=
  ⟨isDiskInnerFunction_id, memAnalyticBesovSpace_id hα hp hq,
    memAnalyticBesovSpace_id (div_nonneg hα ht.le) (mul_pos hp ht) (mul_pos hq ht)⟩

end AnalyticBesov

/-! ### 4. Carleson Subarcs, Carleson Sequences, and Garnett–Cohn Contours -/

/-- Intrinsic parametrization of a radial segment or circular arc $I \subseteq \mathbb{C}$ in a
Garnett–Cohn Carleson contour decomposition on the unit disc. -/
inductive DiskCarlesonSubarc where
  /-- Radial segment $\{r e^{i\theta} : r \in [r_1, r_2]\}$ at angle $\theta$. -/
  | radial (r₁ r₂ θ : ℝ) : DiskCarlesonSubarc
  /-- Circular arc $\{r e^{i\theta} : \theta \in [\theta_1, \theta_2]\}$ at radius $r$. -/
  | circular (r θ₁ θ₂ : ℝ) : DiskCarlesonSubarc

namespace DiskCarlesonSubarc

/-- Well-formedness of a `DiskCarlesonSubarc` inside $\mathbb{D}$: $0 \le r_1 < r_2 < 1$ (radial)
or $0 < r < 1$ and $0 < \theta_2 - \theta_1 \le \pi$ (circular). -/
def InUnitDisc : DiskCarlesonSubarc → Prop
  | radial r₁ r₂ _ => 0 ≤ r₁ ∧ r₁ < r₂ ∧ r₂ < 1
  | circular r θ₁ θ₂ => 0 < r ∧ r < 1 ∧ 0 < θ₂ - θ₁ ∧ θ₂ - θ₁ ≤ Real.pi

/-- The closed subarc $I \subseteq \mathbb{C}$ traced by a `DiskCarlesonSubarc`. -/
noncomputable def arc : DiskCarlesonSubarc → Set ℂ
  | radial r₁ r₂ θ => (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc r₁ r₂
  | circular r θ₁ θ₂ => (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc θ₁ θ₂

/-- The open 1D subarc $\mathring{I} \subseteq \mathbb{C}$ (excluding both endpoints). -/
noncomputable def openArc : DiskCarlesonSubarc → Set ℂ
  | radial r₁ r₂ θ => (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Ioo r₁ r₂
  | circular r θ₁ θ₂ => (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Ioo θ₁ θ₂

/-- The left (or inner) endpoint of a `DiskCarlesonSubarc`. -/
noncomputable def leftEndpoint : DiskCarlesonSubarc → ℂ
  | radial r₁ _ θ => (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  | circular r θ₁ _ => (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)

/-- The right (or outer) endpoint of a `DiskCarlesonSubarc`. -/
noncomputable def rightEndpoint : DiskCarlesonSubarc → ℂ
  | radial _ r₂ θ => (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  | circular r _ θ₂ => (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)

/-- The parameter midpoint of a `DiskCarlesonSubarc`. -/
noncomputable def midpoint : DiskCarlesonSubarc → ℂ
  | radial r₁ r₂ θ => (((r₁ + r₂) / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  | circular r θ₁ θ₂ => (r : ℂ) * Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * Complex.I)

/-- The intrinsic 1D arclength measure $|dz|$ on a `DiskCarlesonSubarc`. -/
noncomputable def arcMeasure : DiskCarlesonSubarc → Measure ℂ
  | radial r₁ r₂ θ => Measure.map (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (volume.restrict (Set.Icc r₁ r₂))
  | circular r θ₁ θ₂ => ENNReal.ofReal r • Measure.map
      (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (volume.restrict (Set.Icc θ₁ θ₂))

@[simp, grind =] lemma inUnitDisc_radial (r₁ r₂ θ : ℝ) :
    (radial r₁ r₂ θ).InUnitDisc ↔ 0 ≤ r₁ ∧ r₁ < r₂ ∧ r₂ < 1 := Iff.rfl

@[simp, grind =] lemma inUnitDisc_circular (r θ₁ θ₂ : ℝ) :
    (circular r θ₁ θ₂).InUnitDisc ↔ 0 < r ∧ r < 1 ∧ 0 < θ₂ - θ₁ ∧ θ₂ - θ₁ ≤ Real.pi := Iff.rfl

@[simp, grind =] lemma arc_radial (r₁ r₂ θ : ℝ) : (radial r₁ r₂ θ).arc =
    (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc r₁ r₂ := rfl

@[simp, grind =] lemma arc_circular (r θ₁ θ₂ : ℝ) : (circular r θ₁ θ₂).arc =
    (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc θ₁ θ₂ := rfl

@[simp, grind =] lemma openArc_radial (r₁ r₂ θ : ℝ) : (radial r₁ r₂ θ).openArc =
    (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Ioo r₁ r₂ := rfl

@[simp, grind =] lemma openArc_circular (r θ₁ θ₂ : ℝ) : (circular r θ₁ θ₂).openArc =
    (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Ioo θ₁ θ₂ := rfl

@[simp, grind =] lemma leftEndpoint_radial (r₁ r₂ θ : ℝ) :
    (radial r₁ r₂ θ).leftEndpoint = (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma leftEndpoint_circular (r θ₁ θ₂ : ℝ) :
    (circular r θ₁ θ₂).leftEndpoint = (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma rightEndpoint_radial (r₁ r₂ θ : ℝ) :
    (radial r₁ r₂ θ).rightEndpoint = (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma rightEndpoint_circular (r θ₁ θ₂ : ℝ) :
    (circular r θ₁ θ₂).rightEndpoint = (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma midpoint_radial (r₁ r₂ θ : ℝ) : (radial r₁ r₂ θ).midpoint =
    (((r₁ + r₂) / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma midpoint_circular (r θ₁ θ₂ : ℝ) : (circular r θ₁ θ₂).midpoint =
    (r : ℂ) * Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma arcMeasure_radial (r₁ r₂ θ : ℝ) : (radial r₁ r₂ θ).arcMeasure =
    Measure.map (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (volume.restrict (Set.Icc r₁ r₂)) := rfl

@[simp, grind =] lemma arcMeasure_circular (r θ₁ θ₂ : ℝ) : (circular r θ₁ θ₂).arcMeasure =
    ENNReal.ofReal r • Measure.map (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (volume.restrict (Set.Icc θ₁ θ₂)) := rfl

lemma openArc_subset_arc (I : DiskCarlesonSubarc) : I.openArc ⊆ I.arc := by
  cases I <;> exact Set.image_mono Set.Ioo_subset_Icc_self

lemma InUnitDisc.midpoint_mem_openArc {I : DiskCarlesonSubarc} (hI : I.InUnitDisc) :
    I.midpoint ∈ I.openArc := by
  cases I with
  | radial r₁ r₂ θ => exact ⟨(r₁ + r₂) / 2, ⟨by linarith [hI.2.1], by linarith [hI.2.1]⟩, rfl⟩
  | circular r θ₁ θ₂ =>
    have hlt : θ₁ < θ₂ := sub_pos.mp hI.2.2.1
    exact ⟨(θ₁ + θ₂) / 2, ⟨by linarith, by linarith⟩, rfl⟩

lemma InUnitDisc.arc_subset_ball {I : DiskCarlesonSubarc} (hI : I.InUnitDisc) :
    I.arc ⊆ Metric.ball (0 : ℂ) 1 := by
  cases I with
  | radial r₁ r₂ θ =>
    rintro _ ⟨r, hr, rfl⟩
    exact diskRay_mem_ball (hI.1.trans hr.1) (hr.2.trans_lt hI.2.2) θ
  | circular r θ₁ θ₂ =>
    rintro _ ⟨θ, _, rfl⟩
    exact diskRay_mem_ball hI.1.le hI.2.1 θ

lemma InUnitDisc.midpoint_mem_ball {I : DiskCarlesonSubarc} (hI : I.InUnitDisc) :
    I.midpoint ∈ Metric.ball (0 : ℂ) 1 :=
  hI.arc_subset_ball (openArc_subset_arc I hI.midpoint_mem_openArc)

end DiskCarlesonSubarc

section CarlesonContours

/-- The Carleson window $S(\theta_0, h) = \{r e^{i\theta} \in \mathbb{C} : 1 - h \le r,\,
\theta \in [\theta_0, \theta_0 + h]\}$. -/
def diskCarlesonWindow (θ₀ h : ℝ) : Set ℂ :=
  {z : ℂ | 1 - h ≤ ‖z‖ ∧
    ∃ θ ∈ Set.Icc θ₀ (θ₀ + h), z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

lemma diskCarlesonWindow_def (θ₀ h : ℝ) :
    diskCarlesonWindow θ₀ h =
      {z : ℂ | 1 - h ≤ ‖z‖ ∧
        ∃ θ ∈ Set.Icc θ₀ (θ₀ + h), z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := rfl

@[simp, grind =]
lemma mem_diskCarlesonWindow_iff {θ₀ h : ℝ} {z : ℂ} :
    z ∈ diskCarlesonWindow θ₀ h ↔
      1 - h ≤ ‖z‖ ∧
        ∃ θ ∈ Set.Icc θ₀ (θ₀ + h), z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := Iff.rfl

/-- A sequence $(z_k)_{k \in \iota}$ in $\mathbb{C}$ is **pseudohyperbolically separated** in
$\mathbb{D}$ if every $z_k \in \mathbb{D}$ and $\inf_{n \ne k} \rho(z_n, z_k) > 0$. -/
def IsDiskSeparatedSequence {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧
    ∃ δ > 0, Pairwise (fun n k ↦ δ < diskPseudoDist (z n) (z k))

lemma isDiskSeparatedSequence_def {ι : Type*} (z : ι → ℂ) :
    IsDiskSeparatedSequence z ↔
      (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧
        ∃ δ > 0, Pairwise (fun n k ↦ δ < diskPseudoDist (z n) (z k)) := Iff.rfl

@[simp, grind =]
lemma isDiskSeparatedSequence_iff {ι : Type*} {z : ι → ℂ} :
    IsDiskSeparatedSequence z ↔
      (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧
        ∃ δ > 0, Pairwise (fun n k ↦ δ < diskPseudoDist (z n) (z k)) := Iff.rfl

/-- A family $(z_k)_{k \in \iota}$ in $\mathbb{C}$ is a **Carleson sequence** with constant
$C \in \mathbb{R}$ if every $z_k \in \mathbb{D}$, $\sum_k (1 - \|z_k\|) \le 2\pi C$, and every
Carleson window $S(\theta_0, h)$ ($0 < h < 2\pi$) carries Blaschke weight at most $C h$. -/
def IsDiskCarlesonSequence {ι : Type*} (z : ι → ℂ) (C : ℝ) : Prop :=
  (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧
    (∑' k, ENNReal.ofReal (1 - ‖z k‖) ≤ ENNReal.ofReal (C * (2 * Real.pi))) ∧
    ∀ θ₀ : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      ∑' k, (z ⁻¹' diskCarlesonWindow θ₀ h).indicator
        (fun j ↦ ENNReal.ofReal (1 - ‖z j‖)) k ≤ ENNReal.ofReal (C * h)

lemma isDiskCarlesonSequence_def {ι : Type*} (z : ι → ℂ) (C : ℝ) :
    IsDiskCarlesonSequence z C ↔
      (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧
        (∑' k, ENNReal.ofReal (1 - ‖z k‖) ≤ ENNReal.ofReal (C * (2 * Real.pi))) ∧
        ∀ θ₀ : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∑' k, (z ⁻¹' diskCarlesonWindow θ₀ h).indicator
            (fun j ↦ ENNReal.ofReal (1 - ‖z j‖)) k ≤ ENNReal.ofReal (C * h) := Iff.rfl

@[simp, grind =]
lemma isDiskCarlesonSequence_iff {ι : Type*} {z : ι → ℂ} {C : ℝ} :
    IsDiskCarlesonSequence z C ↔
      (∀ k, z k ∈ Metric.ball (0 : ℂ) 1) ∧
        (∑' k, ENNReal.ofReal (1 - ‖z k‖) ≤ ENNReal.ofReal (C * (2 * Real.pi))) ∧
        ∀ θ₀ : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∑' k, (z ⁻¹' diskCarlesonWindow θ₀ h).indicator
            (fun j ↦ ENNReal.ofReal (1 - ‖z j‖)) k ≤ ENNReal.ofReal (C * h) := Iff.rfl

/-- **Garnett–Cohn Carleson contour predicate**: an open sublevel region $\Omega \subseteq
\mathbb{D}$ and a countable family of well-formed radial/circular subarcs $(I_n)_{n \in \iota}$
covering $\partial \Omega \cap \mathbb{D}$ with pairwise disjoint open arcs, modulus band
$\varepsilon_0 < \|\Theta\| < \varepsilon$ along $\bigcup_n I_n$, sublevel/superlevel separation on
$\Omega$ and $\mathbb{D} \setminus \Omega$, uniform pseudohyperbolic endpoint spacing
$\delta_1 \le \rho(a_n, b_n) \le \delta_2$, and a separated Carleson midpoint sequence. -/
def IsGarnettCarlesonContour (Θ : ℂ → ℂ) (ε : ℝ) {ι : Type*}
    (I : ι → DiskCarlesonSubarc) (Ω : Set ℂ) : Prop :=
  Countable ι ∧ 0 < ε ∧ ε < 1 ∧ IsOpen Ω ∧ Ω ⊆ Metric.ball 0 1 ∧
    (∀ n, (I n).InUnitDisc) ∧ Pairwise (Disjoint on fun n ↦ (I n).openArc) ∧
    (∃ ε₀ ∈ Set.Ioo (0 : ℝ) ε, (∀ z ∈ Ω, ‖Θ z‖ < ε) ∧
      (∀ z ∈ Metric.ball 0 1 \ Ω, ε₀ < ‖Θ z‖) ∧
      (∀ n, ∀ z ∈ (I n).arc, ε₀ < ‖Θ z‖ ∧ ‖Θ z‖ < ε)) ∧
    frontier Ω ∩ Metric.ball 0 1 ⊆ ⋃ n, (I n).arc ∧
    (∃ δ₁ δ₂, 0 < δ₁ ∧ δ₁ ≤ δ₂ ∧ δ₂ < 1 ∧
      ∀ n, δ₁ ≤ diskPseudoDist (I n).leftEndpoint (I n).rightEndpoint ∧
        diskPseudoDist (I n).leftEndpoint (I n).rightEndpoint ≤ δ₂) ∧
    IsDiskSeparatedSequence (fun n ↦ (I n).midpoint) ∧
    ∃ C > 0, IsDiskCarlesonSequence (fun n ↦ (I n).midpoint) C

lemma isGarnettCarlesonContour_def (Θ : ℂ → ℂ) (ε : ℝ) {ι : Type*}
    (I : ι → DiskCarlesonSubarc) (Ω : Set ℂ) :
    IsGarnettCarlesonContour Θ ε I Ω ↔
      Countable ι ∧ 0 < ε ∧ ε < 1 ∧ IsOpen Ω ∧ Ω ⊆ Metric.ball 0 1 ∧
        (∀ n, (I n).InUnitDisc) ∧ Pairwise (Disjoint on fun n ↦ (I n).openArc) ∧
        (∃ ε₀ ∈ Set.Ioo (0 : ℝ) ε, (∀ z ∈ Ω, ‖Θ z‖ < ε) ∧
          (∀ z ∈ Metric.ball 0 1 \ Ω, ε₀ < ‖Θ z‖) ∧
          (∀ n, ∀ z ∈ (I n).arc, ε₀ < ‖Θ z‖ ∧ ‖Θ z‖ < ε)) ∧
        frontier Ω ∩ Metric.ball 0 1 ⊆ ⋃ n, (I n).arc ∧
        (∃ δ₁ δ₂, 0 < δ₁ ∧ δ₁ ≤ δ₂ ∧ δ₂ < 1 ∧
          ∀ n, δ₁ ≤ diskPseudoDist (I n).leftEndpoint (I n).rightEndpoint ∧
            diskPseudoDist (I n).leftEndpoint (I n).rightEndpoint ≤ δ₂) ∧
        IsDiskSeparatedSequence (fun n ↦ (I n).midpoint) ∧
        ∃ C > 0, IsDiskCarlesonSequence (fun n ↦ (I n).midpoint) C := Iff.rfl

@[simp, grind =]
lemma isGarnettCarlesonContour_iff {Θ : ℂ → ℂ} {ε : ℝ} {ι : Type*}
    {I : ι → DiskCarlesonSubarc} {Ω : Set ℂ} :
    IsGarnettCarlesonContour Θ ε I Ω ↔
      Countable ι ∧ 0 < ε ∧ ε < 1 ∧ IsOpen Ω ∧ Ω ⊆ Metric.ball 0 1 ∧
        (∀ n, (I n).InUnitDisc) ∧ Pairwise (Disjoint on fun n ↦ (I n).openArc) ∧
        (∃ ε₀ ∈ Set.Ioo (0 : ℝ) ε, (∀ z ∈ Ω, ‖Θ z‖ < ε) ∧
          (∀ z ∈ Metric.ball 0 1 \ Ω, ε₀ < ‖Θ z‖) ∧
          (∀ n, ∀ z ∈ (I n).arc, ε₀ < ‖Θ z‖ ∧ ‖Θ z‖ < ε)) ∧
        frontier Ω ∩ Metric.ball 0 1 ⊆ ⋃ n, (I n).arc ∧
        (∃ δ₁ δ₂, 0 < δ₁ ∧ δ₁ ≤ δ₂ ∧ δ₂ < 1 ∧
          ∀ n, δ₁ ≤ diskPseudoDist (I n).leftEndpoint (I n).rightEndpoint ∧
            diskPseudoDist (I n).leftEndpoint (I n).rightEndpoint ≤ δ₂) ∧
        IsDiskSeparatedSequence (fun n ↦ (I n).midpoint) ∧
        ∃ C > 0, IsDiskCarlesonSequence (fun n ↦ (I n).midpoint) C := Iff.rfl

/-- **Carleson contour base case (unimodular constants)**: for every unimodular constant
$c \in \mathbb{C}$ ($\|c\| = 1$) and every $\varepsilon \in (0, 1)$, the empty subarc family over
$\Omega = \emptyset$ is a valid Garnett–Cohn Carleson contour for $z \mapsto c$. -/
theorem isGarnettCarlesonContour_const {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsGarnettCarlesonContour (fun _ ↦ c) ε Empty.elim ∅ :=
  ⟨inferInstance, hε₀, hε₁, isOpen_empty, Set.empty_subset _, fun n ↦ n.elim, fun n ↦ n.elim,
    ⟨ε / 2, ⟨half_pos hε₀, half_lt_self hε₀⟩, fun _ hz ↦ hz.elim,
      fun _ _ ↦ by rw [hc]; linarith, fun n ↦ n.elim⟩,
    by simp, ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, fun n ↦ n.elim⟩,
    ⟨fun n ↦ n.elim, 1 / 2, by norm_num, fun n ↦ n.elim⟩,
    ⟨1, zero_lt_one, fun n ↦ n.elim, by simp, fun _ _ _ ↦ by simp⟩⟩

end CarlesonContours

/-! ### 5. Stolz Regions and Stolz-Angle Zero-Sum Integrals -/

section StolzRegions

/-- The **Stolz region**
$\Gamma_\eta(e^{i\theta}) = \{z \in \mathbb{D} : \|z - e^{i\theta}\| \le \eta(1 - \|z\|)\}$
of aperture parameter $\eta \in \mathbb{R}$ at the boundary point $e^{i\theta}$. -/
noncomputable def diskStolzRegion (η θ : ℝ) : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 | ‖z - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ η * (1 - ‖z‖)}

lemma diskStolzRegion_def (η θ : ℝ) :
    diskStolzRegion η θ =
      {z ∈ Metric.ball (0 : ℂ) 1 |
        ‖z - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ η * (1 - ‖z‖)} := rfl

@[simp, grind =]
lemma mem_diskStolzRegion_iff {η θ : ℝ} {z : ℂ} :
    z ∈ diskStolzRegion η θ ↔
      z ∈ Metric.ball (0 : ℂ) 1 ∧
        ‖z - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ η * (1 - ‖z‖) := Iff.rfl

lemma diskStolzRegion_mono {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (θ : ℝ) :
    diskStolzRegion η₁ θ ⊆ diskStolzRegion η₂ θ :=
  fun _ hz ↦ ⟨hz.1,
    hz.2.trans (mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr (mem_ball_zero_iff.mp hz.1).le))⟩

/-- The **Stolz-angle zero sum**
$\sum_{z_k \in \Gamma_\eta(e^{i\theta})} (1 - \|z_k\|)^{-1}$, valued in `ℝ≥0∞`. -/
noncomputable def stolzAngleZeroSum {ι : Type*} (z : ι → ℂ) (η θ : ℝ) : ℝ≥0∞ :=
  ∑' k, (diskStolzRegion η θ).indicator (fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖))) (z k)

lemma stolzAngleZeroSum_def {ι : Type*} (z : ι → ℂ) (η θ : ℝ) :
    stolzAngleZeroSum z η θ =
      ∑' k, (diskStolzRegion η θ).indicator (fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖))) (z k) := rfl

@[simp, grind =]
lemma stolzAngleZeroSum_empty {ι : Type*} [IsEmpty ι] (z : ι → ℂ) (η θ : ℝ) :
    stolzAngleZeroSum z η θ = 0 := by simp [stolzAngleZeroSum_def]

lemma stolzAngleZeroSum_mono {ι : Type*} (z : ι → ℂ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (θ : ℝ) :
    stolzAngleZeroSum z η₁ θ ≤ stolzAngleZeroSum z η₂ θ :=
  tsum_le_tsum fun k ↦
    Set.indicator_le_indicator_of_subset (diskStolzRegion_mono hη θ) (fun _ ↦ bot_le) (z k)

/-- The **Stolz-angle zero-sum $L^p$ integral**
$\int_0^{2\pi} \left(\sum_{z_k \in \Gamma_\eta(e^{i\theta})} (1 - \|z_k\|)^{-1}\right)^p d\theta$,
valued in `ℝ≥0∞`. -/
noncomputable def stolzAngleZeroSumIntegral {ι : Type*} (z : ι → ℂ) (η p : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (stolzAngleZeroSum z η θ) ^ p

lemma stolzAngleZeroSumIntegral_def {ι : Type*} (z : ι → ℂ) (η p : ℝ) :
    stolzAngleZeroSumIntegral z η p =
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (stolzAngleZeroSum z η θ) ^ p := rfl

@[simp]
lemma stolzAngleZeroSumIntegral_empty {ι : Type*} [IsEmpty ι] (z : ι → ℂ) (η : ℝ) {p : ℝ}
    (hp : 0 < p) : stolzAngleZeroSumIntegral z η p = 0 := by
  simp [stolzAngleZeroSumIntegral_def, ENNReal.zero_rpow_of_pos hp]

lemma stolzAngleZeroSumIntegral_mono {ι : Type*} (z : ι → ℂ) {η₁ η₂ p : ℝ}
    (hη : η₁ ≤ η₂) (hp : 0 ≤ p) :
    stolzAngleZeroSumIntegral z η₁ p ≤ stolzAngleZeroSumIntegral z η₂ p :=
  lintegral_mono fun θ ↦ ENNReal.rpow_le_rpow (stolzAngleZeroSum_mono z hη θ) hp

/-- **Stolz-angle Blaschke base case (unimodular constants)**: every unimodular constant function
$z \mapsto c$ ($\|c\| = 1$) is an empty-zero Blaschke product with vanishing Stolz-angle zero-sum
integral for all $\eta \in \mathbb{R}$ and $p > 0$. -/
theorem isDiskBlaschkeProductWithZeros_const_and_stolz_zero {c : ℂ} (hc : ‖c‖ = 1) (η : ℝ)
    {p : ℝ} (hp : 0 < p) :
    IsDiskBlaschkeProductWithZeros (fun _ ↦ c) (Empty.elim : Empty → ℂ) ∧
      stolzAngleZeroSumIntegral (Empty.elim : Empty → ℂ) η p = 0 := by
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hc; exact zero_ne_one hc
  exact ⟨⟨satisfiesDiskBlaschkeCondition_of_finite fun k ↦ k.elim,
    isDiskInnerFunction_const hc, c, hc, fun w _ ↦ by
      rw [inv_mul_cancel₀ hc0]; exact hasProd_empty⟩,
    stolzAngleZeroSumIntegral_empty Empty.elim η hp⟩

/-- **Stolz-angle Blaschke base case (coordinate inner function)**: for any $\eta \ge 1$ and
$p > 0$, the identity function $\mathrm{id}$ is a Blaschke product with a single zero at the origin
and finite Stolz-angle zero-sum integral (with $\mathrm{id}' = 1 \in H^p(\mathbb{D})$). -/
theorem isDiskBlaschkeProductWithZeros_id_and_stolz_lt_top {η p : ℝ}
    (hη : 1 ≤ η) (hp : 0 < p) :
    MemDiskHardySpace (deriv (id : ℂ → ℂ)) p ∧
      IsDiskBlaschkeProductWithZeros id (fun _ : Unit ↦ (0 : ℂ)) ∧
      stolzAngleZeroSumIntegral (fun _ : Unit ↦ (0 : ℂ)) η p < ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from funext deriv_id]
    exact memDiskHardySpace_const 1 hp
  · refine ⟨satisfiesDiskBlaschkeCondition_of_finite fun _ ↦ by simp,
      isDiskInnerFunction_id, 1, norm_one, fun w _ ↦ ?_⟩
    rw [inv_one, one_mul, id_eq]; simp [diskBlaschkeFactor_zero_left]
  · have hmem : ∀ θ : ℝ, (0 : ℂ) ∈ diskStolzRegion η θ := fun θ ↦ by
      rw [mem_diskStolzRegion_iff, zero_sub, norm_neg, Complex.norm_exp_ofReal_mul_I, norm_zero,
        sub_zero, mul_one]
      exact ⟨by simp, hη⟩
    have hsum : ∀ θ : ℝ, stolzAngleZeroSum (fun _ : Unit ↦ (0 : ℂ)) η θ = 1 := fun θ ↦ by
      rw [stolzAngleZeroSum_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
        Set.indicator_of_mem (hmem θ), norm_zero, sub_zero, div_one, ENNReal.ofReal_one]
    rw [stolzAngleZeroSumIntegral_def]
    simp_rw [hsum, ENNReal.one_rpow, setLIntegral_one, volume_Ioc_two_pi]
    exact ENNReal.ofReal_lt_top

/-- **Sub-unit aperture degeneracy ($\eta < 1$)**: for every $\eta < 1$ and $\theta \in \mathbb{R}$,
the Stolz region $\Gamma_\eta(e^{i\theta})$ is empty. -/
theorem diskStolzRegion_eq_empty_of_lt_one {η : ℝ} (hη : η < 1) (θ : ℝ) :
    diskStolzRegion η θ = ∅ := by
  ext z; rw [mem_diskStolzRegion_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hz_ball, hstolz⟩
  have htri : 1 - ‖z‖ ≤ ‖z - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    have h := norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) z
    rwa [Complex.norm_exp_ofReal_mul_I, norm_sub_rev] at h
  nlinarith [mem_ball_zero_iff.mp hz_ball]

/-- For every $\eta < 1$, $p > 0$, and arbitrary sequence $(z_k)$, the Stolz-angle zero-sum $L^p$
integral vanishes identically. -/
theorem stolzAngleZeroSumIntegral_eq_zero_of_lt_one {ι : Type*} (z : ι → ℂ) {η p : ℝ}
    (hη : η < 1) (hp : 0 < p) :
    stolzAngleZeroSumIntegral z η p = 0 := by
  rw [stolzAngleZeroSumIntegral_def]
  have h0 : ∀ θ : ℝ, (stolzAngleZeroSum z η θ) ^ p = 0 := fun θ ↦ by
    rw [stolzAngleZeroSum_def]
    simp [diskStolzRegion_eq_empty_of_lt_one hη θ, ENNReal.zero_rpow_of_pos hp]
  simp_rw [h0, lintegral_zero]

end StolzRegions

end Complex
