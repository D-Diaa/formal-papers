module

public import PaperLib.Probability.VariationalSPDE.CylindricalNoise
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Analysis.Convolution.Young
import TauCeti.Probability.Independence.InfinitePi

/-!
# Euclidean Bessel Potential Kernels, Cylindrical Brownian Realizations, and Wiener Integrals

This module develops (under standard Lean axioms) analytical and probabilistic foundations for
parabolic SPDEs on
Euclidean spaces:

1. **Euclidean Bessel potential kernel and Young $L^p$ contractivity**: for any order $s > 0$ on a
   finite-dimensional real inner product space `E`, the heat-kernel subordination formula
   $$G_s(x) = \Gamma(s / 2)^{-1} \int_0^\infty t^{s / 2 - 1} e^{-t} K_t(x)\,dt$$
   defines a nonnegative even integrable probability kernel (`ProbabilityTheory.besselKernel`) with
   total mass $1$ and $L^1$-norm $1$ uniformly across all $s > 0$ and all dimensions, proved via
   Tonelli's theorem without handling the spatial singularity at $x = 0$. The associated convolution
   operator `ProbabilityTheory.besselPotentialOp` preserves constants and is a contraction on every
   $L^p(E)$ ($1 \le p \le \infty$) by Young's inequality. We also introduce the gradient-potential
   operator `ProbabilityTheory.besselGradPotentialOp`.
2. **Countable and arbitrary-index cylindrical pre-Brownian motion realizations**: taking an
   infinite product `Measure.infinitePi` of pathwise-glued continuous standard Wiener copies
   (`ProbabilityTheory.stdWienerInfinitePi`) equipped with the product filtration realizes a
   pathwise-continuous cylindrical filtered pre-Brownian family for any nonempty index type `κ`
   (`ProbabilityTheory.exists_isCylindricalPreBrownian`), specializing to `ℕ` and to pairs of
   mutually independent `ℕ`-indexed cylindrical Brownian motions.
3. **Scalar cylindrical Wiener integral martingale characterization**: defines the cumulative
   $\ell^2$-bracket `ProbabilityTheory.cylindricalBracket` and the martingale-problem predicate
   `ProbabilityTheory.IsCylindricalWienerIntegral`, establishing zero mean, the exact Itô isometry
   $\mathbb{E}[I_t^2] = \mathbb{E}[\langle I \rangle_t]$, and positive/negative witnesses.
4. **Sharpness and concrete witnesses**: unit mass and constant preservation at $s = 2$ on `ℝ`,
   and vanishing at $s = 0$ demonstrating sharpness of $s > 0$.

## Main declarations

* `ProbabilityTheory.besselKernel`, `ProbabilityTheory.besselKernel_def`,
  `ProbabilityTheory.besselKernel_neg`, `ProbabilityTheory.besselKernel_nonneg`,
  `ProbabilityTheory.integrable_besselKernel`, `ProbabilityTheory.integral_besselKernel`,
  `ProbabilityTheory.eLpNorm_one_besselKernel`: Euclidean Bessel potential kernel via heat-kernel
  subordination, evenness, nonnegativity, $L^1$ integrability, and unit mass.
* `ProbabilityTheory.besselPotentialOp`, `ProbabilityTheory.besselPotentialOp_def`,
  `ProbabilityTheory.besselPotentialOp_zero`, `ProbabilityTheory.besselPotentialOp_const`,
  `ProbabilityTheory.besselPotentialOp_eq_convolution`,
  `ProbabilityTheory.besselGradPotentialOp`, `ProbabilityTheory.besselGradPotentialOp_def`,
  `ProbabilityTheory.besselGradPotentialOp_zero`,
  `ProbabilityTheory.eLpNorm_besselPotentialOp_le`,
  `ProbabilityTheory.lintegral_enorm_besselPotentialOp_rpow_le`: Bessel potential and
  gradient-potential operators and Young $L^p$ contractivity.
* `ProbabilityTheory.exists_isCylindricalPreBrownian`,
  `ProbabilityTheory.exists_isCylindricalPreBrownian_nat`,
  `ProbabilityTheory.exists_indep_pair_isCylindricalPreBrownian_nat`: unconditional pathwise
  continuous cylindrical Brownian realizations on product Wiener spaces.
* `ProbabilityTheory.cylindricalBracket`, `ProbabilityTheory.cylindricalBracket_def`,
  `ProbabilityTheory.cylindricalBracket_apply`, `ProbabilityTheory.cylindricalBracket_zero_time`,
  `ProbabilityTheory.cylindricalBracket_zero_integrand`,
  `ProbabilityTheory.cylindricalBracket_nonneg`, `ProbabilityTheory.IsCylindricalWienerIntegral`,
  `ProbabilityTheory.isCylindricalWienerIntegral_def`,
  `ProbabilityTheory.isCylindricalWienerIntegral_iff`,
  `ProbabilityTheory.IsCylindricalWienerIntegral.integral_eq_zero`,
  `ProbabilityTheory.IsCylindricalWienerIntegral.integral_sq_eq`,
  `ProbabilityTheory.isCylindricalWienerIntegral_zero`,
  `ProbabilityTheory.not_isCylindricalWienerIntegral_const_one`: scalar cylindrical Wiener integral
  martingale characterization, Itô isometry, and witnesses.
* `ProbabilityTheory.integral_besselKernel_real`, `ProbabilityTheory.besselPotentialOp_const_one`,
  `ProbabilityTheory.besselKernel_zero_eq_zero`: positive and negative witnesses for the Bessel
  kernel.
-/

@[expose] public section

open MeasureTheory TauCeti
open scoped NNReal ENNReal Convolution

namespace ProbabilityTheory

/-! ### Euclidean Bessel potential kernel and Young $L^p$ contractivity -/

section BesselKernelBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean **Bessel potential kernel** $G_s$ of order $s > 0$ on a real inner product space
`E`, defined by heat-kernel subordination:
$G_s(x) = \Gamma(s / 2)^{-1} \int_{(0, \infty)} t^{s / 2 - 1} e^{-t} K_t(x)\,dt$. -/
noncomputable def besselKernel (s : ℝ) (x : E) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x

/-- Definitional formula for `ProbabilityTheory.besselKernel`. -/
theorem besselKernel_def (s : ℝ) (x : E) :
    besselKernel s x =
      (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x := rfl

/-- The Bessel potential kernel is even: `besselKernel s (-x) = besselKernel s x`. -/
@[simp]
theorem besselKernel_neg (s : ℝ) (x : E) : besselKernel s (-x) = besselKernel s x := by
  simp [besselKernel_def]

/-- For every order `s > 0`, the Bessel potential kernel is pointwise nonnegative. -/
theorem besselKernel_nonneg {s : ℝ} (hs : 0 < s) (x : E) : 0 ≤ besselKernel s x := by
  rw [besselKernel_def]
  have hγ : 0 ≤ (Real.Gamma (s / 2))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le
  refine mul_nonneg hγ (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  have ht' : 0 < t := ht
  have hK : 0 < TauCeti.heatKernel t x := TauCeti.heatKernel_pos ht' x
  positivity

/-- Sharpness witness: at `s = 0`, `besselKernel 0 x = 0` because `Real.Gamma 0 = 0`, so `0 < s`
is necessary for the unit-mass theorem. -/
@[simp]
theorem besselKernel_zero_eq_zero (x : E) : besselKernel 0 x = 0 := by
  simp [besselKernel_def]

end BesselKernelBasic

section BesselKernelMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_besselSubordinateIntegrand (s : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) := by
  have h1 : Measurable (fun p : ℝ × E ↦ p.1 ^ (s / 2 - 1) * Real.exp (-p.1)) :=
    (measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have h2 : Measurable (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) =
        fun p : ℝ × E ↦
          (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by
      ext p; exact TauCeti.heatKernel_apply p.1 p.2
    rw [heq]
    have hpre : Measurable (fun p : ℝ × E ↦
        (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
      (measurable_const.mul measurable_fst).pow_const _
    have hexp : Measurable (fun p : ℝ × E ↦ Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) :=
      Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
          (measurable_const.mul measurable_fst))
    exact hpre.mul hexp
  exact h1.mul h2

private lemma lintegral_besselSubordinateIntegrand {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : E, ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) =
      ENNReal.ofReal (Real.Gamma (s / 2)) := by
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)) :=
    ENNReal.measurable_ofReal.comp (measurable_besselSubordinateIntegrand (E := E) s)
  rw [← lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ x : E, ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) =
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t)) := by
    intro t ht
    have ht' : 0 < t := ht
    have hcoeff : 0 ≤ t ^ (s / 2 - 1) * Real.exp (-t) := by positivity
    simp_rw [ENNReal.ofReal_mul hcoeff]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel ht')
        (.of_forall fun x ↦ (TauCeti.heatKernel_pos ht' x).le),
      TauCeti.integral_heatKernel ht', ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hγ_int :
      IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-t)) (Set.Ioi 0) volume := by
    have hconv := Real.GammaIntegral_convergent (half_pos hs)
    refine hconv.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hγ_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by have ht' : 0 < t := ht; positivity),
    Real.Gamma_eq_integral (half_pos hs)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

private lemma lintegral_enorm_besselKernel {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : E, ‖besselKernel s x‖ₑ = 1 := by
  have hton := lintegral_besselSubordinateIntegrand (E := E) hs
  have hmeas_inner : Measurable (fun x : E ↦
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_besselSubordinateIntegrand (E := E) s)).lintegral_prod_left'
  have hae_fin : ∀ᵐ x : E ∂volume,
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) < ⊤ :=
    ae_lt_top hmeas_inner (hton.symm ▸ ENNReal.ofReal_ne_top)
  have hγ_pos : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hae_eq : ∀ᵐ x : E ∂volume,
      ‖besselKernel s x‖ₑ = ENNReal.ofReal ((Real.Gamma (s / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) := by
    filter_upwards [hae_fin] with x hx
    have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' : 0 < t := ht
        have hK := TauCeti.heatKernel_pos ht' x
        positivity
    have hint_t : IntegrableOn
        (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)
        (Set.Ioi 0) volume := by
      refine ⟨((measurable_besselSubordinateIntegrand (E := E) s).comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ),
            ‖t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x‖ₑ =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) :=
        lintegral_congr_ae (hnonneg.mono fun t ht ↦ Real.eNorm_eq_ofReal ht)
      rwa [hcongr]
    rw [Real.eNorm_eq_ofReal (besselKernel_nonneg hs x), besselKernel_def,
      ENNReal.ofReal_mul (inv_nonneg.mpr hγ_pos.le),
      ofReal_integral_eq_lintegral_ofReal hint_t hnonneg]
  rw [lintegral_congr_ae hae_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hton,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ_pos.le), inv_mul_cancel₀ hγ_pos.ne',
    ENNReal.ofReal_one]

/-- For every order `s > 0`, the Bessel potential kernel `besselKernel s` is Lebesgue integrable
on `E`. -/
theorem integrable_besselKernel {s : ℝ} (hs : 0 < s) :
    Integrable (besselKernel s : E → ℝ) volume := by
  have hsm : StronglyMeasurable (besselKernel s : E → ℝ) :=
    stronglyMeasurable_const.mul
      ((measurable_besselSubordinateIntegrand (E := E) s).stronglyMeasurable.integral_prod_left)
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_enorm_besselKernel hs]
  exact ENNReal.one_lt_top

/-- For every order `s > 0`, the Bessel potential kernel has total mass one:
`∫ x : E, besselKernel s x = 1`. -/
@[simp]
theorem integral_besselKernel {s : ℝ} (hs : 0 < s) : ∫ x : E, besselKernel s x = 1 := by
  have hof : ENNReal.ofReal (∫ x : E, besselKernel s x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_besselKernel hs)
      (.of_forall (besselKernel_nonneg hs))]
    have hcongr : ∫⁻ x : E, ENNReal.ofReal (besselKernel s x) =
        ∫⁻ x : E, ‖besselKernel s x‖ₑ :=
      lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (besselKernel_nonneg hs x)).symm
    rw [hcongr, lintegral_enorm_besselKernel hs, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (besselKernel_nonneg hs)) zero_le_one).mp hof

/-- For every order `s > 0`, the Bessel potential kernel has unit `L¹` norm:
`eLpNorm (besselKernel s) 1 volume = 1`. -/
@[simp]
theorem eLpNorm_one_besselKernel {s : ℝ} (hs : 0 < s) :
    eLpNorm (besselKernel s : E → ℝ) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_besselKernel hs).aestronglyMeasurable,
    lintegral_enorm_besselKernel hs]

/-- The **Bessel potential operator** `(G_s ⋆ f)(x) = ∫ y, besselKernel s (x - y) * f y`. -/
noncomputable def besselPotentialOp (s : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, besselKernel s (x - y) * f y

/-- Definitional formula for `ProbabilityTheory.besselPotentialOp`. -/
theorem besselPotentialOp_def (s : ℝ) (f : E → ℝ) (x : E) :
    besselPotentialOp s f x = ∫ y : E, besselKernel s (x - y) * f y := rfl

/-- The Bessel potential operator vanishes on the zero function. -/
@[simp]
theorem besselPotentialOp_zero (s : ℝ) (x : E) : besselPotentialOp s 0 x = 0 := by
  simp [besselPotentialOp_def]

/-- For every order `s > 0`, the Bessel potential operator fixes constant functions. -/
@[simp]
theorem besselPotentialOp_const {s : ℝ} (hs : 0 < s) (c : ℝ) (x : E) :
    besselPotentialOp s (fun _ ↦ c) x = c := by
  rw [besselPotentialOp_def, integral_mul_const,
    integral_sub_left_eq_self (besselKernel s) volume x, integral_besselKernel hs, one_mul]

/-- The Bessel potential operator agrees with Mathlib convolution `besselKernel s ⋆ f`. -/
theorem besselPotentialOp_eq_convolution (s : ℝ) (f : E → ℝ) :
    besselPotentialOp s f = besselKernel s ⋆ f := by
  ext x
  rw [besselPotentialOp_def, convolution_lsmul_swap]
  simp only [smul_eq_mul]

/-- The **Bessel gradient-potential operator**
`x ↦ ∫ y, (fderiv ℝ (besselKernel s) (x - y)) (f y)` acting on vector fields `f : E → E`. -/
noncomputable def besselGradPotentialOp (s : ℝ) (f : E → E) (x : E) : ℝ :=
  ∫ y : E, (fderiv ℝ (besselKernel s) (x - y)) (f y)

/-- Definitional formula for `ProbabilityTheory.besselGradPotentialOp`. -/
theorem besselGradPotentialOp_def (s : ℝ) (f : E → E) (x : E) :
    besselGradPotentialOp s f x = ∫ y : E, (fderiv ℝ (besselKernel s) (x - y)) (f y) := rfl

/-- The Bessel gradient-potential operator vanishes on the zero vector field. -/
@[simp]
theorem besselGradPotentialOp_zero (s : ℝ) (x : E) : besselGradPotentialOp s 0 x = 0 := by
  simp [besselGradPotentialOp_def]

/-- **Young $L^p$ contractivity of the Bessel potential operator**: for every order `s > 0`,
exponent `1 ≤ p ≤ ∞`, and a.e. strongly measurable `f : E → ℝ`,
`eLpNorm (besselPotentialOp s f) p volume ≤ eLpNorm f p volume`. -/
theorem eLpNorm_besselPotentialOp_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (besselPotentialOp s f) p volume ≤ eLpNorm f p volume := by
  rw [besselPotentialOp_eq_convolution]
  have hL : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_)
    simp [norm_mul]
  refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_besselKernel hs).aestronglyMeasurable hf hp).trans ?_
  rw [eLpNorm_one_besselKernel hs, mul_one]
  exact mul_le_of_le_one_left' hL

/-- Extended-nonnegative $L^p$ power form of Young contractivity for `besselPotentialOp`:
for `0 < s`, real `1 ≤ p`, and a.e. strongly measurable `f : E → ℝ`,
`∫⁻ x, ‖besselPotentialOp s f x‖ₑ ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p`. -/
theorem lintegral_enorm_besselPotentialOp_rpow_le {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : E, ‖besselPotentialOp s f x‖ₑ ^ p ≤ ∫⁻ x : E, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hconv_meas : AEStronglyMeasurable (besselPotentialOp s f) volume := by
    rw [besselPotentialOp_eq_convolution]
    exact (integrable_besselKernel hs).aestronglyMeasurable.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hle := eLpNorm_besselPotentialOp_le hs hq1 hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hconv_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf, hq_toReal] at hle
  have hrpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hrpow

/-- Positive witness on `ℝ`: the second-order Bessel potential kernel `besselKernel 2` has total
mass `1`. -/
theorem integral_besselKernel_real : ∫ x : ℝ, besselKernel 2 x = 1 :=
  integral_besselKernel (by norm_num : (0 : ℝ) < 2)

/-- Positive witness on `ℝ`: the second-order Bessel potential operator fixes the constant
function `1`. -/
theorem besselPotentialOp_const_one (x : ℝ) :
    besselPotentialOp 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 1 :=
  besselPotentialOp_const (by norm_num : (0 : ℝ) < 2) 1 x

end BesselKernelMeasure

/-! ### Countable and general-index cylindrical pre-Brownian motion realizations -/

section CylindricalRealization

private lemma indep_iSup_comap_infinitePi {κ : Type*} {α : κ → Type*}
    {mA mB : ∀ k, MeasurableSpace (α k)} [mα : ∀ k, MeasurableSpace (α k)]
    {P : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (P k)]
    (hA : ∀ k, mA k ≤ mα k) (hB : ∀ k, mB k ≤ mα k)
    (hind : ∀ k, @Indep (α k) (mA k) (mB k) (mα k) (P k)) :
    @Indep (∀ j, α j) (⨆ k, (mA k).comap (fun ω : ∀ j, α j ↦ ω k))
      (⨆ k, (mB k).comap (fun ω : ∀ j, α j ↦ ω k))
      (@MeasurableSpace.pi κ α mα) (@Measure.infinitePi κ α mα P) := by
  classical
  let πA (k : κ) : Set (Set (∀ j, α j)) :=
    {S | MeasurableSet[(mA k).comap (fun ω : ∀ j, α j ↦ ω k)] S}
  let πB (k : κ) : Set (Set (∀ j, α j)) :=
    {S | MeasurableSet[(mB k).comap (fun ω : ∀ j, α j ↦ ω k)] S}
  have hleA :
      (⨆ k, (mA k).comap (fun ω : ∀ j, α j ↦ ω k)) ≤ @MeasurableSpace.pi κ α mα :=
    iSup_le fun k ↦
      (MeasurableSpace.comap_mono (hA k)).trans (@measurable_pi_apply κ α mα k).comap_le
  have hleB :
      (⨆ k, (mB k).comap (fun ω : ∀ j, α j ↦ ω k)) ≤ @MeasurableSpace.pi κ α mα :=
    iSup_le fun k ↦
      (MeasurableSpace.comap_mono (hB k)).trans (@measurable_pi_apply κ α mα k).comap_le
  have hgenA : (⨆ k, (mA k).comap (fun ω : ∀ j, α j ↦ ω k)) =
      MeasurableSpace.generateFrom (piiUnionInter πA Set.univ) := by
    simpa [πA] using (generateFrom_piiUnionInter_measurableSet
      (fun k ↦ (mA k).comap (fun ω : ∀ j, α j ↦ ω k)) Set.univ).symm
  have hgenB : (⨆ k, (mB k).comap (fun ω : ∀ j, α j ↦ ω k)) =
      MeasurableSpace.generateFrom (piiUnionInter πB Set.univ) := by
    simpa [πB] using (generateFrom_piiUnionInter_measurableSet
      (fun k ↦ (mB k).comap (fun ω : ∀ j, α j ↦ ω k)) Set.univ).symm
  refine IndepSets.indep hleA hleB
    (isPiSystem_piiUnionInter πA
      (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet _ ((mA k).comap _)) Set.univ)
    (isPiSystem_piiUnionInter πB
      (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet _ ((mB k).comap _)) Set.univ)
    hgenA hgenB ?_
  rw [IndepSets_iff]
  rintro S T ⟨I, _, fA, hfA, rfl⟩ ⟨J, _, fB, hfB, rfl⟩
  have hchooseA (k : κ) : ∃ A : Set (α k),
      MeasurableSet[mA k] A ∧ (k ∈ I → (fun ω : ∀ j, α j ↦ ω k) ⁻¹' A = fA k) := by
    by_cases hk : k ∈ I
    · obtain ⟨A, hAm, hAeq⟩ := hfA k hk
      exact ⟨A, hAm, fun _ ↦ hAeq⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd h hk⟩
  have hchooseB (k : κ) : ∃ B : Set (α k),
      MeasurableSet[mB k] B ∧ (k ∈ J → (fun ω : ∀ j, α j ↦ ω k) ⁻¹' B = fB k) := by
    by_cases hk : k ∈ J
    · obtain ⟨B, hBm, hBeq⟩ := hfB k hk
      exact ⟨B, hBm, fun _ ↦ hBeq⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd h hk⟩
  choose A hAm hAeq using hchooseA
  choose B hBm hBeq using hchooseB
  let K : Finset κ := I ∪ J
  let A' (k : κ) : Set (α k) := if k ∈ I then A k else Set.univ
  let B' (k : κ) : Set (α k) := if k ∈ J then B k else Set.univ
  have hA'm (k : κ) : MeasurableSet[mA k] (A' k) := by
    dsimp only [A']; split_ifs
    · exact hAm k
    · exact MeasurableSet.univ
  have hB'm (k : κ) : MeasurableSet[mB k] (B' k) := by
    dsimp only [B']; split_ifs
    · exact hBm k
    · exact MeasurableSet.univ
  have hS : (⋂ k ∈ I, fA k) = Set.pi (↑K) A' := by
    ext ω; simp only [Set.mem_iInter, Set.mem_pi, Finset.mem_coe, K, Finset.mem_union, A']
    constructor
    · intro h k _
      split_ifs with hk
      · exact (Set.ext_iff.mp (hAeq k hk) ω).mpr (h k hk)
      · trivial
    · intro h k hk
      have hk' := h k (Or.inl hk)
      simp only [hk, ↓reduceIte] at hk'
      exact (Set.ext_iff.mp (hAeq k hk) ω).mp hk'
  have hT : (⋂ k ∈ J, fB k) = Set.pi (↑K) B' := by
    ext ω; simp only [Set.mem_iInter, Set.mem_pi, Finset.mem_coe, K, Finset.mem_union, B']
    constructor
    · intro h k _
      split_ifs with hk
      · exact (Set.ext_iff.mp (hBeq k hk) ω).mpr (h k hk)
      · trivial
    · intro h k hk
      have hk' := h k (Or.inr hk)
      simp only [hk, ↓reduceIte] at hk'
      exact (Set.ext_iff.mp (hBeq k hk) ω).mp hk'
  rw [hS, hT, ← Set.pi_inter_distrib,
    Measure.infinitePi_pi _ fun k _ ↦ (hA k _ (hA'm k)).inter (hB k _ (hB'm k)),
    Measure.infinitePi_pi _ fun k _ ↦ hA k _ (hA'm k),
    Measure.infinitePi_pi _ fun k _ ↦ hB k _ (hB'm k),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦
    (Indep_iff _ _ _).1 (hind k) (A' k) (B' k) (hA'm k) (hB'm k)

private noncomputable def gluedWienerFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

private lemma isFilteredPreBrownianReal_gluedWiener :
    TauCeti.Probability.IsFilteredPreBrownianReal
      gluedWienerFiltration gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

private noncomputable def infinitePiFiltration (κ : Type) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (κ → ℕ → C(unitInterval, ℝ))) where
  seq t :=
    ⨆ k : κ,
      (gluedWienerFiltration t).comap (fun ω : κ → ℕ → C(unitInterval, ℝ) ↦ ω k)
  mono' _ _ hst := iSup_mono fun _ ↦ MeasurableSpace.comap_mono (gluedWienerFiltration.mono hst)
  le' t := iSup_le fun k ↦
    (MeasurableSpace.comap_mono (gluedWienerFiltration.le t)).trans
      (measurable_pi_apply k).comap_le

private lemma isCylindricalPreBrownian_infinitePi (κ : Type) :
    IsCylindricalPreBrownian (infinitePiFiltration κ)
      (fun k t (ω : κ → ℕ → C(unitInterval, ℝ)) ↦ gluedWienerProcess t (ω k))
      (Measure.infinitePi fun _ : κ ↦ stdWienerInfinitePi) := by
  let P : Measure (κ → ℕ → C(unitInterval, ℝ)) :=
    Measure.infinitePi fun _ : κ ↦ stdWienerInfinitePi
  let hW := isFilteredPreBrownianReal_gluedWiener
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
      (measurePreserving_eval_infinitePi (fun _ : κ ↦ stdWienerInfinitePi) k).hasLaw⟩
  · intro k t
    refine ((hW.adapted t).comp
      (comap_measurable (fun ω : κ → ℕ → C(unitInterval, ℝ) ↦ ω k))).mono ?_ le_rfl
    exact le_iSup
      (fun j : κ ↦
        (gluedWienerFiltration t).comap (fun ω : κ → ℕ → C(unitInterval, ℝ) ↦ ω j)) k
  · intro s t hst
    have hcomap :
        MeasurableSpace.comap
          (fun (ω : κ → ℕ → C(unitInterval, ℝ)) (k : κ) ↦
            gluedWienerProcess t (ω k) - gluedWienerProcess s (ω k)) inferInstance =
          ⨆ k : κ, (MeasurableSpace.comap (gluedWienerProcess t - gluedWienerProcess s)
            inferInstance).comap (fun ω : κ → ℕ → C(unitInterval, ℝ) ↦ ω k) := by
      change MeasurableSpace.comap
          (fun (ω : κ → ℕ → C(unitInterval, ℝ)) (k : κ) ↦
            gluedWienerProcess t (ω k) - gluedWienerProcess s (ω k))
          (⨆ k : κ, MeasurableSpace.comap (fun x : κ → ℝ ↦ x k) inferInstance) = _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      rfl
    rw [hcomap]
    exact indep_iSup_comap_infinitePi
      (fun _ ↦ ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comap_le)
      (fun _ ↦ gluedWienerFiltration.le s)
      (fun _ ↦ hW.indep_sub hst)
  · intro k l hkl s t hst
    have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : κ ↦ stdWienerInfinitePi)).indepFun hkl
    have hm := (measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)
    exact hind.comp hm hm

/-- **Cylindrical Brownian realization for any nonempty index type `κ`**: there exists a nontrivial
probability space `(Ω, P)` with filtration `ℱ` carrying a pathwise-continuous `κ`-indexed
cylindrical filtered pre-Brownian family `β`. -/
theorem exists_isCylindricalPreBrownian (κ : Type) [Nonempty κ] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β : κ → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        @IsCylindricalPreBrownian Ω κ mΩ ℱ β P ∧
        (∀ k ω, Continuous (fun t : ℝ≥0 ↦ β k t ω)) :=
  ⟨κ → ℕ → C(unitInterval, ℝ), inferInstance,
    Measure.infinitePi fun _ : κ ↦ stdWienerInfinitePi,
    infinitePiFiltration κ,
    fun k t ω ↦ gluedWienerProcess t (ω k),
    inferInstance, inferInstance,
    isCylindricalPreBrownian_infinitePi κ,
    fun k ω ↦ continuous_gluedWienerProcess (ω k)⟩

/-- **Countable cylindrical Brownian realization (`κ = ℕ`)**: there exists a nontrivial
probability space carrying an `ℕ`-indexed pathwise-continuous cylindrical filtered pre-Brownian
family. -/
theorem exists_isCylindricalPreBrownian_nat :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β : ℕ → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        @IsCylindricalPreBrownian Ω ℕ mΩ ℱ β P ∧
        (∀ k ω, Continuous (fun t : ℝ≥0 ↦ β k t ω)) :=
  exists_isCylindricalPreBrownian ℕ

/-- **Independent pair of countable cylindrical Brownian motions**: there exists a nontrivial
probability space carrying two mutually independent `ℕ`-indexed pathwise-continuous cylindrical
Brownian motions `β, w` whose disjoint union `Sum.elim β w` is cylindrical pre-Brownian. -/
theorem exists_indep_pair_isCylindricalPreBrownian_nat :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        @IsCylindricalPreBrownian Ω (ℕ ⊕ ℕ) mΩ ℱ (Sum.elim β w) P ∧
        @IndepFun Ω (ℕ → ℝ≥0 → ℝ) (ℕ → ℝ≥0 → ℝ) mΩ
          inferInstance inferInstance
          (fun ω k t ↦ β k t ω) (fun ω k t ↦ w k t ω) P ∧
        (∀ k ω, Continuous (fun t : ℝ≥0 ↦ β k t ω)) ∧
        (∀ k ω, Continuous (fun t : ℝ≥0 ↦ w k t ω)) := by
  let Ω := (ℕ ⊕ ℕ) → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ⊕ ℕ ↦ stdWienerInfinitePi
  let β : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ gluedWienerProcess t (ω (Sum.inl k))
  let w : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ gluedWienerProcess t (ω (Sum.inr k))
  have helim : Sum.elim β w =
      fun j t (ω : Ω) ↦ gluedWienerProcess t (ω j) := by
    ext j t ω; cases j <;> rfl
  have hdisj :
      Disjoint (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ))
        (Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨l, h⟩
    cases h
  have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ⊕ ℕ ↦ stdWienerInfinitePi) hdisj
  let S := Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ)
  let T := Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ)
  let φ : (↥S → ℕ → C(unitInterval, ℝ)) → (ℕ → ℝ≥0 → ℝ) :=
    fun x k t ↦ gluedWienerProcess t (x ⟨Sum.inl k, k, rfl⟩)
  let ψ : (↥T → ℕ → C(unitInterval, ℝ)) → (ℕ → ℝ≥0 → ℝ) :=
    fun x k t ↦ gluedWienerProcess t (x ⟨Sum.inr k, k, rfl⟩)
  have hφ : Measurable φ :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun t ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply _)
  have hψ : Measurable ψ :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun t ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply _)
  exact ⟨Ω, inferInstance, P, infinitePiFiltration (ℕ ⊕ ℕ), β, w,
    inferInstance, inferInstance,
    helim.symm ▸ isCylindricalPreBrownian_infinitePi (ℕ ⊕ ℕ),
    hdom.comp hφ hψ,
    fun k ω ↦ continuous_gluedWienerProcess (ω (Sum.inl k)),
    fun k ω ↦ continuous_gluedWienerProcess (ω (Sum.inr k))⟩

end CylindricalRealization

/-! ### Scalar cylindrical Wiener integral predicate and Itô isometry -/

section CylindricalWienerIntegral

variable {Ω : Type*}

/-- The cumulative quadratic variation bracket
$\langle I \rangle_t(\omega) = \int_{(0, t]} \sum_{k = 0}^\infty \Phi_r(\omega, k)^2\,dr$
associated with an $\ell^2$-valued integrand `Φ : ℝ≥0 → Ω → ℕ → ℝ`. -/
noncomputable def cylindricalBracket (Φ : ℝ≥0 → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  ∫ r in Set.Ioc (0 : ℝ≥0) t, (∑' k : ℕ, (Φ r ω k) ^ 2) ∂nnvolume

/-- Definitional formula for `ProbabilityTheory.cylindricalBracket`. -/
theorem cylindricalBracket_def (Φ : ℝ≥0 → Ω → ℕ → ℝ) :
    cylindricalBracket Φ =
      fun t ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, (∑' k : ℕ, (Φ r ω k) ^ 2) ∂nnvolume :=
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.cylindricalBracket`. -/
@[grind =]
theorem cylindricalBracket_apply (Φ : ℝ≥0 → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylindricalBracket Φ t ω =
      ∫ r in Set.Ioc (0 : ℝ≥0) t, (∑' k : ℕ, (Φ r ω k) ^ 2) ∂nnvolume := rfl

/-- The cylindrical quadratic variation bracket vanishes identically at time `0`. -/
@[simp]
theorem cylindricalBracket_zero_time (Φ : ℝ≥0 → Ω → ℕ → ℝ) (ω : Ω) :
    cylindricalBracket Φ 0 ω = 0 := by
  simp [cylindricalBracket_apply]

/-- The cylindrical quadratic variation bracket vanishes for the zero integrand. -/
@[simp]
theorem cylindricalBracket_zero_integrand (t : ℝ≥0) (ω : Ω) :
    cylindricalBracket (0 : ℝ≥0 → Ω → ℕ → ℝ) t ω = 0 := by
  simp [cylindricalBracket_apply]

/-- Every value of the cylindrical quadratic variation bracket is nonnegative. -/
theorem cylindricalBracket_nonneg (Φ : ℝ≥0 → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ cylindricalBracket Φ t ω :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _

variable {mΩ : MeasurableSpace Ω}

/-- **Martingale characterization of a scalar cylindrical Wiener integral**: a process
`I : ℝ≥0 → Ω → ℝ` is a scalar cylindrical Wiener integral of
`Φ : ℝ≥0 → Ω → ℕ → ℝ` against `β : ℕ → ℝ≥0 → Ω → ℝ` on `[0, T]` relative to `(ℱ, P)` if:
1. `I 0 = 0`,
2. `I` is `P`-a.s. continuous on `[0, T]`,
3. `I t` is `ℱ t`-strongly measurable and belongs to `L²(P)` for all `t ≤ T`,
4. `I` is an `ℱ`-martingale on `[0, T]`,
5. `Φ` is `P`-a.s. `nnvolume`-a.e. `ℓ²`-summable on `(0, T]` with pathwise integrable bracket
   density `r ↦ ∑' k, (Φ r ω k) ^ 2` and mode densities `r ↦ Φ r ω k` on `(0, T]`,
6. `I t ^ 2 - cylindricalBracket Φ t` is an integrable `ℱ`-martingale on `[0, T]`, and
7. for every mode `k : ℕ`, `I t * β k t - ∫ r in Ioc 0 t, Φ r · k ∂nnvolume` is an
   integrable `ℱ`-martingale on `[0, T]`. -/
def IsCylindricalWienerIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (Φ : ℝ≥0 → Ω → ℕ → ℝ)
    (I : ℝ≥0 → Ω → ℝ) : Prop :=
  I 0 = 0 ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ I t ω) (Set.Icc 0 T)) ∧
    (∀ t ≤ T, StronglyMeasurable[ℱ t] (I t) ∧ MemLp (I t) 2 P) ∧
    (∀ ⦃s t⦄, s ≤ t → t ≤ T → P[I t | ℱ s] =ᵐ[P] I s) ∧
    ((∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
        Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
      (∀ k : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ Φ r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume)) ∧
    ((∀ t ≤ T, Integrable (cylindricalBracket Φ t) P) ∧
      ∀ ⦃s t⦄, s ≤ t → t ≤ T →
        P[(fun ω ↦ (I t ω) ^ 2 - cylindricalBracket Φ t ω) | ℱ s] =ᵐ[P]
          fun ω ↦ (I s ω) ^ 2 - cylindricalBracket Φ s ω) ∧
    ((∀ k : ℕ, ∀ t ≤ T,
        Integrable (fun ω ↦ I t ω * β k t ω) P ∧
          Integrable (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) P) ∧
      ∀ k : ℕ, ∀ ⦃s t⦄, s ≤ t → t ≤ T →
        P[(fun ω ↦ I t ω * β k t ω -
          ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) | ℱ s] =ᵐ[P]
          fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω k ∂nnvolume)

section IsCylindricalWienerIntegralAPI

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ}
  {I : ℝ≥0 → Ω → ℝ}

/-- Definitional expansion of `ProbabilityTheory.IsCylindricalWienerIntegral`. -/
theorem isCylindricalWienerIntegral_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (β : ℕ → ℝ≥0 → Ω → ℝ) (Φ : ℝ≥0 → Ω → ℕ → ℝ)
    (I : ℝ≥0 → Ω → ℝ) :
    IsCylindricalWienerIntegral ℱ P T β Φ I =
      (I 0 = 0 ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ I t ω) (Set.Icc 0 T)) ∧
        (∀ t ≤ T, StronglyMeasurable[ℱ t] (I t) ∧ MemLp (I t) 2 P) ∧
        (∀ ⦃s t⦄, s ≤ t → t ≤ T → P[I t | ℱ s] =ᵐ[P] I s) ∧
        ((∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
            Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2)) ∧
          (∀ᵐ ω ∂P, IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2)
            (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
          (∀ k : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ Φ r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume)) ∧
        ((∀ t ≤ T, Integrable (cylindricalBracket Φ t) P) ∧
          ∀ ⦃s t⦄, s ≤ t → t ≤ T →
            P[(fun ω ↦ (I t ω) ^ 2 - cylindricalBracket Φ t ω) | ℱ s] =ᵐ[P]
              fun ω ↦ (I s ω) ^ 2 - cylindricalBracket Φ s ω) ∧
        ((∀ k : ℕ, ∀ t ≤ T,
            Integrable (fun ω ↦ I t ω * β k t ω) P ∧
              Integrable (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) P) ∧
          ∀ k : ℕ, ∀ ⦃s t⦄, s ≤ t → t ≤ T →
            P[(fun ω ↦ I t ω * β k t ω -
              ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) | ℱ s] =ᵐ[P]
              fun ω ↦ I s ω * β k s ω -
                ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω k ∂nnvolume)) := rfl

/-- Characterization equivalence for `ProbabilityTheory.IsCylindricalWienerIntegral`. -/
@[simp, grind =]
theorem isCylindricalWienerIntegral_iff :
    IsCylindricalWienerIntegral ℱ P T β Φ I ↔
      I 0 = 0 ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ I t ω) (Set.Icc 0 T)) ∧
        (∀ t ≤ T, StronglyMeasurable[ℱ t] (I t) ∧ MemLp (I t) 2 P) ∧
        (∀ ⦃s t⦄, s ≤ t → t ≤ T → P[I t | ℱ s] =ᵐ[P] I s) ∧
        ((∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
            Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2)) ∧
          (∀ᵐ ω ∂P, IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2)
            (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
          (∀ k : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ Φ r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume)) ∧
        ((∀ t ≤ T, Integrable (cylindricalBracket Φ t) P) ∧
          ∀ ⦃s t⦄, s ≤ t → t ≤ T →
            P[(fun ω ↦ (I t ω) ^ 2 - cylindricalBracket Φ t ω) | ℱ s] =ᵐ[P]
              fun ω ↦ (I s ω) ^ 2 - cylindricalBracket Φ s ω) ∧
        ((∀ k : ℕ, ∀ t ≤ T,
            Integrable (fun ω ↦ I t ω * β k t ω) P ∧
              Integrable (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) P) ∧
          ∀ k : ℕ, ∀ ⦃s t⦄, s ≤ t → t ≤ T →
            P[(fun ω ↦ I t ω * β k t ω -
              ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) | ℱ s] =ᵐ[P]
              fun ω ↦ I s ω * β k s ω -
                ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω k ∂nnvolume) :=
  Iff.rfl

/-- A cylindrical Wiener integral starts at zero: `I 0 = 0`. -/
theorem IsCylindricalWienerIntegral.eval_zero (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) :
    I 0 = 0 := hI.1

/-- Sample paths of a cylindrical Wiener integral are `P`-a.s. continuous on `[0, T]`. -/
theorem IsCylindricalWienerIntegral.ae_continuousOn
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ I t ω) (Set.Icc 0 T) := hI.2.1

/-- For `t ≤ T`, `I t` is `ℱ t`-strongly measurable. -/
theorem IsCylindricalWienerIntegral.stronglyMeasurable
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (I t) := (hI.2.2.1 t ht).1

/-- For `t ≤ T`, `I t` belongs to `L²(P)`. -/
theorem IsCylindricalWienerIntegral.memLp
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (I t) 2 P := (hI.2.2.1 t ht).2

/-- Martingale property `P[I t | ℱ s] =ᵐ[P] I s` for `s ≤ t ≤ T`. -/
theorem IsCylindricalWienerIntegral.condExp_eq
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) :
    P[I t | ℱ s] =ᵐ[P] I s := hI.2.2.2.1 hst ht

/-- The integrand `Φ` is `P`-a.s. `nnvolume`-a.e. square-summable on `(0, T]`. -/
theorem IsCylindricalWienerIntegral.ae_summable_sq
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
      Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) := hI.2.2.2.2.1.1

/-- The bracket integrand `r ↦ ∑' k, (Φ r ω k) ^ 2` is `P`-a.s. integrable on `(0, T]`. -/
theorem IsCylindricalWienerIntegral.ae_integrableOn_tsum_sq
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) :
    ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2)
      (Set.Ioc (0 : ℝ≥0) T) nnvolume := hI.2.2.2.2.1.2.1

/-- Each coordinate integrand `r ↦ Φ r ω k` is `P`-a.s. integrable on `(0, T]`. -/
theorem IsCylindricalWienerIntegral.ae_integrableOn_mode
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) (k : ℕ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ Φ r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume :=
  hI.2.2.2.2.1.2.2 k

/-- Integrability of the quadratic variation bracket `cylindricalBracket Φ t` for `t ≤ T`. -/
theorem IsCylindricalWienerIntegral.integrable_bracket
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (cylindricalBracket Φ t) P := hI.2.2.2.2.2.1.1 t ht

/-- Quadratic variation martingale property for `s ≤ t ≤ T`. -/
theorem IsCylindricalWienerIntegral.condExp_sq_sub_bracket_eq
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) :
    P[(fun ω ↦ (I t ω) ^ 2 - cylindricalBracket Φ t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ (I s ω) ^ 2 - cylindricalBracket Φ s ω := hI.2.2.2.2.2.1.2 hst ht

/-- Integrability of the mode-`k` cross product `I t * β k t` for `t ≤ T`. -/
theorem IsCylindricalWienerIntegral.integrable_mul_mode
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ I t ω * β k t ω) P := (hI.2.2.2.2.2.2.1 k t ht).1

/-- Integrability of the mode-`k` covariation drift `∫ r in Ioc 0 t, Φ r · k ∂nnvolume`. -/
theorem IsCylindricalWienerIntegral.integrable_mode_drift
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) P :=
  (hI.2.2.2.2.2.2.1 k t ht).2

/-- Cross-variation martingale property against mode `β k` for `s ≤ t ≤ T`. -/
theorem IsCylindricalWienerIntegral.condExp_mul_sub_drift_eq
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) (k : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ T) :
    P[(fun ω ↦ I t ω * β k t ω -
      ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) | ℱ s] =ᵐ[P]
      fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω k ∂nnvolume :=
  hI.2.2.2.2.2.2.2 k hst ht

/-- **Zero mean of a cylindrical Wiener integral**: for every `t ≤ T`,
`∫ ω, I t ω ∂P = 0`. -/
theorem IsCylindricalWienerIntegral.integral_eq_zero [IsProbabilityMeasure P]
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, I t ω ∂P = 0 := by
  calc ∫ ω, I t ω ∂P
      = ∫ ω, P[I t | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, I 0 ω ∂P := integral_congr_ae (hI.condExp_eq (zero_le (a := t)) ht)
    _ = 0 := by simp [hI.eval_zero]

/-- **Itô isometry for scalar cylindrical Wiener integrals**: for every `t ≤ T`,
`∫ ω, (I t ω) ^ 2 ∂P = ∫ ω, cylindricalBracket Φ t ω ∂P`. -/
theorem IsCylindricalWienerIntegral.integral_sq_eq [IsProbabilityMeasure P]
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (I t ω) ^ 2 ∂P = ∫ ω, cylindricalBracket Φ t ω ∂P := by
  have hsub : ∫ ω, ((I t ω) ^ 2 - cylindricalBracket Φ t ω) ∂P = 0 := by
    calc ∫ ω, ((I t ω) ^ 2 - cylindricalBracket Φ t ω) ∂P
        = ∫ ω, P[(fun ω ↦ (I t ω) ^ 2 - cylindricalBracket Φ t ω) | ℱ 0] ω ∂P :=
          (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, ((I 0 ω) ^ 2 - cylindricalBracket Φ 0 ω) ∂P :=
          integral_congr_ae (hI.condExp_sq_sub_bracket_eq (zero_le (a := t)) ht)
      _ = 0 := by simp [hI.eval_zero]
  have hsq : Integrable (fun ω ↦ (I t ω) ^ 2) P := (hI.memLp ht).integrable_sq
  rw [integral_sub hsq (hI.integrable_bracket ht)] at hsub
  exact sub_eq_zero.mp hsub

/-- Positive witness: the zero process `0` is a cylindrical Wiener integral of the zero integrand
`0` against any family `β`. -/
theorem isCylindricalWienerIntegral_zero [IsProbabilityMeasure P] :
    IsCylindricalWienerIntegral ℱ P T β 0 0 := by
  refine ⟨rfl, .of_forall fun _ ↦ continuousOn_const,
    fun _ _ ↦ ⟨stronglyMeasurable_const, MemLp.zero⟩,
    fun _ _ _ _ ↦ by simp,
    ⟨.of_forall fun _ ↦ .of_forall fun _ ↦ by simp,
      .of_forall fun _ ↦ by simp,
      fun _ ↦ .of_forall fun _ ↦ integrableOn_zero⟩,
    ⟨fun t _ ↦ (integrable_zero Ω ℝ P).congr
      (.of_forall fun ω ↦ (cylindricalBracket_zero_integrand t ω).symm),
      fun _ _ _ _ ↦ by simp⟩,
    ⟨fun _ _ _ ↦ ⟨by simp, by simp⟩, fun _ _ _ _ _ ↦ by simp⟩⟩

/-- Negative witness: on any nonempty space `Ω`, the constant-one process is not a cylindrical
Wiener integral because it violates the initial condition `I 0 = 0`. -/
theorem not_isCylindricalWienerIntegral_const_one [Nonempty Ω] :
    ¬ IsCylindricalWienerIntegral ℱ P T β 0 (fun _ _ ↦ 1) := by
  intro h
  have h0 : (1 : ℝ) = 0 := congrFun h.eval_zero (Classical.arbitrary Ω)
  exact one_ne_zero h0

end IsCylindricalWienerIntegralAPI

end CylindricalWienerIntegral

end ProbabilityTheory
