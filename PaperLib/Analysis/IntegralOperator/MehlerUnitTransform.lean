module

public import PaperLib.Analysis.IntegralOperator.MehlerFockTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Spectral Measure and Isometric Unit-Interval Mehler–Fock $u$-Transform

This module builds on `PaperLib.Analysis.IntegralOperator.MehlerFockTransform` to establish the
spectral Plancherel measure and the isometric extension of the unit-interval Mehler–Fock
$u$-transform on $L^2(0, 1)$ under standard Lean axioms:
1. **$L^1(0, 1)$ integrability of unit-interval Carleman eigenfunctions**
   (`Real.integrableOn_carlemanUnitEigenfun`): although $u(x; \mu) = x^{-1} P_{-1/2 + i\mu}(x^{-1})$
   has an $x^{-1} \log(x^{-1})$ singularity at $0$ and therefore fails to belong to $L^2(0, 1)$, it
   belongs to $L^1(0, 1)$ for every $\mu \in \mathbb{R}$.
2. **Spectral measure and isometric $u$-transform extension** (`MeasureTheory.mehlerWeight`,
   `MeasureTheory.mehlerMeasure`, `MeasureTheory.uTransformFun`,
   `MeasureTheory.uTransformIsometry`, `MeasureTheory.uTransformIsometry_toLp_ae_eq_of_bdd`):
   the Plancherel density $\mu \tanh(\pi \mu)\,d\mu$ on $(0, \infty)$ defines a $\sigma$-finite
   locally finite measure `mehlerMeasure`, and $(U f)(\mu) = \int_0^1 f(x) u(x; \mu)\,dx$ extends
   by Plancherel and test-function density from $C_c^\infty((0, 1))$ to a linear isometry
   `uTransformIsometry : Lp ℝ 2 (volume.restrict (Ioo 0 1)) →ₗᵢ[ℝ] Lp ℝ 2 mehlerMeasure` agreeing
   almost everywhere with `uTransformFun f` for every bounded measurable $f$ on $(0, 1)$.

The companion modules `PaperLib.Analysis.IntegralOperator.MehlerUnitEquiv` and
`PaperLib.Analysis.IntegralOperator.CarlemanDiagonalization` prove the surjectivity of
`uTransformIsometry`, package the unitary equivalence `uTransformEquiv`, and diagonalize the
bounded finite Carleman operator on $L^2(0, 1)$.

## Main declarations

- `Real.bijOn_inv_cosh`, `Real.exp_half_div_four_le_sinh_half`,
  `Real.integrableOn_carlemanUnitEigenfun`
- `MeasureTheory.mehlerWeight`, `MeasureTheory.mehlerWeight_def`, `MeasureTheory.mehlerWeight_zero`,
  `MeasureTheory.mehlerMeasure`, `MeasureTheory.mehlerMeasure_def`
- `MeasureTheory.uTransformFun`, `MeasureTheory.uTransformFun_def`,
  `MeasureTheory.uTransformFun_zero`, `MeasureTheory.denseRange_ambientToLp_restrict`,
  `MeasureTheory.exists_Icc_subset_Ioo_of_tsupport_subset`
- `MeasureTheory.uTransformIsometry`, `MeasureTheory.uTransformIsometry_toLp_ae_eq_of_bdd`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  RealInnerProductSpace Topology

/-! ### Section 1: Hyperbolic unit-interval diffeomorphism and $L^1(0, 1)$ integrability -/

namespace Real

/-- The hyperbolic substitution `t ↦ (cosh t)⁻¹` is a smooth bijection `(0, ∞) → (0, 1)` with
derivative `-sinh t / cosh t ^ 2`. -/
theorem bijOn_inv_cosh :
    BijOn (fun t : ℝ ↦ (cosh t)⁻¹) (Ioi 0) (Ioo 0 1) ∧
      ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ (cosh t)⁻¹)
        (-sinh t / cosh t ^ 2) (Ioi 0) t := by
  refine ⟨⟨fun t (ht : 0 < t) ↦ ⟨inv_pos.mpr (cosh_pos t),
      inv_lt_one_of_one_lt₀ ((one_lt_cosh).mpr ht.ne')⟩,
    fun t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) h ↦ cosh_injOn ht₁.le ht₂.le (inv_injective h),
    fun x ⟨hx0, hx1⟩ ↦ ?_⟩,
    fun t _ ↦ ((hasDerivAt_cosh t).inv (cosh_pos t).ne').hasDerivWithinAt⟩
  have hx_gt : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  refine ⟨arcosh x⁻¹, arcosh_pos hx_gt, ?_⟩
  dsimp only
  rw [cosh_arcosh hx_gt.le, inv_inv]

/-- Lower bound `exp (t / 2) / 4 ≤ sinh (t / 2)` for `1 ≤ t`. -/
theorem exp_half_div_four_le_sinh_half {t : ℝ} (ht1 : 1 ≤ t) :
    exp (t / 2) / 4 ≤ sinh (t / 2) := by
  have hprod : exp (t / 2) * exp (-(t / 2)) = 1 := by rw [← exp_add]; simp
  have hsq_ge : 2 ≤ exp (t / 2) * exp (t / 2) := by
    rw [← exp_add, add_halves]; linarith [add_one_le_exp t]
  have hle : 2 * exp (-(t / 2)) ≤ exp (t / 2) := by nlinarith [exp_pos (t / 2), exp_pos (-(t / 2))]
  rw [sinh_eq]; linarith

/-- Every unit-interval Carleman eigenfunction `x ↦ carlemanUnitEigenfun x μ` belongs to
`L¹(0, 1)`, even though its `x⁻¹ log(x⁻¹)` singularity at `0` prevents membership in `L²(0, 1)`. -/
theorem integrableOn_carlemanUnitEigenfun (μ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ carlemanUnitEigenfun x μ) (Ioo 0 1) := by
  let ψ : ℝ → ℝ := fun t ↦ (cosh t)⁻¹
  obtain ⟨hψ_bij, hψ_deriv⟩ := bijOn_inv_cosh
  have hcont_eig : ContinuousOn (fun x : ℝ ↦ carlemanUnitEigenfun x μ) (Ioc 0 1) :=
    continuousOn_carlemanUnitEigenfun.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, trivial⟩
  have hmeas_pull : ContinuousOn
      (fun t : ℝ ↦ |-sinh t / cosh t ^ 2| * carlemanUnitEigenfun (ψ t) μ) (Ioi 0) :=
    (((continuous_sinh.neg.div (continuous_cosh.pow 2)
      fun t ↦ pow_ne_zero 2 (cosh_pos t).ne').abs).continuousOn).mul
      (hcont_eig.comp ((continuous_cosh.inv₀ fun t ↦ (cosh_pos t).ne').continuousOn)
        fun _ ht ↦ Ioo_subset_Ioc_self (hψ_bij.mapsTo ht))
  have hpoint_abs : ∀ t > (0 : ℝ),
      ‖|-sinh t / cosh t ^ 2| * carlemanUnitEigenfun (ψ t) μ‖ =
        (sinh t / cosh t) * |conicalLegendre μ t| := fun t ht0 ↦ by
    have hx := hψ_bij.mapsTo ht0
    have hval : carlemanUnitEigenfun (ψ t) μ = cosh t * conicalLegendre μ t := by
      rw [carlemanUnitEigenfun_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2.le⟩ h]
      dsimp only [ψ]; rw [inv_inv, arcosh_cosh ht0.le]
    have hch : 0 < cosh t := cosh_pos t
    rw [Real.norm_eq_abs, abs_mul, abs_abs, hval, abs_div, abs_neg,
      abs_of_pos (sinh_pos_iff.mpr ht0), abs_pow, abs_of_pos hch, abs_mul, abs_of_pos hch]
    field_simp [hch.ne']
  have hth_le : ∀ t : ℝ, sinh t / cosh t ≤ 1 := fun t ↦ by
    rw [div_le_one (cosh_pos t), sinh_eq, cosh_eq]; linarith [exp_pos (-t)]
  rw [← hψ_bij.image_eq,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_bij.injOn]
  simp_rw [smul_eq_mul]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun ht ↦ lt_or_ge t 1 |>.imp_left (⟨ht, ·⟩),
      fun h ↦ h.elim (·.1) (zero_lt_one.trans_le ·)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      ((hmeas_pull.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, _⟩
    rw [hpoint_abs t ht0]
    exact (mul_le_mul (hth_le t) (abs_conicalLegendre_le_one μ t) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  · have hexp_int : IntegrableOn (fun t : ℝ ↦ 4 * √2 * exp (-(1 / 4 : ℝ) * t)) (Ici 1) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (a := -(1 / 4 : ℝ)) (by norm_num) 1).const_mul (4 * √2)
    refine hexp_int.mono'
      ((hmeas_pull.mono fun _ ht ↦ zero_lt_one.trans_le ht).aestronglyMeasurable
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht1 : 1 ≤ t)
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hsh2 : 0 < sinh (t / 2) := sinh_pos_iff.mpr (half_pos ht0)
    rw [hpoint_abs t ht0]
    have hlog_le_sqrt : log (1 + sinh (t / 2)) ≤ 2 * √(sinh (t / 2)) := by
      rw [log_le_iff_le_exp (by linarith)]
      calc 1 + sinh (t / 2)
          ≤ (√(sinh (t / 2)) + 1) ^ 2 := by
            nlinarith [sq_sqrt hsh2.le, sqrt_nonneg (sinh (t / 2))]
        _ ≤ (exp (√(sinh (t / 2)))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (add_one_le_exp (√(sinh (t / 2)))) 2
        _ = exp (2 * √(sinh (t / 2))) := by rw [← exp_nat_mul]; norm_num
    have hdiv_sqrt : 2 * √(sinh (t / 2)) / sinh (t / 2) = 2 / √(sinh (t / 2)) := by
      have hsq := sq_sqrt hsh2.le
      have hsr_pos : 0 < √(sinh (t / 2)) := sqrt_pos.mpr hsh2
      field_simp [hsh2.ne', hsr_pos.ne']; linarith
    have hsqrt_lb : exp (t / 4) / 2 ≤ √(sinh (t / 2)) := by
      have hexp4 : (exp (t / 4) / 2) ^ 2 = exp (t / 2) / 4 := by
        rw [div_pow, ← exp_nat_mul]; norm_num; ring_nf
      rw [← sqrt_sq (by positivity : 0 ≤ exp (t / 4) / 2), hexp4]
      exact sqrt_le_sqrt (exp_half_div_four_le_sinh_half ht1)
    have hlog_bound : √2 * log (1 + sinh (t / 2)) / sinh (t / 2) ≤
        4 * √2 * exp (-(1 / 4 : ℝ) * t) := by
      calc √2 * log (1 + sinh (t / 2)) / sinh (t / 2)
          ≤ √2 * (2 * √(sinh (t / 2))) / sinh (t / 2) := by gcongr
        _ = √2 * (2 / √(sinh (t / 2))) := by rw [mul_div_assoc, hdiv_sqrt]
        _ ≤ √2 * (2 / (exp (t / 4) / 2)) := by gcongr
        _ = 4 * √2 * exp (-(1 / 4 : ℝ) * t) := by
            rw [neg_mul, exp_neg, show (1 / 4 : ℝ) * t = t / 4 by ring]
            field_simp [(exp_pos (t / 4)).ne']; norm_num
    calc sinh t / cosh t * |conicalLegendre μ t|
        ≤ 1 * (√2 * log (1 + sinh (t / 2)) / sinh (t / 2)) :=
          mul_le_mul (hth_le t) (abs_conicalLegendre_le_log_div μ ht0) (abs_nonneg _) zero_le_one
      _ ≤ 4 * √2 * exp (-(1 / 4 : ℝ) * t) := by linarith

end Real

/-! ### Section 2: Spectral measure and isometric $u$-transform extension -/

namespace MeasureTheory

/-- Plancherel spectral density `μ ↦ ENNReal.ofReal (μ * tanh (π * μ))` of the Mehler–Fock and
unit-interval $u$-transforms on `(0, ∞)`. -/
@[expose]
def mehlerWeight (μ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (μ * tanh (π * μ))

/-- Defining formula for `MeasureTheory.mehlerWeight`. -/
theorem mehlerWeight_def (μ : ℝ) :
    mehlerWeight μ = ENNReal.ofReal (μ * tanh (π * μ)) :=
  rfl

/-- At `μ = 0`, the Plancherel density `mehlerWeight 0` vanishes. -/
@[simp, grind =]
theorem mehlerWeight_zero : mehlerWeight 0 = 0 := by
  simp [mehlerWeight_def]

/-- Spectral measure `(volume.restrict (Ioi 0)).withDensity mehlerWeight` on `(0, ∞)`. -/
@[expose]
def mehlerMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity mehlerWeight

/-- Defining formula for `MeasureTheory.mehlerMeasure`. -/
theorem mehlerMeasure_def :
    mehlerMeasure = (volume.restrict (Ioi 0)).withDensity mehlerWeight :=
  rfl

/-- Continuity of the real spectral density `μ ↦ μ * tanh (π * μ)`. -/
theorem continuous_mehlerWeight_real : Continuous (fun μ : ℝ ↦ μ * tanh (π * μ)) := by
  simp_rw [tanh_eq_sinh_div_cosh]
  exact continuous_id.mul ((continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (continuous_cosh.comp (continuous_const.mul continuous_id)) fun _ ↦ (cosh_pos _).ne')

/-- Measurability of `mehlerWeight`. -/
theorem measurable_mehlerWeight : Measurable mehlerWeight :=
  continuous_mehlerWeight_real.measurable.ennreal_ofReal

instance : SigmaFinite mehlerMeasure := by
  change SigmaFinite
    ((volume.restrict (Ioi 0)).withDensity fun μ ↦ ENNReal.ofReal (μ * tanh (π * μ)))
  infer_instance

instance : IsLocallyFiniteMeasure mehlerMeasure := by
  change IsLocallyFiniteMeasure
    ((volume.restrict (Ioi 0)).withDensity fun μ ↦ ENNReal.ofReal (μ * tanh (π * μ)))
  exact IsLocallyFiniteMeasure.withDensity_ofReal continuous_mehlerWeight_real

/-- Pointwise unit-interval $u$-transform `(uTransformFun f)(μ) = ∫ x in Ioo 0 1,
f x * carlemanUnitEigenfun x μ`. -/
@[expose]
def uTransformFun (f : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, f x * carlemanUnitEigenfun x μ

/-- Defining formula for `MeasureTheory.uTransformFun`. -/
theorem uTransformFun_def (f : ℝ → ℝ) (μ : ℝ) :
    uTransformFun f μ = ∫ x in Ioo (0 : ℝ) 1, f x * carlemanUnitEigenfun x μ :=
  rfl

/-- The pointwise $u$-transform of the zero function is identically `0`. -/
@[simp, grind =]
theorem uTransformFun_zero (μ : ℝ) : uTransformFun 0 μ = 0 := by
  simp [uTransformFun_def]

/-- Smooth compactly supported test functions on an open set `U ⊆ ℝ` are dense in
`Lp ℝ 2 (volume.restrict U)` via `TestFunction.ambientToLp`. -/
theorem denseRange_ambientToLp_restrict {U : Set ℝ} (hU : IsOpen U) :
    DenseRange ((TestFunction.ambientToLp 2 (volume.restrict U) :
      𝓓^{⊤}(⟨U, hU⟩, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict U)).toLinearMap) := by
  let Ω : Opens ℝ := ⟨U, hU⟩
  have hmeas : MeasurableSet U := hU.measurableSet
  let μΩ : Measure Ω := volume.comap ((↑) : Ω → ℝ)
  have : μΩ.Regular := Measure.Regular.comap' volume hU.isOpenEmbedding_subtypeVal
  have : IsFiniteMeasureOnCompacts μΩ := inferInstance
  have hdense := TestFunction.denseRange_toLp (Ω := Ω) (F := ℝ) (n := ⊤)
    (μ := μΩ) (p := 2) (by norm_num)
  let E := (Lp.comapSubtypeEquivₗᵢ (E := ℝ) (p := 2) ℝ volume hmeas).symm
  have heq : ((TestFunction.ambientToLp 2 (volume.restrict U) :
      𝓓^{⊤}(Ω, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict U)) : 𝓓^{⊤}(Ω, ℝ) → Lp ℝ 2 (volume.restrict U)) =
      E ∘ (TestFunction.toLp 2 μΩ : 𝓓^{⊤}(Ω, ℝ) →L[ℝ] Lp ℝ 2 μΩ) := by
    ext1 φ; apply Lp.ext
    have h1 := TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict U) φ
    have h2 := Lp.coeFn_comapSubtypeEquivₗᵢ_symm (𝕜 := ℝ) (μ := volume) hmeas
      (TestFunction.toLp 2 μΩ φ)
    have h3 : ⇑(TestFunction.toLp 2 μΩ φ) =ᵐ[μΩ] fun x : Ω ↦ φ x := TestFunction.coeFn_toLp φ
    have h3' : Function.extend ((↑) : Ω → ℝ) ⇑(TestFunction.toLp 2 μΩ φ) 0
        =ᵐ[volume.restrict U] φ := by
      rw [Filter.EventuallyEq, ae_restrict_iff_subtype hmeas]
      filter_upwards [h3] with x hx
      exact (Subtype.coe_injective.extend_apply (⇑(TestFunction.toLp 2 μΩ φ))
        (0 : ℝ → ℝ) x).trans hx
    exact h1.trans (h2.trans h3').symm
  change DenseRange ((TestFunction.ambientToLp 2 (volume.restrict U) :
    𝓓^{⊤}(Ω, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict U)) : 𝓓^{⊤}(Ω, ℝ) → Lp ℝ 2 (volume.restrict U))
  rw [heq]
  exact E.surjective.denseRange.comp hdense E.continuous

/-- Every compactly supported function `φ` with `tsupport φ ⊆ Ioo 0 1` vanishes outside `[a, b]`
for some `0 < a` and `b < 1`. -/
theorem exists_Icc_subset_Ioo_of_tsupport_subset {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ioo 0 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ x, x ∉ Icc a b → φ x = 0 := by
  by_cases hne : (tsupport φ).Nonempty
  · have hK : IsCompact (tsupport φ) := hsupp
    have ha0 : 0 < sInf (tsupport φ) := (hsub (hK.sInf_mem hne)).1
    have hb1 : sSup (tsupport φ) < 1 := (hsub (hK.sSup_mem hne)).2
    have hab : sInf (tsupport φ) ≤ sSup (tsupport φ) := csInf_le_csSup hne hK.bddBelow hK.bddAbove
    refine ⟨sInf (tsupport φ) / 2, (sSup (tsupport φ) + 1) / 2,
      by linarith, by linarith, by linarith, fun x hx ↦ ?_⟩
    by_contra hφx
    have hxmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hφx)
    exact hx ⟨by linarith [csInf_le hK.bddBelow hxmem], by linarith [le_csSup hK.bddAbove hxmem]⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, fun x _ ↦ ?_⟩
    by_contra hφx
    have hxmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hφx)
    rw [hne] at hxmem; exact hxmem

private lemma contDiff_cosh_real : ContDiff ℝ ∞ Real.cosh := by
  rw [show Real.cosh = fun t : ℝ ↦ (rexp t + rexp (-t)) / 2 from funext cosh_eq]
  exact (contDiff_exp.add (contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_inv_cosh : ContDiff ℝ ∞ (fun t : ℝ ↦ (cosh t)⁻¹) :=
  contDiff_cosh_real.inv fun t ↦ (cosh_pos t).ne'

/-- Hyperbolic pullback of a test function on `(0, 1)`: `g(t) = (cosh t)⁻¹ * φ((cosh t)⁻¹)` on
`(0, ∞)` is smooth, compactly supported in `(0, ∞)`, and intertwines `uTransformFun` with
`mehlerTransform` and the `L²(0, 1)` norm with the Plancherel norm on `mehlerMeasure`. -/
private lemma uTransformFun_testFunction_plancherel
    (φ : 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∃ hmem : MemLp (uTransformFun φ) 2 mehlerMeasure,
      ‖hmem.toLp (uTransformFun φ)‖ =
        ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ‖ := by
  let fφ : ℝ → ℝ := φ
  obtain ⟨a, b, ha0, hab, hb1, hφ_vanish⟩ :=
    exists_Icc_subset_Ioo_of_tsupport_subset (φ := fφ) φ.hasCompactSupport φ.tsupport_subset
  let g : ℝ → ℝ := fun t ↦ if 0 < t then (cosh t)⁻¹ * fφ (cosh t)⁻¹ else 0
  have hb_inv_gt : 1 < b⁻¹ := one_lt_inv₀ (ha0.trans hab) |>.mpr hb1
  have ha_inv_gt : 1 < a⁻¹ := one_lt_inv₀ ha0 |>.mpr (hab.trans hb1)
  set t₀ : ℝ := arcosh b⁻¹
  set t₁ : ℝ := arcosh a⁻¹
  have ht₀_pos : 0 < t₀ := arcosh_pos hb_inv_gt
  have hg_vanish_Iio : ∀ t < t₀, g t = 0 := fun t ht ↦ by
    dsimp only [g]
    split_ifs with ht0
    · have hch_lt : cosh t < b⁻¹ := by
        have h1 : cosh t < cosh t₀ :=
          cosh_lt_cosh.mpr (by rw [abs_of_pos ht0, abs_of_pos ht₀_pos]; exact ht)
        rwa [cosh_arcosh hb_inv_gt.le] at h1
      have hinv_gt : b < (cosh t)⁻¹ := (lt_inv_comm₀ (cosh_pos t) (ha0.trans hab)).mp hch_lt
      rw [hφ_vanish (cosh t)⁻¹ (fun hmem ↦ not_lt_of_ge hmem.2 hinv_gt), mul_zero]
    · rfl
  have hg_vanish_Ioi : ∀ t > t₁, g t = 0 := fun t ht ↦ by
    dsimp only [g]
    have ht0 : 0 < t := (arcosh_pos ha_inv_gt).trans ht
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
    have hch_gt : a⁻¹ < cosh t := by
      have h1 : cosh t₁ < cosh t :=
        cosh_lt_cosh.mpr (by rw [abs_of_pos (arcosh_pos ha_inv_gt), abs_of_pos ht0]; exact ht)
      rwa [cosh_arcosh ha_inv_gt.le] at h1
    have hinv_lt : (cosh t)⁻¹ < a := (inv_lt_comm₀ ha0 (cosh_pos t)).mp hch_gt
    rw [hφ_vanish (cosh t)⁻¹ (fun hmem ↦ not_lt_of_ge hmem.1 hinv_lt), mul_zero]
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ≤ 0
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds (ht.trans_lt ht₀_pos)) fun s hs ↦
          hg_vanish_Iio s hs)
    · have ht' : 0 < t := lt_of_not_ge ht
      exact (contDiff_inv_cosh.mul ((φ.contDiff.of_le le_rfl).comp contDiff_inv_cosh)).contDiffAt
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht') fun s (hs : 0 < s) ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hs h)
  have hg_tsupp : tsupport g ⊆ Icc (t₀ / 2) t₁ := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    rw [Function.mem_support] at ht
    exact ⟨by by_contra hlt; exact ht (hg_vanish_Iio t (by linarith [lt_of_not_ge hlt])),
      by by_contra hgt; exact ht (hg_vanish_Ioi t (lt_of_not_ge hgt))⟩
  have hg_supp : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hg_tsupp
  have hg_pos : tsupport g ⊆ Ioi 0 :=
    hg_tsupp.trans fun t ht ↦ lt_of_lt_of_le (half_pos ht₀_pos) ht.1
  obtain ⟨hψ_bij, hψ_deriv⟩ := bijOn_inv_cosh
  have hu_eq : ∀ μ : ℝ, uTransformFun fφ μ = mehlerTransform g μ := fun μ ↦ by
    rw [uTransformFun_def, ← hψ_bij.image_eq,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hψ_deriv hψ_bij.injOn,
      mehlerTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hx := hψ_bij.mapsTo ht
    have hch : 0 < cosh t := cosh_pos t
    rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos (sinh_pos_iff.mpr ht), abs_pow, abs_of_pos hch,
      carlemanUnitEigenfun_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2.le⟩ h]
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, inv_inv, arcosh_cosh ht.le]
    field_simp [hch.ne']
  have hsq_eq : ∫ x in Ioo (0 : ℝ) 1, (fφ x) ^ 2 = ∫ t in Ioi (0 : ℝ), g t ^ 2 * sinh t := by
    rw [← hψ_bij.image_eq,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hψ_deriv hψ_bij.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hch : 0 < cosh t := cosh_pos t
    rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos (sinh_pos_iff.mpr ht), abs_pow, abs_of_pos hch]
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    field_simp [hch.ne']
  have hplanch := integral_sq_mul_sinh_eq_mehler hg_smooth hg_supp hg_pos
  have hu_cont : Continuous (uTransformFun fφ) := by
    rw [funext hu_eq]
    have hK_cont : Continuous (fun p : ℝ × ℝ ↦ g p.2 * conicalLegendre p.1 p.2 * sinh p.2) :=
      ((hg_smooth.continuous.comp continuous_snd).mul
        continuous_conicalLegendre).mul (continuous_sinh.comp continuous_snd)
    have hgt_int : IntegrableOn (fun t : ℝ ↦ |g t| * sinh t) (Ioi 0) :=
      ((hg_smooth.continuous.abs.mul continuous_sinh).integrable_of_hasCompactSupport
        hg_supp.abs.mul_right).integrableOn
    refine continuous_of_dominated (bound := fun t ↦ |g t| * sinh t)
      (fun _ ↦ (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun μ ↦ ?_) hgt_int (ae_of_all _ fun _ ↦
        hK_cont.comp (continuous_id.prodMk continuous_const))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sinh_pos_iff.mpr ht)]
    calc |g t| * |conicalLegendre μ t| * sinh t
        ≤ |g t| * 1 * sinh t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_conicalLegendre_le_one μ t) (abs_nonneg _))
            (sinh_pos_iff.mpr ht).le
      _ = |g t| * sinh t := by ring
  have hw_nonneg : ∀ μ ∈ Ioi (0 : ℝ), 0 ≤ μ * tanh (π * μ) := fun μ (hμ : 0 < μ) ↦ by
    rw [tanh_eq_sinh_div_cosh]
    exact mul_nonneg hμ.le (div_nonneg (sinh_pos_iff.mpr (mul_pos pi_pos hμ)).le (cosh_pos _).le)
  have hw_lt_top : ∀ᵐ μ ∂volume.restrict (Ioi 0), mehlerWeight μ < (⊤ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmem : MemLp (uTransformFun fφ) 2 mehlerMeasure := by
    rw [memLp_two_iff_integrable_sq hu_cont.aestronglyMeasurable, mehlerMeasure_def,
      integrable_withDensity_iff_integrable_smul₀' measurable_mehlerWeight.aemeasurable hw_lt_top]
    refine (integrableOn_sq_mehlerTransform_mul_tanh hg_smooth hg_supp hg_pos).congr_fun
      (fun μ (hμ : 0 < μ) ↦ ?_) measurableSet_Ioi
    rw [mehlerWeight_def, ENNReal.toReal_ofReal (hw_nonneg μ hμ), smul_eq_mul, hu_eq μ]; ring
  refine ⟨hmem, ?_⟩
  have hsq_norm : ‖hmem.toLp (uTransformFun fφ)‖ ^ 2 =
      ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ‖ ^ 2 := by
    rw [MemLp.norm_toLp_sq, TestFunction.norm_ambientToLp_sq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [mehlerMeasure_def,
      integral_withDensity_eq_integral_toReal_smul measurable_mehlerWeight hw_lt_top]
    have hrhs_eq : (∫ μ in Ioi (0 : ℝ), (mehlerWeight μ).toReal • uTransformFun fφ μ ^ 2) =
        ∫ μ in Ioi (0 : ℝ), mehlerTransform g μ ^ 2 * μ * tanh (π * μ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ (hμ : 0 < μ) ↦ ?_
      rw [mehlerWeight_def, ENNReal.toReal_ofReal (hw_nonneg μ hμ), smul_eq_mul, hu_eq μ]; ring
    rw [hrhs_eq, ← hplanch]
    exact hsq_eq.symm
  nlinarith [norm_nonneg (hmem.toLp (uTransformFun fφ)),
    norm_nonneg (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ)]

/-- Integrability of `x ↦ φ x * carlemanUnitEigenfun x μ` on `(0, 1)` for any test function `φ`. -/
theorem integrableOn_testFunction_mul_carlemanUnitEigenfun
    (φ : 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) (μ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ φ x * carlemanUnitEigenfun x μ) (Ioo 0 1) := by
  refine ((integrableOn_carlemanUnitEigenfun μ).abs.const_mul ‖(φ : ℝ →ᵇ ℝ)‖).mono' ?_ ?_
  · exact (φ.continuous.continuousOn.mul
      (continuousOn_carlemanUnitEigenfun.comp (continuousOn_id.prodMk continuousOn_const)
        fun x (hx : x ∈ Ioo 0 1) ↦ ⟨Ioo_subset_Ioc_self hx, trivial⟩)).aestronglyMeasurable
      measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (φ x)]
    exact mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_coe_le_norm (φ : ℝ →ᵇ ℝ) x) (abs_nonneg _)

/-- Linear map sending a test function on `(0, 1)` to the `L²(mehlerMeasure)` class of its
pointwise $u$-transform. -/
private def uTransformTestLM :
    𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) →ₗ[ℝ] Lp ℝ 2 mehlerMeasure where
  toFun φ := (uTransformFun_testFunction_plancherel φ).choose.toLp (uTransformFun φ)
  map_add' φ₁ φ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun μ ↦ ?_)
    rw [Pi.add_apply, uTransformFun_def, uTransformFun_def, uTransformFun_def,
      ← integral_add (integrableOn_testFunction_mul_carlemanUnitEigenfun φ₁ μ)
        (integrableOn_testFunction_mul_carlemanUnitEigenfun φ₂ μ)]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      simp only [FunLike.coe_add, Pi.add_apply, add_mul]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun μ ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, uTransformFun_def, uTransformFun_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Isometric extension of the $u$-transform from `𝓓^{⊤}((0, 1), ℝ)` to
`Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
def uTransformIsometry :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗᵢ[ℝ] Lp ℝ 2 mehlerMeasure :=
  uTransformTestLM.extendOfIsometry (denseRange_ambientToLp_restrict isOpen_Ioo)
    fun φ ↦ (uTransformFun_testFunction_plancherel φ).choose_spec

private lemma uTransformIsometry_ambientToLp (φ : 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    uTransformIsometry (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ) =
      uTransformTestLM φ :=
  LinearMap.extendOfIsometry_eq (f := uTransformTestLM)
    (e := (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1))).toLinearMap)
    (denseRange_ambientToLp_restrict isOpen_Ioo)
    (fun ψ ↦ (uTransformFun_testFunction_plancherel ψ).choose_spec) φ

private lemma coeFn_uTransformIsometry_ambientToLp (φ : 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ⇑(uTransformIsometry (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ))
      =ᵐ[mehlerMeasure] uTransformFun φ := by
  rw [uTransformIsometry_ambientToLp]
  exact (uTransformFun_testFunction_plancherel φ).choose.coeFn_toLp

private def liftTestFunctionIoo {a : ℝ} (ha : 0 < a)
    (φ : 𝓓^{⊤}(⟨Ioo a 1, isOpen_Ioo⟩, ℝ)) : 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans fun _ hx ↦ ⟨ha.trans hx.1, hx.2⟩⟩

/-- For any `f ∈ L²(0, 1)` vanishing outside `(a, 1)` (`0 < a < 1`), `uTransformIsometry` agrees
`mehlerMeasure`-almost everywhere with `uTransformFun f`. -/
private lemma uTransformIsometry_toLp_ae_eq_of_support_Ioo {f : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hf : MemLp f 2 (volume.restrict (Ioo 0 1)))
    (hsupp : ∀ x ∈ Ioo (0 : ℝ) 1, x ≤ a → f x = 0) :
    ⇑(uTransformIsometry (hf.toLp f)) =ᵐ[mehlerMeasure] uTransformFun f := by
  have hsub_meas : volume.restrict (Ioo a 1) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left ha0.le) le_rfl
  have hf_sub : MemLp f 2 (volume.restrict (Ioo a 1)) := hf.mono_measure hsub_meas
  let ιa := (TestFunction.ambientToLp 2 (volume.restrict (Ioo a 1)) :
    𝓓^{⊤}(⟨Ioo a 1, isOpen_Ioo⟩, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a 1)))
  obtain ⟨yseq, hy_mem, hy_tendsto⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_ambientToLp_restrict (isOpen_Ioo (a := a) (b := 1)) (hf_sub.toLp f))
  choose φseq hφ_eq using hy_mem
  have hφ_tendsto : Tendsto (fun n ↦ ιa (φseq n)) atTop (𝓝 (hf_sub.toLp f)) :=
    hy_tendsto.congr fun n ↦ (hφ_eq n).symm
  let Φ : ℕ → 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) := fun n ↦ liftTestFunctionIoo ha0 (φseq n)
  have hΦ_vanish : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, x ≤ a → (Φ n : ℝ → ℝ) x = 0 := fun n x _ hxa ↦ by
    by_contra hne
    linarith [((φseq n).tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hne))).1]
  have hnorm_eq : ∀ n,
      ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖ =
        ‖ιa (φseq n) - hf_sub.toLp f‖ := fun n ↦ by
    have hsq :
        ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖ ^ 2 =
          ‖ιa (φseq n) - hf_sub.toLp f‖ ^ 2 := by
      have hm1 := ((Φ n).continuous.memLp_of_hasCompactSupport (p := 2)
        (μ := volume.restrict (Ioo 0 1)) (Φ n).hasCompactSupport).sub hf
      have hm2 := ((φseq n).continuous.memLp_of_hasCompactSupport (p := 2)
        (μ := volume.restrict (Ioo a 1)) (φseq n).hasCompactSupport).sub hf_sub
      have he1 : TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f =
          hm1.toLp (⇑(Φ n) - f) := by rw [TestFunction.ambientToLp_apply, MemLp.toLp_sub]
      have he2 : ιa (φseq n) - hf_sub.toLp f = hm2.toLp (⇑(φseq n) - f) := by
        rw [TestFunction.ambientToLp_apply, MemLp.toLp_sub]
      rw [he1, he2, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq]
      have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 a ∪ ({a} ∪ Ioo a 1) := by
        ext x; simp only [mem_Ioo, mem_union, mem_singleton_iff]
        refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy x a with hlt | rfl | hgt
          · exact Or.inl ⟨hx0, hlt⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hgt, hx1⟩)
        · rcases h with ⟨hx0, hxa⟩ | rfl | ⟨hax, hx1⟩
          · exact ⟨hx0, hxa.trans ha1⟩
          · exact ⟨ha0, ha1⟩
          · exact ⟨ha0.trans hax, hx1⟩
      have hzero_left : ∫ x in Ioo 0 a, ‖((φseq n : ℝ → ℝ) - f) x‖ ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x ⟨hx0, hxa⟩ ↦ by
          have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hxa.trans ha1⟩
          have hφ0 : (φseq n : ℝ → ℝ) x = 0 := hΦ_vanish n x hxIoo hxa.le
          simp [Pi.sub_apply, hφ0, hsupp x hxIoo hxa.le]
      have hdisj1 : Disjoint (Ioo 0 a) ({a} ∪ Ioo a 1) := by
        rw [Set.disjoint_left]; rintro x ⟨_, hxa⟩ (rfl | ⟨hax, _⟩) <;> linarith
      have hdisj2 : Disjoint ({a} : Set ℝ) (Ioo a 1) := by
        rw [Set.disjoint_left]; rintro x rfl ⟨hax, _⟩; linarith
      have hint_all : IntegrableOn (fun x ↦ ‖((φseq n : ℝ → ℝ) - f) x‖ ^ 2) (Ioo 0 1) :=
        (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1
      have hsub1 : Ioo (0 : ℝ) a ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ha1.le
      have hsub3 : ({a} : Set ℝ) ⊆ Ioo 0 1 := singleton_subset_iff.mpr ⟨ha0, ha1⟩
      have hsub4 : Ioo a 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ha0.le
      change ∫ x in Ioo 0 1, ‖((φseq n : ℝ → ℝ) - f) x‖ ^ 2 =
        ∫ x in Ioo a 1, ‖((φseq n : ℝ → ℝ) - f) x‖ ^ 2
      rw [hsplit, setIntegral_union hdisj1 (measurableSet_singleton a |>.union measurableSet_Ioo)
        (hint_all.mono_set hsub1) (hint_all.mono_set (union_subset hsub3 hsub4)),
        hzero_left, zero_add,
        setIntegral_union hdisj2 measurableSet_Ioo
          (hint_all.mono_set hsub3) (hint_all.mono_set hsub4),
        MeasureTheory.integral_singleton, Measure.real_def, Real.volume_singleton,
        ENNReal.toReal_zero, zero_smul, zero_add]
    nlinarith [norm_nonneg
      (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f),
      norm_nonneg (ιa (φseq n) - hf_sub.toLp f)]
  have hΦ_L2 : Tendsto (fun n ↦ TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n))
      atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [hnorm_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hφ_tendsto
  have hU_L2 : Tendsto
      (fun n ↦ uTransformIsometry (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n)))
      atTop (𝓝 (uTransformIsometry (hf.toLp f))) :=
    uTransformIsometry.continuous.continuousAt.tendsto.comp hΦ_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hU_L2).exists_seq_tendsto_ae
  have hpoint : ∀ μ : ℝ, Tendsto (fun n ↦ uTransformFun (Φ n) μ) atTop (𝓝 (uTransformFun f μ)) :=
    fun μ ↦ by
      have hbound_diff : ∀ n, |uTransformFun (Φ n) μ - uTransformFun f μ| ≤
          a⁻¹ * ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖ := by
        intro n
        have hcont_eig : ContinuousOn (fun x : ℝ ↦ carlemanUnitEigenfun x μ) (Ioo 0 1) :=
          continuousOn_carlemanUnitEigenfun.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨Ioo_subset_Ioc_self hx, trivial⟩
        have h1_int := integrableOn_testFunction_mul_carlemanUnitEigenfun (Φ n) μ
        have h2_int : IntegrableOn (fun x ↦ f x * carlemanUnitEigenfun x μ) (Ioo 0 1) := by
          refine ((hf.integrable (by norm_num)).norm.const_mul a⁻¹).mono'
            (hf.aestronglyMeasurable.mul (hcont_eig.aestronglyMeasurable measurableSet_Ioo)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          by_cases hxa : x ≤ a
          · rw [hsupp x hx hxa, zero_mul, norm_zero, mul_zero]
          · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm a⁻¹]
            exact mul_le_mul_of_nonneg_left
              ((abs_carlemanUnitEigenfun_le_inv hx.1 hx.2.le μ).trans
                (inv_anti₀ ha0 (lt_of_not_ge hxa).le)) (abs_nonneg _)
        rw [uTransformFun_def, uTransformFun_def, ← integral_sub h1_int h2_int, ← Real.norm_eq_abs]
        have hdiff_mem : MemLp (⇑(Φ n) - f) 2 (volume.restrict (Ioo 0 1)) :=
          ((Φ n).continuous.memLp_of_hasCompactSupport (Φ n).hasCompactSupport).sub hf
        have hdiff_L1_le : ∫ x in Ioo (0 : ℝ) 1, |(Φ n : ℝ → ℝ) x - f x| ≤
            ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖ := by
          have h1_mem : MemLp (1 : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := memLp_const 1
          have hcs := abs_real_inner_le_norm (hdiff_mem.abs.toLp |⇑(Φ n) - f|)
            (h1_mem.toLp (1 : ℝ → ℝ))
          rw [L2.inner_def] at hcs
          have hinner_eq : ∫ x in Ioo (0 : ℝ) 1,
              ⟪(hdiff_mem.abs.toLp |⇑(Φ n) - f|) x, (h1_mem.toLp (1 : ℝ → ℝ)) x⟫_ℝ =
                ∫ x in Ioo (0 : ℝ) 1, |(Φ n : ℝ → ℝ) x - f x| := by
            refine integral_congr_ae ?_
            filter_upwards [hdiff_mem.abs.coeFn_toLp, h1_mem.coeFn_toLp] with x hx1 hx2
            rw [hx1, hx2]; simp
          have hnorm1 : ‖h1_mem.toLp (1 : ℝ → ℝ)‖ = 1 := by
            have hsq1 : ‖h1_mem.toLp (1 : ℝ → ℝ)‖ ^ 2 = 1 := by rw [MemLp.norm_toLp_sq]; simp
            nlinarith [norm_nonneg (h1_mem.toLp (1 : ℝ → ℝ))]
          have hnorm_abs : ‖hdiff_mem.abs.toLp |⇑(Φ n) - f|‖ =
              ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖ := by
            rw [show TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f =
              hdiff_mem.toLp (⇑(Φ n) - f) by rw [TestFunction.ambientToLp_apply, MemLp.toLp_sub]]
            have hsq_eq_abs : ‖hdiff_mem.abs.toLp |⇑(Φ n) - f|‖ ^ 2 =
                ‖hdiff_mem.toLp (⇑(Φ n) - f)‖ ^ 2 := by
              rw [MemLp.norm_toLp_sq, MemLp.norm_toLp_sq]; simp
            nlinarith [norm_nonneg (hdiff_mem.abs.toLp |⇑(Φ n) - f|),
              norm_nonneg (hdiff_mem.toLp (⇑(Φ n) - f))]
          rw [hinner_eq, hnorm1, mul_one, hnorm_abs] at hcs
          exact (le_abs_self _).trans hcs
        calc ‖∫ x in Ioo (0 : ℝ) 1,
              ((Φ n : ℝ → ℝ) x * carlemanUnitEigenfun x μ - f x * carlemanUnitEigenfun x μ)‖
            ≤ ∫ x in Ioo (0 : ℝ) 1,
                ‖(Φ n : ℝ → ℝ) x * carlemanUnitEigenfun x μ - f x * carlemanUnitEigenfun x μ‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ioo (0 : ℝ) 1, a⁻¹ * |(Φ n : ℝ → ℝ) x - f x| := by
              refine integral_mono_ae (h1_int.sub h2_int).norm
                ((hdiff_mem.integrable (by norm_num)).abs.const_mul a⁻¹) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              rw [← sub_mul, Real.norm_eq_abs, abs_mul]
              by_cases hxa : x ≤ a
              · rw [hΦ_vanish n x hx hxa, hsupp x hx hxa, sub_self, abs_zero, zero_mul, mul_zero]
              · rw [mul_comm a⁻¹]
                exact mul_le_mul_of_nonneg_left
                  ((abs_carlemanUnitEigenfun_le_inv hx.1 hx.2.le μ).trans
                    (inv_anti₀ ha0 (lt_of_not_ge hxa).le)) (abs_nonneg _)
          _ = a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, |(Φ n : ℝ → ℝ) x - f x| := integral_const_mul _ _
          _ ≤ a⁻¹ * ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖ :=
              mul_le_mul_of_nonneg_left hdiff_L1_le (inv_pos.mpr ha0).le
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Tendsto
          (fun n ↦ a⁻¹ * ‖TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ n) - hf.toLp f‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hΦ_L2).const_mul a⁻¹
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hbound_diff n).trans_lt (by simpa [Real.dist_eq, abs_of_nonneg, ha0.le] using hN n hn)
  have hae_all : ∀ᵐ μ ∂mehlerMeasure,
      ∀ k : ℕ, (uTransformIsometry
        (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) (Φ (ns k)))) μ =
          uTransformFun (Φ (ns k)) μ :=
    ae_all_iff.mpr fun k ↦ coeFn_uTransformIsometry_ambientToLp (Φ (ns k))
  filter_upwards [hns_ae, hae_all] with μ hμ_lim hμ_eq
  refine tendsto_nhds_unique hμ_lim ?_
  simp_rw [hμ_eq]
  exact (hpoint μ).comp hns_mono.tendsto_atTop

/-- For every measurable function `f` bounded on `(0, 1)`, `uTransformIsometry` agrees
`mehlerMeasure`-almost everywhere with `uTransformFun f`. -/
theorem uTransformIsometry_toLp_ae_eq_of_bdd {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1))) {B : ℝ} (hB : 0 ≤ B)
    (hf_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ B) :
    have hf : MemLp f 2 (volume.restrict (Ioo 0 1)) :=
      MemLp.of_bound hf_meas B
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hf_bdd x hx)
    ⇑(uTransformIsometry (hf.toLp f)) =ᵐ[mehlerMeasure] uTransformFun f := by
  intro hf
  let a : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
  have ha0 : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha1 : ∀ n, a n < 1 := fun n ↦ by
    dsimp only [a]; rw [div_lt_one (by positivity)]; linarith
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun n ↦ by
      dsimp only [Function.comp_apply, a]; push_cast; ring
  let fn : ℕ → ℝ → ℝ := fun n ↦ (Ioo (a n) 1).indicator f
  have hfn_mem : ∀ n, MemLp (fn n) 2 (volume.restrict (Ioo 0 1)) :=
    fun n ↦ hf.indicator measurableSet_Ioo.nullMeasurableSet
  have hfn_supp : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, x ≤ a n → fn n x = 0 := fun n x _ hxa ↦
    indicator_of_notMem (fun h : x ∈ Ioo (a n) 1 ↦ not_lt_of_ge hxa h.1) f
  have hfn_L2 : Tendsto (fun n ↦ (hfn_mem n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_le : ∀ n, ‖(hfn_mem n).toLp (fn n) - hf.toLp f‖ ^ 2 ≤ B ^ 2 * a n := fun n ↦ by
      have hm := (hfn_mem n).sub hf
      rw [show (hfn_mem n).toLp (fn n) - hf.toLp f = hm.toLp (fn n - f) from
        (MemLp.toLp_sub (hfn_mem n) hf).symm, MemLp.norm_toLp_sq]
      have hdom : IntegrableOn (fun x : ℝ ↦ (Ioc 0 (a n)).indicator (fun _ ↦ B ^ 2) x) (Ioo 0 1) :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B ^ 2)).indicator measurableSet_Ioc
      calc ∫ x in Ioo (0 : ℝ) 1, ‖(fn n - f) x‖ ^ 2
          ≤ ∫ x in Ioo (0 : ℝ) 1, (Ioc 0 (a n)).indicator (fun _ ↦ B ^ 2) x := by
            refine integral_mono_ae
              ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm) hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            by_cases hxa : x ≤ a n
            · have hxIoc : x ∈ Ioc 0 (a n) := ⟨hx.1, hxa⟩
              rw [indicator_of_mem hxIoc, Pi.sub_apply, hfn_supp n x hx hxa, zero_sub,
                norm_neg, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x hx) 2
            · have hxIoo : x ∈ Ioo (a n) 1 := ⟨lt_of_not_ge hxa, hx.2⟩
              have hxnot : x ∉ Ioc 0 (a n) := fun h ↦ hxa h.2
              simp [fn, indicator_of_mem hxIoo, indicator_of_notMem hxnot]
        _ = ∫ x in Ioo (0 : ℝ) 1 ∩ Ioc 0 (a n), B ^ 2 := setIntegral_indicator measurableSet_Ioc
        _ = B ^ 2 * a n := by
            have hinter : Ioo (0 : ℝ) 1 ∩ Ioc 0 (a n) = Ioc 0 (a n) :=
              inter_eq_right.mpr fun x ⟨hx0, hxa⟩ ↦ ⟨hx0, hxa.trans_lt (ha1 n)⟩
            rw [hinter, MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc,
              sub_zero, ENNReal.toReal_ofReal (ha0 n).le, smul_eq_mul, mul_comm]
    have hsq_tendsto : Tendsto (fun n ↦ ‖(hfn_mem n).toLp (fn n) - hf.toLp f‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using ha_tendsto.const_mul (B ^ 2))
    have hsqrt := Continuous.tendsto continuous_sqrt 0
    rw [sqrt_zero] at hsqrt
    exact (hsqrt.comp hsq_tendsto).congr fun _ ↦ sqrt_sq (norm_nonneg _)
  have hU_L2 : Tendsto (fun n ↦ uTransformIsometry ((hfn_mem n).toLp (fn n)))
      atTop (𝓝 (uTransformIsometry (hf.toLp f))) :=
    uTransformIsometry.continuous.continuousAt.tendsto.comp hfn_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hU_L2).exists_seq_tendsto_ae
  have hpoint : ∀ μ : ℝ, Tendsto (fun n ↦ uTransformFun (fn n) μ) atTop (𝓝 (uTransformFun f μ)) :=
    fun μ ↦ by
      simp_rw [uTransformFun_def]
      have hcont_eig : ContinuousOn (fun x : ℝ ↦ carlemanUnitEigenfun x μ) (Ioo 0 1) :=
        continuousOn_carlemanUnitEigenfun.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨Ioo_subset_Ioc_self hx, trivial⟩
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ B * |carlemanUnitEigenfun x μ|)
        (fun n ↦ ((hfn_mem n).aestronglyMeasurable.mul
          (hcont_eig.aestronglyMeasurable measurableSet_Ioo)))
        ((integrableOn_carlemanUnitEigenfun μ).abs.const_mul B)
        (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        dsimp only [fn]
        by_cases hmem : x ∈ Ioo (a n) 1
        · rw [indicator_of_mem hmem]; exact hf_bdd x hx
        · rw [indicator_of_notMem hmem, abs_zero]; exact hB
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.mp ha_tendsto).2 x hx.1] with n hn
        have hxmem : x ∈ Ioo (a n) 1 := ⟨hn, hx.2⟩
        dsimp only [fn]; rw [indicator_of_mem hxmem]
  have hae_all : ∀ᵐ μ ∂mehlerMeasure,
      ∀ k : ℕ, (uTransformIsometry ((hfn_mem (ns k)).toLp (fn (ns k)))) μ =
        uTransformFun (fn (ns k)) μ :=
    ae_all_iff.mpr fun k ↦
      uTransformIsometry_toLp_ae_eq_of_support_Ioo (ha0 (ns k)) (ha1 (ns k))
        (hfn_mem (ns k)) (hfn_supp (ns k))
  filter_upwards [hns_ae, hae_all] with μ hμ_lim hμ_eq
  refine tendsto_nhds_unique hμ_lim ?_
  simp_rw [hμ_eq]
  exact (hpoint μ).comp hns_mono.tendsto_atTop

end MeasureTheory
