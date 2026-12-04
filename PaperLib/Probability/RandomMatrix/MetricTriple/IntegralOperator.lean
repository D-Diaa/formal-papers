module

public import PaperLib.Probability.RandomMatrix.MetricTriple.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Integral Kernel Operators of Metric Triples

For a metric triple `τ = (X, μ, ρ)`, the integral operator with distance kernel is defined on
measurable functions `f : X → ℝ` by

`(I_τ f)(y) = ∫ x, dist x y * f x ∂μ(x)`.

This module constructs `I_τ` on the canonical function spaces `L^∞(μ)` and `L^2(μ)` and establishes
its fundamental operator-theoretic properties:

* When `dist ∈ L^1(μ ⊗ μ)`, `I_τ` defines a bounded linear operator `L^∞(μ) →L[ℝ] L^1(μ)`
  (`PaperLib.MeasureTheory.MetricTriple.integralOperatorLInftyToLOne`), and when
  `y ↦ ∫ x, dist x y ∂μ(x)` lies in `L^∞(μ)` (in particular whenever `(X, dist)` has bounded
  diameter or is compact), `I_τ` defines a bounded linear operator `L^∞(μ) →L[ℝ] L^∞(μ)`
  (`PaperLib.MeasureTheory.MetricTriple.integralOperatorLInfty`).
* When `dist ∈ L^2(μ ⊗ μ)`, `I_τ` defines a bounded self-adjoint Hilbert–Schmidt (hence compact)
  linear operator `L^2(μ) →L[ℝ] L^2(μ)` (`PaperLib.MeasureTheory.MetricTriple.integralOperator`)
  with `‖I_τ‖ ≤ ‖dist‖_{L^2(μ ⊗ μ)}` and `‖I_τ‖_HS = ‖dist‖_{L^2(μ ⊗ μ)}`. Consequently, `L^2(μ)`
  admits an orthonormal basis of eigenvectors of `I_τ` with real, square-summable eigenvalues
  (`PaperLib.MeasureTheory.MetricTriple.exists_hilbertBasis_integralOperator`).

## Main declarations

* `PaperLib.MeasureTheory.MetricTriple.integralOperatorLInftyToLOne`: bounded linear operator
  `Lp ℝ ⊤ τ.measure →L[ℝ] Lp ℝ 1 τ.measure` for `L^1(μ ⊗ μ)` metrics.
* `PaperLib.MeasureTheory.MetricTriple.integralOperatorLInfty`: bounded linear operator
  `Lp ℝ ⊤ τ.measure →L[ℝ] Lp ℝ ⊤ τ.measure` when `y ↦ ∫ x, dist x y ∂τ.measure` is in `L^∞(μ)`.
* `PaperLib.MeasureTheory.MetricTriple.memLp_top_integral_dist_of_bounded`,
  `PaperLib.MeasureTheory.MetricTriple.memLp_top_integral_dist_of_compact`: bounded and compact
  metric spaces satisfy both `L^1(μ ⊗ μ)` and `L^∞(μ)` marginal integrability.
* `PaperLib.MeasureTheory.MetricTriple.integralOperator`: bounded linear operator
  `Lp ℝ 2 τ.measure →L[ℝ] Lp ℝ 2 τ.measure` for `L^2(μ ⊗ μ)` metrics.
* `PaperLib.MeasureTheory.MetricTriple.integralOperator_ae_eq`,
  `PaperLib.MeasureTheory.MetricTriple.norm_integralOperator_le`,
  `PaperLib.MeasureTheory.MetricTriple.isSymmetric_integralOperator`: pointwise formula, operator
  norm bound, and self-adjointness of `I_τ` on `L^2(μ)`.
* `PaperLib.MeasureTheory.MetricTriple.hilbertSchmidtEnergy_integralOperator`,
  `PaperLib.MeasureTheory.MetricTriple.hilbertSchmidtNorm_integralOperator`,
  `PaperLib.MeasureTheory.MetricTriple.isCompactOperator_integralOperator`: Hilbert–Schmidt
  energy/norm identities and compactness of `I_τ`.
* `PaperLib.MeasureTheory.MetricTriple.exists_hilbertBasis_integralOperator`: existence of an
  orthonormal eigenbasis of `L^2(μ)` for `I_τ` with square-summable eigenvalues.

## References

* V. Koltchinskii and E. Giné, *Random Matrix Approximation of Spectra of Integral Operators*,
  Bernoulli **6** (2000), no. 1, 113–167, doi:10.2307/3318636.
* A. M. Vershik, *Random metric spaces and universality*, Russian Math. Surveys **59** (2004),
  no. 2, 259–295, doi:10.1070/rm2004v059n02abeh000718.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.MeasureTheory.MetricTriple

universe u

private lemma ae_norm_le_norm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top (Lp.memLp f).aestronglyMeasurable,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), ← Lp.norm_def, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).mp hx

private lemma measurable_uncurry_dist (τ : MetricTriple.{u}) :
    Measurable (Function.uncurry (dist : τ → τ → ℝ)) :=
  (continuous_dist (α := τ)).measurable

private lemma eq_toLp_of_coeFn_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ℝ} (hf : MemLp f p μ) (u : Lp ℝ p μ) (h : f =ᵐ[μ] u) :
    hf.toLp f = u :=
  Subtype.ext (AEEqFun.ext (hf.coeFn_toLp.trans h))

/-! ### Integral operator on `L^∞(μ)` for integrable metrics -/

section LInfty

private lemma integrable_prod_dist_mul_of_memLp_top (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (f : Lp ℝ ⊤ τ.measure) :
    Integrable (fun p : τ × τ ↦ dist p.1 p.2 * f p.1) (τ.measure.prod τ.measure) := by
  have hbound : ∀ᵐ p ∂(τ.measure.prod τ.measure), ‖f p.1‖ ≤ ‖f‖ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_norm_le_norm_top f)
  have hmul : Integrable (fun p : τ × τ ↦ f p.1 * dist p.1 p.2) (τ.measure.prod τ.measure) :=
    hL1.bdd_mul (Lp.memLp f).aestronglyMeasurable.comp_fst hbound
  exact hmul.congr (ae_of_all _ fun p ↦ mul_comm _ _)

/-- When `dist ∈ L^1(μ ⊗ μ)` and `f ∈ L^∞(μ)`, the kernel integral `y ↦ ∫ x, dist x y * f x ∂μ`
lies in `L^1(μ)`. -/
lemma memLp_one_integral_dist_mul (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (f : Lp ℝ ⊤ τ.measure) :
    MemLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) 1 τ.measure :=
  memLp_one_iff_integrable.mpr
    (integrable_prod_dist_mul_of_memLp_top τ hL1 f).integral_prod_right

/-- Almost-everywhere additivity of the distance integral operator on `L^∞(μ)`. -/
lemma integral_dist_mul_add_ae (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (f g : Lp ℝ ⊤ τ.measure) :
    (fun y : τ ↦ ∫ x, dist x y * (f + g) x ∂τ.measure) =ᵐ[τ.measure]
      (fun y : τ ↦ (∫ x, dist x y * f x ∂τ.measure) + (∫ x, dist x y * g x ∂τ.measure)) := by
  have hf_int := (integrable_prod_dist_mul_of_memLp_top τ hL1 f).prod_left_ae
  have hg_int := (integrable_prod_dist_mul_of_memLp_top τ hL1 g).prod_left_ae
  filter_upwards [hf_int, hg_int] with y hyf hyg
  have hcongr : (fun x ↦ dist x y * (f + g) x) =ᵐ[τ.measure]
      (fun x ↦ dist x y * f x + dist x y * g x) := by
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, mul_add]
  rw [integral_congr_ae hcongr, integral_add hyf hyg]

/-- Almost-everywhere homogeneity of the distance integral operator on `L^∞(μ)`. -/
lemma integral_dist_mul_smul_ae (τ : MetricTriple.{u}) (c : ℝ) (f : Lp ℝ ⊤ τ.measure) :
    (fun y : τ ↦ ∫ x, dist x y * (c • f) x ∂τ.measure) =ᵐ[τ.measure]
      (fun y : τ ↦ c * ∫ x, dist x y * f x ∂τ.measure) := by
  refine ae_of_all τ.measure fun y ↦ ?_
  dsimp only
  have hcongr : (fun x ↦ dist x y * (c • f) x) =ᵐ[τ.measure]
      (fun x ↦ c * (dist x y * f x)) := by
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

private lemma norm_integral_dist_mul_le_of_memLp_top (τ : MetricTriple.{u})
    (f : Lp ℝ ⊤ τ.measure) {y : τ} (hy : Integrable (fun x : τ ↦ dist x y) τ.measure) :
    ‖∫ x, dist x y * f x ∂τ.measure‖ ≤ (∫ x, dist x y ∂τ.measure) * ‖f‖ := by
  have hsub : ∀ᵐ x ∂τ.measure, ‖dist x y * f x‖ ≤ dist x y * ‖f‖ := by
    filter_upwards [ae_norm_le_norm_top f] with x hx
    rw [norm_mul, Real.norm_of_nonneg dist_nonneg]
    exact mul_le_mul_of_nonneg_left hx dist_nonneg
  have hint_abs : Integrable (fun x ↦ ‖dist x y * f x‖) τ.measure :=
    ((hy.bdd_mul (Lp.memLp f).aestronglyMeasurable
      (ae_norm_le_norm_top f)).congr (ae_of_all _ fun x ↦ mul_comm _ _)).norm
  calc ‖∫ x, dist x y * f x ∂τ.measure‖
      ≤ ∫ x, ‖dist x y * f x‖ ∂τ.measure := norm_integral_le_integral_norm _
    _ ≤ ∫ x, dist x y * ‖f‖ ∂τ.measure :=
        integral_mono_ae hint_abs (hy.mul_const ‖f‖) hsub
    _ = (∫ x, dist x y ∂τ.measure) * ‖f‖ := integral_mul_const _ _

/-- When `dist ∈ L^1(μ ⊗ μ)`, the integral kernel operator `(I_τ f)(y) = ∫ x, dist x y * f x ∂μ`
defines a bounded linear operator `L^∞(μ) →L[ℝ] L^1(μ)`. -/
def integralOperatorLInftyToLOne (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure)) :
    Lp ℝ ⊤ τ.measure →L[ℝ] Lp ℝ 1 τ.measure :=
  let Tlin : Lp ℝ ⊤ τ.measure →ₗ[ℝ] Lp ℝ 1 τ.measure :=
    { toFun := fun f ↦ (memLp_one_integral_dist_mul τ hL1 f).toLp _
      map_add' := fun f g ↦ eq_toLp_of_coeFn_eq _ _ <| by
        filter_upwards [integral_dist_mul_add_ae τ hL1 f g,
          Lp.coeFn_add ((memLp_one_integral_dist_mul τ hL1 f).toLp _)
            ((memLp_one_integral_dist_mul τ hL1 g).toLp _),
          (memLp_one_integral_dist_mul τ hL1 f).coeFn_toLp,
          (memLp_one_integral_dist_mul τ hL1 g).coeFn_toLp] with y hy hadd hf hg
        rw [hy, hadd, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ eq_toLp_of_coeFn_eq _ _ <| by
        filter_upwards [integral_dist_mul_smul_ae τ c f,
          Lp.coeFn_smul c ((memLp_one_integral_dist_mul τ hL1 f).toLp _),
          (memLp_one_integral_dist_mul τ hL1 f).coeFn_toLp] with y hy hsmul hf
        rw [hy, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf] }
  LinearMap.mkContinuous Tlin
    (∫ p : τ × τ, dist p.1 p.2 ∂(τ.measure.prod τ.measure))
    (fun f ↦ by
      have hmem := memLp_one_integral_dist_mul τ hL1 f
      have hint1 : Integrable (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) τ.measure :=
        hmem.integrable le_rfl
      dsimp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp _ hmem, eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint1]
      have hle : (∫ y, ‖∫ x, dist x y * f x ∂τ.measure‖ ∂τ.measure) ≤
          (∫ p : τ × τ, dist p.1 p.2 ∂(τ.measure.prod τ.measure)) * ‖f‖ := by
        have hdom : Integrable (fun y : τ ↦ (∫ x, dist x y ∂τ.measure) * ‖f‖) τ.measure :=
          hL1.integral_prod_right.mul_const ‖f‖
        have hpt : ∀ᵐ y ∂τ.measure, ‖∫ x, dist x y * f x ∂τ.measure‖ ≤
            (∫ x, dist x y ∂τ.measure) * ‖f‖ := by
          filter_upwards [hL1.prod_left_ae] with y hy
          exact norm_integral_dist_mul_le_of_memLp_top τ f hy
        have hsymm : (∫ y, ∫ x, dist x y ∂τ.measure ∂τ.measure) =
            ∫ p : τ × τ, dist p.1 p.2 ∂(τ.measure.prod τ.measure) :=
          (integral_prod_symm _ hL1).symm
        calc (∫ y, ‖∫ x, dist x y * f x ∂τ.measure‖ ∂τ.measure)
            ≤ ∫ y, (∫ x, dist x y ∂τ.measure) * ‖f‖ ∂τ.measure :=
              integral_mono_ae hint1.norm hdom hpt
          _ = (∫ y, ∫ x, dist x y ∂τ.measure ∂τ.measure) * ‖f‖ := integral_mul_const _ _
          _ = (∫ p : τ × τ, dist p.1 p.2 ∂(τ.measure.prod τ.measure)) * ‖f‖ := by
              rw [hsymm]
      have hprod_nn : 0 ≤ (∫ p : τ × τ, dist p.1 p.2 ∂(τ.measure.prod τ.measure)) * ‖f‖ :=
        mul_nonneg (integral_nonneg fun _ ↦ dist_nonneg) (norm_nonneg f)
      rw [← ENNReal.toReal_ofReal hprod_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hle))

@[simp]
theorem integralOperatorLInftyToLOne_apply (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (f : Lp ℝ ⊤ τ.measure) :
    τ.integralOperatorLInftyToLOne hL1 f =
      (memLp_one_integral_dist_mul τ hL1 f).toLp
        (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) := by
  rfl

private lemma ae_norm_integral_dist_mul_le (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (hbdd : MemLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) ⊤ τ.measure)
    (f : Lp ℝ ⊤ τ.measure) :
    ∀ᵐ y ∂τ.measure, ‖∫ x, dist x y * f x ∂τ.measure‖ ≤
      ‖hbdd.toLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure)‖ * ‖f‖ := by
  let g0 : Lp ℝ ⊤ τ.measure := hbdd.toLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure)
  filter_upwards [hL1.prod_left_ae, hbdd.coeFn_toLp, ae_norm_le_norm_top g0]
    with y hy hy_eq hyC
  have hyC' : ∫ x, dist x y ∂τ.measure ≤ ‖g0‖ := by
    have hnn : 0 ≤ ∫ x, dist x y ∂τ.measure := integral_nonneg fun _ ↦ dist_nonneg
    have hy_eq' : (g0 : τ → ℝ) y = ∫ x, dist x y ∂τ.measure := hy_eq
    rw [hy_eq', Real.norm_of_nonneg hnn] at hyC
    exact hyC
  exact (norm_integral_dist_mul_le_of_memLp_top τ f hy).trans
    (mul_le_mul_of_nonneg_right hyC' (norm_nonneg f))

/-- When `dist ∈ L^1(μ ⊗ μ)`, `y ↦ ∫ x, dist x y ∂μ` is in `L^∞(μ)`, and `f ∈ L^∞(μ)`, the
integral `y ↦ ∫ x, dist x y * f x ∂μ` belongs to `L^∞(μ)`. -/
lemma memLp_top_integral_dist_mul (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (hbdd : MemLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) ⊤ τ.measure)
    (f : Lp ℝ ⊤ τ.measure) :
    MemLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) ⊤ τ.measure :=
  memLp_top_of_bound (memLp_one_integral_dist_mul τ hL1 f).aestronglyMeasurable _
    (ae_norm_integral_dist_mul_le τ hL1 hbdd f)

/-- When `dist ∈ L^1(μ ⊗ μ)` and `y ↦ ∫ x, dist x y ∂μ(x)` lies in `L^∞(μ)`, the integral kernel
operator `I_τ` defines a bounded linear operator `L^∞(μ) →L[ℝ] L^∞(μ)`. -/
def integralOperatorLInfty (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (hbdd : MemLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) ⊤ τ.measure) :
    Lp ℝ ⊤ τ.measure →L[ℝ] Lp ℝ ⊤ τ.measure :=
  let Tlin : Lp ℝ ⊤ τ.measure →ₗ[ℝ] Lp ℝ ⊤ τ.measure :=
    { toFun := fun f ↦ (memLp_top_integral_dist_mul τ hL1 hbdd f).toLp _
      map_add' := fun f g ↦ eq_toLp_of_coeFn_eq _ _ <| by
        filter_upwards [integral_dist_mul_add_ae τ hL1 f g,
          Lp.coeFn_add ((memLp_top_integral_dist_mul τ hL1 hbdd f).toLp _)
            ((memLp_top_integral_dist_mul τ hL1 hbdd g).toLp _),
          (memLp_top_integral_dist_mul τ hL1 hbdd f).coeFn_toLp,
          (memLp_top_integral_dist_mul τ hL1 hbdd g).coeFn_toLp] with y hy hadd hf hg
        rw [hy, hadd, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ eq_toLp_of_coeFn_eq _ _ <| by
        filter_upwards [integral_dist_mul_smul_ae τ c f,
          Lp.coeFn_smul c ((memLp_top_integral_dist_mul τ hL1 hbdd f).toLp _),
          (memLp_top_integral_dist_mul τ hL1 hbdd f).coeFn_toLp] with y hy hsmul hf
        rw [hy, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf] }
  LinearMap.mkContinuous Tlin
    ‖hbdd.toLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure)‖
    (fun f ↦ by
      have hmem := memLp_top_integral_dist_mul τ hL1 hbdd f
      dsimp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp _ hmem, eLpNorm_exponent_top hmem.aestronglyMeasurable]
      have hbound : eLpNormEssSup (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) τ.measure ≤
          ENNReal.ofReal
            (‖hbdd.toLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure)‖ * ‖f‖) :=
        eLpNormEssSup_le_of_ae_bound (ae_norm_integral_dist_mul_le τ hL1 hbdd f)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

@[simp]
theorem integralOperatorLInfty_apply (τ : MetricTriple.{u})
    (hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure))
    (hbdd : MemLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) ⊤ τ.measure)
    (f : Lp ℝ ⊤ τ.measure) :
    τ.integralOperatorLInfty hL1 hbdd f =
      (memLp_top_integral_dist_mul τ hL1 hbdd f).toLp
        (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) := by
  rfl

/-- On any metric triple of bounded diameter, `dist` belongs to `L^1(μ ⊗ μ)` and
`y ↦ ∫ x, dist x y ∂μ(x)` belongs to `L^∞(μ)`. -/
theorem memLp_top_integral_dist_of_bounded (τ : MetricTriple.{u}) {D : ℝ}
    (hD : ∀ x y : τ, dist x y ≤ D) :
    Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure) ∧
      MemLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) ⊤ τ.measure := by
  have hL1 : Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure) := by
    refine Integrable.of_bound (measurable_uncurry_dist τ).aestronglyMeasurable D
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hD p.1 p.2
  have hmeas : AEStronglyMeasurable (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) τ.measure :=
    hL1.integral_prod_right.aestronglyMeasurable
  refine ⟨hL1, memLp_top_of_bound hmeas D (ae_of_all _ fun y ↦ ?_)⟩
  have hy : Integrable (fun x : τ ↦ dist x y) τ.measure := by
    refine Integrable.of_bound (continuous_id.dist continuous_const).aestronglyMeasurable D
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hD x y
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)]
  calc ∫ x, dist x y ∂τ.measure
      ≤ ∫ _, D ∂τ.measure := integral_mono hy (integrable_const D) fun x ↦ hD x y
    _ = D := by simp

/-- On any compact metric triple, `dist` belongs to `L^1(μ ⊗ μ)` and `y ↦ ∫ x, dist x y ∂μ(x)`
belongs to `L^∞(μ)`. -/
theorem memLp_top_integral_dist_of_compact (τ : MetricTriple.{u}) [CompactSpace τ] :
    Integrable (Function.uncurry (dist : τ → τ → ℝ)) (τ.measure.prod τ.measure) ∧
      MemLp (fun y : τ ↦ ∫ x, dist x y ∂τ.measure) ⊤ τ.measure := by
  obtain ⟨p, _, hp⟩ := (isCompact_univ (X := τ × τ)).exists_isMaxOn
    (⟨(τ.nonempty.some, τ.nonempty.some), trivial⟩) continuous_dist.continuousOn
  exact memLp_top_integral_dist_of_bounded τ fun x y ↦ hp (Set.mem_univ (x, y))

end LInfty

/-! ### Integral operator on `L^2(μ)` for square-integrable metrics -/

section L2

private lemma inner_L2_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) : ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_L2_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_L2_eq_integral]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  ring

/-- The distance kernel `Function.uncurry dist` viewed as an element of `L^2(μ ⊗ μ)`. -/
@[expose] def kernelLp (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    Lp ℝ 2 (τ.measure.prod τ.measure) :=
  hL2.toLp (Function.uncurry dist)

/-- Unfolding identity for `kernelLp`. -/
theorem kernelLp_def (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    kernelLp τ hL2 = hL2.toLp (Function.uncurry dist) := by
  rfl

/-- The squared `L^2(μ ⊗ μ)` norm of `kernelLp` equals the double integral of `dist^2`. -/
theorem norm_sq_kernelLp (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    ‖kernelLp τ hL2‖ ^ 2 = ∫ p : τ × τ, (dist p.1 p.2) ^ 2 ∂(τ.measure.prod τ.measure) := by
  rw [kernelLp_def, norm_sq_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hL2.coeFn_toLp] with p hp
  rw [hp]
  rfl

private lemma integrable_sq_dist (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    Integrable (fun p : τ × τ ↦ (dist p.1 p.2) ^ 2) (τ.measure.prod τ.measure) :=
  (memLp_two_iff_integrable_sq (measurable_uncurry_dist τ).aestronglyMeasurable).mp hL2

private lemma integrable_prod_dist_mul_of_memLp_two (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : Lp ℝ 2 τ.measure) :
    Integrable (fun p : τ × τ ↦ dist p.1 p.2 * f p.1) (τ.measure.prod τ.measure) :=
  memLp_one_iff_integrable.mp (hL2.fun_mul ((Lp.memLp f).comp_fst τ.measure))

private lemma memLp_dist_slice (τ : MetricTriple.{u}) (y : τ)
    (hy : Integrable (fun x : τ ↦ (dist x y) ^ 2) τ.measure) :
    MemLp (fun x : τ ↦ dist x y) 2 τ.measure :=
  (memLp_two_iff_integrable_sq
    (continuous_id.dist continuous_const).aestronglyMeasurable).mpr hy

private lemma inner_dist_slice_toLp (τ : MetricTriple.{u}) (y : τ)
    (hy_mem : MemLp (fun x : τ ↦ dist x y) 2 τ.measure) (f : Lp ℝ 2 τ.measure) :
    ⟪hy_mem.toLp (fun x ↦ dist x y), f⟫_ℝ = ∫ x, dist x y * f x ∂τ.measure := by
  rw [inner_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hy_mem.coeFn_toLp] with x hx
  have hx' : (hy_mem.toLp (fun x' ↦ dist x' y) : τ → ℝ) x = dist x y := hx
  rw [hx']

private lemma norm_sq_dist_slice_toLp (τ : MetricTriple.{u}) (y : τ)
    (hy_mem : MemLp (fun x : τ ↦ dist x y) 2 τ.measure) :
    ‖hy_mem.toLp (fun x ↦ dist x y)‖ ^ 2 = ∫ x, (dist x y) ^ 2 ∂τ.measure := by
  rw [norm_sq_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hy_mem.coeFn_toLp] with x hx
  have hx' : (hy_mem.toLp (fun x' ↦ dist x' y) : τ → ℝ) x = dist x y := hx
  rw [hx']

private lemma sq_integral_dist_mul_le (τ : MetricTriple.{u}) (f : Lp ℝ 2 τ.measure) (y : τ)
    (hy : Integrable (fun x : τ ↦ (dist x y) ^ 2) τ.measure) :
    (∫ x, dist x y * f x ∂τ.measure) ^ 2 ≤ (∫ x, (dist x y) ^ 2 ∂τ.measure) * ‖f‖ ^ 2 := by
  have hy_mem := memLp_dist_slice τ y hy
  let ky : Lp ℝ 2 τ.measure := hy_mem.toLp (fun x ↦ dist x y)
  have hinner : ⟪ky, f⟫_ℝ = ∫ x, dist x y * f x ∂τ.measure :=
    inner_dist_slice_toLp τ y hy_mem f
  have hky_norm : ‖ky‖ ^ 2 = ∫ x, (dist x y) ^ 2 ∂τ.measure :=
    norm_sq_dist_slice_toLp τ y hy_mem
  have hcs : |∫ x, dist x y * f x ∂τ.measure| ≤ ‖ky‖ * ‖f‖ := by
    simpa only [hinner] using abs_real_inner_le_norm ky f
  calc (∫ x, dist x y * f x ∂τ.measure) ^ 2
      = |∫ x, dist x y * f x ∂τ.measure| ^ 2 := (sq_abs _).symm
    _ ≤ (‖ky‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = (∫ x, (dist x y) ^ 2 ∂τ.measure) * ‖f‖ ^ 2 := by rw [mul_pow, hky_norm]

/-- When `dist ∈ L^2(μ ⊗ μ)` and `f ∈ L^2(μ)`, the kernel integral `y ↦ ∫ x, dist x y * f x ∂μ`
belongs to `L^2(μ)`. -/
lemma memLp_two_integral_dist_mul (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : Lp ℝ 2 τ.measure) :
    MemLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) 2 τ.measure := by
  have hT_int : Integrable (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) τ.measure :=
    (integrable_prod_dist_mul_of_memLp_two τ hL2 f).integral_prod_right
  refine (memLp_two_iff_integrable_sq hT_int.aestronglyMeasurable).mpr ?_
  have hsq := integrable_sq_dist τ hL2
  have hdom : Integrable (fun y : τ ↦ (∫ x, (dist x y) ^ 2 ∂τ.measure) * ‖f‖ ^ 2) τ.measure :=
    hsq.integral_prod_right.mul_const (‖f‖ ^ 2)
  refine hdom.mono' (hT_int.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hsq.prod_left_ae] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_dist_mul_le τ f y hy

/-- The underlying `ℝ`-linear map of the `L^2(μ)` distance integral operator. -/
def integralOperatorLM (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    Lp ℝ 2 τ.measure →ₗ[ℝ] Lp ℝ 2 τ.measure where
  toFun f := (memLp_two_integral_dist_mul τ hL2 f).toLp _
  map_add' f g := eq_toLp_of_coeFn_eq _ _ <| by
    have hf_int := (integrable_prod_dist_mul_of_memLp_two τ hL2 f).prod_left_ae
    have hg_int := (integrable_prod_dist_mul_of_memLp_two τ hL2 g).prod_left_ae
    filter_upwards [hf_int, hg_int,
      Lp.coeFn_add ((memLp_two_integral_dist_mul τ hL2 f).toLp _)
        ((memLp_two_integral_dist_mul τ hL2 g).toLp _),
      (memLp_two_integral_dist_mul τ hL2 f).coeFn_toLp,
      (memLp_two_integral_dist_mul τ hL2 g).coeFn_toLp] with y hyf hyg hadd hf hg
    have hcongr : (fun x ↦ dist x y * (f + g) x) =ᵐ[τ.measure]
        (fun x ↦ dist x y * f x + dist x y * g x) := by
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, mul_add]
    rw [integral_congr_ae hcongr, integral_add hyf hyg, hadd, Pi.add_apply, hf, hg]
  map_smul' c f := eq_toLp_of_coeFn_eq _ _ <| by
    filter_upwards [Lp.coeFn_smul c ((memLp_two_integral_dist_mul τ hL2 f).toLp _),
      (memLp_two_integral_dist_mul τ hL2 f).coeFn_toLp] with y hsmul hf
    have hcongr : (fun x ↦ dist x y * (c • f) x) =ᵐ[τ.measure]
        (fun x ↦ c * (dist x y * f x)) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul, RingHom.id_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hf]

@[simp]
theorem integralOperatorLM_apply (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : Lp ℝ 2 τ.measure) :
    integralOperatorLM τ hL2 f =
      (memLp_two_integral_dist_mul τ hL2 f).toLp
        (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure) := by
  rfl

/-- Cauchy–Schwarz `L^2(μ)` norm bound `‖integralOperatorLM τ hL2 f‖ ≤ ‖kernelLp τ hL2‖ * ‖f‖`.
-/
lemma integralOperatorLM_norm_le (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : Lp ℝ 2 τ.measure) :
    ‖integralOperatorLM τ hL2 f‖ ≤ ‖kernelLp τ hL2‖ * ‖f‖ := by
  have hmem := memLp_two_integral_dist_mul τ hL2 f
  have hsq := integrable_sq_dist τ hL2
  have hdom : Integrable (fun y : τ ↦ (∫ x, (dist x y) ^ 2 ∂τ.measure) * ‖f‖ ^ 2) τ.measure :=
    hsq.integral_prod_right.mul_const (‖f‖ ^ 2)
  change ‖hmem.toLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure)‖ ≤ ‖kernelLp τ hL2‖ * ‖f‖
  have hsq_le : ‖hmem.toLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure)‖ ^ 2 ≤
      ‖kernelLp τ hL2‖ ^ 2 * ‖f‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral]
    have hcongr : (fun y : τ ↦ (hmem.toLp (fun y' : τ ↦ ∫ x, dist x y' * f x ∂τ.measure) y) ^ 2)
        =ᵐ[τ.measure] (fun y : τ ↦ (∫ x, dist x y * f x ∂τ.measure) ^ 2) := by
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
    rw [integral_congr_ae hcongr]
    have hpt : ∀ᵐ y ∂τ.measure,
        (∫ x, dist x y * f x ∂τ.measure) ^ 2 ≤ (∫ x, (dist x y) ^ 2 ∂τ.measure) * ‖f‖ ^ 2 := by
      filter_upwards [hsq.prod_left_ae] with y hy
      exact sq_integral_dist_mul_le τ f y hy
    calc (∫ y, (∫ x, dist x y * f x ∂τ.measure) ^ 2 ∂τ.measure)
        ≤ ∫ y, (∫ x, (dist x y) ^ 2 ∂τ.measure) * ‖f‖ ^ 2 ∂τ.measure :=
          integral_mono_ae ((memLp_two_iff_integrable_sq
            hmem.aestronglyMeasurable).mp hmem) hdom hpt
      _ = (∫ y, ∫ x, (dist x y) ^ 2 ∂τ.measure ∂τ.measure) * ‖f‖ ^ 2 :=
          integral_mul_const _ _
      _ = ‖kernelLp τ hL2‖ ^ 2 * ‖f‖ ^ 2 := by
          rw [← integral_prod_symm _ hsq, norm_sq_kernelLp τ hL2]
  calc ‖hmem.toLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure)‖
      = √(‖hmem.toLp (fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(‖kernelLp τ hL2‖ ^ 2 * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = ‖kernelLp τ hL2‖ * ‖f‖ := by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- When `dist ∈ L^2(μ ⊗ μ)`, the integral kernel operator `(I_τ f)(y) = ∫ x, dist x y * f x ∂μ`
defines a bounded linear operator `L^2(μ) →L[ℝ] L^2(μ)`. -/
def integralOperator (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    Lp ℝ 2 τ.measure →L[ℝ] Lp ℝ 2 τ.measure :=
  LinearMap.mkContinuous (integralOperatorLM τ hL2) ‖kernelLp τ hL2‖
    (integralOperatorLM_norm_le τ hL2)

@[simp]
theorem coe_integralOperator (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    (τ.integralOperator hL2 : Lp ℝ 2 τ.measure →ₗ[ℝ] Lp ℝ 2 τ.measure) =
      integralOperatorLM τ hL2 := by
  rfl

@[simp]
theorem integralOperator_apply (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : Lp ℝ 2 τ.measure) :
    τ.integralOperator hL2 f = integralOperatorLM τ hL2 f := by
  rfl

/-- Pointwise almost-everywhere representation `(I_τ f)(y) = ∫ x, dist x y * f x ∂μ` of the
`L^2(μ)` integral operator. -/
theorem integralOperator_ae_eq (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : Lp ℝ 2 τ.measure) :
    (τ.integralOperator hL2 f : τ → ℝ) =ᵐ[τ.measure]
      fun y : τ ↦ ∫ x, dist x y * f x ∂τ.measure :=
  (memLp_two_integral_dist_mul τ hL2 f).coeFn_toLp

/-- Operator norm bound `‖I_τ‖ ≤ ‖dist‖_{L^2(μ ⊗ μ)}`. -/
theorem norm_integralOperator_le (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    ‖τ.integralOperator hL2‖ ≤ ‖kernelLp τ hL2‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (integralOperatorLM_norm_le τ hL2)

private lemma integrable_prod_dist_mul_mul (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f g : Lp ℝ 2 τ.measure) :
    Integrable (fun p : τ × τ ↦ dist p.1 p.2 * f p.1 * g p.2) (τ.measure.prod τ.measure) := by
  have hmeas : AEStronglyMeasurable (fun p : τ × τ ↦ dist p.1 p.2 * f p.1 * g p.2)
      (τ.measure.prod τ.measure) :=
    ((measurable_uncurry_dist τ).aestronglyMeasurable.mul
      (Lp.memLp f).aestronglyMeasurable.comp_fst).mul
      (Lp.memLp g).aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [(integrable_prod_dist_mul_of_memLp_two τ hL2 f).prod_left_ae] with y hy
    exact hy.mul_const (g y)
  · have habs_f : MemLp (fun x : τ ↦ |f x|) 2 τ.measure := (Lp.memLp f).abs
    let abs_f : Lp ℝ 2 τ.measure := habs_f.toLp (fun x ↦ |f x|)
    have hIf : MemLp (fun y : τ ↦ ∫ x, dist x y * abs_f x ∂τ.measure) 2 τ.measure :=
      memLp_two_integral_dist_mul τ hL2 abs_f
    have hprod_mem : MemLp (fun y : τ ↦ (∫ x, dist x y * abs_f x ∂τ.measure) * |g y|) 1
        τ.measure :=
      hIf.fun_mul (Lp.memLp g).abs
    have hdom : Integrable (fun y : τ ↦ (∫ x, dist x y * abs_f x ∂τ.measure) * |g y|)
        τ.measure :=
      memLp_one_iff_integrable.mp hprod_mem
    have hmeas_int : AEStronglyMeasurable
        (fun y : τ ↦ ∫ x, ‖dist x y * f x * g y‖ ∂τ.measure) τ.measure := by
      have hae_eq : (fun y : τ ↦ (∫ x, dist x y * abs_f x ∂τ.measure) * |g y|) =ᵐ[τ.measure]
          (fun y : τ ↦ ∫ x, ‖dist x y * f x * g y‖ ∂τ.measure) := by
        filter_upwards [(integrable_prod_dist_mul_of_memLp_two τ hL2 abs_f).prod_left_ae] with y _
        have hcongr : (fun x : τ ↦ (dist x y * abs_f x) * |g y|) =ᵐ[τ.measure]
            (fun x : τ ↦ ‖dist x y * f x * g y‖) := by
          filter_upwards [habs_f.coeFn_toLp] with x hx
          have hx' : (abs_f : τ → ℝ) x = |f x| := hx
          rw [hx', norm_mul, norm_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_eq_abs,
            Real.norm_eq_abs]
        rw [← integral_mul_const, integral_congr_ae hcongr]
      exact hdom.aestronglyMeasurable.congr hae_eq
    refine hdom.mono' hmeas_int ?_
    filter_upwards [(integrable_prod_dist_mul_of_memLp_two τ hL2 abs_f).prod_left_ae] with y _
    have hcongr : (fun x : τ ↦ ‖dist x y * f x * g y‖) =ᵐ[τ.measure]
        (fun x : τ ↦ (dist x y * abs_f x) * |g y|) := by
      filter_upwards [habs_f.coeFn_toLp] with x hx
      have hx' : (abs_f : τ → ℝ) x = |f x| := hx
      rw [hx', norm_mul, norm_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_eq_abs,
        Real.norm_eq_abs]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), integral_congr_ae hcongr,
      integral_mul_const]

/-- The `L^2(μ)` integral operator `I_τ` is self-adjoint (symmetric). -/
theorem isSymmetric_integralOperator (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    (τ.integralOperator hL2 : Lp ℝ 2 τ.measure →ₗ[ℝ] Lp ℝ 2 τ.measure).IsSymmetric := by
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_L2_eq_integral, inner_L2_eq_integral]
  have hf_int := (integrable_prod_dist_mul_of_memLp_two τ hL2 f).prod_left_ae
  have hg_int := (integrable_prod_dist_mul_of_memLp_two τ hL2 g).prod_left_ae
  have h1 : (∫ y, (τ.integralOperator hL2 f) y * g y ∂τ.measure) =
      ∫ y, (∫ x, dist x y * f x ∂τ.measure) * g y ∂τ.measure := by
    refine integral_congr_ae ?_
    filter_upwards [τ.integralOperator_ae_eq hL2 f] with y hy
    rw [hy]
  have h2 : (∫ y, (∫ x, dist x y * f x ∂τ.measure) * g y ∂τ.measure) =
      ∫ y, ∫ x, dist x y * f x * g y ∂τ.measure ∂τ.measure := by
    refine integral_congr_ae ?_
    filter_upwards [hf_int] with y _
    exact (integral_mul_const (g y) (fun x ↦ dist x y * f x)).symm
  have h3 : (∫ y, ∫ x, dist x y * f x * g y ∂τ.measure ∂τ.measure) =
      ∫ p : τ × τ, dist p.1 p.2 * f p.1 * g p.2 ∂(τ.measure.prod τ.measure) :=
    (integral_prod_symm _ (integrable_prod_dist_mul_mul τ hL2 f g)).symm
  have hswap : (∫ p : τ × τ, dist p.1 p.2 * f p.1 * g p.2 ∂(τ.measure.prod τ.measure)) =
      ∫ p : τ × τ, dist p.1 p.2 * g p.1 * f p.2 ∂(τ.measure.prod τ.measure) := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [dist_comm p.2 p.1]
    ring
  have h4 : (∫ p : τ × τ, dist p.1 p.2 * g p.1 * f p.2 ∂(τ.measure.prod τ.measure)) =
      ∫ x, ∫ y, dist y x * g y * f x ∂τ.measure ∂τ.measure :=
    integral_prod_symm _ (integrable_prod_dist_mul_mul τ hL2 g f)
  have h5 : (∫ x, ∫ y, dist y x * g y * f x ∂τ.measure ∂τ.measure) =
      ∫ x, (∫ y, dist y x * g y ∂τ.measure) * f x ∂τ.measure := by
    refine integral_congr_ae ?_
    filter_upwards [hg_int] with x _
    exact integral_mul_const (f x) (fun y ↦ dist y x * g y)
  have h6 : (∫ x, (∫ y, dist y x * g y ∂τ.measure) * f x ∂τ.measure) =
      ∫ x, f x * (τ.integralOperator hL2 g) x ∂τ.measure := by
    refine integral_congr_ae ?_
    filter_upwards [τ.integralOperator_ae_eq hL2 g] with x hx
    rw [hx, mul_comm]
  exact h1.trans (h2.trans (h3.trans (hswap.trans (h4.trans (h5.trans h6)))))

/-- The Hilbert–Schmidt energy of `I_τ` relative to any Hilbert basis of `L^2(μ)` is finite and
equals `ENNReal.ofReal (‖kernelLp τ hL2‖ ^ 2)`. -/
@[simp]
theorem hilbertSchmidtEnergy_integralOperator {ι : Type*} (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (b : HilbertBasis ι ℝ (Lp ℝ 2 τ.measure)) :
    (τ.integralOperator hL2).hilbertSchmidtEnergy b = ENNReal.ofReal (‖kernelLp τ hL2‖ ^ 2) := by
  classical
  have hsq := integrable_sq_dist τ hL2
  have hslice : ∀ᵐ y ∂τ.measure, Integrable (fun x : τ ↦ (dist x y) ^ 2) τ.measure :=
    hsq.prod_left_ae
  have hcol : ∀ (u : Lp ℝ 2 τ.measure) (y : τ)
      (hy : Integrable (fun x : τ ↦ (dist x y) ^ 2) τ.measure),
      ⟪u, (memLp_dist_slice τ y hy).toLp (fun x ↦ dist x y)⟫_ℝ =
        ∫ x, dist x y * u x ∂τ.measure := by
    intro u y hy
    rw [real_inner_comm]
    exact inner_dist_slice_toLp τ y (memLp_dist_slice τ y hy) u
  -- Upper bound via Bessel's inequality on finite subsets.
  have hle : (τ.integralOperator hL2).hilbertSchmidtEnergy b ≤
      ENNReal.ofReal (‖kernelLp τ hL2‖ ^ 2) := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have hfin_eq : (∑ i ∈ F, ‖(τ.integralOperator hL2) (b i)‖ₑ ^ 2) =
        ENNReal.ofReal (∑ i ∈ F, ‖(τ.integralOperator hL2) (b i)‖ ^ 2) := by
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
    rw [hfin_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_fn : ∀ i : ι,
        Integrable (fun y ↦ (∫ x, dist x y * (b i) x ∂τ.measure) ^ 2) τ.measure := fun i ↦
      (memLp_two_iff_integrable_sq
        (memLp_two_integral_dist_mul τ hL2 (b i)).aestronglyMeasurable).mp
        (memLp_two_integral_dist_mul τ hL2 (b i))
    have hsum_int : (∑ i ∈ F, ‖(τ.integralOperator hL2) (b i)‖ ^ 2) =
        ∫ y, ∑ i ∈ F, (∫ x, dist x y * (b i) x ∂τ.measure) ^ 2 ∂τ.measure := by
      have hterm : ∀ i ∈ F, ‖(τ.integralOperator hL2) (b i)‖ ^ 2 =
          ∫ y, (∫ x, dist x y * (b i) x ∂τ.measure) ^ 2 ∂τ.measure := by
        intro i _
        rw [norm_sq_L2_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [τ.integralOperator_ae_eq hL2 (b i)] with y hy
        rw [hy]
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum F fun i _ ↦ hint_fn i]
    rw [hsum_int]
    have hpt : ∀ᵐ y ∂τ.measure,
        (∑ i ∈ F, (∫ x, dist x y * (b i) x ∂τ.measure) ^ 2) ≤ ∫ x, (dist x y) ^ 2 ∂τ.measure := by
      filter_upwards [hslice] with y hy
      have hy_mem := memLp_dist_slice τ y hy
      let ky : Lp ℝ 2 τ.measure := hy_mem.toLp (fun x ↦ dist x y)
      have hhas : HasSum (fun i : ι ↦ ⟪b i, ky⟫_ℝ ^ 2) (‖ky‖ ^ 2) := by
        have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr ky)
        simpa [b.repr_apply_apply, b.repr.norm_map, Real.norm_eq_abs, sq_abs] using h
      have hsub := sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) hhas
      rw [norm_sq_dist_slice_toLp τ y hy_mem] at hsub
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsub
      rw [hcol (b i) y hy]
    calc (∫ y, ∑ i ∈ F, (∫ x, dist x y * (b i) x ∂τ.measure) ^ 2 ∂τ.measure)
        ≤ ∫ y, ∫ x, (dist x y) ^ 2 ∂τ.measure ∂τ.measure :=
          integral_mono_ae (integrable_finsetSum F fun i _ ↦ hint_fn i)
            hsq.integral_prod_right hpt
      _ = ‖kernelLp τ hL2‖ ^ 2 := by rw [← integral_prod_symm _ hsq, norm_sq_kernelLp τ hL2]
  -- Lower bound via a countable dense family of kernel slices.
  have hge : ENNReal.ofReal (‖kernelLp τ hL2‖ ^ 2) ≤
      (τ.integralOperator hL2).hilbertSchmidtEnergy b := by
    obtain ⟨z₀, hz₀⟩ := hslice.exists
    have hne_τ : Nonempty τ := τ.nonempty
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense τ
    have hD_ne : D.Nonempty := hD_dense.nonempty
    have : Nonempty D := hD_ne.to_subtype
    have : Countable D := hD_count.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat D
    let c : ℕ → τ := fun n ↦ (f n).1
    have hc : DenseRange c := hD_dense.mono fun x hx ↦
      ⟨(hf ⟨x, hx⟩).choose, congrArg Subtype.val (hf ⟨x, hx⟩).choose_spec⟩
    have hcn_sq : ∀ n : ℕ, Integrable (fun x : τ ↦ (dist x (c n)) ^ 2) τ.measure := by
      intro n
      have hdom : Integrable (fun x : τ ↦ 2 * (dist x z₀) ^ 2 + 2 * (dist z₀ (c n)) ^ 2)
          τ.measure :=
        (hz₀.const_mul 2).add (integrable_const _)
      refine hdom.mono' ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable
        (ae_of_all τ.measure fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : dist x (c n) ≤ dist x z₀ + dist z₀ (c n) := dist_triangle x z₀ (c n)
      nlinarith [dist_nonneg (x := x) (y := c n), sq_nonneg (dist x z₀ - dist z₀ (c n))]
    let k_seq : ℕ → Lp ℝ 2 τ.measure := fun n ↦
      ((memLp_two_iff_integrable_sq
        (continuous_id.dist continuous_const).aestronglyMeasurable).mpr (hcn_sq n)).toLp
        (fun x ↦ dist x (c n))
    let S₀ : Set ι := ⋃ n : ℕ, {i : ι | ⟪b i, k_seq n⟫_ℝ ≠ 0}
    have hS₀_count : Countable S₀ := by
      refine (Set.countable_iUnion fun n ↦ ?_).to_subtype
      have hsum : Summable (fun i : ι ↦ ‖⟪b i, k_seq n⟫_ℝ‖ ^ 2) := by
        have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr (k_seq n))
        exact (by simpa [b.repr_apply_apply] using h :
          HasSum (fun i : ι ↦ ‖⟪b i, k_seq n⟫_ℝ‖ ^ 2) (‖b.repr (k_seq n)‖ ^ 2)).summable
      have hsupp : {i : ι | ⟪b i, k_seq n⟫_ℝ ≠ 0} =
          Function.support (fun i : ι ↦ ‖⟪b i, k_seq n⟫_ℝ‖ ^ 2) := by
        ext i
        simp
      rw [hsupp]
      exact hsum.countable_support
    have hvanish : ∀ (i : ι) (_ : i ∉ S₀) (y : τ)
        (hy : Integrable (fun x : τ ↦ (dist x y) ^ 2) τ.measure),
        ∫ x, dist x y * (b i) x ∂τ.measure = 0 := by
      intro i hiS y hy
      have hi_seq : ∀ n : ℕ, ∫ x, dist x (c n) * (b i) x ∂τ.measure = 0 := by
        intro n
        have hnot : i ∉ {j : ι | ⟪b j, k_seq n⟫_ℝ ≠ 0} :=
          fun hmem ↦ hiS (Set.mem_iUnion.mpr ⟨n, hmem⟩)
        simp only [Set.mem_ofPred_eq, not_not] at hnot
        rw [← hcol (b i) (c n) (hcn_sq n)]
        exact hnot
      choose u hu using fun m : ℕ ↦
        Metric.denseRange_iff.mp hc y (1 / ((m : ℝ) + 1)) (by positivity)
      have hu_tendsto : Tendsto (fun m : ℕ ↦ c (u m)) atTop (𝓝 y) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [dist_comm]
        have hle_m : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        exact (hu m).trans_le (hle_m.trans hN.le)
      have hdom_sq : Integrable (fun x : τ ↦ (dist x y + 1) ^ 2) τ.measure := by
        have hdom2 : Integrable (fun x : τ ↦ 2 * (dist x y) ^ 2 + 2) τ.measure :=
          (hy.const_mul 2).add (integrable_const 2)
        refine hdom2.mono'
          (((continuous_id.dist continuous_const).add continuous_const).pow 2).aestronglyMeasurable
          (ae_of_all τ.measure fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (dist x y - 1)]
      have hdom_mem : MemLp (fun x : τ ↦ dist x y + 1) 2 τ.measure :=
        (memLp_two_iff_integrable_sq
          ((continuous_id.dist continuous_const).add continuous_const).aestronglyMeasurable).mpr
          hdom_sq
      have hdom_int : Integrable (fun x : τ ↦ (dist x y + 1) * |(b i) x|) τ.measure :=
        memLp_one_iff_integrable.mp (hdom_mem.fun_mul (Lp.memLp (b i)).abs)
      have htend : Tendsto (fun m : ℕ ↦ ∫ x, dist x (c (u m)) * (b i) x ∂τ.measure)
          atTop (𝓝 (∫ x, dist x y * (b i) x ∂τ.measure)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ (dist x y + 1) * |(b i) x|) ?_ hdom_int ?_ ?_
        · intro m
          exact ((continuous_id.dist continuous_const).aestronglyMeasurable.mul
            (Lp.memLp (b i)).aestronglyMeasurable)
        · intro m
          refine ae_of_all τ.measure fun x ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_eq_abs]
          have htri : dist x (c (u m)) ≤ dist x y + dist y (c (u m)) :=
            dist_triangle x y (c (u m))
          have hle1 : dist y (c (u m)) ≤ 1 := by
            have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            exact (hu m).le.trans h1
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        · refine ae_of_all τ.measure fun x ↦ ?_
          have hcont : Continuous (fun z : τ ↦ dist x z * (b i) x) :=
            (continuous_const.dist continuous_id).mul continuous_const
          exact (hcont.tendsto y).comp hu_tendsto
      have hzero : (fun m : ℕ ↦ ∫ x, dist x (c (u m)) * (b i) x ∂τ.measure) =
          fun _ ↦ (0 : ℝ) := funext fun m ↦ hi_seq (u m)
      rw [hzero] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hlhs : ENNReal.ofReal (‖kernelLp τ hL2‖ ^ 2) =
        ∫⁻ y, ENNReal.ofReal (∫ x, (dist x y) ^ 2 ∂τ.measure) ∂τ.measure := by
      rw [norm_sq_kernelLp τ hL2, integral_prod_symm _ hsq,
        ofReal_integral_eq_lintegral_ofReal hsq.integral_prod_right
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    have hrhs : (∑' i : S₀, ‖(τ.integralOperator hL2) (b i.1)‖ₑ ^ 2) =
        ∫⁻ y, ∑' i : S₀, ENNReal.ofReal ((∫ x, dist x y * (b i.1) x ∂τ.measure) ^ 2)
          ∂τ.measure := by
      have hterm : ∀ i : S₀, ‖(τ.integralOperator hL2) (b i.1)‖ₑ ^ 2 =
          ∫⁻ y, ENNReal.ofReal ((∫ x, dist x y * (b i.1) x ∂τ.measure) ^ 2) ∂τ.measure := by
        intro i
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_L2_eq_integral]
        have hcongr : (fun y : τ ↦ ((τ.integralOperator hL2) (b i.1) y) ^ 2) =ᵐ[τ.measure]
            (fun y : τ ↦ (∫ x, dist x y * (b i.1) x ∂τ.measure) ^ 2) := by
          filter_upwards [τ.integralOperator_ae_eq hL2 (b i.1)] with y hy
          rw [hy]
        have hmem_i := memLp_two_integral_dist_mul τ hL2 (b i.1)
        rw [integral_congr_ae hcongr, ofReal_integral_eq_lintegral_ofReal
          ((memLp_two_iff_integrable_sq hmem_i.aestronglyMeasurable).mp hmem_i)
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
      simp_rw [hterm]
      refine (lintegral_tsum fun i ↦ ?_).symm
      exact ((memLp_two_integral_dist_mul τ hL2 (b i.1)).aestronglyMeasurable.pow
        2).aemeasurable.ennreal_ofReal
    have htsum_eq : ENNReal.ofReal (‖kernelLp τ hL2‖ ^ 2) =
        ∑' i : S₀, ‖(τ.integralOperator hL2) (b i.1)‖ₑ ^ 2 := by
      rw [hlhs, hrhs]
      refine lintegral_congr_ae ?_
      filter_upwards [hslice] with y hy
      have hy_mem := memLp_dist_slice τ y hy
      let ky : Lp ℝ 2 τ.measure := hy_mem.toLp (fun x ↦ dist x y)
      have hreal : HasSum (fun i : ι ↦ (∫ x, dist x y * (b i) x ∂τ.measure) ^ 2)
          (∫ x, (dist x y) ^ 2 ∂τ.measure) := by
        have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr ky)
        have hnorm_repr : ‖b.repr ky‖ ^ (2 : ℝ≥0∞).toReal = ‖ky‖ ^ 2 := by
          rw [b.repr.norm_map, ENNReal.toReal_ofNat]
          norm_cast
        rw [hnorm_repr, norm_sq_dist_slice_toLp τ y hy_mem] at h
        refine h.congr_fun fun i ↦ ?_
        rw [b.repr_apply_apply, hcol (b i) y hy, Real.norm_eq_abs, ENNReal.toReal_ofNat]
        norm_cast
        exact (sq_abs _).symm
      have htsum_enn : ENNReal.ofReal (∫ x, (dist x y) ^ 2 ∂τ.measure) =
          ∑' i : ι, ENNReal.ofReal ((∫ x, dist x y * (b i) x ∂τ.measure) ^ 2) := by
        rw [← hreal.tsum_eq]
        exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hreal.summable
      rw [htsum_enn]
      refine (tsum_subtype_eq_of_support_subset ?_).symm
      intro i hi
      by_contra hiS
      simp [hvanish i hiS y hy] at hi
    rw [htsum_eq, ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have himg : (∑ x ∈ F, ‖(τ.integralOperator hL2) (b x.1)‖ₑ ^ 2) =
        ∑ i ∈ F.image Subtype.val, ‖(τ.integralOperator hL2) (b i)‖ₑ ^ 2 := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact Subtype.coe_injective h
    exact himg.trans_le (sum_le_tsum _)
  exact le_antisymm hle hge

/-- The Hilbert–Schmidt norm of `I_τ` equals `‖kernelLp τ hL2‖` (the `L^2(μ ⊗ μ)` norm of
`dist`). -/
@[simp]
theorem hilbertSchmidtNorm_integralOperator (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    (τ.integralOperator hL2).hilbertSchmidtNorm = ‖kernelLp τ hL2‖ := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 τ.measure)
  rw [(τ.integralOperator hL2).hilbertSchmidtNorm_eq_sqrt b,
    hilbertSchmidtEnergy_integralOperator τ hL2 b,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- When `dist ∈ L^2(μ ⊗ μ)`, the integral operator `I_τ` on `L^2(μ)` is compact. -/
theorem isCompactOperator_integralOperator (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    IsCompactOperator (τ.integralOperator hL2) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 τ.measure)
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  rw [hilbertSchmidtEnergy_integralOperator τ hL2 b]
  exact ENNReal.ofReal_ne_top

/-- **Spectral decomposition of the distance integral operator**: when `dist ∈ L^2(μ ⊗ μ)`, there
exists an orthonormal basis `b : HilbertBasis s ℝ (L^2(μ))` consisting of eigenvectors of `I_τ`
with real eigenvalues `ν : s → ℝ` satisfying `Summable (fun m ↦ ν m ^ 2)`. -/
theorem exists_hilbertBasis_integralOperator (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    ∃ (s : Set (Lp ℝ 2 τ.measure)) (b : HilbertBasis s ℝ (Lp ℝ 2 τ.measure)) (ν : s → ℝ),
      ⇑b = ((↑) : s → Lp ℝ 2 τ.measure) ∧
      (∀ m : s, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
        ν m • (m : Lp ℝ 2 τ.measure)) ∧
      Summable (fun m : s ↦ ν m ^ 2) := by
  obtain ⟨s, b, ν, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (τ.isCompactOperator_integralOperator hL2) (τ.isSymmetric_integralOperator hL2)
  have hev' : ∀ m : s, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
      ν m • (m : Lp ℝ 2 τ.measure) := fun m ↦
    Module.End.mem_eigenspace_iff.mp (hev m).1
  have hsum : Summable (fun m : s ↦ ν m ^ 2) := by
    have hE := τ.hilbertSchmidtEnergy_integralOperator hL2 b
    have hne : (τ.integralOperator hL2).hilbertSchmidtEnergy b ≠ ∞ := by
      rw [hE]
      exact ENNReal.ofReal_ne_top
    have hs := ((τ.integralOperator hL2).hilbertSchmidtEnergy_ne_top_iff_summable b).mp hne
    refine hs.congr fun m ↦ ?_
    have hbi : ‖b m‖ = 1 := b.orthonormal.1 m
    have hb' : b m = (m : Lp ℝ 2 τ.measure) := congrFun hb m
    rw [hb'] at hbi ⊢
    rw [hev' m, norm_smul, Real.norm_eq_abs, hbi, mul_one, sq_abs]
  exact ⟨s, b, ν, hb, hev', hsum⟩

end L2

end PaperLib.MeasureTheory.MetricTriple
