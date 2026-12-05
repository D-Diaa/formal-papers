module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Orbit.Continuity
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Killed Jump Semigroups and Self-Adjoint Semigroup Quadratic Forms

Constructs the self-adjoint `L²(D)` contraction semigroup `killedSemigroup` associated with any
pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel`, and develops the spectral-theorem-free
theory of the quadratic form `semigroupForm` and bilinear form `semigroupFormBilin` of a
self-adjoint contraction semigroup, including convexity of `s ↦ ⟪S(s) u, u⟫`, antitonicity of the
difference-quotient approximations `semigroupFormApprox`, lower semicontinuity (closedness),
generator identification on the generator domain, and the square-root triangle inequality.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Distributions

namespace ProbabilityTheory

/-! ### 1. Pointwise and `L²(D)` Kernel Operators for Symmetric Sub-Markov Densities -/

section KernelOperator

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ → EuclideanSpace ℝ (Fin d) →
  EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise kernel operator `(P_t^D f)(x) = ∫ y in D, p t x y * f y` for `t > 0`, and the
indicator restriction `D.indicator f` at `t ≤ 0`. -/
noncomputable def kernelOp (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∫ y in D, p t x y * f y else D.indicator f x

lemma kernelOp_of_pos {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelOp p D t f x = ∫ y in D, p t x y * f y := by
  simp [kernelOp, ht]

lemma kernelOp_of_nonpos {t : ℝ} (ht : t ≤ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelOp p D t f x = D.indicator f x := by
  simp [kernelOp, not_lt.mpr ht]

/-- Operator-valued scalar multiplication kernel `y ↦ p t x y • id` for
`TauCeti.integralOperatorLp`. -/
noncomputable def scalarKernelCLM (p : ℝ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ →L[ℝ] ℝ :=
  p t x y • ContinuousLinearMap.id ℝ ℝ

private lemma enorm_scalarKernelCLM (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖scalarKernelCLM p t x y‖ₑ = ENNReal.ofReal (p t x y) := by
  have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ₑ = 1 := by
    rw [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one]
  rw [scalarKernelCLM, eNorm_smul, hid, mul_one, Real.eNorm_eq_ofReal (hp.nonneg ht x y)]

lemma aestronglyMeasurable_scalarKernelCLM (hp : IsSymmetricSubMarkovDensity D p volume)
    (t : ℝ) :
    AEStronglyMeasurable (Function.uncurry (scalarKernelCLM p t))
      ((volume.restrict D).prod (volume.restrict D)) := by
  have hmeas_p : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2) :=
    hp.measurable.comp (measurable_const.prodMk measurable_id)
  have hcont : Continuous (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) :=
    continuous_id.smul continuous_const
  exact (hcont.measurable.comp hmeas_p).aestronglyMeasurable

lemma row_enorm_le_one (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ‖scalarKernelCLM p t x y‖ₑ ∂(volume.restrict D) ≤ (1 : ℝ≥0) := by
  simp_rw [enorm_scalarKernelCLM hp ht]
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht x)
    (ae_of_all _ fun y ↦ hp.nonneg ht x y)]
  exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht x)

lemma col_enorm_le_one (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ‖scalarKernelCLM p t x y‖ₑ ∂(volume.restrict D) ≤ (1 : ℝ≥0) := by
  have hsymm : (fun x ↦ ‖scalarKernelCLM p t x y‖ₑ) = fun x ↦ ‖scalarKernelCLM p t y x‖ₑ := by
    ext x
    rw [enorm_scalarKernelCLM hp ht, enorm_scalarKernelCLM hp ht, hp.symm ht x y]
  rw [hsymm]
  exact row_enorm_le_one hp ht y

/-- Bounded contraction operator on `L²(D)` induced by a symmetric sub-Markov transition density
`p` at nonnegative time `t : ℝ≥0`. -/
noncomputable def kernelCLM (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  if ht : 0 < (t : ℝ) then
    TauCeti.integralOperatorLp (scalarKernelCLM p t) 2
      (aestronglyMeasurable_scalarKernelCLM hp t)
      (ae_of_all _ (row_enorm_le_one hp ht))
      (ae_of_all _ (col_enorm_le_one hp ht))
  else
    ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict D))

@[simp] lemma kernelCLM_zero (hp : IsSymmetricSubMarkovDensity D p volume) :
    kernelCLM hp 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict D)) := by
  simp [kernelCLM]

lemma norm_kernelCLM_le_one (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ≥0) :
    ‖kernelCLM hp t‖ ≤ 1 := by
  by_cases ht : 0 < (t : ℝ)
  · simp only [kernelCLM, ht, ↓reduceDIte]
    simpa using TauCeti.norm_integralOperatorLp_le_max
      (K := scalarKernelCLM p t) (p := 2)
      (hK := aestronglyMeasurable_scalarKernelCLM hp t)
      (hA := ae_of_all _ (row_enorm_le_one hp ht))
      (hB := ae_of_all _ (col_enorm_le_one hp ht))
  · simp only [kernelCLM, ht, ↓reduceDIte]
    exact ContinuousLinearMap.norm_id_le

lemma coeFn_kernelCLM (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 2 (volume.restrict D)) :
    (kernelCLM hp t f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun x ↦ ∫ y in D, p t x y * f y := by
  simp only [kernelCLM, ht, ↓reduceDIte]
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (K := scalarKernelCLM p t) (p := 2)
    (hK := aestronglyMeasurable_scalarKernelCLM hp t)
    (hA := ae_of_all _ (row_enorm_le_one hp ht))
    (hB := ae_of_all _ (col_enorm_le_one hp ht)) f] with x hx
  simpa [scalarKernelCLM, smul_eq_mul] using hx

lemma ae_integrable_kernel_mul (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    ∀ᵐ x ∂(volume.restrict D), IntegrableOn (fun y ↦ p t x y * f y) D volume := by
  filter_upwards [TauCeti.ae_integrable_apply_of_memLp
    (aestronglyMeasurable_scalarKernelCLM hp t) hf one_le_two
    (ae_of_all _ (row_enorm_le_one hp ht))
    (ae_of_all _ (col_enorm_le_one hp ht))] with x hx
  simpa [IntegrableOn, scalarKernelCLM, smul_eq_mul] using hx

lemma integrable_prod_kernel_mul (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 (volume.restrict D)) (hv : MemLp v 2 (volume.restrict D)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * u q.2 * v q.1)
      ((volume.restrict D).prod (volume.restrict D)) := by
  simpa [scalarKernelCLM, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, mul_comm,
    mul_left_comm, mul_assoc] using
    TauCeti.integrable_inner_apply_kernel (aestronglyMeasurable_scalarKernelCLM hp t)
      (ae_of_all _ (row_enorm_le_one hp ht))
      (ae_of_all _ (col_enorm_le_one hp ht)) hu hv

lemma inner_kernelCLM_eq_integral (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ≥0}
    (ht : 0 < (t : ℝ)) (u v : Lp ℝ 2 (volume.restrict D)) :
    ⟪kernelCLM hp t u, v⟫_ℝ =
      ∫ x in D, (∫ y in D, p t x y * u y) * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelCLM hp ht u] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

lemma inner_kernelCLM_comm (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ≥0)
    (u v : Lp ℝ 2 (volume.restrict D)) :
    ⟪kernelCLM hp t u, v⟫_ℝ = ⟪u, kernelCLM hp t v⟫_ℝ := by
  by_cases ht : 0 < (t : ℝ)
  · rw [inner_kernelCLM_eq_integral hp ht u v, real_inner_comm (kernelCLM hp t v) u,
      inner_kernelCLM_eq_integral hp ht v u]
    have hint := integrable_prod_kernel_mul hp ht (Lp.memLp u) (Lp.memLp v)
    have h1 : (∫ x in D, (∫ y in D, p t x y * u y) * v x) =
        ∫ q, p t q.1 q.2 * u q.2 * v q.1 ∂((volume.restrict D).prod (volume.restrict D)) := by
      rw [integral_prod _ hint]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
    have h2 : (∫ x in D, (∫ y in D, p t x y * v y) * u x) =
        ∫ q, p t q.1 q.2 * u q.2 * v q.1 ∂((volume.restrict D).prod (volume.restrict D)) := by
      have hint' : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p t q.1 q.2 * v q.2 * u q.1)
          ((volume.restrict D).prod (volume.restrict D)) :=
        integrable_prod_kernel_mul hp ht (Lp.memLp v) (Lp.memLp u)
      have hint_u : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p t q.1 q.2 * u q.2 * v q.1)
          ((volume.restrict D).prod (volume.restrict D)) :=
        integrable_prod_kernel_mul hp ht (Lp.memLp u) (Lp.memLp v)
      calc (∫ x in D, (∫ y in D, p t x y * v y) * u x)
          = ∫ x in D, ∫ y in D, p t x y * v y * u x :=
              integral_congr_ae (ae_of_all _ fun x ↦ (integral_mul_const _ _).symm)
        _ = ∫ y in D, ∫ x in D, p t x y * v y * u x :=
              integral_integral_swap hint'
        _ = ∫ y in D, ∫ x in D, p t y x * u x * v y :=
              integral_congr_ae (ae_of_all _ fun y ↦
                integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht x y]; ring))
        _ = ∫ q, p t q.1 q.2 * u q.2 * v q.1 ∂((volume.restrict D).prod (volume.restrict D)) :=
              (integral_prod _ hint_u).symm
    rw [h1, h2]
  · simp [kernelCLM, ht]

lemma kernelCLM_add (hp : IsSymmetricSubMarkovDensity D p volume) (s t : ℝ≥0) :
    kernelCLM hp (s + t) = (kernelCLM hp s).comp (kernelCLM hp t) := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg s) with hs0 | hs
  · have hs' : s = 0 := NNReal.coe_eq_zero.mp hs0.symm
    subst hs'; simp [kernelCLM_zero]
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht
  · have ht' : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    subst ht'; simp [kernelCLM_zero]
  have hst : 0 < ((s + t : ℝ≥0) : ℝ) := by exact_mod_cast add_pos hs ht
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_kernelCLM hp hst f,
    coeFn_kernelCLM hp hs (kernelCLM hp t f),
    ae_integrable_kernel_mul hp hs (Lp.memLp (kernelCLM hp t f))] with x hst_x hs_x hxs_int
  rw [hst_x, ContinuousLinearMap.comp_apply, hs_x]
  have heq_inner : ∫ z in D, p s x z * (kernelCLM hp t f) z =
      ∫ z in D, p s x z * ∫ y in D, p t z y * f y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kernelCLM hp ht f] with z hz
    rw [hz]
  rw [heq_inner]
  have hps_meas : AEStronglyMeasurable (fun z ↦ p s x z) (volume.restrict D) :=
    (hp.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hps_memLp : MemLp (fun z ↦ p s x z) 2 (volume.restrict D) := by
    rw [memLp_two_iff_integrable_sq hps_meas]
    have hmul := hp.integrableOn_mul hs hs x x
    refine hmul.congr_fun (fun z _ ↦ ?_) hp.measurableSet
    dsimp only
    rw [hp.symm hs z x, sq]
  have hprod_int : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p s x q.1 * (p t q.1 q.2 * f q.2))
      ((volume.restrict D).prod (volume.restrict D)) := by
    have h := integrable_prod_kernel_mul hp ht (Lp.memLp f) hps_memLp
    exact h.congr (ae_of_all _ fun q ↦ by ring)
  rw [show (∫ z in D, p s x z * ∫ y in D, p t z y * f y) =
      ∫ z in D, ∫ y in D, p s x z * (p t z y * f y) from
        integral_congr_ae (ae_of_all _ fun z ↦ (integral_const_mul _ _).symm),
    integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hck := hp.chapmanKolmogorov hs ht x y
  rw [NNReal.coe_add, hck, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  ring

/-- Pointwise nonnegativity preservation of `kernelCLM`. -/
lemma kernelCLM_nonneg_ae (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ≥0)
    {f : Lp ℝ 2 (volume.restrict D)}
    (hf : 0 ≤ᵐ[volume.restrict D] (f : EuclideanSpace ℝ (Fin d) → ℝ)) :
    0 ≤ᵐ[volume.restrict D] (kernelCLM hp t f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  by_cases ht : 0 < (t : ℝ)
  · filter_upwards [coeFn_kernelCLM hp ht f] with x hx
    rw [hx]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf] with y hy
    exact mul_nonneg (hp.nonneg ht x y) hy
  · simp only [kernelCLM, ht, ↓reduceDIte, ContinuousLinearMap.id_apply]
    exact hf

/-- Pointwise monotonicity of `kernelCLM`. -/
lemma kernelCLM_mono_ae (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ≥0)
    {f g : Lp ℝ 2 (volume.restrict D)}
    (hfg : (f : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume.restrict D] g) :
    (kernelCLM hp t f : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume.restrict D] kernelCLM hp t g := by
  have hdiff : 0 ≤ᵐ[volume.restrict D] ((g - f : Lp ℝ 2 (volume.restrict D)) :
      EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [Lp.coeFn_sub g f, hfg] with x hx hle
    rw [hx, Pi.sub_apply]
    exact sub_nonneg.mpr hle
  filter_upwards [kernelCLM_nonneg_ae hp t hdiff,
    Lp.coeFn_sub (kernelCLM hp t g) (kernelCLM hp t f)] with x h0 hsub
  rw [map_sub] at h0
  rw [hsub, Pi.sub_apply] at h0
  exact sub_nonneg.mp h0

/-- Sub-Markov constant domination for `kernelCLM`. -/
lemma kernelCLM_le_const_ae (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ≥0)
    {f : Lp ℝ 2 (volume.restrict D)} {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ᵐ y ∂(volume.restrict D), f y ≤ c) :
    ∀ᵐ x ∂(volume.restrict D), kernelCLM hp t f x ≤ c := by
  by_cases ht : 0 < (t : ℝ)
  · filter_upwards [coeFn_kernelCLM hp ht f,
      ae_integrable_kernel_mul hp ht (Lp.memLp f)] with x hx hint
    rw [hx]
    have hle : ∫ y in D, p t x y * f y ≤ ∫ y in D, p t x y * c := by
      refine integral_mono_ae hint ((hp.integrableOn ht x).mul_const c) ?_
      filter_upwards [hfc] with y hy
      exact mul_le_mul_of_nonneg_left hy (hp.nonneg ht x y)
    rw [integral_mul_const] at hle
    exact hle.trans (mul_le_of_le_one_left hc (hp.survivalProb_le_one ht x))
  · simp only [kernelCLM, ht, ↓reduceDIte, ContinuousLinearMap.id_apply]
    exact hfc

/-- Pointwise continuity of `x ↦ ∫ y in D, p t x y * f y` on an open set `D` for `t > 0` and
`f ∈ L²(D)`, proved via Chapman–Kolmogorov `‖p(t, x', ·) - p(t, x, ·)‖₂² = p(2t, x', x') -
2 p(2t, x', x) + p(2t, x, x)`. -/
theorem continuousOn_kernelOp_of_memLp
    (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p (2 * t) q.1 q.2) (D ×ˢ D))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) :
    ContinuousOn (fun x ↦ ∫ y in D, p t x y * f y) D := by
  have hmem_p : ∀ x ∈ D, MemLp (fun y ↦ p t x y) 2 (volume.restrict D) := fun x _ ↦ by
    have hm : AEStronglyMeasurable (fun y ↦ p t x y) (volume.restrict D) :=
      (hp.measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine (hp.integrableOn_mul ht ht x x).congr_fun (fun y _ ↦ ?_) hp.measurableSet
    dsimp only
    rw [hp.symm ht y x, sq]
  have hsq_diff : ∀ x ∈ D, ∀ x' ∈ D,
      ∫ y in D, (p t x' y - p t x y) ^ 2 =
        p (2 * t) x' x' - 2 * p (2 * t) x' x + p (2 * t) x x := fun x _ x' _ ↦ by
    have h1 : IntegrableOn (fun y ↦ p t x' y * p t x' y) D volume :=
      (hp.integrableOn_mul ht ht x' x').congr_fun
        (fun y _ ↦ by dsimp only; rw [hp.symm ht y x']) hp.measurableSet
    have h2 : IntegrableOn (fun y ↦ p t x' y * p t x y) D volume :=
      (hp.integrableOn_mul ht ht x' x).congr_fun
        (fun y _ ↦ by dsimp only; rw [hp.symm ht y x]) hp.measurableSet
    have h3 : IntegrableOn (fun y ↦ p t x y * p t x y) D volume :=
      (hp.integrableOn_mul ht ht x x).congr_fun
        (fun y _ ↦ by dsimp only; rw [hp.symm ht y x]) hp.measurableSet
    have h12 : IntegrableOn (fun y ↦ p t x' y * p t x' y - 2 * (p t x' y * p t x y)) D volume :=
      h1.sub (h2.const_mul 2)
    have hexp : (fun y ↦ (p t x' y - p t x y) ^ 2) =
        fun y ↦ (p t x' y * p t x' y - 2 * (p t x' y * p t x y)) + p t x y * p t x y := by
      ext y; ring
    rw [hexp, integral_add h12 h3, integral_sub h1 (h2.const_mul 2), integral_const_mul]
    have hck1 := hp.chapmanKolmogorov ht ht x' x'
    have hck2 := hp.chapmanKolmogorov ht ht x' x
    have hck3 := hp.chapmanKolmogorov ht ht x x
    rw [← two_mul] at hck1 hck2 hck3
    have hi1 : ∫ y in D, p t x' y * p t x' y = p (2 * t) x' x' := by
      rw [hck1]; exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hp.symm ht y x'])
    have hi2 : ∫ y in D, p t x' y * p t x y = p (2 * t) x' x := by
      rw [hck2]; exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hp.symm ht y x])
    have hi3 : ∫ y in D, p t x y * p t x y = p (2 * t) x x := by
      rw [hck3]; exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hp.symm ht y x])
    rw [hi1, hi2, hi3]
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hnormf : 0 ≤ ‖hf.toLp f‖ := norm_nonneg _
  have hphi_cont : ContinuousWithinAt
      (fun x' ↦ p (2 * t) x' x' - 2 * p (2 * t) x' x + p (2 * t) x x) D x := by
    have hc1 : ContinuousWithinAt (fun x' ↦ p (2 * t) x' x') D x :=
      ContinuousWithinAt.comp (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p (2 * t) q.1 q.2) (f := fun x' ↦ (x', x'))
        (hcont (x, x) ⟨hx, hx⟩)
        (continuous_id.prodMk continuous_id).continuousWithinAt
        (fun _ hy ↦ ⟨hy, hy⟩)
    have hc2 : ContinuousWithinAt (fun x' ↦ p (2 * t) x' x) D x :=
      ContinuousWithinAt.comp (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p (2 * t) q.1 q.2) (f := fun x' ↦ (x', x))
        (hcont (x, x) ⟨hx, hx⟩)
        (continuous_id.prodMk continuous_const).continuousWithinAt
        (fun _ hy ↦ ⟨hy, hx⟩)
    exact (hc1.sub (hc2.const_mul 2)).add continuousWithinAt_const
  have hphi_zero : p (2 * t) x x - 2 * p (2 * t) x x + p (2 * t) x x = 0 := by ring
  have hη : 0 < (ε / (‖hf.toLp f‖ + 1)) ^ 2 := by positivity
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp hphi_cont _ hη
  refine ⟨δ, hδ, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hint_x' : IntegrableOn (fun y ↦ p t x' y * f y) D volume :=
    (hmem_p x' hx').integrable_mul hf
  have hint_x : IntegrableOn (fun y ↦ p t x y * f y) D volume :=
    (hmem_p x hx).integrable_mul hf
  have hsub_eq : (∫ y in D, p t x' y * f y) - ∫ y in D, p t x y * f y =
      ⟪((hmem_p x' hx').sub (hmem_p x hx)).toLp _, hf.toLp f⟫_ℝ := by
    rw [← integral_sub hint_x' hint_x, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((hmem_p x' hx').sub (hmem_p x hx)),
      MemLp.coeFn_toLp hf] with y hy1 hy2
    rw [hy1, hy2, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hsub_eq]
  have hcs : |⟪((hmem_p x' hx').sub (hmem_p x hx)).toLp _, hf.toLp f⟫_ℝ| ≤
      ‖((hmem_p x' hx').sub (hmem_p x hx)).toLp _‖ * ‖hf.toLp f‖ :=
    abs_real_inner_le_norm _ _
  have hnorm_sq : ‖((hmem_p x' hx').sub (hmem_p x hx)).toLp _‖ ^ 2 =
      p (2 * t) x' x' - 2 * p (2 * t) x' x + p (2 * t) x x := by
    rw [← hsq_diff x hx x' hx', ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((hmem_p x' hx').sub (hmem_p x hx))] with y hy
    rw [hy, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
  have hlt := hδ_bound hx' hdist
  rw [Real.dist_eq, hphi_zero, sub_zero, ← hnorm_sq, abs_of_nonneg (sq_nonneg _)] at hlt
  have hnorm_lt : ‖((hmem_p x' hx').sub (hmem_p x hx)).toLp _‖ < ε / (‖hf.toLp f‖ + 1) := by
    nlinarith [norm_nonneg (((hmem_p x' hx').sub (hmem_p x hx)).toLp _),
      div_pos hε (by linarith : 0 < ‖hf.toLp f‖ + 1)]
  calc |⟪((hmem_p x' hx').sub (hmem_p x hx)).toLp _, hf.toLp f⟫_ℝ|
      ≤ ‖((hmem_p x' hx').sub (hmem_p x hx)).toLp _‖ * ‖hf.toLp f‖ := hcs
    _ ≤ (ε / (‖hf.toLp f‖ + 1)) * ‖hf.toLp f‖ :=
        mul_le_mul_of_nonneg_right hnorm_lt.le hnormf
    _ < (ε / (‖hf.toLp f‖ + 1)) * (‖hf.toLp f‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by linarith))
    _ = ε := div_mul_cancel₀ ε (by linarith)

end KernelOperator

/-! ### 2. Density of Compactly Supported Lipschitz Functions and `killedSemigroup` -/

section KilledSemigroup

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Every `f ∈ L²(D)` on an open set `D ⊆ ℝᵈ` can be approximated arbitrarily closely in `L²(D)`
by a compactly supported Lipschitz function `u` with `tsupport u ⊆ D`. -/
theorem exists_ccLip_L2_approx {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (f : Lp ℝ 2 (volume.restrict D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : MemLp u 2 (volume.restrict D)),
      HasCompactSupport u ∧ LipschitzWith K u ∧ tsupport u ⊆ D ∧
        ‖hu.toLp u - f‖ < ε := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  let μΩ : Measure Ω := volume.comap ((↑) : D → EuclideanSpace ℝ (Fin d))
  have : μΩ.Regular := Measure.Regular.comap' volume hD.isOpenEmbedding_subtypeVal
  have hdense := TestFunction.denseRange_toLp (E := EuclideanSpace ℝ (Fin d))
    (Ω := Ω) (F := ℝ) (n := (⊤ : ℕ∞)) (p := 2) (μ := μΩ) ENNReal.ofNat_ne_top
  let e : Lp ℝ 2 (volume.restrict D) ≃ₗᵢ[ℝ] Lp ℝ 2 μΩ :=
    Lp.comapSubtypeEquivₗᵢ ℝ volume hD.measurableSet
  have hmem : e f ∈ closure (Set.range (TestFunction.toLp (n := (⊤ : ℕ∞)) 2 μΩ :
      𝓓^{⊤}(Ω, ℝ) →L[ℝ] Lp ℝ 2 μΩ)) := hdense (e f)
  obtain ⟨g, ⟨φ, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨K, hK⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict D) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  refine ⟨K, (φ : EuclideanSpace ℝ (Fin d) → ℝ), hφ_mem, φ.hasCompactSupport, hK,
    φ.tsupport_subset, ?_⟩
  have he_eq : e (hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin d) → ℝ)) =
      TestFunction.toLp (n := (⊤ : ℕ∞)) 2 μΩ φ := by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) (μ := volume) hD.measurableSet
      (hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin d) → ℝ))
    have h2 : (fun x : D ↦
        hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)))
        =ᵐ[μΩ] fun x : D ↦ φ (x : EuclideanSpace ℝ (Fin d)) :=
      (measurePreserving_subtype_coe hD.measurableSet).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp hφ_mem)
    have h3 : (TestFunction.toLp (n := (⊤ : ℕ∞)) 2 μΩ φ : D → ℝ) =ᵐ[μΩ]
        fun x : D ↦ φ (x : EuclideanSpace ℝ (Fin d)) :=
      TestFunction.coeFn_toLp (p := 2) (μ := μΩ) φ
    exact (h1.trans h2).trans h3.symm
  rw [← e.norm_map, map_sub, he_eq, ← dist_eq_norm, dist_comm]
  exact hg_dist

/-- Strong continuity at `0` on `L²(D)` for the killed kernel operators of a pure-jump Hunt
heat-kernel system on any open set `D ⊆ ℝᵈ`. -/
theorem continuousAt_zero_kernelCLM (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (f : Lp ℝ 2 (volume.restrict D)) :
    ContinuousAt (fun t : ℝ≥0 ↦ kernelCLM (hsys.killedFamily.isSymmetricSubMarkovDensity hD) t f)
      0 := by
  set hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K, u, hu_mem, hu_supp, hu_lip, hu_D, hu_dist⟩ :=
    exists_ccLip_L2_approx hD f (by positivity : 0 < ε / 3)
  let uL2 : Lp ℝ 2 (volume.restrict D) := hu_mem.toLp u
  have hlim := hsys.tendsto_dirichletForm hD hu_supp hu_supp hu_lip hu_lip hu_D hu_D
  have hmul_zero : Tendsto (fun t : ℝ ↦
      t * (t⁻¹ * ∫ x in D, u x * (u x - ∫ y in D, pD D t x y * u y)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (0 * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u))) :=
    (continuousWithinAt_id.tendsto).mul hlim
  rw [zero_mul] at hmul_zero
  have hdiff_zero : Tendsto (fun t : ℝ ↦
      ∫ x in D, u x * (u x - ∫ y in D, pD D t x y * u y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hmul_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_inv_cancel_left₀ ht.ne']
  have hsq_bound : ∀ t : ℝ≥0, 0 < (t : ℝ) →
      ‖kernelCLM hp t uL2 - uL2‖ ^ 2 ≤
        2 * ∫ x in D, u x * (u x - ∫ y in D, pD D t x y * u y) := fun t ht ↦ by
    have hnorm_le : ‖kernelCLM hp t uL2‖ ≤ ‖uL2‖ := by
      calc ‖kernelCLM hp t uL2‖ ≤ ‖kernelCLM hp t‖ * ‖uL2‖ := (kernelCLM hp t).le_opNorm uL2
        _ ≤ 1 * ‖uL2‖ := mul_le_mul_of_nonneg_right (norm_kernelCLM_le_one hp t) (norm_nonneg _)
        _ = ‖uL2‖ := one_mul _
    have hnorm_sq_le : ‖kernelCLM hp t uL2‖ ^ 2 ≤ ⟪uL2, uL2⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hinner_eq : ⟪uL2, uL2⟫_ℝ - ⟪kernelCLM hp t uL2, uL2⟫_ℝ =
        ∫ x in D, u x * (u x - ∫ y in D, pD D t x y * u y) := by
      have h1 : ⟪uL2, uL2⟫_ℝ = ∫ x in D, u x * u x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hu_mem] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
      have h2 : ⟪kernelCLM hp t uL2, uL2⟫_ℝ = ∫ x in D, u x * ∫ y in D, pD D t x y * u y := by
        rw [inner_kernelCLM_eq_integral hp ht uL2 uL2]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hu_mem] with x hx
        rw [hx, mul_comm]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hu_mem] with y hy
        rw [hy]
      have hint1 : IntegrableOn (fun x ↦ u x * u x) D volume := hu_mem.integrable_mul hu_mem
      have hint2 : IntegrableOn (fun x ↦ u x * ∫ y in D, pD D t x y * u y) D volume := by
        have hmem_Ku : MemLp (fun x ↦ ∫ y in D, pD D t x y * u y) 2 (volume.restrict D) := by
          refine (Lp.memLp (kernelCLM hp t uL2)).ae_eq ?_
          filter_upwards [coeFn_kernelCLM hp ht uL2] with x hx
          rw [hx]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hu_mem] with y hy
          rw [hy]
        exact hu_mem.integrable_mul hmem_Ku
      rw [h1, h2, ← integral_sub hint1 hint2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq uL2]
    linarith
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |∫ x in D, u x * (u x - ∫ y in D, pD D t x y * u y)| < (ε / 3) ^ 2 / 2 :=
    (Metric.tendsto_nhds.mp hdiff_zero ((ε / 3) ^ 2 / 2) (by positivity)).mono fun t ht ↦ by
      simpa [Real.dist_eq] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_ev⟩ := hev
  refine ⟨δ, hδ, fun t ht_dist ↦ ?_⟩
  rw [kernelCLM_zero, ContinuousLinearMap.id_apply, dist_eq_norm]
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht_pos
  · have ht' : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    subst ht'; simpa [kernelCLM_zero] using hε
  have hdist_r : dist (t : ℝ) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    simpa [NNReal.dist_eq, abs_of_pos ht_pos] using ht_dist
  have hlt_int := hδ_ev hdist_r ht_pos
  have hu_step : ‖kernelCLM hp t uL2 - uL2‖ < ε / 3 := by
    have hsq : ‖kernelCLM hp t uL2 - uL2‖ ^ 2 < (ε / 3) ^ 2 :=
      (hsq_bound t ht_pos).trans_lt (by linarith [(le_abs_self _).trans_lt hlt_int])
    nlinarith [norm_nonneg (kernelCLM hp t uL2 - uL2)]
  have hdiff_t : ‖kernelCLM hp t f - kernelCLM hp t uL2‖ ≤ ‖f - uL2‖ := by
    rw [← map_sub]
    calc ‖kernelCLM hp t (f - uL2)‖ ≤ ‖kernelCLM hp t‖ * ‖f - uL2‖ := (kernelCLM hp t).le_opNorm _
      _ ≤ 1 * ‖f - uL2‖ := mul_le_mul_of_nonneg_right (norm_kernelCLM_le_one hp t) (norm_nonneg _)
      _ = ‖f - uL2‖ := one_mul _
  have hsplit : kernelCLM hp t f - f =
      (kernelCLM hp t f - kernelCLM hp t uL2) + (kernelCLM hp t uL2 - uL2) + (uL2 - f) := by abel
  calc ‖kernelCLM hp t f - f‖
      ≤ ‖kernelCLM hp t f - kernelCLM hp t uL2‖ + ‖kernelCLM hp t uL2 - uL2‖ + ‖uL2 - f‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖f - uL2‖ + ‖kernelCLM hp t uL2 - uL2‖ + ‖uL2 - f‖ := by gcongr
    _ = ‖uL2 - f‖ + ‖kernelCLM hp t uL2 - uL2‖ + ‖uL2 - f‖ := by rw [norm_sub_rev]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The strongly continuous contraction semigroup on `L²(D)` generated by the killed Dirichlet
heat kernel `pD D` of a pure-jump Hunt heat-kernel system on any open set `D ⊆ ℝᵈ`. -/
noncomputable def killedSemigroup (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (volume.restrict D)) where
  toFun := kernelCLM (hsys.killedFamily.isSymmetricSubMarkovDensity hD)
  map_zero' := kernelCLM_zero _
  map_add' := kernelCLM_add _
  continuousAt_zero' := continuousAt_zero_kernelCLM hsys hD
  contracting := norm_kernelCLM_le_one _

lemma killedSemigroup_apply (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ≥0) :
    killedSemigroup hsys hD t =
      kernelCLM (hsys.killedFamily.isSymmetricSubMarkovDensity hD) t := rfl

lemma killedSemigroup_realOperator (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ) :
    (killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator t =
      kernelCLM (hsys.killedFamily.isSymmetricSubMarkovDensity hD) t.toNNReal :=
  (killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator_def t

lemma killedSemigroup_inner_comm (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ)
    (u v : Lp ℝ 2 (volume.restrict D)) :
    ⟪(killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator t u, v⟫_ℝ =
      ⟪u, (killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator t v⟫_ℝ := by
  rw [killedSemigroup_realOperator]
  exact inner_kernelCLM_comm (hsys.killedFamily.isSymmetricSubMarkovDensity hD) t.toNNReal u v

end KilledSemigroup

/-! ### 3. Self-Adjoint Contraction Semigroup Quadratic Forms (Spectral-Theorem-Free) -/

section SelfAdjointSemigroupForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-time difference-quotient quadratic form `Q_t(u) = t⁻¹ ⟪u, u - S(t) u⟫` for `t > 0`. -/
noncomputable def semigroupFormApprox (S : TauCeti.Semigroups.ContractionSemigroup H)
    (t : ℝ) (u : H) : ℝ :=
  t⁻¹ * ⟪u, u - S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ

/-- Definitional unfolding of `semigroupFormApprox`. -/
lemma semigroupFormApprox_def (S : TauCeti.Semigroups.ContractionSemigroup H) (t : ℝ) (u : H) :
    semigroupFormApprox S t u =
      t⁻¹ * ⟪u, u - S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ := rfl

@[simp] lemma semigroupFormApprox_zero (S : TauCeti.Semigroups.ContractionSemigroup H) (t : ℝ) :
    semigroupFormApprox S t 0 = 0 := by
  simp [semigroupFormApprox]

/-- Finite-time bilinear form `Q_t(u, v) = t⁻¹ ⟪u, v - S(t) v⟫` for `t > 0`. -/
noncomputable def semigroupFormBilinApprox (S : TauCeti.Semigroups.ContractionSemigroup H)
    (t : ℝ) (u v : H) : ℝ :=
  t⁻¹ * ⟪u, v - S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ

/-- Definitional unfolding of `semigroupFormBilinApprox`. -/
lemma semigroupFormBilinApprox_def (S : TauCeti.Semigroups.ContractionSemigroup H)
    (t : ℝ) (u v : H) :
    semigroupFormBilinApprox S t u v =
      t⁻¹ * ⟪u, v - S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ := rfl

@[simp] lemma semigroupFormBilinApprox_zero_left (S : TauCeti.Semigroups.ContractionSemigroup H)
    (t : ℝ) (v : H) : semigroupFormBilinApprox S t 0 v = 0 := by
  simp [semigroupFormBilinApprox]

@[simp] lemma semigroupFormBilinApprox_zero_right (S : TauCeti.Semigroups.ContractionSemigroup H)
    (t : ℝ) (u : H) : semigroupFormBilinApprox S t u 0 = 0 := by
  simp [semigroupFormBilinApprox]

lemma semigroupFormApprox_nonneg (S : TauCeti.Semigroups.ContractionSemigroup H)
    {t : ℝ} (ht : 0 < t) (u : H) :
    0 ≤ semigroupFormApprox S t u := by
  rw [semigroupFormApprox]
  refine mul_nonneg (inv_nonneg.mpr ht.le) ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hle : ⟪u, S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ ≤ ‖u‖ ^ 2 := by
    calc ⟪u, S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ
        ≤ ‖u‖ * ‖S.toStronglyContinuousSemigroup.realOperator t u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S.toStronglyContinuousSemigroup.realOperator t‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm u)
            (norm_nonneg _)
      _ ≤ ‖u‖ * (1 * ‖u‖) := by
          gcongr
          rw [S.toStronglyContinuousSemigroup.realOperator_def]
          exact S.contracting t.toNNReal
      _ = ‖u‖ ^ 2 := by ring
  linarith

/-- Quadratic form domain `D(Q) = {u : H | BddAbove ((semigroupFormApprox S · u) '' Ioi 0)}`. -/
def semigroupFormDom (S : TauCeti.Semigroups.ContractionSemigroup H) : Set H :=
  {u | BddAbove ((fun t : ℝ ↦ semigroupFormApprox S t u) '' Ioi 0)}

/-- Membership characterization of `semigroupFormDom`. -/
lemma mem_semigroupFormDom_iff (S : TauCeti.Semigroups.ContractionSemigroup H) (u : H) :
    u ∈ semigroupFormDom S ↔ BddAbove ((fun t : ℝ ↦ semigroupFormApprox S t u) '' Ioi 0) :=
  Iff.rfl

@[simp] lemma zero_mem_semigroupFormDom (S : TauCeti.Semigroups.ContractionSemigroup H) :
    (0 : H) ∈ semigroupFormDom S :=
  ⟨0, by rintro _ ⟨t, _, rfl⟩; simp⟩

/-- Extended-to-`ℝ` semigroup quadratic form `Q(u) = sSup_{t > 0} Q_t(u)`. -/
noncomputable def semigroupForm (S : TauCeti.Semigroups.ContractionSemigroup H) (u : H) : ℝ :=
  sSup ((fun t : ℝ ↦ semigroupFormApprox S t u) '' Ioi 0)

/-- Definitional unfolding of `semigroupForm`. -/
lemma semigroupForm_def (S : TauCeti.Semigroups.ContractionSemigroup H) (u : H) :
    semigroupForm S u = sSup ((fun t : ℝ ↦ semigroupFormApprox S t u) '' Ioi 0) := rfl

@[simp] lemma semigroupForm_zero (S : TauCeti.Semigroups.ContractionSemigroup H) :
    semigroupForm S 0 = 0 := by
  have hset : (fun t : ℝ ↦ semigroupFormApprox S t 0) '' Ioi 0 = {0} := by
    ext r; simp only [mem_image, mem_Ioi, semigroupFormApprox_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨1, one_pos, hr.symm⟩⟩
  rw [semigroupForm_def, hset, csSup_singleton]

/-- Bilinear semigroup Dirichlet form `Q(u, v) = ¼ (Q(u + v) - Q(u - v))`. -/
noncomputable def semigroupFormBilin (S : TauCeti.Semigroups.ContractionSemigroup H)
    (u v : H) : ℝ :=
  (1 / 4 : ℝ) * (semigroupForm S (u + v) - semigroupForm S (u - v))

/-- Definitional unfolding of `semigroupFormBilin`. -/
lemma semigroupFormBilin_def (S : TauCeti.Semigroups.ContractionSemigroup H) (u v : H) :
    semigroupFormBilin S u v =
      (1 / 4 : ℝ) * (semigroupForm S (u + v) - semigroupForm S (u - v)) := rfl

@[simp] lemma semigroupFormBilin_zero_right (S : TauCeti.Semigroups.ContractionSemigroup H)
    (u : H) : semigroupFormBilin S u 0 = 0 := by
  simp [semigroupFormBilin_def]

lemma semigroupFormApprox_le_semigroupForm {S : TauCeti.Semigroups.ContractionSemigroup H}
    {u : H} (hu : u ∈ semigroupFormDom S) {t : ℝ} (ht : 0 < t) :
    semigroupFormApprox S t u ≤ semigroupForm S u :=
  le_csSup hu ⟨t, ht, rfl⟩

lemma semigroupForm_nonneg (S : TauCeti.Semigroups.ContractionSemigroup H) (u : H) :
    0 ≤ semigroupForm S u := by
  by_cases hu : u ∈ semigroupFormDom S
  · exact (semigroupFormApprox_nonneg S one_pos u).trans
      (semigroupFormApprox_le_semigroupForm hu one_pos)
  · simp [semigroupForm, Real.sSup_of_not_bddAbove hu]

/-- Lower semicontinuity (closedness) of `semigroupForm` in the Hilbert norm. -/
theorem semigroupForm_le_liminf {S : TauCeti.Semigroups.ContractionSemigroup H}
    {u : ℕ → H} {u₀ : H} (hlim : Tendsto u atTop (nhds u₀)) {M : ℝ}
    (hdom : ∀ n, u n ∈ semigroupFormDom S) (hbdd : ∀ n, semigroupForm S (u n) ≤ M) :
    u₀ ∈ semigroupFormDom S ∧ semigroupForm S u₀ ≤ M := by
  have hbound_t : ∀ t > 0, semigroupFormApprox S t u₀ ≤ M := fun t ht ↦ by
    have hcont : Tendsto (fun n ↦ semigroupFormApprox S t (u n)) atTop
        (nhds (semigroupFormApprox S t u₀)) := by
      refine tendsto_const_nhds.mul ?_
      exact hlim.inner (hlim.sub
        (((S.toStronglyContinuousSemigroup.realOperator t).continuous.tendsto u₀).comp hlim))
    exact le_of_tendsto hcont (Eventually.of_forall fun n ↦
      (semigroupFormApprox_le_semigroupForm (hdom n) ht).trans (hbdd n))
  refine ⟨⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hbound_t t ht⟩, ?_⟩
  exact csSup_le ⟨semigroupFormApprox S 1 u₀, ⟨1, one_pos, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hbound_t t ht)

lemma semigroupFormApprox_add_le (S : TauCeti.Semigroups.ContractionSemigroup H)
    {t : ℝ} (ht : 0 < t) (u v : H) :
    semigroupFormApprox S t (u + v) ≤
      2 * semigroupFormApprox S t u + 2 * semigroupFormApprox S t v := by
  have hpar : semigroupFormApprox S t (u + v) + semigroupFormApprox S t (u - v) =
      2 * semigroupFormApprox S t u + 2 * semigroupFormApprox S t v := by
    simp only [semigroupFormApprox, map_add, map_sub, inner_add_left, inner_sub_left,
      inner_add_right, inner_sub_right]
    ring
  linarith [semigroupFormApprox_nonneg S ht (u - v)]

lemma semigroupFormDom_add {S : TauCeti.Semigroups.ContractionSemigroup H}
    {u v : H} (hu : u ∈ semigroupFormDom S) (hv : v ∈ semigroupFormDom S) :
    u + v ∈ semigroupFormDom S := by
  refine ⟨2 * semigroupForm S u + 2 * semigroupForm S v, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (semigroupFormApprox_add_le S ht u v).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left (semigroupFormApprox_le_semigroupForm hu ht) (by norm_num))
      (mul_le_mul_of_nonneg_left (semigroupFormApprox_le_semigroupForm hv ht) (by norm_num)))

lemma semigroupFormDom_smul {S : TauCeti.Semigroups.ContractionSemigroup H}
    (c : ℝ) {u : H} (hu : u ∈ semigroupFormDom S) :
    c • u ∈ semigroupFormDom S := by
  refine ⟨c ^ 2 * semigroupForm S u, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have hsc : semigroupFormApprox S t (c • u) = c ^ 2 * semigroupFormApprox S t u := by
    simp only [semigroupFormApprox, map_smul, ← smul_sub, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hsc]
  exact mul_le_mul_of_nonneg_left (semigroupFormApprox_le_semigroupForm hu ht) (sq_nonneg c)

lemma semigroupFormDom_sub {S : TauCeti.Semigroups.ContractionSemigroup H}
    {u v : H} (hu : u ∈ semigroupFormDom S) (hv : v ∈ semigroupFormDom S) :
    u - v ∈ semigroupFormDom S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact semigroupFormDom_add hu (semigroupFormDom_smul (-1) hv)

/-- Symmetry of the generator of a self-adjoint contraction semigroup. -/
lemma inner_generator_comm {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    (x y : S.toStronglyContinuousSemigroup.generator.domain) :
    ⟪S.toStronglyContinuousSemigroup.generator x, (y : H)⟫_ℝ =
      ⟪(x : H), S.toStronglyContinuousSemigroup.generator y⟫_ℝ := by
  let S₀ := S.toStronglyContinuousSemigroup
  have hx := S₀.generator_tendsto ⟨x.1, by rw [← S₀.generator_domain]; exact x.2⟩
  have hy := S₀.generator_tendsto ⟨y.1, by rw [← S₀.generator_domain]; exact y.2⟩
  have h1 : Tendsto (fun t : ℝ ↦ ⟪(1 / t) • (S₀.realOperator t x.1 - x.1), y.1⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (nhds ⟪S₀.generator x, y.1⟫_ℝ) :=
    (Continuous.tendsto (continuous_id.inner continuous_const) _).comp hx
  have h2 : Tendsto (fun t : ℝ ↦ ⟪x.1, (1 / t) • (S₀.realOperator t y.1 - y.1)⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (nhds ⟪x.1, S₀.generator y⟫_ℝ) :=
    (Continuous.tendsto (continuous_const.inner continuous_id) _).comp hy
  have heq : (fun t : ℝ ↦ ⟪(1 / t) • (S₀.realOperator t x.1 - x.1), y.1⟫_ℝ) =
      fun t : ℝ ↦ ⟪x.1, (1 / t) • (S₀.realOperator t y.1 - y.1)⟫_ℝ := by
    ext t
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hsymm t x.1 y.1]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

variable [CompleteSpace H]

/-- Convexity of `s ↦ ⟪S(s) u, u⟫` on `[0, ∞)` for every self-adjoint contraction semigroup `S`
and every `u : H`, proved without the spectral theorem via `D(A²)` density and
`(d²/ds²) ⟪S(s) u, u⟫ = ‖S(s/2) A u‖² ≥ 0`. -/
theorem convexOn_inner_realOperator {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    (u : H) :
    ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ ⟪S.toStronglyContinuousSemigroup.realOperator s u, u⟫_ℝ) := by
  let S₀ := S.toStronglyContinuousSemigroup
  -- Step 1: prove convexity for `v ∈ D(A²)`.
  have hconv_dom2 : ∀ v : H, v ∈ S₀.generator.domainPow 2 →
      ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ ⟪S₀.realOperator s v, v⟫_ℝ) := fun v hv ↦ by
    obtain ⟨hv1, hAv1⟩ := LinearPMap.mem_domainPow_succ.mp hv
    obtain ⟨hv2, _⟩ := LinearPMap.mem_domainPow_succ.mp hAv1
    have hv1' : v ∈ S₀.domain := by rwa [← S₀.generator_domain]
    let Av : H := S₀.generator ⟨v, hv1⟩
    have hv2' : Av ∈ S₀.domain := by rwa [← S₀.generator_domain]
    let A2v : H := S₀.generator ⟨Av, hv2⟩
    let f : ℝ → ℝ := fun s ↦ ⟪S₀.realOperator s v, v⟫_ℝ
    let f' : ℝ → ℝ := fun s ↦ ⟪S₀.realOperator s Av, v⟫_ℝ
    let f'' : ℝ → ℝ := fun s ↦ ⟪S₀.realOperator s A2v, v⟫_ℝ
    have hf_cont : ContinuousOn f (Ici 0) :=
      ((S₀.continuous_realOperator_apply v).inner continuous_const).continuousOn
    have hf'_cont : ContinuousOn f' (Ici 0) :=
      ((S₀.continuous_realOperator_apply Av).inner continuous_const).continuousOn
    have hf_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s := fun s hs ↦ by
      have hd_ici := S₀.realOperator_hasDerivWithinAt_Ici ⟨v, hv1'⟩ hs.le
      have hd : HasDerivAt (fun r ↦ S₀.realOperator r v) (S₀.realOperator s Av) s := by
        have h1 := hd_ici.hasDerivAt (Ici_mem_nhds hs)
        rwa [S₀.realOperator_generator_map ⟨v, hv1'⟩] at h1
      exact (hd.inner ℝ (hasDerivAt_const s v)).congr_deriv (by simp [f', Av])
    have hf'_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' s) s := fun s hs ↦ by
      have hd_ici := S₀.realOperator_hasDerivWithinAt_Ici ⟨Av, hv2'⟩ hs.le
      have hd : HasDerivAt (fun r ↦ S₀.realOperator r Av) (S₀.realOperator s A2v) s := by
        have h1 := hd_ici.hasDerivAt (Ici_mem_nhds hs)
        rwa [S₀.realOperator_generator_map ⟨Av, hv2'⟩] at h1
      exact (hd.inner ℝ (hasDerivAt_const s v)).congr_deriv (by simp [f'', A2v])
    have hf''_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f'' s := fun s hs ↦ by
      have hhalf : 0 ≤ s / 2 := (half_pos hs).le
      have hsplit : S₀.realOperator s A2v =
          S₀.realOperator (s / 2) (S₀.realOperator (s / 2) A2v) := by
        rw [← S₀.realOperator_add_apply (s / 2) (s / 2) hhalf hhalf, add_halves]
      have hmem_s2 : S₀.realOperator (s / 2) Av ∈ S₀.generator.domain := by
        rw [S₀.generator_domain]; exact S₀.realOperator_mem_domain hv2'
      have hcomm1 : S₀.realOperator (s / 2) A2v =
          S₀.generator ⟨S₀.realOperator (s / 2) Av, hmem_s2⟩ :=
        (S₀.realOperator_generator_map ⟨Av, hv2'⟩).symm
      have hmem_v2 : S₀.realOperator (s / 2) v ∈ S₀.generator.domain := by
        rw [S₀.generator_domain]; exact S₀.realOperator_mem_domain hv1'
      have hcomm2 : S₀.realOperator (s / 2) Av =
          S₀.generator ⟨S₀.realOperator (s / 2) v, hmem_v2⟩ :=
        (S₀.realOperator_generator_map ⟨v, hv1'⟩).symm
      dsimp only [f'']
      rw [hsplit, hsymm (s / 2), hcomm1, inner_generator_comm hsymm
        ⟨S₀.realOperator (s / 2) Av, hmem_s2⟩ ⟨S₀.realOperator (s / 2) v, hmem_v2⟩,
        ← hcomm2, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hf'_mono : MonotoneOn f' (Ioi 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
        (hf'_cont.mono Ioi_subset_Ici_self)
        (fun s hs ↦ (hf'_deriv s (by rwa [interior_Ioi] at hs)).hasDerivWithinAt)
        (fun s hs ↦ hf''_nonneg s (by rwa [interior_Ioi] at hs))
    have hderiv_mono : MonotoneOn (deriv f) (interior (Ici 0)) := by
      rw [interior_Ici]
      intro a ha b hb hab
      rw [(hf_deriv a ha).deriv, (hf_deriv b hb).deriv]
      exact hf'_mono ha hb hab
    exact hderiv_mono.convexOn_of_deriv (convex_Ici 0) hf_cont
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hf_deriv s hs).differentiableAt.differentiableWithinAt)
  -- Step 2: extend from the dense subspace `D(A²)` to all `u : H`.
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hdense := S₀.dense_domainPow 2
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  have hcont_at : ∀ t : ℝ, Tendsto (fun n ↦ ⟪S₀.realOperator t (v n), v n⟫_ℝ)
      atTop (nhds ⟪S₀.realOperator t u, u⟫_ℝ) := fun t ↦
    (((S₀.realOperator t).continuous.tendsto u).comp hv_lim).inner hv_lim
  exact le_of_tendsto_of_tendsto (hcont_at (a * x + b * y))
    ((tendsto_const_nhds.mul (hcont_at x)).add (tendsto_const_nhds.mul (hcont_at y)))
    (Eventually.of_forall fun n ↦ (hconv_dom2 (v n) (hv_mem n)).2 hx hy ha hb hab)

/-- Antitonicity of `t ↦ semigroupFormApprox S t u` on `(0, ∞)` for a self-adjoint contraction
semigroup. -/
theorem antitoneOn_semigroupFormApprox {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    (u : H) :
    AntitoneOn (fun t : ℝ ↦ semigroupFormApprox S t u) (Ioi 0) := by
  intro s hs t ht hst
  have hconv := convexOn_inner_realOperator hsymm u
  have hslope := hconv.secant_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (Ioi_subset_Ici_self hs) (Ioi_subset_Ici_self ht) hs.ne' ht.ne' hst
  simp only [sub_zero, S.toStronglyContinuousSemigroup.realOperator_zero_apply] at hslope
  have hneg : -(⟪S.toStronglyContinuousSemigroup.realOperator t u, u⟫_ℝ - ⟪u, u⟫_ℝ) / t ≤
      -(⟪S.toStronglyContinuousSemigroup.realOperator s u, u⟫_ℝ - ⟪u, u⟫_ℝ) / s := by
    rw [neg_div, neg_div]
    exact neg_le_neg hslope
  have hrewrite : ∀ r : ℝ,
      -(⟪S.toStronglyContinuousSemigroup.realOperator r u, u⟫_ℝ - ⟪u, u⟫_ℝ) / r =
        semigroupFormApprox S r u := fun r ↦ by
    rw [semigroupFormApprox, inner_sub_right,
      real_inner_comm (S.toStronglyContinuousSemigroup.realOperator r u) u, div_eq_inv_mul]
    ring
  simpa only [hrewrite] using hneg

/-- Semigroup contraction decreases `semigroupFormApprox`: `Q_t(S(r) u) ≤ Q_t(u)` for all
`r ≥ 0` and `t > 0`. -/
theorem semigroupFormApprox_realOperator_le {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (u : H) :
    semigroupFormApprox S t (S.toStronglyContinuousSemigroup.realOperator r u) ≤
      semigroupFormApprox S t u := by
  let S₀ := S.toStronglyContinuousSemigroup
  have hconv := convexOn_inner_realOperator hsymm u
  have hslope : (⟪S₀.realOperator t u, u⟫_ℝ - ⟪S₀.realOperator 0 u, u⟫_ℝ) / (t - 0) ≤
      (⟪S₀.realOperator (2 * r + t) u, u⟫_ℝ - ⟪S₀.realOperator (2 * r) u, u⟫_ℝ) /
        ((2 * r + t) - 2 * r) := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp
    · have h1 := hconv.secant_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show t ∈ Ici 0 from ht.le) (show 2 * r + t ∈ Ici 0 by change 0 ≤ 2 * r + t; linarith)
        ht.ne' (by linarith) (by linarith)
      have h2 := hconv.secant_mono (show 2 * r + t ∈ Ici 0 by change 0 ≤ 2 * r + t; linarith)
        (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show 2 * r ∈ Ici 0 by change 0 ≤ 2 * r; linarith)
        (by linarith) (by linarith) (by linarith)
      have heq1 : (⟪S₀.realOperator 0 u, u⟫_ℝ - ⟪S₀.realOperator (2 * r + t) u, u⟫_ℝ) /
          (0 - (2 * r + t)) =
          (⟪S₀.realOperator (2 * r + t) u, u⟫_ℝ - ⟪S₀.realOperator 0 u, u⟫_ℝ) /
            ((2 * r + t) - 0) := by
        rw [← neg_div_neg_eq]; ring_nf
      have heq2 : (⟪S₀.realOperator (2 * r) u, u⟫_ℝ - ⟪S₀.realOperator (2 * r + t) u, u⟫_ℝ) /
          (2 * r - (2 * r + t)) =
          (⟪S₀.realOperator (2 * r + t) u, u⟫_ℝ - ⟪S₀.realOperator (2 * r) u, u⟫_ℝ) /
            ((2 * r + t) - 2 * r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq1, heq2] at h2
      exact h1.trans h2
  have hS2r : ⟪S₀.realOperator r u, S₀.realOperator r u⟫_ℝ = ⟪S₀.realOperator (2 * r) u, u⟫_ℝ := by
    rw [hsymm r, ← S₀.realOperator_add_apply r r hr hr, ← two_mul, real_inner_comm]
  have hS2rt : ⟪S₀.realOperator r u, S₀.realOperator t (S₀.realOperator r u)⟫_ℝ =
      ⟪S₀.realOperator (2 * r + t) u, u⟫_ℝ := by
    rw [← S₀.realOperator_add_apply t r ht.le hr, hsymm r,
      ← S₀.realOperator_add_apply r (t + r) hr (by linarith), real_inner_comm,
      show r + (t + r) = 2 * r + t by ring]
  rw [semigroupFormApprox, semigroupFormApprox, inner_sub_right, inner_sub_right, hS2r, hS2rt,
    real_inner_comm (S₀.realOperator t u) u]
  simp only [sub_zero, add_sub_cancel_left, S₀.realOperator_zero_apply] at hslope
  have hneg := neg_le_neg hslope
  rw [← neg_div, ← neg_div] at hneg
  simpa [div_eq_inv_mul, neg_sub] using hneg

lemma tendsto_semigroupFormApprox {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {u : H} (hu : u ∈ semigroupFormDom S) :
    Tendsto (fun t : ℝ ↦ semigroupFormApprox S t u) (nhdsWithin 0 (Ioi 0))
      (nhds (semigroupForm S u)) := by
  have hanti := antitoneOn_semigroupFormApprox hsymm u
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : ((fun t : ℝ ↦ semigroupFormApprox S t u) '' Ioi 0).Nonempty :=
    ⟨semigroupFormApprox S 1 u, 1, one_pos, rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (semigroupForm S u) hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds ht₀] with t ht ht_pos
  have hle1 : semigroupFormApprox S t₀ u ≤ semigroupFormApprox S t u :=
    hanti ht_pos ht₀ (le_of_lt ht)
  have hle2 : semigroupFormApprox S t u ≤ semigroupForm S u :=
    semigroupFormApprox_le_semigroupForm hu ht_pos
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2)]
  linarith

lemma semigroupForm_eq_of_tendsto {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {u : H} {L : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ semigroupFormApprox S t u) (nhdsWithin 0 (Ioi 0)) (nhds L)) :
    u ∈ semigroupFormDom S ∧ semigroupForm S u = L := by
  have hanti := antitoneOn_semigroupFormApprox hsymm u
  have hbdd : ∀ t > 0, semigroupFormApprox S t u ≤ L := fun t ht ↦ by
    have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
        semigroupFormApprox S t u ≤ semigroupFormApprox S s u := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds ht] with s hs hs_pos
      exact hanti hs_pos ht hs.le
    exact ge_of_tendsto hlim hev
  have hdom : u ∈ semigroupFormDom S := ⟨L, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  have hlim2 := tendsto_semigroupFormApprox hsymm hdom
  exact ⟨hdom, tendsto_nhds_unique hlim2 hlim⟩

lemma mem_semigroupFormDom_of_mem_generator {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    (u : S.toStronglyContinuousSemigroup.generator.domain) :
    (u : H) ∈ semigroupFormDom S ∧
      semigroupForm S (u : H) = -⟪(u : H), S.toStronglyContinuousSemigroup.generator u⟫_ℝ := by
  let S₀ := S.toStronglyContinuousSemigroup
  have hgen := S₀.generator_tendsto ⟨u.1, by rw [← S₀.generator_domain]; exact u.2⟩
  have hlim : Tendsto (fun t : ℝ ↦ -⟪u.1, (1 / t) • (S₀.realOperator t u.1 - u.1)⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (nhds (-⟪u.1, S₀.generator u⟫_ℝ)) :=
    ((Continuous.tendsto (continuous_const.inner continuous_id) _).comp hgen).neg
  refine semigroupForm_eq_of_tendsto hsymm (hlim.congr' (Eventually.of_forall fun t ↦ ?_))
  dsimp only
  rw [semigroupFormApprox, real_inner_smul_right, one_div, inner_sub_right, inner_sub_right]
  ring

lemma tendsto_semigroupFormBilinApprox {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {u v : H} (hu : u ∈ semigroupFormDom S) (hv : v ∈ semigroupFormDom S) :
    Tendsto (fun t : ℝ ↦ semigroupFormBilinApprox S t u v) (nhdsWithin 0 (Ioi 0))
      (nhds (semigroupFormBilin S u v)) := by
  have h1 := tendsto_semigroupFormApprox hsymm (semigroupFormDom_add hu hv)
  have h2 := tendsto_semigroupFormApprox hsymm (semigroupFormDom_sub hu hv)
  have hlim := tendsto_const_nhds (x := (1 / 4 : ℝ)).mul (h1.sub h2)
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  simp only [semigroupFormBilinApprox, semigroupFormApprox, map_add, map_sub,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
  have hcomm : ⟪v, S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ =
      ⟪u, S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ := by
    rw [real_inner_comm (S.toStronglyContinuousSemigroup.realOperator t u) v, hsymm t u v]
  rw [hcomm, real_inner_comm u v]
  ring

lemma semigroupFormBilin_self {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {u : H} (hu : u ∈ semigroupFormDom S) :
    semigroupFormBilin S u u = semigroupForm S u :=
  tendsto_nhds_unique (tendsto_semigroupFormBilinApprox hsymm hu hu)
    (tendsto_semigroupFormApprox hsymm hu)

lemma semigroupFormBilin_eq_neg_inner_generator {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    (u : S.toStronglyContinuousSemigroup.generator.domain)
    {v : H} (hv : v ∈ semigroupFormDom S) :
    semigroupFormBilin S (u : H) v = -⟪S.toStronglyContinuousSemigroup.generator u, v⟫_ℝ := by
  let S₀ := S.toStronglyContinuousSemigroup
  have hu : (u : H) ∈ semigroupFormDom S := (mem_semigroupFormDom_of_mem_generator hsymm u).1
  have h1 := tendsto_semigroupFormBilinApprox hsymm hu hv
  have hgen := S₀.generator_tendsto ⟨u.1, by rw [← S₀.generator_domain]; exact u.2⟩
  have h2 : Tendsto (fun t : ℝ ↦ -⟪(1 / t) • (S₀.realOperator t u.1 - u.1), v⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (nhds (-⟪S₀.generator u, v⟫_ℝ)) :=
    ((Continuous.tendsto (continuous_id.inner continuous_const) _).comp hgen).neg
  have h2' : Tendsto (fun t : ℝ ↦ semigroupFormBilinApprox S t u.1 v)
      (nhdsWithin 0 (Ioi 0)) (nhds (-⟪S₀.generator u, v⟫_ℝ)) := by
    refine h2.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [semigroupFormBilinApprox, real_inner_smul_left, one_div, inner_sub_left, inner_sub_right,
      hsymm t u.1 v]
    ring
  exact tendsto_nhds_unique h1 h2'

lemma semigroupForm_sqrt_triangle {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {u v : H} (hu : u ∈ semigroupFormDom S) (hv : v ∈ semigroupFormDom S) :
    Real.sqrt (semigroupForm S (u + v)) ≤
      Real.sqrt (semigroupForm S u) + Real.sqrt (semigroupForm S v) := by
  have hcs : ∀ t > 0, semigroupFormBilinApprox S t u v ^ 2 ≤
      semigroupFormApprox S t u * semigroupFormApprox S t v := fun t ht ↦ by
    have hq : ∀ s : ℝ, 0 ≤ semigroupFormApprox S t u * s ^ 2 +
        2 * semigroupFormBilinApprox S t u v * s + semigroupFormApprox S t v := fun s ↦ by
      have h0 := semigroupFormApprox_nonneg S ht (s • u + v)
      have hexp : semigroupFormApprox S t (s • u + v) =
          semigroupFormApprox S t u * s ^ 2 + 2 * semigroupFormBilinApprox S t u v * s +
            semigroupFormApprox S t v := by
        simp only [semigroupFormApprox, semigroupFormBilinApprox, map_add, map_smul,
          inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          inner_sub_right]
        have hcomm : ⟪v, S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ =
            ⟪u, S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ := by
          rw [real_inner_comm (S.toStronglyContinuousSemigroup.realOperator t u) v, hsymm t u v]
        rw [real_inner_comm u v, hcomm]
        ring
      rwa [hexp] at h0
    by_cases ha : semigroupFormApprox S t u = 0
    · by_contra hlt
      push Not at hlt
      rw [ha, zero_mul] at hlt
      have hb : semigroupFormBilinApprox S t u v ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hlt; exact lt_irrefl 0 hlt
      have hspec := hq (-(semigroupFormApprox S t v + 1) / (2 * semigroupFormBilinApprox S t u v))
      rw [ha, zero_mul, zero_add] at hspec
      have hcancel : 2 * semigroupFormBilinApprox S t u v *
          (-(semigroupFormApprox S t v + 1) / (2 * semigroupFormBilinApprox S t u v)) =
          -(semigroupFormApprox S t v + 1) :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hb)
      linarith
    · have ha_pos : 0 < semigroupFormApprox S t u :=
        lt_of_le_of_ne (semigroupFormApprox_nonneg S ht u) (Ne.symm ha)
      have hspec := hq (-semigroupFormBilinApprox S t u v / semigroupFormApprox S t u)
      have hmul := mul_nonneg hspec ha_pos.le
      have halg : (semigroupFormApprox S t u * (-semigroupFormBilinApprox S t u v /
          semigroupFormApprox S t u) ^ 2 +
          2 * semigroupFormBilinApprox S t u v * (-semigroupFormBilinApprox S t u v /
            semigroupFormApprox S t u) + semigroupFormApprox S t v) *
          semigroupFormApprox S t u =
          semigroupFormApprox S t u * semigroupFormApprox S t v -
            semigroupFormBilinApprox S t u v ^ 2 := by
        field_simp [ha_pos.ne']
        ring
      linarith
  have hbilin_le : semigroupFormBilin S u v ≤
      Real.sqrt (semigroupForm S u) * Real.sqrt (semigroupForm S v) := by
    have hsq : semigroupFormBilin S u v ^ 2 ≤ semigroupForm S u * semigroupForm S v :=
      le_of_tendsto_of_tendsto
        ((tendsto_semigroupFormBilinApprox hsymm hu hv).pow 2)
        ((tendsto_semigroupFormApprox hsymm hu).mul (tendsto_semigroupFormApprox hsymm hv))
        (eventually_nhdsWithin_of_forall fun t ht ↦ hcs t ht)
    rw [← Real.sqrt_mul (semigroupForm_nonneg S u)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hexp_sum : semigroupForm S (u + v) =
      semigroupForm S u + 2 * semigroupFormBilin S u v + semigroupForm S v := by
    have h1 := tendsto_semigroupFormApprox hsymm (semigroupFormDom_add hu hv)
    have h2 := ((tendsto_semigroupFormApprox hsymm hu).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_semigroupFormBilinApprox hsymm hu hv))).add
      (tendsto_semigroupFormApprox hsymm hv)
    refine tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun t ↦ ?_))
    dsimp only
    simp only [semigroupFormApprox, semigroupFormBilinApprox, map_add, inner_add_left,
      inner_add_right, inner_sub_right]
    have hcomm : ⟪v, S.toStronglyContinuousSemigroup.realOperator t u⟫_ℝ =
        ⟪u, S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ := by
      rw [real_inner_comm (S.toStronglyContinuousSemigroup.realOperator t u) v, hsymm t u v]
    rw [real_inner_comm u v, hcomm]
    ring
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hexp_sum]
  nlinarith [Real.sq_sqrt (semigroupForm_nonneg S u), Real.sq_sqrt (semigroupForm_nonneg S v)]

end SelfAdjointSemigroupForm

end ProbabilityTheory
