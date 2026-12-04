module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse

/-!
# Analytic Poincaré Lemma and Compatible Square-Root First-Order PDE Systems

Real-analytic local theory of two-dimensional closed $1$-forms, $\sigma$-odd potential
factorizations, and compatible square-root PDE systems $\partial_x \alpha = F(x, \alpha)$,
$(\partial_y \alpha)^2 = G(x, \alpha)$ near a singular point $(x_0, \alpha_0)$ with
$F(x_0, \alpha_0) = G(x_0, \alpha_0) = 0$.

## Main declarations

* `IsClosedOneForm2DOn`, `poincarePotential2D`, `hasDerivAt_poincarePotential2D_fst`,
  `hasDerivAt_poincarePotential2D_snd`, `analyticAt_poincarePotential2D`, `oddPotentialFactor`,
  `oddPotentialSq`, `analyticAt_oddPotentialFactor`, `analyticAt_oddPotentialSq`,
  `mul_oddPotentialFactor_eq_integral`
* `IsSquareRootPDESolOn`, `frobeniusIntegrabilityCoeff`, `IsCompatibleSquareRootPairAt`,
  `IsCompatibleSquareRootPairAt.exists_unique_analyticAt_sol`,
  `IsCompatibleSquareRootPairAt.yIndep_sol`,
  `IsCompatibleSquareRootPairAt.eventuallyEq_or_eventuallyEq_yIndep`
* `IsCompatibleSquareRootPairAt.deriv_fst_at_base`, `deriv_snd_at_base`, `deriv2_fst_at_base`,
  `deriv2_fst_snd_at_base`, `deriv2_snd_at_base`, `eventually_quadratic_bounds`,
  `isStrictLocalMin_at_base`, `not_isLocalExtr_of_G_pos`
* `isCompatibleSquareRootPairAt_quadratic_model`, `not_isCompatibleSquareRootPairAt_zero`,
  `not_isSquareRootPDESolOn_zero_const`
-/

@[expose] public section
open Filter MeasureTheory Set intervalIntegral
open scoped Interval Topology
namespace TauCeti.PDE

/-! ### 1. 2D Closed 1-Forms, Analytic Poincaré Lemma, and σ-Odd Factorization -/

/-- A planar $1$-form $P\,dx + Q\,dy$ is closed on $U \subseteq \mathbb{R}^2$ if $P, Q$ are
differentiable on $U$ and $\partial_y P = \partial_x Q$ throughout $U$. -/
def IsClosedOneForm2DOn (P Q : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  DifferentiableOn ℝ P U ∧ DifferentiableOn ℝ Q U ∧
    ∀ p ∈ U, deriv (fun y ↦ P (p.1, y)) p.2 = deriv (fun x ↦ Q (x, p.2)) p.1

@[simp, grind =] theorem isClosedOneForm2DOn_iff (P Q : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsClosedOneForm2DOn P Q U ↔ DifferentiableOn ℝ P U ∧ DifferentiableOn ℝ Q U ∧
      ∀ p ∈ U, deriv (fun y ↦ P (p.1, y)) p.2 = deriv (fun x ↦ Q (x, p.2)) p.1 := Iff.rfl

/-- Canonical Poincaré potential of $P\,dx + Q\,dy$ along $(0, 0) \to (x, 0) \to (x, y)$. -/
noncomputable def poincarePotential2D (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..p.1, P (u, 0)) + ∫ v in (0 : ℝ)..p.2, Q (p.1, v)

theorem poincarePotential2D_def (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poincarePotential2D P Q p =
      (∫ u in (0 : ℝ)..p.1, P (u, 0)) + ∫ v in (0 : ℝ)..p.2, Q (p.1, v) := rfl

@[simp, grind =] theorem poincarePotential2D_zero (P Q : ℝ × ℝ → ℝ) :
    poincarePotential2D P Q (0, 0) = 0 := by simp [poincarePotential2D_def]

private lemma hasDerivAt_fst_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt

private lemma hasDerivAt_snd_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt

private lemma hasDerivAt_partial_fst {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 := by
  have h := hasDerivAt_fst_of_differentiableAt hf; rwa [← h.deriv] at h

private lemma hasDerivAt_partial_snd {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 := by
  have h := hasDerivAt_snd_of_differentiableAt hf; rwa [← h.deriv] at h

private lemma fderiv_apply_eq_add {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (u v : ℝ) :
    fderiv ℝ f p (u, v) =
      u * deriv (fun x ↦ f (x, p.2)) p.1 + v * deriv (fun y ↦ f (p.1, y)) p.2 := by
  have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    (hasDerivAt_fst_of_differentiableAt hf).deriv, (hasDerivAt_snd_of_differentiableAt hf).deriv]

private lemma analyticAt_partial_fst {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ deriv (fun x ↦ f (x, q.2)) q.1) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦
      (hasDerivAt_fst_of_differentiableAt hq.differentiableAt).deriv.symm)

private lemma analyticAt_partial_snd {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦
      (hasDerivAt_snd_of_differentiableAt hq.differentiableAt).deriv.symm)

private lemma deriv_partial_snd_fst_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : AnalyticAt ℝ f p) :
    deriv (fun y ↦ deriv (fun x ↦ f (x, y)) p.1) p.2 =
      deriv (fun x ↦ deriv (fun y ↦ f (x, y)) p.2) p.1 := by
  have h1 : HasDerivAt (fun y ↦ deriv (fun x ↦ f (x, y)) p.1)
      (fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)) p.2 :=
    ((((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
        hf.fderiv.differentiableAt.hasFDerivAt).comp p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt).congr_of_eventuallyEq
      (((show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually
        hf.eventually_analyticAt).mono
        fun _ hy ↦ (hasDerivAt_fst_of_differentiableAt hy.differentiableAt).deriv)
  have h2 : HasDerivAt (fun x ↦ deriv (fun y ↦ f (x, y)) p.2)
      (fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)) p.1 :=
    ((((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
        hf.fderiv.differentiableAt.hasFDerivAt).comp p.1
      (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt).congr_of_eventuallyEq
      (((show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually
        hf.eventually_analyticAt).mono
        fun _ hx ↦ (hasDerivAt_snd_of_differentiableAt hx.differentiableAt).deriv)
  rw [h1.deriv, h2.deriv, hf.contDiffAt.isSymmSndFDerivAt_of_omega (0, 1) (1, 0)]

/-- Helper: `HasDerivAt` for the second partial derivative of `poincarePotential2D` on an open
neighborhood containing the vertical segment from `(p.1, 0)` to `p`. -/
theorem hasDerivAt_poincarePotential2D_snd {P Q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hQ : ContinuousOn Q U) (hseg : ∀ v ∈ [[(0 : ℝ), p.2]], (p.1, v) ∈ U)
    (hpU : U ∈ 𝓝 p) :
    HasDerivAt (fun y ↦ poincarePotential2D P Q (p.1, y)) (Q p) p.2 := by
  have hQ_meas : StronglyMeasurableAtFilter (fun v ↦ Q (p.1, v)) (𝓝 p.2) volume := by
    obtain ⟨s, hs_sub, hs_open, hp2s⟩ := eventually_nhds_iff.mp
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hpU)
    exact ⟨s, hs_open.mem_nhds hp2s,
      (hQ.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hy ↦ hs_sub _ hy).aestronglyMeasurable hs_open.measurableSet⟩
  have hd := integral_hasDerivAt_right
    (hQ.comp (continuous_const.prodMk continuous_id).continuousOn hseg).intervalIntegrable
    hQ_meas ((hQ.continuousAt hpU).comp (continuous_const.prodMk continuous_id).continuousAt)
  simpa only [poincarePotential2D_def, Function.comp_apply, id_eq, zero_add] using
    (hasDerivAt_const p.2 (∫ u in (0 : ℝ)..p.1, P (u, 0))).fun_add hd

/-- For a closed $C^1$ planar $1$-form $P\,dx + Q\,dy$ on an open set $U$ containing the axis
segments from $(0,0)$ to $(p.1, 0)$ and from $(p.1, 0)$ to $p$, the first partial derivative of
`poincarePotential2D P Q` at $p$ equals $P(p)$. -/
theorem hasDerivAt_poincarePotential2D_fst {P Q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hclosed : IsClosedOneForm2DOn P Q U)
    (hP_c1 : ContDiffOn ℝ 1 P U) (hQ_c1 : ContDiffOn ℝ 1 Q U)
    (hseg1 : ∀ u ∈ [[(0 : ℝ), p.1]], (u, (0 : ℝ)) ∈ U)
    (hseg2 : ∀ v ∈ [[(0 : ℝ), p.2]], (p.1, v) ∈ U) :
    HasDerivAt (fun x ↦ poincarePotential2D P Q (x, p.2)) (P p) p.1 := by
  have hp0U : (p.1, (0 : ℝ)) ∈ U := hseg1 p.1 right_mem_uIcc
  have hP_meas : StronglyMeasurableAtFilter (fun u ↦ P (u, 0)) (𝓝 p.1) volume := by
    obtain ⟨s, hs_sub, hs_open, hp1s⟩ := eventually_nhds_iff.mp
      ((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hp0U))
    exact ⟨s, hs_open.mem_nhds hp1s,
      (hP_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ hs_sub _ hx).aestronglyMeasurable hs_open.measurableSet⟩
  have hd1 : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, P (u, 0)) (P (p.1, 0)) p.1 :=
    integral_hasDerivAt_right
      (hP_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        hseg1).intervalIntegrable
      hP_meas ((hP_c1.continuousOn.continuousAt (hU.mem_nhds hp0U)).comp
        (f := fun u : ℝ ↦ (u, (0 : ℝ))) (by fun_prop))
  obtain ⟨u, v', hu_open, _, hp1u, hIcc_v', huvU⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hU (by
      rintro ⟨x, v⟩ ⟨hx, hv⟩; simp only [Set.mem_singleton_iff] at hx; rw [hx]; exact hseg2 v hv)
  have hQ_c1' : ContDiffOn ℝ 1 (Function.uncurry fun x v ↦ Q (x, v)) (u ×ˢ [[(0 : ℝ), p.2]]) := by
    convert hQ_c1.mono ((Set.prod_mono Subset.rfl hIcc_v').trans huvU) using 1; ext ⟨x, v⟩; rfl
  have hd2_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hu_open.mem_nhds (hp1u rfl)) hQ_c1'
  have hd2 : HasDerivAt (fun x ↦ ∫ v in (0 : ℝ)..p.2, Q (x, v))
      (∫ v in (0 : ℝ)..p.2, deriv (fun x ↦ Q (x, v)) p.1) p.1 := by
    have hfd := hd2_fderiv.hasDerivAt
    have hint_f : IntervalIntegrable (fun v ↦ fderiv ℝ (fun x ↦ Q (x, v)) p.1) volume 0 p.2 := by
      have hcont_fd : ContinuousOn (fun v ↦ fderiv ℝ Q (p.1, v) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)
          [[(0 : ℝ), p.2]] :=
        (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).continuous₂.comp_continuousOn
          (((hQ_c1.continuousOn_fderiv_of_isOpen hU le_rfl).comp
            (continuous_const.prodMk continuous_id).continuousOn hseg2).prodMk continuousOn_const)
      refine hcont_fd.intervalIntegrable.congr fun v hv ↦ ?_
      have hQd := hclosed.2.1.differentiableAt (hU.mem_nhds (hseg2 v (uIoc_subset_uIcc hv)))
      exact ((hQd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 v)).fderiv).symm
    have heq : (∫ v in (0 : ℝ)..p.2, fderiv ℝ (fun x ↦ Q (x, v)) p.1) 1 =
        ∫ v in (0 : ℝ)..p.2, deriv (fun x ↦ Q (x, v)) p.1 := by
      simpa [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv] using
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_f).symm
    rwa [heq] at hfd
  have hFTC : ∫ v in (0 : ℝ)..p.2, deriv (fun x ↦ Q (x, v)) p.1 = P p - P (p.1, 0) := by
    rw [intervalIntegral.integral_congr fun v hv ↦ (hclosed.2.2 (p.1, v) (hseg2 v hv)).symm]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ P (p.1, y))
      (f' := fun v ↦ deriv (fun y ↦ P (p.1, y)) v) (fun v hv ↦
        hasDerivAt_partial_snd (hclosed.1.differentiableAt (hU.mem_nhds (hseg2 v hv)))) ?_
    have hcont_dy : ContinuousOn (fun v ↦ fderiv ℝ P (p.1, v) (0, 1)) [[(0 : ℝ), p.2]] :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        ((hP_c1.continuousOn_fderiv_of_isOpen hU le_rfl).comp
          (continuous_const.prodMk continuous_id).continuousOn hseg2)
    exact hcont_dy.intervalIntegrable.congr fun v hv ↦
      (hasDerivAt_snd_of_differentiableAt
        (hclosed.1.differentiableAt (hU.mem_nhds (hseg2 v (uIoc_subset_uIcc hv))))).deriv.symm
  rw [hFTC] at hd2
  simpa only [poincarePotential2D_def, add_sub_cancel] using hd1.fun_add hd2

/-- **2D real-analytic Poincaré lemma**: if `P, Q : ℝ × ℝ → ℝ` are real-analytic at `(0, 0)`, then
the Poincaré potential `poincarePotential2D P Q` is real-analytic at `(0, 0)`. -/
theorem analyticAt_poincarePotential2D {P Q : ℝ × ℝ → ℝ}
    (hP : AnalyticAt ℝ P (0, 0)) (hQ : AnalyticAt ℝ Q (0, 0)) :
    AnalyticAt ℝ (poincarePotential2D P Q) (0, 0) := by
  let P₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  let P₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hI₁ : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, P (t * p.1, 0)) (0, 0) :=
    (hP.intervalIntegral_comp (L := fun t ↦ t • P₁)
      (continuous_id.smul continuous_const).aestronglyMeasurable (.of_forall fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
        simp only [P₁, smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          zero_apply, Prod.smul_mk, smul_eq_mul, mul_zero, one_mul, Prod.norm_def, norm_zero,
          Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        exact max_le ((mul_le_of_le_one_left (abs_nonneg p.1) ht.2).trans (le_max_left _ _))
          (le_max_of_le_left (abs_nonneg p.1)))).congr (.of_forall fun _ ↦ by simp [P₁])
  have hI₂ : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, Q (p.1, t * p.2)) (0, 0) :=
    (hQ.intervalIntegral_comp (L := fun t ↦ P₁ + t • P₂)
      (continuous_const.add (continuous_id.smul continuous_const)).aestronglyMeasurable
      (.of_forall fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
        simp only [P₁, P₂, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, Prod.smul_mk,
          smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add, one_mul, Prod.norm_def,
          Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        exact max_le (le_max_left _ _)
          ((mul_le_of_le_one_left (abs_nonneg p.2) ht.2).trans (le_max_right _ _)))).congr
      (.of_forall fun _ ↦ by simp [P₁, P₂])
  refine ((analyticAt_fst.mul hI₁).add (analyticAt_snd.mul hI₂)).congr (.of_forall fun p ↦ ?_)
  rw [poincarePotential2D_def]
  have h1 := intervalIntegral.smul_integral_comp_mul_right (fun u ↦ P (u, 0)) p.1 (a := (0 : ℝ))
    (b := 1)
  have h2 := intervalIntegral.smul_integral_comp_mul_right (fun v ↦ Q (p.1, v)) p.2 (a := (0 : ℝ))
    (b := 1)
  simp only [smul_eq_mul, zero_mul, one_mul] at h1 h2
  rw [← h1, ← h2]
  exact congrArg₂ (· + ·) (congrArg (p.1 * ·) (intervalIntegral.integral_congr fun _ _ ↦ by
    ring_nf)) (congrArg (p.2 * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring_nf))

/-- The analytic $\sigma$-odd potential factor $\Psi(F, G) = \int_0^1 B(F, G u^2)\,du$ associated
with a planar integrand $B(F, G)$. -/
noncomputable def oddPotentialFactor (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, B (p.1, p.2 * u ^ 2)

theorem oddPotentialFactor_def (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    oddPotentialFactor B p = ∫ u in (0 : ℝ)..1, B (p.1, p.2 * u ^ 2) := rfl

@[simp, grind =]
theorem oddPotentialFactor_zero (B : ℝ × ℝ → ℝ) :
    oddPotentialFactor B (0, 0) = B (0, 0) := by simp [oddPotentialFactor_def]

/-- The squared $\sigma$-odd potential $f(F, G) = G \cdot \Psi(F, G)^2$. -/
noncomputable def oddPotentialSq (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * (oddPotentialFactor B p) ^ 2

theorem oddPotentialSq_def (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    oddPotentialSq B p = p.2 * (oddPotentialFactor B p) ^ 2 := rfl

@[simp, grind =]
theorem oddPotentialSq_snd_zero (B : ℝ × ℝ → ℝ) (x : ℝ) :
    oddPotentialSq B (x, 0) = 0 := by simp [oddPotentialSq_def]

/-- Real-analyticity of `oddPotentialFactor B` at `(0, 0)` when `B` is real-analytic at `(0, 0)`. -/
theorem analyticAt_oddPotentialFactor {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0, 0)) :
    AnalyticAt ℝ (oddPotentialFactor B) (0, 0) := by
  let P₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  let P₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (hB.intervalIntegral_comp (L := fun u ↦ P₁ + (u ^ 2) • P₂)
    (continuous_const.add ((continuous_pow 2).smul continuous_const)).aestronglyMeasurable
    (.of_forall fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
      have hu2_le : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      simp only [P₁, P₂, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, Prod.smul_mk,
        smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add, one_mul, Prod.norm_def,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact max_le (le_max_left _ _)
        ((mul_le_of_le_one_left (abs_nonneg p.2) hu2_le).trans (le_max_right _ _)))).congr
    (.of_forall fun p ↦ by
      rw [oddPotentialFactor_def]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        simp [P₁, P₂, mul_comm])

/-- Real-analyticity of `oddPotentialSq B` at `(0, 0)` when `B` is real-analytic at `(0, 0)`. -/
theorem analyticAt_oddPotentialSq {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0, 0)) :
    AnalyticAt ℝ (oddPotentialSq B) (0, 0) :=
  analyticAt_snd.mul ((analyticAt_oddPotentialFactor hB).pow 2)

/-- Change of variables $v = s u$: for every $F, s \in \mathbb{R}$,
$s \cdot \Psi(F, s^2) = \int_0^s B(F, v^2)\,dv$. -/
theorem mul_oddPotentialFactor_eq_integral (B : ℝ × ℝ → ℝ) (F s : ℝ) :
    s * oddPotentialFactor B (F, s ^ 2) = ∫ v in (0 : ℝ)..s, B (F, v ^ 2) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun v ↦ B (F, v ^ 2)) s (a := (0 : ℝ))
    (b := 1)
  simp only [smul_eq_mul, zero_mul, one_mul] at h
  rw [oddPotentialFactor_def, ← h]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf

/-! ### 2. Compatible Square-Root PDE Systems and Frobenius Integrability -/

/-- A function $\alpha : \mathbb{R}^2 \to \mathbb{R}$ solves the first-order square-root PDE system
$\partial_x \alpha = F(x, \alpha)$ and $(\partial_y \alpha)^2 = G(x, \alpha)$ on $U \subseteq
\mathbb{R}^2$ if $\alpha$ is differentiable on $U$ and satisfies both equations at every point of
$U$. -/
def IsSquareRootPDESolOn (F G : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (α : ℝ × ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ α U ∧
    ∀ p ∈ U, deriv (fun x ↦ α (x, p.2)) p.1 = F (p.1, α p) ∧
      (deriv (fun y ↦ α (p.1, y)) p.2) ^ 2 = G (p.1, α p)

@[simp, grind =]
theorem isSquareRootPDESolOn_iff (F G : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (α : ℝ × ℝ → ℝ) :
    IsSquareRootPDESolOn F G U α ↔
      DifferentiableOn ℝ α U ∧
        ∀ p ∈ U, deriv (fun x ↦ α (x, p.2)) p.1 = F (p.1, α p) ∧
          (deriv (fun y ↦ α (p.1, y)) p.2) ^ 2 = G (p.1, α p) := Iff.rfl

/-- The Frobenius integrability obstruction $\partial_x G + F\,\partial_\alpha G - 2 G\,
\partial_\alpha F$ of the square-root PDE system $\partial_x \alpha = F(x, \alpha)$,
$(\partial_y \alpha)^2 = G(x, \alpha)$. -/
noncomputable def frobeniusIntegrabilityCoeff (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ G (x, p.2)) p.1 + F p * deriv (fun α ↦ G (p.1, α)) p.2 -
    2 * G p * deriv (fun α ↦ F (p.1, α)) p.2

theorem frobeniusIntegrabilityCoeff_def (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    frobeniusIntegrabilityCoeff F G p =
      deriv (fun x ↦ G (x, p.2)) p.1 + F p * deriv (fun α ↦ G (p.1, α)) p.2 -
        2 * G p * deriv (fun α ↦ F (p.1, α)) p.2 := rfl

/-- **Frobenius integrability equivalence** for the Pfaffian $1$-form $\omega = d\alpha - F\,dx -
q\,dy$ on the smooth locus $q^2 = G(x, \alpha)$ ($q \neq 0$): the wedge coefficient
$F_\alpha q - q_x - F q_\alpha$ vanishes if and only if `frobeniusIntegrabilityCoeff F G p = 0`. -/
theorem frobeniusIntegrabilityCoeff_eq_zero_iff_pfaffian {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {q : ℝ}
    (hq : q ≠ 0) (hq2 : q ^ 2 = G p) :
    frobeniusIntegrabilityCoeff F G p = 0 ↔
      deriv (fun α ↦ F (p.1, α)) p.2 * q -
        (deriv (fun x ↦ G (x, p.2)) p.1 / (2 * q) +
          F p * (deriv (fun α ↦ G (p.1, α)) p.2 / (2 * q))) = 0 := by
  rw [frobeniusIntegrabilityCoeff_def]
  constructor <;> intro h
  · field_simp [hq]; rw [hq2] at *; linarith
  · field_simp [hq] at h; rw [hq2] at h; linarith

/-- A real-analytic pair $(F, G)$ is a *compatible singular square-root pair* at $(x_0, \alpha_0)$
if $F, G$ are real-analytic at $(x_0, \alpha_0)$, vanish there, satisfy the nondegeneracy
conditions $\partial_x F(x_0, \alpha_0) \neq 0$ and $\partial_\alpha G(x_0, \alpha_0) \neq 0$, and
satisfy the Frobenius integrability identity $\partial_x G + F\,\partial_\alpha G =
2 G\,\partial_\alpha F$ on a neighborhood of $(x_0, \alpha_0)$. -/
def IsCompatibleSquareRootPairAt (F G : ℝ × ℝ → ℝ) (x₀ α₀ : ℝ) : Prop :=
  AnalyticAt ℝ F (x₀, α₀) ∧ AnalyticAt ℝ G (x₀, α₀) ∧
    F (x₀, α₀) = 0 ∧ G (x₀, α₀) = 0 ∧
    deriv (fun x ↦ F (x, α₀)) x₀ ≠ 0 ∧
    deriv (fun α ↦ G (x₀, α)) α₀ ≠ 0 ∧
    ∀ᶠ p in 𝓝 (x₀, α₀), frobeniusIntegrabilityCoeff F G p = 0

@[simp, grind =]
theorem isCompatibleSquareRootPairAt_iff (F G : ℝ × ℝ → ℝ) (x₀ α₀ : ℝ) :
    IsCompatibleSquareRootPairAt F G x₀ α₀ ↔
      AnalyticAt ℝ F (x₀, α₀) ∧ AnalyticAt ℝ G (x₀, α₀) ∧
        F (x₀, α₀) = 0 ∧ G (x₀, α₀) = 0 ∧
        deriv (fun x ↦ F (x, α₀)) x₀ ≠ 0 ∧
        deriv (fun α ↦ G (x₀, α)) α₀ ≠ 0 ∧
        ∀ᶠ p in 𝓝 (x₀, α₀), frobeniusIntegrabilityCoeff F G p = 0 := Iff.rfl

namespace IsCompatibleSquareRootPairAt

variable {F G : ℝ × ℝ → ℝ} {x₀ α₀ : ℝ}

/-- At a compatible singular point $(x_0, \alpha_0)$, Frobenius integrability forces
$\partial_x G(x_0, \alpha_0) = 0$. -/
theorem deriv_G_fst_eq_zero (h : IsCompatibleSquareRootPairAt F G x₀ α₀) :
    deriv (fun x ↦ G (x, α₀)) x₀ = 0 := by
  have h0 := h.2.2.2.2.2.2.self_of_nhds
  rw [frobeniusIntegrabilityCoeff_def, h.2.2.1, h.2.2.2.1] at h0; linarith

/-- At a compatible singular point $(x_0, \alpha_0)$, the Jacobian determinant of $(x, \alpha)
\mapsto (F(x, \alpha), G(x, \alpha))$ equals $\partial_x F(x_0, \alpha_0)\,\partial_\alpha G(x_0,
\alpha_0)$ and is nonzero. -/
theorem jacobianDet_ne_zero (h : IsCompatibleSquareRootPairAt F G x₀ α₀) :
    deriv (fun x ↦ F (x, α₀)) x₀ * deriv (fun α ↦ G (x₀, α)) α₀ -
      deriv (fun α ↦ F (x₀, α)) α₀ * deriv (fun x ↦ G (x, α₀)) x₀ ≠ 0 := by
  rw [h.deriv_G_fst_eq_zero, mul_zero, sub_zero]
  exact mul_ne_zero h.2.2.2.2.1 h.2.2.2.2.2.1

private noncomputable def cleOfMat2 {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let Δ := a * d - b * c
  { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
    invFun := fun w ↦ ((d * w.1 - b * w.2) / Δ, (-c * w.1 + a * w.2) / Δ)
    map_add' := fun u v ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    map_smul' := fun r v ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply] <;> ring
    left_inv := fun v ↦ by ext <;> (dsimp only; field_simp [Δ, hdet]; ring)
    right_inv := fun w ↦ by ext <;> (dsimp only; field_simp [Δ, hdet]; ring)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma frobenius_inverse_alg {xu xv au av fx fa gx ga u v : ℝ}
    (eq1 : xu * fx + au * fa = 1) (eq2 : xv * fx + av * fa = 0)
    (eq3 : xu * gx + au * ga = 0) (eq4 : xv * gx + av * ga = 1)
    (hfp : gx + u * ga - 2 * v * fa = 0) :
    au - u * xu = 2 * v * xv := by
  have h1 : (xu * av - xv * au) * gx = -au := by linear_combination av * eq3 - au * eq4
  have h2 : (xu * av - xv * au) * ga = xu := by linear_combination xu * eq4 - xv * eq3
  have h3 : (xu * av - xv * au) * fa = -xv := by linear_combination xu * eq2 - xv * eq1
  linear_combination -(xu * av - xv * au) * hfp + h1 + u * h2 - 2 * v * h3

private lemma mem_ball_zero_pair_iff {q : ℝ × ℝ} {δ : ℝ} :
    q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ ↔ max |q.1| |q.2| < δ := by
  rw [Metric.mem_ball, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs]

private lemma pair_mul_sq_mem_ball {w : ℝ × ℝ} {δ t : ℝ}
    (hw : max |w.1| |w.2| < δ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (w.1, w.2 * t ^ 2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
  rw [mem_ball_zero_pair_iff]
  have ht2 : |t ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  exact max_lt (lt_of_le_of_lt (le_max_left _ _) hw)
    (lt_of_le_of_lt (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg w.2) ht2)
      (lt_of_le_of_lt (le_max_right _ _) hw))

private lemma hasDerivAt_comp_pair {H : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {t₀ f' g' : ℝ}
    (hH : DifferentiableAt ℝ H (f t₀, g t₀))
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ H (f t, g t))
      (f' * deriv (fun x ↦ H (x, g t₀)) (f t₀) + g' * deriv (fun y ↦ H (f t₀, y)) (g t₀)) t₀ := by
  simpa [Function.comp_def, fderiv_apply_eq_add hH] using
    (hH.hasFDerivAt.comp t₀ (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt

private lemma oddPotentialFactor_partial_derivs {B : ℝ × ℝ → ℝ} {δ : ℝ}
    (hB_anOn : AnalyticOnNhd ℝ B (Metric.ball ((0 : ℝ), (0 : ℝ)) δ))
    {q : ℝ × ℝ} (hq : q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :
    deriv (fun v ↦ oddPotentialFactor B (q.1, v)) q.2 =
      (∫ t in (0 : ℝ)..1, t ^ 2 * deriv (fun v ↦ B (q.1, v)) (q.2 * t ^ 2)) ∧
    deriv (fun u ↦ oddPotentialFactor B (u, q.2)) q.1 =
      ∫ t in (0 : ℝ)..1, deriv (fun u ↦ B (u, q.2 * t ^ 2)) q.1 := by
  have hq_norm : max |q.1| |q.2| < δ := mem_ball_zero_pair_iff.mp hq
  have hB_c1 : ContDiffOn ℝ 1 B (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :=
    hB_anOn.contDiffOn (n := 1) Metric.isOpen_ball.uniqueDiffOn
  set r := δ - max |q.1| |q.2|
  have hr : 0 < r := sub_pos.mpr hq_norm
  constructor
  · have hF_c1 : ContDiffOn ℝ 1 (Function.uncurry fun v t ↦ B (q.1, v * t ^ 2))
        (Metric.ball q.2 r ×ˢ [[(0 : ℝ), (1 : ℝ)]]) :=
      hB_c1.comp (show ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (q.1, z.1 * z.2 ^ 2) by fun_prop).contDiffOn
        fun z hz ↦ by
          have hz1 : |z.1 - q.2| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz.1
          have hz2 : z.2 ∈ Set.Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hz.2
          have habs : |z.1| < δ := by
            have := abs_sub_abs_le_abs_sub z.1 q.2; have := le_max_right |q.1| |q.2|; linarith
          exact pair_mul_sq_mem_ball (w := (q.1, z.1))
            (max_lt (lt_of_le_of_lt (le_max_left _ _) hq_norm) habs) hz2
    rw [show deriv (fun v ↦ oddPotentialFactor B (q.1, v)) q.2 =
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ B (q.1, v * t ^ 2)) q.2) 1 from
      (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (Metric.ball_mem_nhds q.2 hr) hF_c1).hasDerivAt.deriv]
    have hderiv_pt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt (fun v ↦ B (q.1, v * t ^ 2))
          (t ^ 2 * deriv (fun v ↦ B (q.1, v)) (q.2 * t ^ 2)) q.2 := by
      simpa [Function.comp_def, mul_comm] using
        (hasDerivAt_partial_snd (hB_anOn _ (pair_mul_sq_mem_ball hq_norm ht)).differentiableAt).comp
          q.2 ((hasDerivAt_id q.2).mul_const (t ^ 2))
    have hint_f : IntervalIntegrable
        (fun t ↦ fderiv ℝ (fun v ↦ B (q.1, v * t ^ 2)) q.2) volume 0 1 := by
      have hcont_B : ContinuousOn (fun w ↦ deriv (fun v ↦ B (w.1, v)) w.2)
          (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) := fun w hw ↦
        (analyticAt_partial_snd (hB_anOn w hw)).continuousAt.continuousWithinAt
      refine (((continuousOn_pow 2).mul (hcont_B.comp (by fun_prop) fun t ht ↦
        pair_mul_sq_mem_ball hq_norm (by rwa [uIcc_of_le zero_le_one] at ht))).smul
          (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))).intervalIntegrable.congr
        fun t ht ↦ ?_
      rw [(hderiv_pt t
        (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht))).hasFDerivAt.fderiv]
      ext; simp
    rw [← ContinuousLinearMap.apply_apply (v := (1 : ℝ)),
      ← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_f]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simpa [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv] using
        (hderiv_pt t (by rwa [uIcc_of_le zero_le_one] at ht)).deriv
  · have hF_c1 : ContDiffOn ℝ 1 (Function.uncurry fun u t ↦ B (u, q.2 * t ^ 2))
        (Metric.ball q.1 r ×ˢ [[(0 : ℝ), (1 : ℝ)]]) :=
      hB_c1.comp (show ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (z.1, q.2 * z.2 ^ 2) by fun_prop).contDiffOn
        fun z hz ↦ by
          have hz1 : |z.1 - q.1| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz.1
          have hz2 : z.2 ∈ Set.Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hz.2
          have habs : |z.1| < δ := by
            have := abs_sub_abs_le_abs_sub z.1 q.1; have := le_max_left |q.1| |q.2|; linarith
          exact pair_mul_sq_mem_ball (w := (z.1, q.2))
            (max_lt habs (lt_of_le_of_lt (le_max_right _ _) hq_norm)) hz2
    rw [show deriv (fun u ↦ oddPotentialFactor B (u, q.2)) q.1 =
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun u ↦ B (u, q.2 * t ^ 2)) q.1) 1 from
      (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (Metric.ball_mem_nhds q.1 hr) hF_c1).hasDerivAt.deriv]
    have hint_f : IntervalIntegrable
        (fun t ↦ fderiv ℝ (fun u ↦ B (u, q.2 * t ^ 2)) q.1) volume 0 1 := by
      have hcont_B : ContinuousOn (fun w ↦ deriv (fun u ↦ B (u, w.2)) w.1)
          (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) := fun w hw ↦
        (analyticAt_partial_fst (hB_anOn w hw)).continuousAt.continuousWithinAt
      refine ((hcont_B.comp (by fun_prop) fun t ht ↦
        pair_mul_sq_mem_ball hq_norm (by rwa [uIcc_of_le zero_le_one] at ht)).smul
          (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))).intervalIntegrable.congr
        fun t ht ↦ ?_
      have htIcc := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)
      rw [(hasDerivAt_partial_fst
        (hB_anOn _ (pair_mul_sq_mem_ball hq_norm htIcc)).differentiableAt).hasFDerivAt.fderiv]
      ext; simp
    rw [← ContinuousLinearMap.apply_apply (v := (1 : ℝ)),
      ← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_f]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv]

private lemma oddPotentialFactor_radial_eq {B : ℝ × ℝ → ℝ} {δ : ℝ}
    (hB_anOn : AnalyticOnNhd ℝ B (Metric.ball ((0 : ℝ), (0 : ℝ)) δ))
    {q : ℝ × ℝ} (hq : q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :
    2 * q.2 * deriv (fun v ↦ oddPotentialFactor B (q.1, v)) q.2 +
      oddPotentialFactor B q = B q := by
  have hq_norm : max |q.1| |q.2| < δ := mem_ball_zero_pair_iff.mp hq
  rw [(oddPotentialFactor_partial_derivs hB_anOn hq).1]
  have hcont_B0 : ContinuousOn (fun t : ℝ ↦ B (q.1, q.2 * t ^ 2)) [[(0 : ℝ), (1 : ℝ)]] :=
    hB_anOn.continuousOn.comp (by fun_prop) fun t ht ↦
      pair_mul_sq_mem_ball hq_norm (by rwa [uIcc_of_le zero_le_one] at ht)
  have hcont_Bv0 : ContinuousOn (fun w ↦ deriv (fun v ↦ B (w.1, v)) w.2)
      (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) := fun w hw ↦
    (analyticAt_partial_snd (hB_anOn w hw)).continuousAt.continuousWithinAt
  have hcont_Bv : ContinuousOn (fun t : ℝ ↦ deriv (fun v ↦ B (q.1, v)) (q.2 * t ^ 2))
      [[(0 : ℝ), (1 : ℝ)]] :=
    hcont_Bv0.comp (by fun_prop) fun t ht ↦
      pair_mul_sq_mem_ball hq_norm (by rwa [uIcc_of_le zero_le_one] at ht)
  have hint_t2 : IntervalIntegrable (fun t : ℝ ↦ 2 * q.2 * (t ^ 2 *
      deriv (fun v ↦ B (q.1, v)) (q.2 * t ^ 2))) volume 0 1 :=
    (continuousOn_const.mul ((continuousOn_pow 2).mul hcont_Bv)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ t * B (q.1, q.2 * t ^ 2))
    (f' := fun t ↦ B (q.1, q.2 * t ^ 2) +
      2 * q.2 * (t ^ 2 * deriv (fun v ↦ B (q.1, v)) (q.2 * t ^ 2)))
    (a := (0 : ℝ)) (b := 1)
    (fun t ht ↦ by
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
      have h1 := hasDerivAt_partial_snd
        (hB_anOn _ (pair_mul_sq_mem_ball hq_norm htIcc)).differentiableAt
      have hprod := (hasDerivAt_id' t).fun_mul (h1.comp t ((hasDerivAt_pow 2 t).const_mul q.2))
      have hprod' : HasDerivAt (fun s ↦ s * B (q.1, q.2 * s ^ 2))
          (1 * B (q.1, q.2 * t ^ 2) +
            t * (deriv (fun v ↦ B (q.1, v)) (q.2 * t ^ 2) * (q.2 * (2 * t ^ (2 - 1))))) t := hprod
      convert hprod' using 1; ring)
    (hcont_B0.intervalIntegrable.add hint_t2)
  rw [intervalIntegral.integral_add hcont_B0.intervalIntegrable hint_t2,
    intervalIntegral.integral_const_mul] at hftc
  simp only [one_pow, mul_one, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] at hftc
  rw [oddPotentialFactor_def]; linarith

private lemma frobenius_curl_on_target
    (Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hΘ_coe : (Θ : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (F p, G p))
    (hsrc_sub : Θ.source ⊆ {p | frobeniusIntegrabilityCoeff F G p = 0})
    (hΦ_anOn : AnalyticOnNhd ℝ (fun p ↦ (F p, G p)) Θ.source)
    (hΘ_symm_anOn : AnalyticOnNhd ℝ Θ.symm Θ.target) {q : ℝ × ℝ} (hq : q ∈ Θ.target) :
    let X := fun w ↦ (Θ.symm w).1; let A := fun w ↦ (Θ.symm w).2
    let P₀ := fun w : ℝ × ℝ ↦ deriv (fun u ↦ A (u, w.2)) w.1 - w.1 * deriv (fun u ↦ X (u, w.2)) w.1
    let Q₀ := fun w : ℝ × ℝ ↦ deriv (fun v ↦ A (w.1, v)) w.2 - w.1 * deriv (fun v ↦ X (w.1, v)) w.2
    P₀ q = 2 * q.2 * deriv (fun v ↦ X (q.1, v)) q.2 ∧
      deriv (fun u ↦ Q₀ (u, q.2)) q.1 - deriv (fun v ↦ P₀ (q.1, v)) q.2 =
        -deriv (fun v ↦ X (q.1, v)) q.2 := by
  intro X A P₀ Q₀
  have hq_an := hΘ_symm_anOn q hq
  have hX_an : AnalyticAt ℝ X q := analyticAt_fst.comp hq_an
  have hA_an : AnalyticAt ℝ A q := analyticAt_snd.comp hq_an
  have hcurl : deriv (fun u ↦ Q₀ (u, q.2)) q.1 - deriv (fun v ↦ P₀ (q.1, v)) q.2 =
      -deriv (fun v ↦ X (q.1, v)) q.2 := by
    have hdQ := (hasDerivAt_partial_fst (analyticAt_partial_snd hA_an).differentiableAt).fun_sub
      ((hasDerivAt_id' q.1).fun_mul
        (hasDerivAt_partial_fst (analyticAt_partial_snd hX_an).differentiableAt))
    have hdP := (hasDerivAt_partial_snd (analyticAt_partial_fst hA_an).differentiableAt).fun_sub
      ((hasDerivAt_partial_snd (analyticAt_partial_fst hX_an).differentiableAt).const_mul q.1)
    rw [hdQ.deriv, hdP.deriv, deriv_partial_snd_fst_eq hA_an, deriv_partial_snd_fst_eq hX_an]; ring
  refine ⟨?_, hcurl⟩
  set p := Θ.symm q
  have hp_src : p ∈ Θ.source := Θ.map_target hq
  have hΦp : (F p, G p) = q := by simpa [hΘ_coe] using Θ.right_inv hq
  have hF_anp : AnalyticAt ℝ F p := analyticAt_fst.comp (hΦ_anOn p hp_src)
  have hG_anp : AnalyticAt ℝ G p := analyticAt_snd.comp (hΦ_anOn p hp_src)
  have hcomp_id : (fun w ↦ (F (Θ.symm w), G (Θ.symm w))) =ᶠ[𝓝 q] id :=
    Filter.Eventually.mono (Θ.open_target.mem_nhds hq) fun w hw ↦ by
      simpa [hΘ_coe] using Θ.right_inv hw
  have chain_u (H : ℝ × ℝ → ℝ) (hH : DifferentiableAt ℝ H p) :=
    hasDerivAt_comp_pair hH (hasDerivAt_partial_fst hX_an.differentiableAt)
      (hasDerivAt_partial_fst hA_an.differentiableAt)
  have chain_v (H : ℝ × ℝ → ℝ) (hH : DifferentiableAt ℝ H p) :=
    hasDerivAt_comp_pair hH (hasDerivAt_partial_snd hX_an.differentiableAt)
      (hasDerivAt_partial_snd hA_an.differentiableAt)
  have htend_u : ContinuousAt (fun u : ℝ ↦ (u, q.2)) q.1 := by fun_prop
  have htend_v : ContinuousAt (fun v : ℝ ↦ (q.1, v)) q.2 := by fun_prop
  have eq1 := (chain_u F hF_anp.differentiableAt).unique ((hasDerivAt_id q.1).congr_of_eventuallyEq
    ((htend_u.eventually hcomp_id).mono fun _ hu ↦ congrArg Prod.fst hu))
  have eq2 := (chain_v F hF_anp.differentiableAt).unique
    ((hasDerivAt_const q.2 q.1).congr_of_eventuallyEq
      ((htend_v.eventually hcomp_id).mono fun _ hv ↦ congrArg Prod.fst hv))
  have eq3 := (chain_u G hG_anp.differentiableAt).unique
    ((hasDerivAt_const q.1 q.2).congr_of_eventuallyEq
      ((htend_u.eventually hcomp_id).mono fun _ hu ↦ congrArg Prod.snd hu))
  have eq4 := (chain_v G hG_anp.differentiableAt).unique ((hasDerivAt_id q.2).congr_of_eventuallyEq
    ((htend_v.eventually hcomp_id).mono fun _ hv ↦ congrArg Prod.snd hv))
  have hfp : frobeniusIntegrabilityCoeff F G p = 0 := hsrc_sub hp_src
  have hFp : F p = q.1 := congrArg Prod.fst hΦp
  have hGp : G p = q.2 := congrArg Prod.snd hΦp
  rw [frobeniusIntegrabilityCoeff_def, hFp, hGp] at hfp
  exact frobenius_inverse_alg eq1 eq2 eq3 eq4 hfp

private lemma oddPotentialFactor_du_of_frobenius
    (Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) {δ : ℝ}
    (hball_tgt : Metric.ball ((0 : ℝ), (0 : ℝ)) δ ⊆ Θ.target)
    (hΘ_symm_anOn : AnalyticOnNhd ℝ Θ.symm Θ.target)
    (hFrob_uv : ∀ q ∈ Θ.target,
      let X := fun w ↦ (Θ.symm w).1; let A := fun w ↦ (Θ.symm w).2
      let P₀ := fun w ↦ deriv (fun u ↦ A (u, w.2)) w.1 - w.1 * deriv (fun u ↦ X (u, w.2)) w.1
      let Q₀ := fun w ↦ deriv (fun v ↦ A (w.1, v)) w.2 - w.1 * deriv (fun v ↦ X (w.1, v)) w.2
      P₀ q = 2 * q.2 * deriv (fun v ↦ X (q.1, v)) q.2 ∧
        deriv (fun u ↦ Q₀ (u, q.2)) q.1 - deriv (fun v ↦ P₀ (q.1, v)) q.2 =
          -deriv (fun v ↦ X (q.1, v)) q.2)
    {q : ℝ × ℝ} (hq : q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :
    let X := fun w ↦ (Θ.symm w).1; let A := fun w ↦ (Θ.symm w).2
    let P₀ := fun w : ℝ × ℝ ↦ deriv (fun u ↦ A (u, w.2)) w.1 - w.1 * deriv (fun u ↦ X (u, w.2)) w.1
    let Q₀ := fun w : ℝ × ℝ ↦ deriv (fun v ↦ A (w.1, v)) w.2 - w.1 * deriv (fun v ↦ X (w.1, v)) w.2
    2 * q.2 * deriv (fun u ↦ oddPotentialFactor (fun w ↦ 2 * Q₀ w) (u, q.2)) q.1 = 2 * P₀ q := by
  intro X A P₀ Q₀
  let B := fun w : ℝ × ℝ ↦ 2 * Q₀ w
  have hB_anOn : AnalyticOnNhd ℝ B (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) := fun w hw ↦ by
    have hw_an := hΘ_symm_anOn w (hball_tgt hw)
    exact analyticAt_const.mul ((analyticAt_partial_snd (analyticAt_snd.comp hw_an)).sub
      (analyticAt_fst.mul (analyticAt_partial_snd (analyticAt_fst.comp hw_an))))
  have hP₀_anOn : AnalyticOnNhd ℝ P₀ Θ.target := fun w hw ↦ by
    have hw_an := hΘ_symm_anOn w hw
    exact (analyticAt_partial_fst (analyticAt_snd.comp hw_an)).sub
      (analyticAt_fst.mul (analyticAt_partial_fst (analyticAt_fst.comp hw_an)))
  have hXv_anOn : AnalyticOnNhd ℝ (fun w ↦ deriv (fun v ↦ X (w.1, v)) w.2) Θ.target :=
    fun w hw ↦ analyticAt_partial_snd (analyticAt_fst.comp (hΘ_symm_anOn w hw))
  have hq_norm : max |q.1| |q.2| < δ := mem_ball_zero_pair_iff.mp hq
  rw [(oddPotentialFactor_partial_derivs hB_anOn hq).2, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun t ↦ 4 * q.2 * t * deriv (fun v ↦ X (q.1, v)) (q.2 * t ^ 2)
  have hg_diff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ g t :=
    ((differentiableAt_const (4 * q.2)).mul differentiableAt_id).mul
      ((hXv_anOn _ (hball_tgt (pair_mul_sq_mem_ball hq_norm ht))).differentiableAt.comp
        (f := fun s : ℝ ↦ (q.1, q.2 * s ^ 2)) t (by fun_prop))
  have hg_deriv_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      deriv g t = 2 * q.2 * deriv (fun u ↦ B (u, q.2 * t ^ 2)) q.1 := by
    have hwt := hball_tgt (pair_mul_sq_mem_ball hq_norm ⟨ht0.le, ht1⟩)
    have hev : (fun s ↦ s * g s) =ᶠ[𝓝 t] fun s ↦ 2 * P₀ (q.1, q.2 * s ^ 2) :=
      ((show Continuous fun s : ℝ ↦ (q.1, q.2 * s ^ 2) by fun_prop).continuousAt.eventually
        (Θ.open_target.mem_nhds hwt)).mono fun s hs ↦ by
          have hfr := (hFrob_uv (q.1, q.2 * s ^ 2) hs).1; dsimp only [g, P₀, X, A] at *; linarith
    have hd_lhs : HasDerivAt (fun s ↦ s * g s) (1 * g t + t * deriv g t) t :=
      (hasDerivAt_id t).mul (hg_diff t ⟨ht0.le, ht1⟩).hasDerivAt
    have hd_rhs := ((hasDerivAt_partial_snd (hP₀_anOn _ hwt).differentiableAt).comp t
      ((hasDerivAt_pow 2 t).const_mul q.2)).const_mul 2
    have heq_d := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
    have hQ_an : AnalyticAt ℝ Q₀ (q.1, q.2 * t ^ 2) :=
      (analyticAt_partial_snd (analyticAt_snd.comp (hΘ_symm_anOn _ hwt))).sub
        (analyticAt_fst.mul (analyticAt_partial_snd (analyticAt_fst.comp (hΘ_symm_anOn _ hwt))))
    have hBu_t : deriv (fun u ↦ B (u, q.2 * t ^ 2)) q.1 =
        2 * deriv (fun u ↦ Q₀ (u, q.2 * t ^ 2)) q.1 :=
      ((hasDerivAt_partial_fst hQ_an.differentiableAt).const_mul 2).deriv
    have hmul : t * deriv g t = t * (2 * q.2 * deriv (fun u ↦ B (u, q.2 * t ^ 2)) q.1) := by
      change 1 * (4 * q.2 * t * deriv (fun v ↦ X (q.1, v)) (q.2 * t ^ 2)) + t * deriv g t = _
        at heq_d
      linear_combination heq_d - 4 * q.2 * t * (hFrob_uv (q.1, q.2 * t ^ 2) hwt).2 -
        2 * q.2 * t * hBu_t
    exact mul_left_cancel₀ ht0.ne' hmul
  have hcont_Bu0 : ContinuousOn (fun w ↦ deriv (fun u ↦ B (u, w.2)) w.1)
      (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :=
    fun w hw ↦ (analyticAt_partial_fst (hB_anOn w hw)).continuousAt.continuousWithinAt
  have hcont_Bu : ContinuousOn (fun t : ℝ ↦ 2 * q.2 * deriv (fun u ↦ B (u, q.2 * t ^ 2)) q.1)
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hcont_Bu0.comp (by fun_prop) fun _ ht ↦ pair_mul_sq_mem_ball hq_norm ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hg_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [← hg_deriv_pos t ht.1 ht.2.le]; exact (hg_diff t (Ioo_subset_Icc_self ht)).hasDerivAt)
    (hcont_Bu.intervalIntegrable_of_Icc zero_le_one)
  have hg1 : g 1 = 2 * P₀ q := by
    have hfr := (hFrob_uv q (hball_tgt hq)).1
    dsimp only [g, P₀, X, A] at *; simp only [one_pow, mul_one]; linarith
  rwa [hg1, show g 0 = 0 by simp [g], sub_zero] at hftc

private lemma exists_pullback_potential (h : IsCompatibleSquareRootPairAt F G x₀ α₀) :
    ∃ (f Ψ : ℝ × ℝ → ℝ),
      AnalyticAt ℝ f (x₀, α₀) ∧ AnalyticAt ℝ Ψ (x₀, α₀) ∧
      f (x₀, α₀) = 0 ∧
      Ψ (x₀, α₀) = 2 / deriv (fun α ↦ G (x₀, α)) α₀ ∧
      deriv (fun α ↦ f (x₀, α)) α₀ = 4 / deriv (fun α ↦ G (x₀, α)) α₀ ∧
      (∀ᶠ p in 𝓝 (x₀, α₀),
        f p = G p * (Ψ p) ^ 2 ∧
        deriv (fun x ↦ f (x, p.2)) p.1 = -2 * F p * Ψ p ∧
        deriv (fun α ↦ f (p.1, α)) p.2 = 2 * Ψ p) := by
  have ⟨hF, hG, hF0, hG0, hFx0, hGa0, hFrob⟩ := h
  have hGx0 := h.deriv_G_fst_eq_zero
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (F p, G p)
  have hΦ_an : AnalyticAt ℝ Φ (x₀, α₀) := hF.prod hG
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := cleOfMat2 h.jacobianDet_ne_zero
  have hΦ_fderiv : fderiv ℝ Φ (x₀, α₀) = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    rw [(hF.differentiableAt.hasFDerivAt.prodMk hG.differentiableAt.hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; apply Prod.ext
    · change fderiv ℝ F (x₀, α₀) (u, v) =
        deriv (fun x ↦ F (x, α₀)) x₀ * u + deriv (fun α ↦ F (x₀, α)) α₀ * v
      rw [fderiv_apply_eq_add hF.differentiableAt u v]; ring
    · change fderiv ℝ G (x₀, α₀) (u, v) =
        deriv (fun x ↦ G (x, α₀)) x₀ * u + deriv (fun α ↦ G (x₀, α)) α₀ * v
      rw [fderiv_apply_eq_add hG.differentiableAt u v]; ring
  obtain ⟨Θ, hΘ_coe, hbase_src, hsrc_sub, hΦ_anOn, hΘ_symm_anOn⟩ :=
    hΦ_an.exists_openPartialHomeomorph hΦ_fderiv
      (s := {p | frobeniusIntegrabilityCoeff F G p = 0}) hFrob
  have hΦ0 : Φ (x₀, α₀) = (0, 0) := Prod.ext hF0 hG0
  have hbase_tgt : (0, 0) ∈ Θ.target := by simpa [hΘ_coe, hΦ0] using Θ.map_source hbase_src
  let X := fun q ↦ (Θ.symm q).1; let A := fun q ↦ (Θ.symm q).2
  have hΘ_symm_an0 : AnalyticAt ℝ Θ.symm (0, 0) := hΘ_symm_anOn (0, 0) hbase_tgt
  have hX_an0 : AnalyticAt ℝ X (0, 0) := analyticAt_fst.comp hΘ_symm_an0
  have hA_an0 : AnalyticAt ℝ A (0, 0) := analyticAt_snd.comp hΘ_symm_an0
  let P₀ := fun q : ℝ × ℝ ↦ deriv (fun u ↦ A (u, q.2)) q.1 - q.1 * deriv (fun u ↦ X (u, q.2)) q.1
  let Q₀ := fun q : ℝ × ℝ ↦ deriv (fun v ↦ A (q.1, v)) q.2 - q.1 * deriv (fun v ↦ X (q.1, v)) q.2
  let B : ℝ × ℝ → ℝ := fun q ↦ 2 * Q₀ q
  have hB_an : AnalyticAt ℝ B (0, 0) :=
    analyticAt_const.mul ((analyticAt_partial_snd hA_an0).sub
      (analyticAt_fst.mul (analyticAt_partial_snd hX_an0)))
  have hsymm_fderiv0 : fderiv ℝ Θ.symm (0, 0) = (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    have hcomp : Θ.symm ∘ Φ =ᶠ[𝓝 (x₀, α₀)] id :=
      Filter.Eventually.mono (Θ.open_source.mem_nhds hbase_src) fun p hp ↦ by
        simpa [Function.comp_apply, Φ, hΘ_coe] using Θ.left_inv hp
    have hd1 : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm (0, 0)) (Φ (x₀, α₀)) := by
      rw [hΦ0]; exact hΘ_symm_an0.differentiableAt.hasFDerivAt
    have heq := (hd1.comp (x₀, α₀) (hΦ_fderiv ▸ hΦ_an.differentiableAt.hasFDerivAt)).unique
      ((hasFDerivAt_id (x₀, α₀)).congr_of_eventuallyEq hcomp)
    apply ContinuousLinearMap.ext; intro w
    simpa using congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ T (L.symm w)) heq
  have hB0 : B (0, 0) = 2 / deriv (fun α ↦ G (x₀, α)) α₀ := by
    have hAv0 : deriv (fun v ↦ A (0, v)) 0 = (fderiv ℝ Θ.symm (0, 0) (0, 1)).2 := by
      rw [(hasDerivAt_snd_of_differentiableAt hA_an0.differentiableAt).deriv]
      exact congrArg (fun T ↦ T (0, 1))
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (0, 0)
          hΘ_symm_an0.differentiableAt.hasFDerivAt).fderiv)
    have hLsymm_snd : (L.symm (0, 1)).2 = deriv (fun x ↦ F (x, α₀)) x₀ /
        (deriv (fun x ↦ F (x, α₀)) x₀ * deriv (fun α ↦ G (x₀, α)) α₀ -
          deriv (fun α ↦ F (x₀, α)) α₀ * deriv (fun x ↦ G (x, α₀)) x₀) := by
      change (-deriv (fun x ↦ G (x, α₀)) x₀ * 0 + deriv (fun x ↦ F (x, α₀)) x₀ * 1) / _ = _; ring
    simp only [B, Q₀, zero_mul, sub_zero, hAv0, hsymm_fderiv0, ContinuousLinearEquiv.coe_coe,
      hLsymm_snd, hGx0, mul_zero, sub_zero]
    field_simp [hFx0, hGa0]
  have hFrob_uv := fun (q : ℝ × ℝ) (hq : q ∈ Θ.target) ↦
    frobenius_curl_on_target Θ hΘ_coe hsrc_sub hΦ_anOn hΘ_symm_anOn hq
  obtain ⟨δ, hδ_pos, hball_tgt⟩ := Metric.isOpen_iff.mp Θ.open_target (0, 0) hbase_tgt
  let Ψ₀ := oddPotentialFactor B; let f₀ := oddPotentialSq B
  have hΨ₀_an : AnalyticAt ℝ Ψ₀ (0, 0) := analyticAt_oddPotentialFactor hB_an
  have hf₀_an : AnalyticAt ℝ f₀ (0, 0) := analyticAt_oddPotentialSq hB_an
  have hB_anOn : AnalyticOnNhd ℝ B (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) := fun q hq ↦ by
    have hq_an := hΘ_symm_anOn q (hball_tgt hq)
    exact analyticAt_const.mul ((analyticAt_partial_snd (analyticAt_snd.comp hq_an)).sub
      (analyticAt_fst.mul (analyticAt_partial_snd (analyticAt_fst.comp hq_an))))
  let f := fun p ↦ f₀ (Φ p); let Ψ := fun p ↦ Ψ₀ (Φ p)
  have hf_an : AnalyticAt ℝ f (x₀, α₀) := hf₀_an.comp_of_eq hΦ_an hΦ0
  have hΨ_an : AnalyticAt ℝ Ψ (x₀, α₀) := hΨ₀_an.comp_of_eq hΦ_an hΦ0
  have hf0 : f (x₀, α₀) = 0 := by simp [f, f₀, hΦ0, oddPotentialSq_def]
  have hΨ0 : Ψ (x₀, α₀) = 2 / deriv (fun α ↦ G (x₀, α)) α₀ := by
    simp [Ψ, Ψ₀, hΦ0, oddPotentialFactor_zero, hB0]
  have hev_eq : ∀ᶠ p in 𝓝 (x₀, α₀), f p = G p * (Ψ p) ^ 2 ∧
      deriv (fun x ↦ f (x, p.2)) p.1 = -2 * F p * Ψ p ∧
      deriv (fun α ↦ f (p.1, α)) p.2 = 2 * Ψ p := by
    filter_upwards [Θ.open_source.mem_nhds hbase_src,
      hΦ_an.continuousAt.eventually (hΦ0.symm ▸ Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ_pos),
      hΦ_an.continuousAt.eventually (hΦ0.symm ▸ hΨ₀_an.eventually_analyticAt)]
      with p hp_src hΦp_ball hΨ₀_anp
    refine ⟨rfl, ?_⟩
    set q := Φ p
    have hq_ball : q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      simpa [q, hΦ0, Metric.mem_ball] using hΦp_ball
    have hΨ_dv := oddPotentialFactor_radial_eq hB_anOn hq_ball
    have hΨ_du := oddPotentialFactor_du_of_frobenius Θ hball_tgt hΘ_symm_anOn hFrob_uv hq_ball
    have hF_anp : AnalyticAt ℝ F p := analyticAt_fst.comp (hΦ_anOn p hp_src)
    have hG_anp : AnalyticAt ℝ G p := analyticAt_snd.comp (hΦ_anOn p hp_src)
    have hfu : HasDerivAt (fun u ↦ f₀ (u, q.2)) (2 * Ψ₀ q * P₀ q) q.1 := by
      have h2 := ((hasDerivAt_partial_fst hΨ₀_anp.differentiableAt).pow 2).const_mul q.2
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
      rwa [show q.2 * (2 * Ψ₀ q * deriv (fun u ↦ Ψ₀ (u, q.2)) q.1) = 2 * Ψ₀ q * P₀ q by
        linear_combination Ψ₀ q * hΨ_du] at h2
    have hfv : HasDerivAt (fun v ↦ f₀ (q.1, v)) (2 * Ψ₀ q * Q₀ q) q.2 := by
      have h2 : HasDerivAt (fun v ↦ v * (Ψ₀ (q.1, v)) ^ 2)
          (1 * (Ψ₀ q) ^ 2 + q.2 * (2 * Ψ₀ q * deriv (fun v ↦ Ψ₀ (q.1, v)) q.2)) q.2 := by
        simpa [pow_one] using HasDerivAt.fun_mul (hasDerivAt_id q.2)
          ((hasDerivAt_partial_snd hΨ₀_anp.differentiableAt).pow 2)
      rwa [show 1 * (Ψ₀ q) ^ 2 + q.2 * (2 * Ψ₀ q * deriv (fun v ↦ Ψ₀ (q.1, v)) q.2) =
          2 * Ψ₀ q * Q₀ q by dsimp only [B] at hΨ_dv; linear_combination Ψ₀ q * hΨ_dv] at h2
    have hf₀_anq : AnalyticAt ℝ f₀ q := analyticAt_snd.mul (hΨ₀_anp.pow 2)
    have hcomp_id : Θ.symm ∘ Φ =ᶠ[𝓝 p] id :=
      Filter.Eventually.mono (Θ.open_source.mem_nhds hp_src) fun w hw ↦ by
        simpa [Function.comp_apply, Φ, hΘ_coe] using Θ.left_inv hw
    have hX_anq : AnalyticAt ℝ X q := analyticAt_fst.comp (hΘ_symm_anOn q (hball_tgt hq_ball))
    have hA_anq : AnalyticAt ℝ A q := analyticAt_snd.comp (hΘ_symm_anOn q (hball_tgt hq_ball))
    have chain_x (H : ℝ × ℝ → ℝ) (hH : DifferentiableAt ℝ H q) :=
      hasDerivAt_comp_pair hH (hasDerivAt_partial_fst hF_anp.differentiableAt)
        (hasDerivAt_partial_fst hG_anp.differentiableAt)
    have chain_a (H : ℝ × ℝ → ℝ) (hH : DifferentiableAt ℝ H q) :=
      hasDerivAt_comp_pair hH (hasDerivAt_partial_snd hF_anp.differentiableAt)
        (hasDerivAt_partial_snd hG_anp.differentiableAt)
    have htend_x : ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 := by fun_prop
    have htend_a : ContinuousAt (fun α : ℝ ↦ (p.1, α)) p.2 := by fun_prop
    have hXx := (chain_x X hX_anq.differentiableAt).unique
      ((hasDerivAt_id p.1).congr_of_eventuallyEq
        ((htend_x.eventually hcomp_id).mono fun _ hx ↦ congrArg Prod.fst hx))
    have hAx := (chain_x A hA_anq.differentiableAt).unique
      ((hasDerivAt_const p.1 p.2).congr_of_eventuallyEq
        ((htend_x.eventually hcomp_id).mono fun _ hx ↦ by simpa [A, Φ] using congrArg Prod.snd hx))
    have hXa := (chain_a X hX_anq.differentiableAt).unique
      ((hasDerivAt_const p.2 p.1).congr_of_eventuallyEq
        ((htend_a.eventually hcomp_id).mono fun _ hα ↦ by simpa [X, Φ] using congrArg Prod.fst hα))
    have hAa := (chain_a A hA_anq.differentiableAt).unique
      ((hasDerivAt_id p.2).congr_of_eventuallyEq
        ((htend_a.eventually hcomp_id).mono fun _ hα ↦ congrArg Prod.snd hα))
    refine ⟨by rw [(chain_x f₀ hf₀_anq.differentiableAt).deriv, hfu.deriv, hfv.deriv]
               dsimp only [P₀, Q₀, Ψ, q, Φ]
               linear_combination 2 * Ψ₀ (F p, G p) * hAx - 2 * F p * Ψ₀ (F p, G p) * hXx,
      by rw [(chain_a f₀ hf₀_anq.differentiableAt).deriv, hfu.deriv, hfv.deriv]
         dsimp only [P₀, Q₀, Ψ, q, Φ]
         linear_combination 2 * Ψ₀ (F p, G p) * hAa - 2 * F p * Ψ₀ (F p, G p) * hXa⟩
  exact ⟨f, Ψ, hf_an, hΨ_an, hf0, hΨ0, by rw [hev_eq.self_of_nhds.2.2, hΨ0]; ring, hev_eq⟩

/-! ### 3. Existence, Germ Uniqueness, and Two-Branch Classification -/

/-- Helper: a real function with vanishing derivative on `Metric.ball c r` is constant there. -/
private lemma eq_of_deriv_eq_zero_on_ball {g : ℝ → ℝ} {c r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball c r) (hdiff : ∀ w ∈ Metric.ball c r, DifferentiableAt ℝ g w)
    (hderiv : ∀ w ∈ Metric.ball c r, deriv g w = 0) : g x = g c :=
  (convex_ball c r).is_const_of_fderivWithin_eq_zero
    (fun w hw ↦ (hdiff w hw).differentiableWithinAt)
    (fun w hw ↦ by
      rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hw) (hdiff w hw)]
      ext; simp [fderiv_eq_smul_deriv, hderiv w hw])
    hx (Metric.mem_ball_self hr)

/-- Helper: every real-analytic solution `φ` near `0` of `(φ')^2 = 4 φ` with `φ(0) = 0` agrees near
`0` with either `0` or `y ↦ y ^ 2`. -/
private lemma analyticAt_sq_deriv_eq_four_mul {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0)
    (hφ0 : φ 0 = 0) (heq : ∀ᶠ y in 𝓝 (0 : ℝ), (deriv φ y) ^ 2 = 4 * φ y) :
    (φ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ)) ∨ (φ =ᶠ[𝓝 (0 : ℝ)] fun y ↦ y ^ 2) := by
  have hφ'_an : AnalyticAt ℝ (deriv φ) 0 := hφ.deriv
  have hφ''_an : AnalyticAt ℝ (deriv (deriv φ)) 0 := hφ'_an.deriv
  have hprod : ∀ᶠ y in 𝓝 (0 : ℝ), deriv φ y * (deriv (deriv φ) y - 2) = 0 := by
    filter_upwards [heq.eventually_nhds, hφ.eventually_analyticAt,
      hφ'_an.eventually_analyticAt] with y hy hφy hφ'y
    have hdL : HasDerivAt (fun t ↦ (deriv φ t) ^ 2) (2 * deriv φ y * deriv (deriv φ) y) y := by
      simpa [pow_one] using HasDerivAt.fun_pow hφ'y.differentiableAt.hasDerivAt 2
    have hdR : HasDerivAt (fun t ↦ 4 * φ t) (4 * deriv φ y) y :=
      hφy.differentiableAt.hasDerivAt.const_mul 4
    have hdu := hdL.unique (hdR.congr_of_eventuallyEq hy)
    linarith
  have hzero_d0 : deriv φ 0 = 0 := by
    have h0 := heq.self_of_nhds; rw [hφ0, mul_zero] at h0; exact sq_eq_zero_iff.mp h0
  rcases hφ'_an.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · left
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (h1.and hφ.eventually_analyticAt)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with y hy
    rw [eq_of_deriv_eq_zero_on_ball hr hy (fun w hw ↦ (hsub hw).2.differentiableAt)
      (fun w hw ↦ (hsub hw).1), hφ0]
  · right
    have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), deriv (deriv φ) y - 2 = 0 := by
      have hpunc : ∀ᶠ y in 𝓝[≠] (0 : ℝ), deriv (deriv φ) y - 2 = 0 := by
        filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds hprod] with y hy1 hy2
        exact (mul_eq_zero.mp hy2).resolve_left hy1
      have h0 : deriv (deriv φ) 0 - 2 = 0 :=
        tendsto_nhds_unique ((hφ''_an.sub analyticAt_const).continuousAt.continuousWithinAt)
          (tendsto_const_nhds.congr' (hpunc.mono fun _ ht ↦ ht.symm))
      rw [eventually_nhdsWithin_iff] at hpunc
      filter_upwards [hpunc] with y hy
      rcases eq_or_ne y 0 with rfl | hne
      · exact h0
      · exact hy hne
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
      (h2.and (hφ.eventually_analyticAt.and hφ'_an.eventually_analyticAt))
    have hd1 : ∀ z ∈ Metric.ball (0 : ℝ) r, deriv φ z - 2 * z = 0 := fun z hz ↦ by
      have hconst := eq_of_deriv_eq_zero_on_ball (g := fun t ↦ deriv φ t - 2 * t) hr hz
        (fun w hw ↦ (hsub hw).2.2.differentiableAt.sub (differentiableAt_id.const_mul 2))
        (fun w hw ↦ by
          have hd : HasDerivAt (fun t ↦ deriv φ t - 2 * t) (deriv (deriv φ) w - 2) w := by
            simpa using HasDerivAt.fun_sub (hsub hw).2.2.differentiableAt.hasDerivAt
              ((hasDerivAt_id' w).const_mul 2)
          rw [hd.deriv, (hsub hw).1])
      simpa [hzero_d0] using hconst
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with y hy
    have hconst := eq_of_deriv_eq_zero_on_ball (g := fun t ↦ φ t - t ^ 2) hr hy
      (fun w hw ↦ (hsub hw).2.1.differentiableAt.sub (differentiableAt_pow 2))
      (fun w hw ↦ by
        have hd : HasDerivAt (fun t ↦ φ t - t ^ 2) (deriv φ w - 2 * w) w := by
          simpa [pow_one] using HasDerivAt.fun_sub (hsub hw).2.1.differentiableAt.hasDerivAt
            (hasDerivAt_pow 2 w)
        rw [hd.deriv, hd1 w hw])
    linarith [hφ0]

/-- Helper: complete two-branch characterization via the pullback potential `(f, Ψ)`. -/
private lemma pullback_potential_classification
    {f Ψ : ℝ × ℝ → ℝ} (hf_an : AnalyticAt ℝ f (x₀, α₀)) (hf0 : f (x₀, α₀) = 0)
    (hev : ∀ᶠ p in 𝓝 (x₀, α₀),
      f p = G p * (Ψ p) ^ 2 ∧
      deriv (fun x ↦ f (x, p.2)) p.1 = -2 * F p * Ψ p ∧
      deriv (fun α ↦ f (p.1, α)) p.2 = 2 * Ψ p)
    {β : ℝ × ℝ → ℝ} (hβ_an : AnalyticAt ℝ β (x₀, 0)) (hβ0 : β (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hβ_sol : IsSquareRootPDESolOn F G U β) :
    (∀ᶠ p in 𝓝 (x₀, 0), f (p.1, β p) = 0) ∨
      (∀ᶠ p in 𝓝 (x₀, 0), f (p.1, β p) = p.2 ^ 2) := by
  let hfun : ℝ × ℝ → ℝ := fun p ↦ f (p.1, β p)
  have hcomp_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.1, β p)) (x₀, 0) :=
    analyticAt_fst.prod hβ_an
  have hcomp0 : (x₀, β (x₀, 0)) = (x₀, α₀) := by rw [hβ0]
  have hh_an : AnalyticAt ℝ hfun (x₀, 0) := hf_an.comp_of_eq hcomp_an hcomp0
  have hh_derivs : ∀ᶠ p in 𝓝 (x₀, 0),
      deriv (fun x ↦ hfun (x, p.2)) p.1 = 0 ∧
      (deriv (fun y ↦ hfun (p.1, y)) p.2) ^ 2 = 4 * hfun p := by
    have hev_p := hcomp_an.continuousAt.eventually (hcomp0.symm ▸ hev)
    have hfan_p := hcomp_an.continuousAt.eventually (hcomp0.symm ▸ hf_an.eventually_analyticAt)
    filter_upwards [hU_open.mem_nhds hU_mem, hβ_an.eventually_analyticAt, hfan_p, hev_p]
      with p hpU hβp hfp hevp
    have hβx := hasDerivAt_fst_of_differentiableAt hβp.differentiableAt
    rw [← hβx.deriv] at hβx
    have hβy := hasDerivAt_snd_of_differentiableAt hβp.differentiableAt
    rw [← hβy.deriv] at hβy
    have hdx := hasDerivAt_comp_pair hfp.differentiableAt (hasDerivAt_id' p.1) hβx
    have hdy := hasDerivAt_comp_pair hfp.differentiableAt (hasDerivAt_const p.2 p.1) hβy
    have hsol := hβ_sol.2 p hpU
    refine ⟨by change deriv (fun x ↦ f (x, β (x, p.2))) p.1 = 0
               rw [hdx.deriv, hevp.2.1, hevp.2.2, hsol.1]; ring, ?_⟩
    have hdy' : deriv (fun y ↦ hfun (p.1, y)) p.2 =
        2 * Ψ (p.1, β p) * deriv (fun y ↦ β (p.1, y)) p.2 := by
      change deriv (fun y ↦ f (p.1, β (p.1, y))) p.2 = _; rw [hdy.deriv, hevp.2.2]; ring
    rw [hdy']
    calc (2 * Ψ (p.1, β p) * deriv (fun y ↦ β (p.1, y)) p.2) ^ 2
        = 4 * (Ψ (p.1, β p)) ^ 2 * (deriv (fun y ↦ β (p.1, y)) p.2) ^ 2 := by ring
      _ = 4 * (Ψ (p.1, β p)) ^ 2 * G (p.1, β p) := by rw [hsol.2]
      _ = 4 * hfun p := by dsimp only [hfun]; rw [hevp.1]; ring
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hh_derivs.and hh_an.eventually_analyticAt)
  have hx_indep : ∀ p ∈ Metric.ball (x₀, (0 : ℝ)) r, hfun p = hfun (x₀, p.2) := fun p hp ↦ by
    have hp_norm : max |p.1 - x₀| |p.2| < r := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp
    have hmem (x : ℝ) (hx : x ∈ Metric.ball x₀ r) : (x, p.2) ∈ Metric.ball (x₀, (0 : ℝ)) r := by
      have hx' : |x - x₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using
        max_lt hx' (lt_of_le_of_lt (le_max_right _ _) hp_norm)
    exact eq_of_deriv_eq_zero_on_ball (g := fun x ↦ hfun (x, p.2)) hr
      (by simpa [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp_norm)
      (fun x hx ↦ (hasDerivAt_fst_of_differentiableAt
        (hball (hmem x hx)).2.differentiableAt).differentiableAt)
      (fun x hx ↦ (hball (hmem x hx)).1.1)
  let φ : ℝ → ℝ := fun y ↦ hfun (x₀, y)
  have hφ_an : AnalyticAt ℝ φ 0 := hh_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hφ0 : φ 0 = 0 := by simp [φ, hfun, hβ0, hf0]
  have hφ_ode : ∀ᶠ y in 𝓝 (0 : ℝ), (deriv φ y) ^ 2 = 4 * φ y :=
    ((show ContinuousAt (fun y : ℝ ↦ (x₀, y)) 0 by fun_prop).eventually hh_derivs).mono
      fun _ hy ↦ hy.2
  have htend2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2) (x₀, 0) := by fun_prop
  rcases analyticAt_sq_deriv_eq_four_mul hφ_an hφ0 hφ_ode with h0 | hsq
  · left
    filter_upwards [Metric.ball_mem_nhds (x₀, (0 : ℝ)) hr, htend2.eventually h0] with p hp hpy
    rw [show f (p.1, β p) = hfun p from rfl, hx_indep p hp]; exact hpy
  · right
    filter_upwards [Metric.ball_mem_nhds (x₀, (0 : ℝ)) hr, htend2.eventually hsq] with p hp hpy
    rw [show f (p.1, β p) = hfun p from rfl, hx_indep p hp]; exact hpy

/-- Helper: a non-trivial (`∂_y α ≢ 0`) real-analytic solution must lie on the `f(x, α) = y²`
branch. -/
private lemma pullback_potential_sq_of_nontriv (h : IsCompatibleSquareRootPairAt F G x₀ α₀)
    {f Ψ : ℝ × ℝ → ℝ} (hf_an : AnalyticAt ℝ f (x₀, α₀)) (hΨ_an : AnalyticAt ℝ Ψ (x₀, α₀))
    (hf0 : f (x₀, α₀) = 0) (hΨ0 : Ψ (x₀, α₀) = 2 / deriv (fun α ↦ G (x₀, α)) α₀)
    (hev : ∀ᶠ p in 𝓝 (x₀, α₀),
      f p = G p * (Ψ p) ^ 2 ∧
      deriv (fun x ↦ f (x, p.2)) p.1 = -2 * F p * Ψ p ∧
      deriv (fun α ↦ f (p.1, α)) p.2 = 2 * Ψ p)
    {β : ℝ × ℝ → ℝ} (hβ_an : AnalyticAt ℝ β (x₀, 0)) (hβ0 : β (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hβ_sol : IsSquareRootPDESolOn F G U β)
    (hβ_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ β (p.1, y)) p.2 = 0) :
    ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, β p) = p.2 ^ 2 := by
  rcases pullback_potential_classification hf_an hf0 hev hβ_an hβ0 hU_open hU_mem
      hβ_sol with h0 | hsq
  · exfalso; apply hβ_nontriv
    have hcomp_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.1, β p)) (x₀, 0) :=
      analyticAt_fst.prod hβ_an
    have hcomp0 : (x₀, β (x₀, 0)) = (x₀, α₀) := by rw [hβ0]
    have hΨ_ne : ∀ᶠ p in 𝓝 (x₀, 0), Ψ (p.1, β p) ≠ 0 :=
      (hΨ_an.comp_of_eq hcomp_an hcomp0).continuousAt.eventually_ne
        (by simpa [Function.comp_apply, hβ0, hΨ0] using div_ne_zero two_ne_zero h.2.2.2.2.2.1)
    filter_upwards [hU_open.mem_nhds hU_mem, h0,
      hcomp_an.continuousAt.eventually (hcomp0.symm ▸ hev), hΨ_ne] with p hpU hf0p hevp hΨp
    have hG0 : G (p.1, β p) = 0 :=
      (mul_eq_zero.mp (by rw [← hevp.1]; exact hf0p)).resolve_right (pow_ne_zero 2 hΨp)
    exact sq_eq_zero_iff.mp (by rw [(hβ_sol.2 p hpU).2, hG0])
  · exact hsq

/-- **Existence and germ uniqueness for compatible square-root PDE systems**: near a compatible
singular point `(x₀, α₀)`, there exists a real-analytic even solution `α` with `α (x₀, 0) = α₀`
and `∂_y α ≢ 0` near `(x₀, 0)`, and any other real-analytic solution `β` with `β (x₀, 0) = α₀`
and `∂_y β ≢ 0` agrees with `α` on a neighborhood of `(x₀, 0)`. -/
theorem exists_unique_analyticAt_sol (h : IsCompatibleSquareRootPairAt F G x₀ α₀) :
    ∃ α : ℝ × ℝ → ℝ,
      AnalyticAt ℝ α (x₀, 0) ∧
      α (x₀, 0) = α₀ ∧
      (∀ p : ℝ × ℝ, α (p.1, -p.2) = α p) ∧
      (∃ U : Set (ℝ × ℝ), IsOpen U ∧ (x₀, 0) ∈ U ∧ IsSquareRootPDESolOn F G U α) ∧
      (¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ α (p.1, y)) p.2 = 0) ∧
      ∀ β : ℝ × ℝ → ℝ, AnalyticAt ℝ β (x₀, 0) → β (x₀, 0) = α₀ →
        (∃ U : Set (ℝ × ℝ), IsOpen U ∧ (x₀, 0) ∈ U ∧ IsSquareRootPDESolOn F G U β) →
        (¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ β (p.1, y)) p.2 = 0) →
        β =ᶠ[𝓝 (x₀, 0)] α := by
  obtain ⟨f, Ψ, hf_an, hΨ_an, hf0, hΨ0, hfa0, hev⟩ := h.exists_pullback_potential
  let H : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ f (z.1.1, z.2) - z.1.2 ^ 2
  have hH_an : AnalyticAt ℝ H ((x₀, 0), α₀) :=
    (hf_an.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).sub
      ((analyticAt_snd.comp analyticAt_fst).pow 2)
  have hH0 : H ((x₀, 0), α₀) = 0 := by simp [H, hf0]
  have hH_da : deriv (fun α ↦ H ((x₀, 0), α)) α₀ ≠ 0 := by
    have : (fun α ↦ H ((x₀, 0), α)) = fun α ↦ f (x₀, α) - 0 ^ 2 := rfl
    simp only [this, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, hfa0]
    exact div_ne_zero (by norm_num) h.2.2.2.2.2.1
  obtain ⟨α₁, hα₁_an, hα₁0, hα₁_zero, hα₁_iff⟩ :=
    hH_an.exists_analyticAt_eventually_eq_zero_iff hH0 hH_da
  let α : ℝ × ℝ → ℝ := fun p ↦ (α₁ p + α₁ (p.1, -p.2)) / 2
  have hα₁_even : (fun p : ℝ × ℝ ↦ α₁ (p.1, -p.2)) =ᶠ[𝓝 (x₀, 0)] α₁ := by
    have hflip : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, -p.2)) (x₀, 0) := by fun_prop
    have hpair : ContinuousAt (fun p : ℝ × ℝ ↦ (p, α₁ (p.1, -p.2))) (x₀, 0) :=
      continuousAt_id.prodMk (hα₁_an.continuousAt.comp_of_eq hflip (by simp))
    have hzero_flip : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, α₁ (p.1, -p.2)) - p.2 ^ 2 = 0 := by
      filter_upwards [hflip.eventually (by simpa [neg_zero] using hα₁_zero)] with p hp
      simpa [H] using hp
    filter_upwards [hzero_flip, hpair.eventually (by simpa [neg_zero, hα₁0] using hα₁_iff)]
      with p hp0 hpiff
    exact (hpiff.mp hp0).symm
  have hα_eq : α =ᶠ[𝓝 (x₀, 0)] α₁ := hα₁_even.mono fun _ hp ↦ by dsimp only [α]; linarith
  have hα_an : AnalyticAt ℝ α (x₀, 0) := hα₁_an.congr hα_eq.symm
  have hα0 : α (x₀, 0) = α₀ := by simp [α, hα₁0]
  have hα_even : ∀ p : ℝ × ℝ, α (p.1, -p.2) = α p := fun p ↦ by simp [α, add_comm]
  have hα_zero : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, α p) = p.2 ^ 2 := by
    filter_upwards [hα_eq, hα₁_zero] with p hp1 hp2
    rw [hp1]; linarith [show f (p.1, α₁ p) - p.2 ^ 2 = 0 from hp2]
  have hcomp_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.1, α p)) (x₀, 0) := analyticAt_fst.prod hα_an
  have hcomp0 : (x₀, α (x₀, 0)) = (x₀, α₀) := by rw [hα0]
  have hΨ_ne0 : ∀ᶠ p in 𝓝 (x₀, 0), Ψ (p.1, α p) ≠ 0 :=
    (hΨ_an.comp_of_eq hcomp_an hcomp0).continuousAt.eventually_ne
      (by simpa [Function.comp_apply, hα0, hΨ0] using div_ne_zero two_ne_zero h.2.2.2.2.2.1)
  have hsol_ev : ∀ᶠ p in 𝓝 (x₀, 0),
      AnalyticAt ℝ α p ∧ deriv (fun x ↦ α (x, p.2)) p.1 = F (p.1, α p) ∧
      deriv (fun y ↦ α (p.1, y)) p.2 * Ψ (p.1, α p) = p.2 ∧
      (deriv (fun y ↦ α (p.1, y)) p.2) ^ 2 = G (p.1, α p) := by
    filter_upwards [hα_zero.eventually_nhds, hα_an.eventually_analyticAt,
      hcomp_an.continuousAt.eventually (hcomp0.symm ▸ hf_an.eventually_analyticAt),
      hcomp_an.continuousAt.eventually (hcomp0.symm ▸ hev), hΨ_ne0] with p hzero hαp hfp hevp hΨp
    have hdx := hasDerivAt_comp_pair hfp.differentiableAt (hasDerivAt_id' p.1)
      (hasDerivAt_partial_fst hαp.differentiableAt)
    have hdy := hasDerivAt_comp_pair hfp.differentiableAt (hasDerivAt_const p.2 p.1)
      (hasDerivAt_partial_snd hαp.differentiableAt)
    have eqx := hdx.unique ((hasDerivAt_const p.1 (p.2 ^ 2)).congr_of_eventuallyEq
      ((show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually hzero))
    have eqy := hdy.unique (by
      simpa [pow_one] using (hasDerivAt_pow 2 p.2).congr_of_eventuallyEq
        ((show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually hzero))
    rw [hevp.2.1, hevp.2.2] at eqx; rw [hevp.2.2] at eqy
    have hfx_eq : deriv (fun x ↦ α (x, p.2)) p.1 = F (p.1, α p) := by
      have hmul : 2 * Ψ (p.1, α p) *
          (deriv (fun x ↦ α (x, p.2)) p.1 - F (p.1, α p)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hΨp)]
    have hdy_eq : deriv (fun y ↦ α (p.1, y)) p.2 * Ψ (p.1, α p) = p.2 := by linarith
    have hsq_eq : (deriv (fun y ↦ α (p.1, y)) p.2) ^ 2 = G (p.1, α p) := by
      have hmul : (Ψ (p.1, α p)) ^ 2 *
          ((deriv (fun y ↦ α (p.1, y)) p.2) ^ 2 - G (p.1, α p)) = 0 := by
        linear_combination (deriv (fun y ↦ α (p.1, y)) p.2 * Ψ (p.1, α p) + p.2) * hdy_eq -
          hzero.self_of_nhds + hevp.1
      linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hΨp)]
    exact ⟨hαp, hfx_eq, hdy_eq, hsq_eq⟩
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := eventually_nhds_iff.mp hsol_ev
  have hα_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ α (p.1, y)) p.2 = 0 := by
    intro hzero
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hzero.and hsol_ev)
    have hmem : dist (x₀, r / 2) (x₀, (0 : ℝ)) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
        abs_of_pos (half_pos hr), max_eq_right (half_pos hr).le]; linarith
    have ⟨hd0, _, _, hmul, _⟩ := hball hmem
    rw [hd0, zero_mul] at hmul; linarith [half_pos hr]
  refine ⟨α, hα_an, hα0, hα_even, ⟨U, hU_open, hU_mem,
    fun p hp ↦ (hU_sub p hp).1.differentiableAt.differentiableWithinAt,
    fun p hp ↦ ⟨(hU_sub p hp).2.1, (hU_sub p hp).2.2.2⟩⟩, hα_nontriv, ?_⟩
  intro β hβ_an hβ0 ⟨V, hV_open, hV_mem, hβ_sol⟩ hβ_nontriv
  have hsq := h.pullback_potential_sq_of_nontriv hf_an hΨ_an hf0 hΨ0 hev hβ_an hβ0 hV_open hV_mem
    hβ_sol hβ_nontriv
  filter_upwards [hsq, (continuousAt_id.prodMk hβ_an.continuousAt).eventually
    (by simpa [hβ0] using hα₁_iff), hα_eq] with p hp_sq hp_iff hp_α
  rw [hp_α, ← (show H (p, β p) = 0 ↔ α₁ p = β p from hp_iff).mp (by dsimp only [H]; linarith)]

/-- The `y`-independent branch `(x, y) ↦ α (x, 0)` obtained from a real-analytic solution `α`
satisfies `G(x, α(x, 0)) = 0` near `x₀` and solves the compatible square-root PDE system on an open
neighborhood of `(x₀, 0)`. -/
theorem yIndep_sol (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α) :
    (∀ᶠ x in 𝓝 x₀, G (x, α (x, 0)) = 0) ∧
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (x₀, 0) ∈ V ∧
      IsSquareRootPDESolOn F G V (fun p ↦ α (p.1, 0)) := by
  obtain ⟨f, Ψ, hf_an, hΨ_an, hf0, hΨ0, _, hev⟩ := h.exists_pullback_potential
  have hf_x0 : ∀ᶠ x in 𝓝 x₀, f (x, α (x, 0)) = 0 := by
    have htend : ContinuousAt (fun x : ℝ ↦ (x, (0 : ℝ))) x₀ := by fun_prop
    rcases pullback_potential_classification hf_an hf0 hev hα_an hα0 hU_open hU_mem hα_sol
      with h0 | hsq
    · exact htend.eventually h0
    · exact (htend.eventually hsq).mono fun _ hx ↦ by simpa using hx
  have hcomp_x : AnalyticAt ℝ (fun x : ℝ ↦ (x, α (x, 0))) x₀ :=
    analyticAt_id.prod (hα_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hcomp_x0 : (x₀, α (x₀, 0)) = (x₀, α₀) := by rw [hα0]
  have hΨ_ne0 : ∀ᶠ x in 𝓝 x₀, Ψ (x, α (x, 0)) ≠ 0 :=
    (hΨ_an.comp_of_eq hcomp_x hcomp_x0).continuousAt.eventually_ne
      (by simpa [Function.comp_apply, hα0, hΨ0] using div_ne_zero two_ne_zero h.2.2.2.2.2.1)
  have hG0 : ∀ᶠ x in 𝓝 x₀, G (x, α (x, 0)) = 0 := by
    filter_upwards [hf_x0, hcomp_x.continuousAt.eventually (hcomp_x0.symm ▸ hev), hΨ_ne0]
      with x hfx hevx hΨx
    exact (mul_eq_zero.mp (hevx.1.symm.trans hfx)).resolve_right (pow_ne_zero 2 hΨx)
  refine ⟨hG0, ?_⟩
  have hβ_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ α (p.1, 0)) (x₀, 0) :=
    hα_an.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl
  have hsol_ev : ∀ᶠ p in 𝓝 (x₀, 0),
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ α (q.1, 0)) p ∧
      deriv (fun x ↦ α (x, 0)) p.1 = F (p.1, α (p.1, 0)) ∧
      (deriv (fun _ : ℝ ↦ α (p.1, 0)) p.2) ^ 2 = G (p.1, α (p.1, 0)) := by
    filter_upwards [hβ_an.eventually_analyticAt,
      (show ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ))) (x₀, 0) by fun_prop).eventually
        (hU_open.mem_nhds hU_mem),
      (show ContinuousAt (fun p : ℝ × ℝ ↦ p.1) (x₀, 0) by fun_prop).eventually hG0]
      with p hβp hpU hGp
    exact ⟨hβp, (hα_sol.2 (p.1, 0) hpU).1, by simp [hGp]⟩
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := eventually_nhds_iff.mp hsol_ev
  exact ⟨V, hV_open, hV_mem, fun p hp ↦ (hV_sub p hp).1.differentiableAt.differentiableWithinAt,
    fun p hp ↦ ⟨(hV_sub p hp).2.1, (hV_sub p hp).2.2⟩⟩

/-- **Complete two-branch classification**: every real-analytic solution `β` near `(x₀, 0)` with
`β (x₀, 0) = α₀` agrees near `(x₀, 0)` either with the non-trivial solution `α` or with the
`y`-independent branch `(x, y) ↦ α (x, 0)`. -/
theorem eventuallyEq_or_eventuallyEq_yIndep (h : IsCompatibleSquareRootPairAt F G x₀ α₀)
    {α β : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α)
    (hα_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ α (p.1, y)) p.2 = 0)
    (hβ_an : AnalyticAt ℝ β (x₀, 0)) (hβ0 : β (x₀, 0) = α₀)
    {V : Set (ℝ × ℝ)} (hV_open : IsOpen V) (hV_mem : (x₀, 0) ∈ V)
    (hβ_sol : IsSquareRootPDESolOn F G V β) :
    (β =ᶠ[𝓝 (x₀, 0)] α) ∨ (β =ᶠ[𝓝 (x₀, 0)] fun p ↦ α (p.1, 0)) := by
  by_cases hβ_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ β (p.1, y)) p.2 = 0
  · left
    obtain ⟨_, _, _, _, _, _, huniq⟩ := h.exists_unique_analyticAt_sol
    exact (huniq β hβ_an hβ0 ⟨V, hV_open, hV_mem, hβ_sol⟩ hβ_nontriv).trans
      (huniq α hα_an hα0 ⟨U, hU_open, hU_mem, hα_sol⟩ hα_nontriv).symm
  · right
    obtain ⟨f, Ψ, hf_an, hΨ_an, hf0, hΨ0, hfa0, hev⟩ := h.exists_pullback_potential
    have hα_sq := h.pullback_potential_sq_of_nontriv hf_an hΨ_an hf0 hΨ0 hev hα_an hα0 hU_open
      hU_mem hα_sol hα_nontriv
    have hf_da : deriv (fun a ↦ f (x₀, a)) α₀ ≠ 0 := by
      rw [hfa0]; exact div_ne_zero (by norm_num) h.2.2.2.2.2.1
    obtain ⟨γ₀, _, _, _, hγ₀_iff⟩ := hf_an.exists_analyticAt_eventually_eq_zero_iff hf0 hf_da
    have hαx0_eq : (fun p : ℝ × ℝ ↦ α (p.1, 0)) =ᶠ[𝓝 (x₀, 0)] fun p ↦ γ₀ p.1 := by
      have htend : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ))) (x₀, 0) := by fun_prop
      filter_upwards [htend.eventually hα_sq,
        (continuousAt_fst.prodMk (hα_an.continuousAt.comp_of_eq htend rfl)).eventually
          (by simpa [hα0] using hγ₀_iff)] with p hp hiff
      exact (hiff.mp (by simpa using hp)).symm
    have hβ_f0 : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, β p) = 0 := by
      have hdy0 : ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ β (p.1, y)) p.2 = 0 := of_not_not hβ_nontriv
      have hcomp_β : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.1, β p)) (x₀, 0) := analyticAt_fst.prod hβ_an
      have hcomp_β0 : (x₀, β (x₀, 0)) = (x₀, α₀) := by rw [hβ0]
      filter_upwards [hV_open.mem_nhds hV_mem, hdy0,
        hcomp_β.continuousAt.eventually (hcomp_β0.symm ▸ hev)] with p hpV hdy hevp
      rw [hevp.1, ← (hβ_sol.2 p hpV).2, hdy]; ring
    filter_upwards [hβ_f0, (continuousAt_fst.prodMk hβ_an.continuousAt).eventually
      (by simpa [hβ0] using hγ₀_iff), hαx0_eq] with p hp hiff hα0p
    rw [hα0p, ← hiff.mp hp]

/-! ### 4. Second Derivatives, Quadratic Bounds, Strict Local Minimum, and Non-Extremum -/

/-- First `x`-partial derivative at `(x₀, 0)` vanishes: `∂_x α(x₀, 0) = 0`. -/
theorem deriv_fst_at_base (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα0 : α (x₀, 0) = α₀) {U : Set (ℝ × ℝ)} (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α) : deriv (fun x ↦ α (x, 0)) x₀ = 0 := by
  rw [(hα_sol.2 (x₀, 0) hU_mem).1, hα0, h.2.2.1]

/-- First `y`-partial derivative at `(x₀, 0)` vanishes: `∂_y α(x₀, 0) = 0`. -/
theorem deriv_snd_at_base (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα0 : α (x₀, 0) = α₀) {U : Set (ℝ × ℝ)} (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α) : deriv (fun y ↦ α (x₀, y)) 0 = 0 := by
  have hsq := (hα_sol.2 (x₀, 0) hU_mem).2; rw [hα0, h.2.2.2.1] at hsq; exact sq_eq_zero_iff.mp hsq

/-- Pure second `x`-derivative at `(x₀, 0)`: `∂_{xx} α(x₀, 0) = F_x(x₀, α₀)`. -/
theorem deriv2_fst_at_base (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α) :
    deriv (fun x ↦ deriv (fun u ↦ α (u, 0)) x) x₀ = deriv (fun x ↦ F (x, α₀)) x₀ := by
  have hev : (fun x ↦ deriv (fun u ↦ α (u, 0)) x) =ᶠ[𝓝 x₀] fun x ↦ F (x, α (x, 0)) :=
    ((show ContinuousAt (fun x : ℝ ↦ (x, (0 : ℝ))) x₀ by fun_prop).eventually
      (hU_open.mem_nhds hU_mem)).mono fun x hx ↦ (hα_sol.2 (x, 0) hx).1
  have hd := hasDerivAt_comp_pair (by rw [hα0]; exact h.1.differentiableAt) (hasDerivAt_id' x₀)
    (hasDerivAt_partial_fst hα_an.differentiableAt)
  rw [hα0] at hd
  rw [(hd.congr_of_eventuallyEq hev).deriv, h.deriv_fst_at_base hα0 hU_mem hα_sol]; ring

/-- Mixed second derivative at `(x₀, 0)` vanishes: `∂_{yx} α(x₀, 0) = 0`. -/
theorem deriv2_fst_snd_at_base (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α) :
    deriv (fun y ↦ deriv (fun x ↦ α (x, y)) x₀) 0 = 0 := by
  have hev : (fun y ↦ deriv (fun x ↦ α (x, y)) x₀) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ F (x₀, α (x₀, y)) :=
    ((show ContinuousAt (fun y : ℝ ↦ (x₀, y)) 0 by fun_prop).eventually
      (hU_open.mem_nhds hU_mem)).mono fun y hy ↦ (hα_sol.2 (x₀, y) hy).1
  have hd := hasDerivAt_comp_pair (by rw [hα0]; exact h.1.differentiableAt) (hasDerivAt_const 0 x₀)
    (hasDerivAt_partial_snd hα_an.differentiableAt)
  rw [hα0] at hd
  rw [(hd.congr_of_eventuallyEq hev).deriv, h.deriv_snd_at_base hα0 hU_mem hα_sol]; ring

/-- Pure second `y`-derivative of the non-trivial branch at `(x₀, 0)`:
`∂_{yy} α(x₀, 0) = (1 / 2) * G_α(x₀, α₀)`. -/
theorem deriv2_snd_at_base (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α)
    (hα_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ α (p.1, y)) p.2 = 0) :
    deriv (fun y ↦ deriv (fun v ↦ α (x₀, v)) y) 0 = (1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀ := by
  obtain ⟨f, Ψ, hf_an, hΨ_an, hf0, hΨ0, _, hev⟩ := h.exists_pullback_potential
  have hα_sq := h.pullback_potential_sq_of_nontriv hf_an hΨ_an hf0 hΨ0 hev hα_an hα0 hU_open hU_mem
    hα_sol hα_nontriv
  have hcomp_y : AnalyticAt ℝ (fun y : ℝ ↦ (x₀, α (x₀, y))) 0 :=
    analyticAt_const.prod (hα_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
  have hcomp_y0 : (x₀, α (x₀, 0)) = (x₀, α₀) := by rw [hα0]
  have hαy_an : AnalyticAt ℝ (fun y ↦ deriv (fun v ↦ α (x₀, v)) y) 0 :=
    (hα_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).deriv
  have hΨy_an : AnalyticAt ℝ (fun y ↦ Ψ (x₀, α (x₀, y))) 0 := hΨ_an.comp_of_eq hcomp_y hcomp_y0
  have hprod_ev : ∀ᶠ y in 𝓝 (0 : ℝ), Ψ (x₀, α (x₀, y)) * deriv (fun v ↦ α (x₀, v)) y = y := by
    have htend : ContinuousAt (fun y : ℝ ↦ (x₀, y)) 0 := by fun_prop
    filter_upwards [htend.eventually hα_sq.eventually_nhds,
      htend.eventually hα_an.eventually_analyticAt,
      hcomp_y.continuousAt.eventually (hcomp_y0.symm ▸ hf_an.eventually_analyticAt),
      hcomp_y.continuousAt.eventually (hcomp_y0.symm ▸ hev)] with y hy_sq hαy hfy hevy
    have hdy := hasDerivAt_comp_pair hfy.differentiableAt (hasDerivAt_const y x₀)
      (hasDerivAt_partial_snd hαy.differentiableAt)
    have hdy0 : HasDerivAt (fun v ↦ f (x₀, α (x₀, v))) (2 * y) y := by
      simpa [pow_one] using (hasDerivAt_pow 2 y).congr_of_eventuallyEq
        ((show ContinuousAt (fun v : ℝ ↦ (x₀, v)) y by fun_prop).eventually hy_sq)
    have heq := hdy.unique hdy0; rw [hevy.2.2] at heq; linarith
  have heq := (hΨy_an.differentiableAt.hasDerivAt.mul hαy_an.differentiableAt.hasDerivAt).unique
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hprod_ev)
  rw [h.deriv_snd_at_base hα0 hU_mem hα_sol, mul_zero, zero_add, hα0, hΨ0] at heq
  have hGa_ne : deriv (fun a ↦ G (x₀, a)) α₀ ≠ 0 := h.2.2.2.2.2.1
  field_simp [hGa_ne] at heq ⊢; linarith

/-- **Two-sided quadratic bounds near `(x₀, 0)`**: when `F_x(x₀, α₀) > 0` and `G_α(x₀, α₀) > 0`,
the non-trivial analytic solution `α` satisfies explicit uniform lower and upper quadratic bounds
`c₁ * ((x - x₀)^2 + y^2) ≤ α (x, y) - α₀ ≤ c₂ * ((x - x₀)^2 + y^2)` near `(x₀, 0)`. -/
theorem eventually_quadratic_bounds (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α)
    (hα_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ α (p.1, y)) p.2 = 0)
    (hFx_pos : 0 < deriv (fun x ↦ F (x, α₀)) x₀)
    (hGa_pos : 0 < deriv (fun a ↦ G (x₀, a)) α₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ p in 𝓝 (x₀, 0),
        c₁ * ((p.1 - x₀) ^ 2 + p.2 ^ 2) ≤ α p - α₀ ∧
        α p - α₀ ≤ c₂ * ((p.1 - x₀) ^ 2 + p.2 ^ 2) := by
  have ⟨P, hP⟩ := hα_an
  obtain ⟨R, hR_an, hR_fac, _, hR_eq⟩ := hP.exists_analyticAt_sub_partialSum_eq 2
  have hfderiv0 : fderiv ℝ α (x₀, 0) = 0 := by
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    rw [fderiv_apply_eq_add hα_an.differentiableAt u v, h.deriv_fst_at_base hα0 hU_mem hα_sol,
      h.deriv_snd_at_base hα0 hU_mem hα_sol]; simp
  have hpartial2 (v : ℝ × ℝ) : P.partialSum 2 v = α₀ := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : P 0 (fun _ ↦ v) = α₀ := by simpa [hα0] using hP.coeff_zero (fun _ ↦ v)
    have h1 : P 1 (fun _ ↦ v) = 0 := by
      have hev := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T v)
        (hP.hasFDerivAt.fderiv.symm.trans hfderiv0)
      rw [show (fun _ : Fin 1 ↦ v) = ![v] from funext fun i ↦ by fin_cases i; rfl]; simpa using hev
    rw [h0, h1, add_zero]
  have hR0_eval (u v : ℝ) :
      R (x₀, 0) (fun _ ↦ (u, v)) =
        (1 / 2) * (deriv (fun x ↦ F (x, α₀)) x₀ * u ^ 2 +
          (1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀ * v ^ 2) := by
    have h2 : (2 : ℝ) * R (x₀, 0) (fun _ ↦ (u, v)) =
        fderiv ℝ (fderiv ℝ α) (x₀, 0) (u, v) (u, v) := by
      simpa [iteratedFDeriv_two_apply, Nat.factorial_two, two_smul, two_mul] using
        congrArg (fun M : (ℝ × ℝ) [×2]→L[ℝ] ℝ ↦ M (fun _ ↦ (u, v))) hR_fac
    have hf2_eq : fderiv ℝ (fderiv ℝ α) (x₀, 0) (u, v) (u, v) =
        u ^ 2 * fderiv ℝ (fderiv ℝ α) (x₀, 0) (1, 0) (1, 0) +
        u * v * fderiv ℝ (fderiv ℝ α) (x₀, 0) (1, 0) (0, 1) +
        v * u * fderiv ℝ (fderiv ℝ α) (x₀, 0) (0, 1) (1, 0) +
        v ^ 2 * fderiv ℝ (fderiv ℝ α) (x₀, 0) (0, 1) (0, 1) := by
      have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [huv]
      simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hd_slice_x (e : ℝ × ℝ) : HasDerivAt (fun x ↦ fderiv ℝ α (x, 0) e)
        (fderiv ℝ (fderiv ℝ α) (x₀, 0) (1, 0) e) x₀ := by
      simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt
        x₀ (hα_an.fderiv.differentiableAt.hasFDerivAt.comp x₀
          (hasFDerivAt_prodMk_left x₀ (0 : ℝ))).hasDerivAt
    have hd_slice_y (e : ℝ × ℝ) : HasDerivAt (fun y ↦ fderiv ℝ α (x₀, y) e)
        (fderiv ℝ (fderiv ℝ α) (x₀, 0) (0, 1) e) 0 := by
      simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt
        0 (hα_an.fderiv.differentiableAt.hasFDerivAt.comp 0
          (hasFDerivAt_prodMk_right x₀ (0 : ℝ))).hasDerivAt
    have hxx : fderiv ℝ (fderiv ℝ α) (x₀, 0) (1, 0) (1, 0) = deriv (fun x ↦ F (x, α₀)) x₀ := by
      rw [← ((hd_slice_x (1, 0)).congr_of_eventuallyEq
        (((show ContinuousAt (fun x : ℝ ↦ (x, (0 : ℝ))) x₀ by fun_prop).eventually
          hα_an.eventually_analyticAt).mono fun _ hx ↦
            (hasDerivAt_fst_of_differentiableAt hx.differentiableAt).deriv)).deriv,
        h.deriv2_fst_at_base hα_an hα0 hU_open hU_mem hα_sol]
    have hyx : fderiv ℝ (fderiv ℝ α) (x₀, 0) (0, 1) (1, 0) = 0 := by
      rw [← ((hd_slice_y (1, 0)).congr_of_eventuallyEq
        (((show ContinuousAt (fun y : ℝ ↦ (x₀, y)) 0 by fun_prop).eventually
          hα_an.eventually_analyticAt).mono fun _ hy ↦
            (hasDerivAt_fst_of_differentiableAt hy.differentiableAt).deriv)).deriv,
        h.deriv2_fst_snd_at_base hα_an hα0 hU_open hU_mem hα_sol]
    have hxy : fderiv ℝ (fderiv ℝ α) (x₀, 0) (1, 0) (0, 1) = 0 := by
      rw [← hα_an.contDiffAt.isSymmSndFDerivAt_of_omega (0, 1) (1, 0), hyx]
    have hyy : fderiv ℝ (fderiv ℝ α) (x₀, 0) (0, 1) (0, 1) =
        (1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀ := by
      rw [← ((hd_slice_y (0, 1)).congr_of_eventuallyEq
        (((show ContinuousAt (fun y : ℝ ↦ (x₀, y)) 0 by fun_prop).eventually
          hα_an.eventually_analyticAt).mono fun _ hy ↦
            (hasDerivAt_snd_of_differentiableAt hy.differentiableAt).deriv)).deriv,
        h.deriv2_snd_at_base hα_an hα0 hU_open hU_mem hα_sol hα_nontriv]
    rw [hf2_eq, hxx, hxy, hyx, hyy] at h2; linarith
  set lmin := min (deriv (fun x ↦ F (x, α₀)) x₀) ((1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀)
  set lmax := max (deriv (fun x ↦ F (x, α₀)) x₀) ((1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀)
  have hlmin_pos : 0 < lmin := lt_min hFx_pos (by positivity)
  have hlmax_pos : 0 < lmax := lt_max_of_lt_left hFx_pos
  have hε_pos : 0 < lmin / 4 := by positivity
  refine ⟨lmin / 4, lmax / 2 + lmin / 4, hε_pos, by positivity, ?_⟩
  have hR_close : ∀ᶠ p in 𝓝 (x₀, 0), ‖R p - R (x₀, 0)‖ ≤ lmin / 4 :=
    (hR_an.continuousAt.eventually (Metric.ball_mem_nhds (R (x₀, 0)) hε_pos)).mono
      fun p hp ↦ by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hp).le
  filter_upwards [hR_eq, hR_close] with p hp_eq hp_close
  set d : ℝ × ℝ := p - (x₀, 0)
  set s : ℝ := (p.1 - x₀) ^ 2 + p.2 ^ 2
  have hd1 : d.1 = p.1 - x₀ := rfl
  have hd2 : d.2 = p.2 := by simp [d]
  have hnorm_sq : ‖d‖ ^ 2 ≤ s := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hd1, hd2]
    rcases le_total |p.1 - x₀| |p.2| with hle | hle
    · rw [max_eq_right hle, sq_abs]; nlinarith [sq_nonneg (p.1 - x₀)]
    · rw [max_eq_left hle, sq_abs]; nlinarith [sq_nonneg p.2]
  have hdiff_le : |R p (fun _ ↦ d) - R (x₀, 0) (fun _ ↦ d)| ≤ (lmin / 4) * s :=
    calc |R p (fun _ ↦ d) - R (x₀, 0) (fun _ ↦ d)|
        = ‖(R p - R (x₀, 0)) (fun _ ↦ d)‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖R p - R (x₀, 0)‖ * ∏ _ : Fin 2, ‖d‖ := (R p - R (x₀, 0)).le_opNorm _
      _ = ‖R p - R (x₀, 0)‖ * ‖d‖ ^ 2 := by simp [sq]
      _ ≤ (lmin / 4) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hp_close (sq_nonneg _)
      _ ≤ (lmin / 4) * s := mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
  have hR0_d : R (x₀, 0) (fun _ ↦ d) =
      (1 / 2) * (deriv (fun x ↦ F (x, α₀)) x₀ * (p.1 - x₀) ^ 2 +
        (1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀ * p.2 ^ 2) := by
    have hpair : d = (d.1, d.2) := rfl; rw [hpair, hR0_eval d.1 d.2, hd1, hd2]
  have hα_sub : α p - α₀ = R p (fun _ ↦ d) := by simpa [hpartial2 d] using hp_eq
  have hbounds := abs_le.mp hdiff_le
  have hlow0 : (1 / 2) * lmin * s ≤ R (x₀, 0) (fun _ ↦ d) := by
    rw [hR0_d]; dsimp only [s] at *
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (deriv (fun x ↦ F (x, α₀)) x₀)
        ((1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀)) (sq_nonneg (p.1 - x₀)),
      mul_le_mul_of_nonneg_right (min_le_right (deriv (fun x ↦ F (x, α₀)) x₀)
        ((1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀)) (sq_nonneg p.2)]
  have hup0 : R (x₀, 0) (fun _ ↦ d) ≤ (1 / 2) * lmax * s := by
    rw [hR0_d]; dsimp only [s] at *
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left (deriv (fun x ↦ F (x, α₀)) x₀)
        ((1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀)) (sq_nonneg (p.1 - x₀)),
      mul_le_mul_of_nonneg_right (le_max_right (deriv (fun x ↦ F (x, α₀)) x₀)
        ((1 / 2) * deriv (fun a ↦ G (x₀, a)) α₀)) (sq_nonneg p.2)]
  rw [hα_sub]; constructor <;> linarith [hbounds.1, hbounds.2, hlow0, hup0,
    show (1 / 2) * lmin * s - (lmin / 4) * s = (lmin / 4) * s by ring,
    show (1 / 2) * lmax * s + (lmin / 4) * s = (lmax / 2 + lmin / 4) * s by ring]

/-- **Strict local minimum at `(x₀, 0)`** when `F_x(x₀, α₀) > 0` and `G_α(x₀, α₀) > 0`. -/
theorem isStrictLocalMin_at_base (h : IsCompatibleSquareRootPairAt F G x₀ α₀) {α : ℝ × ℝ → ℝ}
    (hα_an : AnalyticAt ℝ α (x₀, 0)) (hα0 : α (x₀, 0) = α₀)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_mem : (x₀, 0) ∈ U)
    (hα_sol : IsSquareRootPDESolOn F G U α)
    (hα_nontriv : ¬ ∀ᶠ p in 𝓝 (x₀, 0), deriv (fun y ↦ α (p.1, y)) p.2 = 0)
    (hFx_pos : 0 < deriv (fun x ↦ F (x, α₀)) x₀)
    (hGa_pos : 0 < deriv (fun a ↦ G (x₀, a)) α₀) :
    IsLocalMin α (x₀, 0) ∧ ∀ᶠ p in 𝓝[≠] (x₀, 0), α (x₀, 0) < α p := by
  obtain ⟨c₁, _, hc₁_pos, _, hqb⟩ :=
    h.eventually_quadratic_bounds hα_an hα0 hU_open hU_mem hα_sol hα_nontriv hFx_pos hGa_pos
  refine ⟨by rw [IsLocalMin, IsMinFilter]; filter_upwards [hqb] with p hp
             nlinarith [hp.1, hα0, sq_nonneg (p.1 - x₀), sq_nonneg p.2], ?_⟩
  rw [eventually_nhdsWithin_iff]; filter_upwards [hqb] with p hp hne
  have hsq : 0 < (p.1 - x₀) ^ 2 + p.2 ^ 2 := by
    by_contra hle; push Not at hle
    exact hne (Prod.ext (by nlinarith [sq_nonneg (p.1 - x₀), sq_nonneg p.2])
      (by nlinarith [sq_nonneg (p.1 - x₀), sq_nonneg p.2]))
  linarith [hp.1, hα0, mul_pos hc₁_pos hsq]

end IsCompatibleSquareRootPairAt

/-- **Absence of local extrema when `G > 0`**: `∂_y α(p) ≠ 0` and `α` has no local extremum. -/
theorem not_isLocalExtr_of_G_pos {F G α : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hsol : IsSquareRootPDESolOn F G U α) {p : ℝ × ℝ} (hp : p ∈ U)
    (hGpos : 0 < G (p.1, α p)) :
    deriv (fun y ↦ α (p.1, y)) p.2 ≠ 0 ∧ ¬ IsLocalExtr α p := by
  have hsq : (deriv (fun y ↦ α (p.1, y)) p.2) ^ 2 = G (p.1, α p) := (hsol.2 p hp).2
  have hne : deriv (fun y ↦ α (p.1, y)) p.2 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq; linarith
  refine ⟨hne, fun hextr ↦ ?_⟩
  have hcont : ContinuousAt (Prod.mk p.1) p.2 := by fun_prop
  exact hne (IsLocalExtr.deriv_eq_zero
    ((show IsLocalExtr α (p.1, p.2) from hextr).comp_of_tendsto hcont.tendsto))

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

/-- **Positive witness**: `F(x, α) = 4(x - 1)`, `G(x, α) = 8 α - 16(x - 1)^2` is a compatible
square-root pair at `(1, 0)`, solved globally by `α(x, y) = 2(x - 1)^2 + 2 y^2`. -/
theorem isCompatibleSquareRootPairAt_quadratic_model :
    IsCompatibleSquareRootPairAt (fun p : ℝ × ℝ ↦ 4 * (p.1 - 1))
      (fun p : ℝ × ℝ ↦ 8 * p.2 - 16 * (p.1 - 1) ^ 2) 1 0 ∧
    IsSquareRootPDESolOn (fun p : ℝ × ℝ ↦ 4 * (p.1 - 1))
      (fun p : ℝ × ℝ ↦ 8 * p.2 - 16 * (p.1 - 1) ^ 2) Set.univ
      (fun p : ℝ × ℝ ↦ 2 * (p.1 - 1) ^ 2 + 2 * p.2 ^ 2) := by
  have hFx (p : ℝ × ℝ) : HasDerivAt (fun x ↦ 4 * (x - 1)) 4 p.1 := by
    simpa using ((hasDerivAt_id p.1).sub_const 1).const_mul 4
  have hGx (p : ℝ × ℝ) : HasDerivAt (fun x ↦ 8 * p.2 - 16 * (x - 1) ^ 2) (-32 * (p.1 - 1)) p.1 := by
    convert (hasDerivAt_const p.1 (8 * p.2)).fun_sub
      ((((hasDerivAt_id' p.1).sub_const 1).pow 2).const_mul 16) using 1
    simp only [Nat.cast_ofNat]; ring
  have hGa (p : ℝ × ℝ) : HasDerivAt (fun a ↦ 8 * a - 16 * (p.1 - 1) ^ 2) 8 p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul 8).sub_const (16 * (p.1 - 1) ^ 2)
  refine ⟨⟨analyticAt_const.mul (analyticAt_fst.sub analyticAt_const),
    (analyticAt_const.mul analyticAt_snd).sub
      (analyticAt_const.mul ((analyticAt_fst.sub analyticAt_const).pow 2)),
    by norm_num, by norm_num, by rw [(hFx (1, 0)).deriv]; norm_num,
    by rw [(hGa (1, 0)).deriv]; norm_num, .of_forall fun p ↦ by
      rw [frobeniusIntegrabilityCoeff_def, (hGx p).deriv, (hGa p).deriv,
        (hasDerivAt_const p.2 (4 * (p.1 - 1))).deriv]; ring⟩,
    (show Differentiable ℝ fun p : ℝ × ℝ ↦ 2 * (p.1 - 1) ^ 2 + 2 * p.2 ^ 2 by
      fun_prop).differentiableOn, fun p _ ↦ ?_⟩
  have hdx : HasDerivAt (fun x ↦ 2 * (x - 1) ^ 2 + 2 * p.2 ^ 2) (4 * (p.1 - 1)) p.1 := by
    convert ((((hasDerivAt_id' p.1).sub_const 1).pow 2).const_mul 2).add_const (2 * p.2 ^ 2) using 1
    simp only [Nat.cast_ofNat]; ring
  have hdy : HasDerivAt (fun y ↦ 2 * (p.1 - 1) ^ 2 + 2 * y ^ 2) (4 * p.2) p.2 := by
    convert ((hasDerivAt_pow 2 p.2).const_mul 2).const_add (2 * (p.1 - 1) ^ 2) using 1
    simp only [Nat.cast_ofNat]; ring
  rw [hdx.deriv, hdy.deriv]; exact ⟨rfl, by ring⟩

/-- **Negative witness for `IsCompatibleSquareRootPairAt`**: zero fails `F_x(0, 0) ≠ 0`. -/
theorem not_isCompatibleSquareRootPairAt_zero :
    ¬ IsCompatibleSquareRootPairAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun _ : ℝ × ℝ ↦ (0 : ℝ)) 0 0 :=
  fun ⟨_, _, _, _, hFx, _, _⟩ ↦ hFx (by simp)

/-- **Negative witness for `IsSquareRootPDESolOn`**: zero fails `(∂_y α)^2 = 1`. -/
theorem not_isSquareRootPDESolOn_zero_const :
    ¬ IsSquareRootPDESolOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun _ : ℝ × ℝ ↦ (1 : ℝ))
      Set.univ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) :=
  fun hsol ↦ by have hsq := (hsol.2 (0, 0) trivial).2; simp at hsq

end TauCeti.PDE
