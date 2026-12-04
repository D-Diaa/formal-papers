module

public import PaperLib.Analysis.PDE.ElasticWave.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.ElasticWave.Propagation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Time Antiderivatives and Energy Identities for Planar Elastic Waves

Regularity, commutation with spatial elastic wave operators, finite speed of propagation, and
exact energy identities for the pointwise time antiderivative `∫ s in (0 : ℝ)..t, u s x` of
smooth solutions to the two-dimensional isotropic linear elastic wave equation on
`EuclideanSpace ℝ (Fin 2)`.

## Main definitions

- `PaperLib.Elasticity.timeAntideriv`

## Main results

- `PaperLib.Elasticity.timeAntideriv_def`, `PaperLib.Elasticity.timeAntideriv_zero`,
  `PaperLib.Elasticity.timeAntideriv_zero_eq`,
  `PaperLib.Elasticity.timeAntideriv_eq_smul_integral_unit`
- `PaperLib.Elasticity.contDiff_uncurry_timeAntideriv`,
  `PaperLib.Elasticity.hasDerivAt_timeAntideriv_of_continuous`,
  `PaperLib.Elasticity.timeDeriv_timeAntideriv_of_continuous`,
  `PaperLib.Elasticity.timeDeriv_timeAntideriv`, `PaperLib.Elasticity.timeDeriv_timeAntideriv_eq`
- `PaperLib.Elasticity.eq_zero_timeAntideriv_of_lt_norm`,
  `PaperLib.Elasticity.eq_zero_timeAntideriv_of_lt_norm_nonneg`,
  `PaperLib.Elasticity.isSmoothElasticWaveSolution_timeAntideriv`,
  `PaperLib.Elasticity.elasticEnergy_timeAntideriv_eq`

## References

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, 1983, DOI:10.1007/978-1-4612-5561-1.
- M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences 115, Springer,
  2010, DOI:10.1007/978-1-4419-7055-8.
-/

public section

noncomputable section

namespace PaperLib.Elasticity

open _root_.Elasticity (vectorDiv vectorDiv_def vectorDiv_eq_sum_fderiv)
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace Interval RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma differentiableAt_proj_fin2 {u : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ u y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).differentiableAt

private lemma fderiv_proj_apply_fin2 {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x)
    (i : Fin 2) (v : E2) : fderiv ℝ (fun y ↦ u y i) x v = (fderiv ℝ u x v) i :=
  DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv v

private lemma integrable_of_continuous_support_closedBall {f : E2 → ℝ} (hf : Continuous f)
    (x₀ : E2) (R : ℝ) (hsupp : ∀ x ∉ Metric.closedBall x₀ R, f x = 0) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) fun x hx ↦
      by_contra fun h ↦ hx (hsupp x h))

private lemma continuousOn_integral_Icc_of_support {f : ℝ → E2 → ℝ}
    (hf : Continuous (Function.uncurry f)) {t R : ℝ}
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x ∉ Metric.closedBall (0 : E2) R, f s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, f s x) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 0) (b := t)).prod
    (isCompact_closedBall (0 : E2) R)).exists_bound_of_continuousOn hf.continuousOn
  let bound : E2 → ℝ := (Metric.closedBall (0 : E2) R).indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine continuousOn_of_dominated (bound := bound)
    (fun s _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_) hbound_int
    (Filter.Eventually.of_forall fun x ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)
  by_cases hx : x ∈ Metric.closedBall (0 : E2) R
  · exact (Real.norm_eq_abs (f s x) ▸ hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0) |>.trans_eq
      (by simp [bound, hx])
  · rw [hsupp s hs x hx, norm_zero]; simp [bound, hx]

/-- Pointwise time antiderivative `∫ s in (0 : ℝ)..t, u s x` of a spacetime vector field `u`. -/
def timeAntideriv (u : ℝ → E2 → E2) (t : ℝ) (x : E2) : E2 := ∫ s in (0 : ℝ)..t, u s x

theorem timeAntideriv_def (u : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    timeAntideriv u t x = ∫ s in (0 : ℝ)..t, u s x := by rfl

@[simp, grind =] theorem timeAntideriv_zero (u : ℝ → E2 → E2) (x : E2) :
    timeAntideriv u 0 x = 0 := by simp [timeAntideriv]

@[simp, grind =] theorem timeAntideriv_zero_eq (u : ℝ → E2 → E2) :
    timeAntideriv u 0 = 0 := by ext x i; simp

/-- Change-of-variables representation
`timeAntideriv u t x = t • ∫ θ in (0 : ℝ)..1, u (t * θ) x`. -/
theorem timeAntideriv_eq_smul_integral_unit (u : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    timeAntideriv u t x = t • ∫ θ in (0 : ℝ)..1, u (t * θ) x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [timeAntideriv_def, intervalIntegral.integral_comp_mul_left (fun s ↦ u s x) ht,
      mul_zero, mul_one, smul_inv_smul₀ ht]

/-- Joint `C^∞` spacetime regularity of `timeAntideriv u` for `C^∞` spacetime fields `u`. -/
theorem contDiff_uncurry_timeAntideriv {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (timeAntideriv u)) := by
  have heq : Function.uncurry (timeAntideriv u) =
      fun p : ℝ × E2 ↦ p.1 • ∫ θ in (0 : ℝ)..1, u (p.1 * θ) p.2 :=
    funext fun p ↦ timeAntideriv_eq_smul_integral_unit u p.1 p.2
  rw [heq]
  exact contDiff_fst.smul (hu.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk
    contDiff_fst.snd)).parametric_intervalIntegral

/-- Pointwise `HasDerivAt` for `timeAntideriv u · x` when `s ↦ u s x` is continuous. -/
theorem hasDerivAt_timeAntideriv_of_continuous {u : ℝ → E2 → E2} {x : E2}
    (hu : Continuous (fun s ↦ u s x)) (t : ℝ) :
    HasDerivAt (fun s ↦ timeAntideriv u s x) (u t x) t := by
  exact (hu.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Pointwise time derivative `timeDeriv (timeAntideriv u) t x = u t x` when `s ↦ u s x` is
continuous. -/
theorem timeDeriv_timeAntideriv_of_continuous {u : ℝ → E2 → E2} {x : E2}
    (hu : Continuous (fun s ↦ u s x)) (t : ℝ) :
    timeDeriv (timeAntideriv u) t x = u t x := by
  rw [timeDeriv_def]
  exact (hasDerivAt_timeAntideriv_of_continuous hu t).deriv

/-- Fundamental theorem of calculus for `timeAntideriv`:
`timeDeriv (timeAntideriv u) t x = u t x`. -/
theorem timeDeriv_timeAntideriv {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) (x : E2) :
    timeDeriv (timeAntideriv u) t x = u t x :=
  timeDeriv_timeAntideriv_of_continuous (contDiff_timeCurve hu x).continuous t

/-- Slice form of `timeDeriv_timeAntideriv`: `timeDeriv (timeAntideriv u) t = u t`. -/
theorem timeDeriv_timeAntideriv_eq {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) :
    timeDeriv (timeAntideriv u) t = u t := funext (timeDeriv_timeAntideriv hu t)

/-- Finite speed of propagation for `timeAntideriv u`: `timeAntideriv u t x = 0` whenever
`b * |t| + L < ‖x‖`. -/
theorem eq_zero_timeAntideriv_of_lt_norm {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} {x : E2} (htx : b * |t| + L < ‖x‖) :
    timeAntideriv u t x = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [timeAntideriv_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : E2)) fun s hs ↦ ?_,
    intervalIntegral.integral_zero]
  have hs_abs : |s| ≤ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [Set.uIcc_of_le ht, Set.mem_Icc] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2
    · rw [Set.uIcc_of_ge ht, Set.mem_Icc] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; linarith [hs.1]
  exact eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy hsupp (by nlinarith [hb])

/-- Nonnegative-time version of `eq_zero_timeAntideriv_of_lt_norm`. -/
theorem eq_zero_timeAntideriv_of_lt_norm_nonneg {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (htx : b * t + L < ‖x‖) :
    timeAntideriv u t x = 0 :=
  eq_zero_timeAntideriv_of_lt_norm ha hab hV_cont hV_nonneg hcauchy hsupp
    (by rwa [abs_of_nonneg ht])

private lemma fderiv_intervalIntegral_of_contDiff {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : ℝ → E2 → E'}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) (x : E2) :
    fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, F s y) x = ∫ s in (0 : ℝ)..t, fderiv ℝ (F s) x := by
  let G : E2 → ℝ → E' := fun y s ↦ F s y
  have hG : ContDiff ℝ 1 (Function.uncurry G) := hF.comp (contDiff_snd.prodMk contDiff_fst)
  simpa [G] using (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := G)
    (x₀ := x) Filter.univ_mem (a := 0) (b := t) hG.contDiffOn).fderiv

private lemma continuous_fderiv_slice {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : ℝ → E2 → E'}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (x : E2) :
    Continuous (fun s ↦ fderiv ℝ (F s) x) := by
  have heq : (fun s ↦ fderiv ℝ (F s) x) = fun s ↦
      (fderiv ℝ (Function.uncurry F) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E2) :=
    funext fun s ↦ (((hF.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).congr_fderiv (by ext; simp)).fderiv
  rw [heq]
  exact ((hF.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))).clm_comp continuous_const

private lemma intervalIntegrable_fderiv_slice {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : ℝ → E2 → E'}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) (x : E2) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (F s) x) volume 0 t :=
  (continuous_fderiv_slice hF x).intervalIntegrable 0 t

private lemma elasticWaveSpatialOp_timeAntideriv {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (a b t : ℝ) (x : E2) :
    elasticWaveSpatialOp a b (timeAntideriv u t) x =
      ∫ s in (0 : ℝ)..t, elasticWaveSpatialOp a b (u s) x := by
  have h1Top : (1 : ℕ∞ω) ≤ ∞ := by norm_num
  have hv_cd := contDiff_uncurry_timeAntideriv hu; have hvt_cd := contDiff_slice hv_cd t
  have hus_diff : ∀ y s, DifferentiableAt ℝ (u s) y := fun y s ↦
    (contDiff_slice hu s).differentiable (by simp) y
  have hfderiv_eq : ∀ y, fderiv ℝ (timeAntideriv u t) y = ∫ s in (0 : ℝ)..t, fderiv ℝ (u s) y :=
    fun y ↦ fderiv_intervalIntegral_of_contDiff (hu.of_le h1Top) t y
  have hdiv_eq : vectorDiv (timeAntideriv u t) = fun y ↦ ∫ s in (0 : ℝ)..t, vectorDiv (u s) y := by
    ext y; have hy_diff := hvt_cd.differentiable (by simp) y
    rw [vectorDiv_eq_sum_fderiv hy_diff, Fin.sum_univ_two,
      fderiv_proj_apply_fin2 hy_diff 0, fderiv_proj_apply_fin2 hy_diff 1, hfderiv_eq y]
    have hintL := intervalIntegrable_fderiv_slice (hu.of_le h1Top) t y
    let L : Fin 2 → (E2 →L[ℝ] E2) →L[ℝ] ℝ := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i (1 : ℝ)))
    have hproj : ∀ i : Fin 2, (∫ s in (0 : ℝ)..t, fderiv ℝ (u s) y)
        (EuclideanSpace.single i (1 : ℝ)) i = ∫ s in (0 : ℝ)..t, L i (fderiv ℝ (u s) y) :=
      fun i ↦ ((L i).intervalIntegral_comp_comm hintL).symm
    have hint : ∀ i : Fin 2, IntervalIntegrable (fun s ↦ L i (fderiv ℝ (u s) y)) volume 0 t :=
      fun i ↦ ((L i).continuous.comp
        (continuous_fderiv_slice (hu.of_le h1Top) y)).intervalIntegrable 0 t
    rw [hproj 0, hproj 1, ← intervalIntegral.integral_add (hint 0) (hint 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [L, vectorDiv_eq_sum_fderiv (hus_diff y s), Fin.sum_univ_two,
      fderiv_proj_apply_fin2 (hus_diff y s)]
  have hgraddiv_eq : ∇ (vectorDiv (timeAntideriv u t)) x =
      ∫ s in (0 : ℝ)..t, ∇ (vectorDiv (u s)) x := by
    have hdiv_cd : ContDiff ℝ 1 (Function.uncurry fun s ↦ vectorDiv (u s)) :=
      (contDiff_uncurry_vectorDiv hu).of_le h1Top
    rw [hdiv_eq, gradient, fderiv_intervalIntegral_of_contDiff hdiv_cd t x]
    let toDualInv : StrongDual ℝ E2 →L[ℝ] E2 :=
      (toDual ℝ E2).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (toDualInv.intervalIntegral_comp_comm (intervalIntegrable_fderiv_slice hdiv_cd t x)).symm
  have hlap_eq : Δ (timeAntideriv u t) x = ∫ s in (0 : ℝ)..t, Δ (u s) x := by
    have hD1 : ContDiff ℝ 1 (Function.uncurry fun s y ↦ fderiv ℝ (u s) y) := by
      have heq : (Function.uncurry fun s y ↦ fderiv ℝ (u s) y) = fun p : ℝ × E2 ↦
          (fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inr ℝ ℝ E2) :=
        funext fun p ↦ (((hu.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).congr_fderiv
          (by ext; simp)).fderiv
      rw [heq]; exact (hu.fderiv_right (m := 1) (by simp)).clm_comp contDiff_const
    have hD2_eq : fderiv ℝ (fderiv ℝ (timeAntideriv u t)) x =
        ∫ s in (0 : ℝ)..t, fderiv ℝ (fderiv ℝ (u s)) x := by
      rw [show fderiv ℝ (timeAntideriv u t) = fun y ↦ ∫ s in (0 : ℝ)..t, fderiv ℝ (u s) y
        from funext hfderiv_eq]
      exact fderiv_intervalIntegral_of_contDiff hD1 t x
    have ht_d2 : DifferentiableAt ℝ (fderiv ℝ (timeAntideriv u t)) x :=
      ((hvt_cd.of_le (by simp) : ContDiff ℝ 2 (timeAntideriv u t)).fderiv_right
        (m := 1) le_rfl).differentiable one_ne_zero x
    have hs_d2 : ∀ s, DifferentiableAt ℝ (fderiv ℝ (u s)) x := fun s ↦
      (((contDiff_slice hu s).of_le (by simp) : ContDiff ℝ 2 (u s)).fderiv_right
        (m := 1) le_rfl).differentiable one_ne_zero x
    have hlap_single : ∀ {f : E2 → E2}, DifferentiableAt ℝ (fderiv ℝ f) x →
        Δ f x = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := fun {f} hf ↦ by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply,
        ((hf.hasFDerivAt).clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)).fderiv]
      simp
    rw [hlap_single ht_d2, hD2_eq, Fin.sum_univ_two]
    have hintD2 := intervalIntegrable_fderiv_slice hD1 t x
    let L2 : Fin 2 → (E2 →L[ℝ] (E2 →L[ℝ] E2)) →L[ℝ] E2 := fun i ↦
      (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] E2) (EuclideanSpace.single i (1 : ℝ)))
    have heval : ∀ i : Fin 2, (∫ s in (0 : ℝ)..t, fderiv ℝ (fderiv ℝ (u s)) x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) =
        ∫ s in (0 : ℝ)..t, L2 i (fderiv ℝ (fderiv ℝ (u s)) x) := fun i ↦
      ((L2 i).intervalIntegral_comp_comm hintD2).symm
    have hint_term : ∀ i : Fin 2,
        IntervalIntegrable (fun s ↦ L2 i (fderiv ℝ (fderiv ℝ (u s)) x)) volume 0 t :=
      fun i ↦ ((L2 i).continuous.comp (continuous_fderiv_slice hD1 x)).intervalIntegrable 0 t
    rw [heval 0, heval 1, ← intervalIntegral.integral_add (hint_term 0) (hint_term 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [L2, hlap_single (hs_d2 s), Fin.sum_univ_two]
  have hcont1 : Continuous (fun s ↦ a ^ 2 • Δ (u s) x) :=
    (((contDiff_timeCurve (contDiff_uncurry_elasticWaveSpatialOp 1 0 hu) x).continuous.add
      (contDiff_timeCurve (contDiff_uncurry_elasticWaveSpatialOp 0 1 hu) x).continuous).const_smul
      (a ^ 2)).congr fun s ↦ by
        dsimp only [Pi.smul_apply, Pi.add_apply]
        rw [elasticWaveSpatialOp_def, elasticWaveSpatialOp_def]; simp
  have hcont2 : Continuous (fun s ↦ (b ^ 2 - a ^ 2) • ∇ (vectorDiv (u s)) x) :=
    ((contDiff_timeCurve (contDiff_uncurry_elasticWaveSpatialOp 0 1 hu) x).continuous.const_smul
      (b ^ 2 - a ^ 2)).congr fun s ↦ by
        dsimp only [Pi.smul_apply]; rw [elasticWaveSpatialOp_def]; simp
  rw [elasticWaveSpatialOp_def, hlap_eq, hgraddiv_eq,
    ← intervalIntegral.integral_smul (a ^ 2) (fun s ↦ Δ (u s) x),
    ← intervalIntegral.integral_smul (b ^ 2 - a ^ 2) (fun s ↦ ∇ (vectorDiv (u s)) x),
    ← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 t) (hcont2.intervalIntegrable 0 t)]
  simp only [elasticWaveSpatialOp_def]

/-- For a smooth Cauchy solution `u` of the homogeneous damped elastic wave equation with initial
data `(u₀, u₁)`, `timeAntideriv u` solves the inhomogeneous damped elastic wave equation with
time-independent forcing `u₁ + V • u₀`. -/
theorem isSmoothElasticWaveSolution_timeAntideriv {a b : ℝ} {V : E2 → ℝ}
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u) :
    IsSmoothElasticWaveSolution a b V (fun _ x ↦ u₁ x + V x • u₀ x) (timeAntideriv u) := by
  have hu := hcauchy.toSolution.contDiff
  rw [isSmoothElasticWaveSolution_iff]
  refine ⟨contDiff_uncurry_timeAntideriv hu, fun t x ↦ ?_⟩
  have hvel_eq : timeDeriv (timeAntideriv u) = u := funext₂ (timeDeriv_timeAntideriv hu)
  have hacc_cont := (contDiff_timeCurve
    (contDiff_uncurry_timeDeriv (contDiff_uncurry_timeDeriv hu)) x).continuous
  have hvel_cont := (contDiff_timeCurve (contDiff_uncurry_timeDeriv hu) x).continuous
  have hacc_sub : timeDeriv (timeDeriv (timeAntideriv u)) t x - u₁ x =
      ∫ s in (0 : ℝ)..t, timeDeriv (timeDeriv u) s x := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((contDiff_timeCurve (contDiff_uncurry_timeDeriv hu) x).differentiable
        (by simp) s).hasDerivAt.congr_deriv (timeDeriv_def (timeDeriv u) s x).symm)
      (hacc_cont.intervalIntegrable 0 t)
    rw [hvel_eq, ← hcauchy.initial_vel]; exact hFTC.symm
  have hu_sub : u t x - u₀ x = ∫ s in (0 : ℝ)..t, timeDeriv u s x := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((contDiff_timeCurve hu x).differentiable (by simp) s).hasDerivAt.congr_deriv
        (timeDeriv_def u s x).symm)
      (hvel_cont.intervalIntegrable 0 t)
    rw [← hcauchy.initial_pos]; exact hFTC.symm
  have hdamp_sub : V x • timeDeriv (timeAntideriv u) t x - V x • u₀ x =
      ∫ s in (0 : ℝ)..t, V x • timeDeriv u s x := by
    rw [hvel_eq, ← smul_sub, hu_sub, intervalIntegral.integral_smul]
  have hop_eq := elasticWaveSpatialOp_timeAntideriv hu a b t x
  have hint1 : IntervalIntegrable (fun s ↦ timeDeriv (timeDeriv u) s x) volume 0 t :=
    hacc_cont.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s ↦ elasticWaveSpatialOp a b (u s) x) volume 0 t :=
    (contDiff_timeCurve (contDiff_uncurry_elasticWaveSpatialOp a b hu)
      x).continuous.intervalIntegrable 0 t
  have hint3 : IntervalIntegrable (fun s ↦ V x • timeDeriv u s x) volume 0 t :=
    (hvel_cont.const_smul (V x)).intervalIntegrable 0 t
  have hcomb : (timeDeriv (timeDeriv (timeAntideriv u)) t x -
      elasticWaveSpatialOp a b (timeAntideriv u t) x + V x • timeDeriv (timeAntideriv u) t x) -
      (u₁ x + V x • u₀ x) =
      ∫ s in (0 : ℝ)..t, (timeDeriv (timeDeriv u) s x - elasticWaveSpatialOp a b (u s) x +
        V x • timeDeriv u s x) := by
    rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2, ← hacc_sub, ← hop_eq, ← hdamp_sub]; abel
  have hpde_zero : ∫ s in (0 : ℝ)..t, (timeDeriv (timeDeriv u) s x -
      elasticWaveSpatialOp a b (u s) x + V x • timeDeriv u s x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E2))
      fun s _ ↦ hcauchy.toSolution.pde s x, intervalIntegral.integral_zero]
  rw [hpde_zero, sub_eq_zero] at hcomb; exact hcomb

/-- **Exact energy identity for the time antiderivative** `timeAntideriv u` of a compactly
supported smooth Cauchy solution `u`. -/
theorem elasticEnergy_timeAntideriv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    {L : ℝ} (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0) {t : ℝ} (ht : 0 ≤ t) :
    elasticEnergy a b (timeAntideriv u) t + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 =
      ((1 / 2 : ℝ) * ∫ x, ‖u₀ x‖ ^ 2) + ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ := by
  have : 0 < b := lt_of_lt_of_le ha hab; have h1Top : (1 : ℕ∞ω) ≤ ∞ := by norm_num
  have hu := hcauchy.toSolution.contDiff
  have hvel_eq : timeDeriv (timeAntideriv u) = u := funext₂ (timeDeriv_timeAntideriv hu)
  have hE0 : elasticEnergy a b (timeAntideriv u) 0 = (1 / 2 : ℝ) * ∫ x, ‖u₀ x‖ ^ 2 := by
    rw [elasticEnergy_def, timeAntideriv_zero_eq, hvel_eq, hcauchy.initial_pos]
    have hdiv0 : vectorDiv (0 : E2 → E2) = 0 := funext vectorDiv_zero
    have hgrad0 : ∀ x, gradNormSq (0 : E2 → E2) x = 0 := gradNormSq_zero
    simp_rw [elasticEnergyDensity_def]
    simp only [hgrad0, hdiv0, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact integral_const_mul (1 / 2 : ℝ) fun x ↦ ‖u₀ x‖ ^ 2
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hE0]
  let v := timeAntideriv u
  have hv_cd := contDiff_uncurry_timeAntideriv hu
  have hsol_v := isSmoothElasticWaveSolution_timeAntideriv hcauchy
  set R := b * (t + 1) + L
  have hu_out : ∀ s ∈ Ioo (-1) (t + 1), ∀ x ∉ Metric.closedBall (0 : E2) R, u s x = 0 := by
    intro s hs x hx; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hs_abs : |s| ≤ t + 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact eq_zero_of_lt_norm ha hab hV_cd.continuous hV_nonneg hcauchy hsupp (by nlinarith)
  have hv_out : ∀ s ∈ Ioo (-1) (t + 1), ∀ x ∉ Metric.closedBall (0 : E2) R, v s x = 0 := by
    intro s hs x hx; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hs_abs : |s| ≤ t + 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact eq_zero_timeAntideriv_of_lt_norm ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (by nlinarith)
  have he_supp_Icc : ∀ s ∈ Icc 0 t, ∀ x ∉ Metric.closedBall (0 : E2) R,
      elasticEnergyDensity a b (v s) (timeDeriv v s) x = 0 := by
    intro s hs x hx
    have hsIoo : s ∈ Ioo (-1) (t + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hvel0 : timeDeriv v s x = 0 := by rw [hvel_eq]; exact hu_out s hsIoo x hx
    have hvs0 : v s =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact hv_out s hsIoo y hy
    have hvs_diff : DifferentiableAt ℝ (v s) x :=
      (contDiff_slice hv_cd s).differentiable (by simp) x
    have hfderiv0 : fderiv ℝ (v s) x = 0 := by rw [hvs0.fderiv_eq]; simp
    have hgrad0 : gradNormSq (v s) x = 0 := (gradNormSq_eq_zero_iff_fderiv hvs_diff).mpr hfderiv0
    have hdiv0 : vectorDiv (v s) x = 0 := by
      rw [vectorDiv_eq_sum_fderiv hvs_diff]; simp [fderiv_proj_apply_fin2 hvs_diff, hfderiv0]
    rw [elasticEnergyDensity_def]; simp [hvel0, hgrad0, hdiv0]
  have hEv_cont : ContinuousOn (elasticEnergy a b v) (Icc 0 t) :=
    (continuousOn_integral_Icc_of_support
      (contDiff_uncurry_elasticEnergyDensity a b hv_cd).continuous he_supp_Icc).congr
      fun s _ ↦ elasticEnergy_def a b v s
  let F₀ : E2 → E2 := fun x ↦ u₁ x + V x • u₀ x
  have hu₀_cd : ContDiff ℝ ∞ u₀ := by rw [← hcauchy.initial_pos]; exact contDiff_slice hu 0
  have hu₁_cd : ContDiff ℝ ∞ u₁ := by
    rw [← hcauchy.initial_vel]; exact contDiff_slice (contDiff_uncurry_timeDeriv hu) 0
  have hF₀_cd : ContDiff ℝ ∞ F₀ := hu₁_cd.add (hV_cd.smul hu₀_cd)
  let ψ : ℝ → E2 → ℝ := fun s x ↦ ⟪F₀ x, v s x⟫_ℝ
  have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) := (hF₀_cd.comp contDiff_snd).inner ℝ hv_cd
  have hψ_supp_Ioo : ∀ s ∈ Ioo (-1) (t + 1), Function.support (ψ s) ⊆ Metric.closedBall 0 R :=
    fun s hs x hx ↦ by_contra fun h ↦ hx (by simp [ψ, hv_out s hs x h])
  let P : ℝ → ℝ := fun s ↦ ∫ x, ψ s x
  have hP_cont : ContinuousOn P (Icc 0 t) :=
    continuousOn_integral_Icc_of_support hψ_cd.continuous (R := R) fun s hs x hx ↦ by
      simp [ψ, hv_out s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx]
  let D : ℝ → ℝ := fun s ↦ ∫ x, V x * ‖u s x‖ ^ 2
  have hD_cont : ContinuousOn D (Icc 0 t) := by
    have hcont : Continuous (fun p : ℝ × E2 ↦ V p.2 * ‖u p.1 p.2‖ ^ 2) :=
      (hV_cd.continuous.comp continuous_snd).mul (hu.continuous.norm.pow 2)
    exact continuousOn_integral_Icc_of_support (f := fun s x ↦ V x * ‖u s x‖ ^ 2) hcont
      (R := R) fun s hs x hx ↦ by simp [hu_out s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx]
  have hEv_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt (elasticEnergy a b v)
      ((∫ x, ⟪F₀ x, u τ x⟫_ℝ) - D τ) τ := by
    intro τ hτ
    have hτIoo : τ ∈ Ioo (-1) (t + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hnhds : ∀ᶠ s in 𝓝 τ, Function.support (v s) ⊆ Metric.closedBall 0 R := by
      filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1) (by linarith [hτ.1])
        (by linarith [hτ.2])] with s hs
      exact fun x hx ↦ by_contra fun h ↦ hx (hv_out s hs x h)
    have hd := hasDerivAt_elasticEnergy_of_inhomog hsol_v hnhds
    have hint1 := integrable_of_continuous_support_closedBall
      (hF₀_cd.continuous.inner (contDiff_slice hu τ).continuous) 0 R
      fun x hx ↦ by simp [hu_out τ hτIoo x hx]
    have hint2 : Integrable (fun x ↦ V x * ‖u τ x‖ ^ 2) volume :=
      integrable_of_continuous_support_closedBall
        (hV_cd.continuous.mul ((contDiff_slice hu τ).continuous.norm.pow 2)) 0 R
        fun x hx ↦ by simp [hu_out τ hτIoo x hx]
    refine hd.congr_deriv ?_
    have heq : (fun x ↦ ⟪F₀ x - V x • timeDeriv v τ x, timeDeriv v τ x⟫_ℝ) =
        fun x ↦ ⟪F₀ x, u τ x⟫_ℝ - V x * ‖u τ x‖ ^ 2 := by
      ext x; rw [hvel_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [heq, integral_sub hint1 hint2]
  have hP_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt P (∫ x, ⟪F₀ x, u τ x⟫_ℝ) τ := by
    intro τ hτ
    have hnhds : ∀ᶠ s in 𝓝 τ, Function.support (ψ s) ⊆ Metric.closedBall 0 R := by
      filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1) (by linarith [hτ.1])
        (by linarith [hτ.2])] with s hs
      exact hψ_supp_Ioo s hs
    refine (hasDerivAt_integral_of_support_subset (hψ_cd.of_le h1Top) hnhds).congr_deriv ?_
    congr 1; ext x
    simpa [ψ, v] using ((hasDerivAt_const τ (F₀ x)).inner ℝ
      (hasDerivAt_timeAntideriv_of_continuous (contDiff_timeCurve hu x).continuous τ)).deriv
  let H : ℝ → ℝ := fun τ ↦ elasticEnergy a b v τ - P τ
  have hH_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt H (-D τ) τ := fun τ hτ ↦
    ((hEv_deriv τ hτ).sub (hP_deriv τ hτ)).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hEv_cont.sub hP_cont)
    hH_deriv (hD_cont.neg.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg] at hFTC
  have hFTC' : -∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 =
      (elasticEnergy a b (timeAntideriv u) t -
        ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ) - ((1 / 2 : ℝ) * ∫ x, ‖u₀ x‖ ^ 2) := by
    dsimp only [H, P, ψ, F₀, v, D] at hFTC
    simp only [Pi.sub_apply] at hFTC
    rw [hE0] at hFTC; simpa [timeAntideriv_zero u] using hFTC
  calc elasticEnergy a b (timeAntideriv u) t + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2
      = (elasticEnergy a b (timeAntideriv u) t -
          ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ) -
          (-∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) +
          ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ := by ring
    _ = ((1 / 2 : ℝ) * ∫ x, ‖u₀ x‖ ^ 2) +
          ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ := by rw [hFTC']; ring

end PaperLib.Elasticity

end
