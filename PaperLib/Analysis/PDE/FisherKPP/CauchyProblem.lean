/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# The Fisher--KPP Cauchy Problem on Euclidean Space

This module develops the global classical well-posedness, parabolic comparison principles, and
canonical solution operator for the Cauchy problem of the Fisher--KPP reaction-diffusion equation

`∂ₜ u = Δ u + f(u)`  in `(0, ∞) × ℝᴺ`,  `u(0, ·) = u₀` in `L¹_loc(ℝᴺ)`,

on `EuclideanSpace ℝ (Fin N)` with a Fisher--KPP nonlinearity `f` (`TauCeti.PDE.IsFisherKPP f`)
and bounded measurable initial datum `u₀ : EuclideanSpace ℝ (Fin N) → [0, 1]`.

## Main declarations

* `TauCeti.PDE.IsFisherKPPSolution`: classical solution predicate on `(0, ∞) × ℝᴺ` with `L¹_loc`
  initial trace.
* `TauCeti.PDE.le_of_classical_subsol_le_supersol_Icc`: closed-slab whole-space parabolic
  comparison principle for classical sub- and supersolutions.
* `TauCeti.PDE.le_of_classical_subsol_le_supersol`: comparison principle on `(0, ∞) × ℝᴺ`
  under `L¹_loc` initial comparison of `(u - v)₊`.
* `TauCeti.PDE.exists_isFisherKPPSolution`: global existence of a classical solution via
  shifted-Duhamel Picard iteration and heat-semigroup regularity bootstrapping.
* `TauCeti.PDE.kppSol`: the canonical solution operator for the Fisher--KPP Cauchy problem,
  together with uniqueness (`eq_kppSol_of_isFisherKPPSolution`), monotonicity
  (`kppSol_le_of_le_ae`), strict positivity from positive balls
  (`kppSol_strict_pos_of_pos_on_ball`), and the linearized heat-equation upper bound
  (`kppSol_le_exp_mul_heatKernel_convolution`).

## Source correspondence

* Fisher--KPP Cauchy problem and comparison principle: `TauCeti.PDE.IsFisherKPPSolution`,
  `TauCeti.PDE.kppSol`, `TauCeti.PDE.le_of_classical_subsol_le_supersol`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution NNReal RealInnerProductSpace

/-! ### Classical Cauchy problem solution predicate -/

section SolutionPredicate

variable {N : ℕ}

/-- A function `u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ` is a classical Fisher--KPP solution with
reaction `f` and locally integrable initial datum `u₀` if it is jointly continuous on
`(0, ∞) × ℝᴺ`, takes values in `[0, 1]`, is differentiable in time and `C²` in space solving
`∂ₜ u = Δ u + kppExt f u` on `(0, ∞) × ℝᴺ`, and attains `u₀` in `L¹_loc(ℝᴺ)` as `t → 0⁺`. -/
def IsFisherKPPSolution (f : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) ∧
    (∀ t > 0, ∀ x, u t x ∈ Icc (0 : ℝ) 1) ∧
    (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
      deriv (fun s ↦ u s x) t = Δ (u t) x + kppExt f (u t x)) ∧
    LocallyIntegrable u₀ volume ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun t ↦ ∫ x in K, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0))

@[simp, grind =]
theorem isFisherKPPSolution_iff (f : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsFisherKPPSolution f u₀ u ↔
      ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) ∧
        (∀ t > 0, ∀ x, u t x ∈ Icc (0 : ℝ) 1) ∧
        (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
          deriv (fun s ↦ u s x) t = Δ (u t) x + kppExt f (u t x)) ∧
        LocallyIntegrable u₀ volume ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
          Tendsto (fun t ↦ ∫ x in K, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0)) := Iff.rfl

variable {f : ℝ → ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N) → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}

theorem IsFisherKPPSolution.continuousOn (hu : IsFisherKPPSolution f u₀ u) :
    ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) := hu.1

theorem IsFisherKPPSolution.mem_Icc (hu : IsFisherKPPSolution f u₀ u) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) : u t x ∈ Icc (0 : ℝ) 1 := hu.2.1 t ht x

theorem IsFisherKPPSolution.differentiableAt_time (hu : IsFisherKPPSolution f u₀ u) {t : ℝ}
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun s ↦ u s x) t := (hu.2.2.1 t ht x).1

theorem IsFisherKPPSolution.contDiffAt_space (hu : IsFisherKPPSolution f u₀ u) {t : ℝ}
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) : ContDiffAt ℝ 2 (u t) x := (hu.2.2.1 t ht x).2.1

theorem IsFisherKPPSolution.deriv_eq (hu : IsFisherKPPSolution f u₀ u) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) :
    deriv (fun s ↦ u s x) t = Δ (u t) x + kppExt f (u t x) := (hu.2.2.1 t ht x).2.2

theorem IsFisherKPPSolution.locallyIntegrable (hu : IsFisherKPPSolution f u₀ u) :
    LocallyIntegrable u₀ volume := hu.2.2.2.1

theorem IsFisherKPPSolution.tendsto_setIntegral_abs_sub (hu : IsFisherKPPSolution f u₀ u)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0) := hu.2.2.2.2 K hK

/-- The classical Fisher--KPP solution predicate is invariant under modifying the initial datum on
a Lebesgue null set. -/
theorem IsFisherKPPSolution.congr_ae (hu : IsFisherKPPSolution f u₀ u)
    (h : u₀ =ᵐ[volume] v₀) : IsFisherKPPSolution f v₀ u := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.locallyIntegrable.congr h, fun K hK ↦ ?_⟩
  refine (hu.tendsto_setIntegral_abs_sub hK).congr fun t ↦ integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with x hx; rw [hx]

/-- The classical Fisher--KPP solution predicate depends only on values at positive times. -/
theorem IsFisherKPPSolution.congr_pos (hu : IsFisherKPPSolution f u₀ u)
    (huv : ∀ t > 0, ∀ x, u t x = v t x) : IsFisherKPPSolution f u₀ v := by
  refine ⟨hu.1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ (huv t ht x).symm,
    fun t ht x ↦ huv t ht x ▸ hu.mem_Icc ht x, fun t ht x ↦ ?_, hu.locallyIntegrable,
    fun K hK ↦ (hu.tendsto_setIntegral_abs_sub hK).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact setIntegral_congr_fun hK.measurableSet fun x _ ↦ by rw [huv t ht x]⟩
  have hslice : v t = u t := funext fun y ↦ (huv t ht y).symm
  have hev : (fun s ↦ v s x) =ᶠ[𝓝 t] fun s ↦ u s x :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (huv s hs x).symm
  exact ⟨(hu.differentiableAt_time ht x).congr_of_eventuallyEq hev,
    hslice ▸ hu.contDiffAt_space ht x, by rw [hev.deriv_eq, hslice, hu.deriv_eq ht x]⟩

end SolutionPredicate

/-! ### Heat kernel and Laplacian helpers -/

section Helpers

variable {N : ℕ}

private theorem continuous_eval_time {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (u t) := by
  simpa [Function.comp_def] using
    hu.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩

private theorem norm_le_one_of_Icc {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hIcc : ∀ x, g x ∈ Icc (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin N)) : ‖g y‖ ≤ (1 : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hIcc y).1]; exact (hIcc y).2

private theorem locallyIntegrable_of_bounded_Icc {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hIcc : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    LocallyIntegrable g volume := fun x ↦
  ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
    Measure.integrableOn_of_bounded (M := 1) (isCompact_closedBall x 1).measure_lt_top.ne hg
      (ae_restrict_of_ae (ae_of_all _ (norm_le_one_of_Icc hIcc)))⟩

private theorem integrable_heatKernel_mul_sub {t M : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable fun z ↦ heatKernel t z * g (x - z) :=
  convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_heatKernel ht) hg (ae_of_all _ hM) x

private theorem ae_restrict_Ioc_sub_pos {t : ℝ} :
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), s ∈ Ioc (0 : ℝ) t ∧ 0 < t - s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff])] with s hs hne
  exact ⟨hs, sub_pos.mpr (lt_of_le_of_ne hs.2 hne)⟩

private theorem contDiffAt_heatCauchyPotential {g : EuclideanSpace ℝ (Fin N) → ℝ} {M s : ℝ}
    (_hg : AEStronglyMeasurable g volume) (hM : ∀ y, ‖g y‖ ≤ M) (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin N)) : ContDiffAt ℝ 2 (heatCauchyPotential g s) y := by
  rw [heatCauchyPotential_eq_convolution_fun g hs]
  exact ((contDiff_heatKernel_convolution hs (ae_of_all _ hM)).of_le (by simp)).contDiffAt

private theorem integrableOn_abs_sub_of_continuous {g g₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hg : Continuous g)
    (hg₀ : LocallyIntegrable g₀ volume) : IntegrableOn (fun x ↦ |g x - g₀ x|) K :=
  ((hg.continuousOn.integrableOn_compact hK).sub (hg₀.integrableOn_isCompact hK)).abs

private theorem exists_kppExt_slope {f : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (kppExt f))
    (u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ s y, c s y ≤ (L : ℝ)) ∧
      (∀ s y, c s y * (u s y - v s y) = kppExt f (u s y) - kppExt f (v s y)) := by
  refine ⟨fun s y ↦ if u s y = v s y then 0 else
      (kppExt f (u s y) - kppExt f (v s y)) / (u s y - v s y), fun s y ↦ ?_, fun s y ↦ ?_⟩
  · dsimp only; split_ifs with h
    · exact L.coe_nonneg
    · refine (le_abs_self _).trans ?_
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
      simpa only [Real.dist_eq] using hL.dist_le_mul (u s y) (v s y)
  · dsimp only; split_ifs with h <;> [simp [h]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

private theorem kppExt_add_mul_lipschitz {f : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L (kppExt f)) {K : ℝ} (hK : 0 < K) (a b : ℝ) :
    |(kppExt f a + K * a) - (kppExt f b + K * b)| ≤ ((L : ℝ) + K) * |a - b| := by
  have h1 : |kppExt f a - kppExt f b| ≤ (L : ℝ) * |a - b| := by
    simpa [Real.dist_eq] using hL.dist_le_mul a b
  rw [show (kppExt f a + K * a) - (kppExt f b + K * b) =
    (kppExt f a - kppExt f b) + K * (a - b) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hK]; nlinarith)

private theorem stronglyMeasurable_heatCauchyPotential_comp {α : Type*} [MeasurableSpace α]
    {g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hg : StronglyMeasurable (Function.uncurry g))
    {s : α → ℝ} (hs : Measurable s) {t : α → ℝ} (ht : Measurable t)
    {x : α → EuclideanSpace ℝ (Fin N)} (hx : Measurable x) :
    StronglyMeasurable fun a ↦ heatCauchyPotential (g (s a)) (t a) (x a) := by
  have hK₁ : StronglyMeasurable fun q : α × EuclideanSpace ℝ (Fin N) ↦ heatKernel (1 : ℝ) q.2 :=
    ((contDiff_heatKernel (k := 0) 1).continuous.measurable.comp measurable_snd).stronglyMeasurable
  have harg := hK₁.mul (hg.comp_measurable ((hs.comp measurable_fst).prodMk
    ((hx.comp measurable_fst).sub
      ((Real.continuous_sqrt.measurable.comp (ht.comp measurable_fst)).smul measurable_snd))))
  simpa [heatCauchyPotential_def] using harg.integral_prod_right'

private theorem continuousOn_heatCauchyPotential_of_aestronglyMeasurable
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, ‖g y‖ ≤ M) :
    ContinuousOn (Function.uncurry (heatCauchyPotential g)) (Ioi (0 : ℝ) ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨(ht₀ : 0 < t₀), -⟩
  set ε := t₀ / 2; have hε : 0 < ε := half_pos ht₀
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := heatCauchyPotential g ε
  have hφ_cont : Continuous φ := by
    change Continuous (heatCauchyPotential g ε)
    rw [heatCauchyPotential_eq_convolution_fun g hε]
    exact (contDiff_heatKernel_convolution hε (ae_of_all _ hM)).continuous
  have hshift : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      heatCauchyPotential φ (p.1 - ε) p.2) (Ioi ε ×ˢ univ) :=
    ((continuous_heatCauchyPotential hφ_cont (fun y ↦ norm_heatCauchyPotential_le hM ε y)).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)).continuousOn
  have heq : EqOn (Function.uncurry (heatCauchyPotential g))
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ heatCauchyPotential φ (p.1 - ε) p.2)
      (Ioi ε ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨(ht : ε < t), -⟩
    have hte : 0 < t - ε := sub_pos.mpr ht
    have ha := congrFun (convolution_assoc_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun x y z ↦ mul_assoc x y z)
      (integrable_heatKernel hte) (integrable_heatKernel hε) hg (ae_of_all _ hM)) x
    rw [heatKernel_convolution_heatKernel hte hε, sub_add_cancel] at ha
    simpa only [Function.uncurry_apply_pair, φ, heatCauchyPotential_eq_convolution_fun _ hε,
      heatCauchyPotential_eq_convolution _ hte, heatCauchyPotential_eq_convolution _ (hε.trans ht)]
      using ha
  have hmem : (t₀, x₀) ∈ Ioi ε ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
    ⟨half_lt_self ht₀, mem_univ x₀⟩
  exact ((hshift.congr heq) (t₀, x₀) hmem).mono_left
    (nhdsWithin_le_nhds.trans (by rw [nhdsWithin_eq_nhds.mpr
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)]))

private theorem sum_sum_one_mul_fderiv_fderiv_eq_laplacian
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j *
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      Δ g x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem heatKernel_convolution_nonneg_of_ae_nonneg {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ∀ᵐ y, 0 ≤ g y) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ (heatKernel t ⋆ g) x := by
  rw [convolution_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant (volume :
    Measure (EuclideanSpace ℝ (Fin N))) x).ae hg] with z hz
  exact mul_nonneg (heatKernel_pos ht z).le hz

private theorem heatKernel_convolution_le_const {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {M C : ℝ}
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (hC : ∀ᵐ y, g y ≤ C) (x : EuclideanSpace ℝ (Fin N)) :
    (heatKernel t ⋆ g) x ≤ C := by
  have h1 : (heatKernel t ⋆ g) x ≤ (heatKernel t ⋆ fun _ : EuclideanSpace ℝ (Fin N) ↦ C) x := by
    rw [convolution_def, convolution_def]
    refine integral_mono_ae
      (convolutionExists_of_integrable_of_ae_norm_le _ (integrable_heatKernel ht) hg hM x)
      (convolutionExists_of_integrable_of_ae_norm_le _ (integrable_heatKernel ht)
        aestronglyMeasurable_const (ae_of_all _ fun _ ↦ le_rfl (a := ‖C‖)) x) ?_
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant (volume :
      Measure (EuclideanSpace ℝ (Fin N))) x).ae hC] with z hz
    exact mul_le_mul_of_nonneg_left hz (heatKernel_pos ht z).le
  exact h1.trans_eq (by simp [convolution_def, integral_mul_const, integral_heatKernel ht])

private theorem exists_norm_heatKernel_convolution_sub_le_space :
    ∃ C ≥ 0, ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ} {M t : ℝ},
      AEStronglyMeasurable g → (∀ᵐ y, ‖g y‖ ≤ M) → 0 ≤ M → 0 < t →
      ∀ x y, |(heatKernel t ⋆ g) x - (heatKernel t ⋆ g) y| ≤
        C * M * t ^ (-1 / 2 : ℝ) * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin N)) 1
  refine ⟨max C 0, le_max_right _ _, fun {g M t} _hg hM hM0 ht x y ↦ ?_⟩
  have hdiff : Differentiable ℝ (heatKernel t ⋆ g) :=
    (contDiff_heatKernel_convolution ht hM).differentiable (by simp)
  have hbd : ∀ z, ‖fderiv ℝ (heatKernel t ⋆ g) z‖ ≤ max C 0 * M * t ^ (-1 / 2 : ℝ) := fun z ↦ by
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 1 z).trans ?_
    have h2 : (∫ w : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 1 (heatKernel t) w‖) ≤
        max C 0 * t ^ (-1 / 2 : ℝ) :=
      (by simpa using hC t ht : _ ≤ C * t ^ (-1 / 2 : ℝ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc (∫ w : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 1 (heatKernel t) w‖) * M
        ≤ (max C 0 * t ^ (-1 / 2 : ℝ)) * M := mul_le_mul_of_nonneg_right h2 hM0
      _ = max C 0 * M * t ^ (-1 / 2 : ℝ) := by ring
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ hbd z) (mem_univ y) (mem_univ x)

private theorem tendsto_setIntegral_abs_sub_heatKernel_convolution
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, |(heatKernel t ⋆ g) x - g x|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₀, hM₀, hM'⟩ : ∃ M₀ ≥ 0, ∀ᵐ y, ‖g y‖ ≤ M₀ :=
    ⟨max M 0, le_max_right _ _, hM.mono fun _ hy ↦ hy.trans (le_max_left _ _)⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  have hKR' : K ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (max R 0) :=
    hKR.trans (Metric.ball_subset_ball (le_max_left R 0))
  set B : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (max R 0 + 1)
  set g₁ := B.indicator g; set g₂ := Bᶜ.indicator g
  have hg₁_m : AEStronglyMeasurable g₁ := hg.indicator measurableSet_ball
  have hg₂_m : AEStronglyMeasurable g₂ := hg.indicator measurableSet_ball.compl
  have hg_M : ∀ S : Set (EuclideanSpace ℝ (Fin N)), ∀ᵐ y, ‖S.indicator g y‖ ≤ M₀ := fun S ↦
    hM'.mono fun y hy ↦ by by_cases h : y ∈ S <;> [simpa [h] using hy; simp [h, hM₀]]
  have hg₁_mem : MemLp g₁ 1 volume := memLp_one_iff_integrable.mpr <|
    (integrable_indicator_iff measurableSet_ball).mpr <|
      Measure.integrableOn_of_bounded measure_ball_lt_top.ne hg (ae_restrict_of_ae hM')
  have h1_lim : Tendsto (fun t ↦ ∫ x, |(heatKernel t ⋆ g₁) x - g₁ x|) (𝓝[>] 0) (𝓝 0) := by
    have hdist : Tendsto (fun t ↦ ‖convolutionLp (by simp) (heatKernel t) volume
        (hg₁_mem.toLp g₁) - hg₁_mem.toLp g₁‖) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_norm.tendsto _).comp <|
        (tendsto_convolutionLp_heatKernel (E := EuclideanSpace ℝ (Fin N)) (F := ℝ) (p := 1)
          (by simp) (hg₁_mem.toLp g₁)).sub (tendsto_const_nhds (x := hg₁_mem.toLp g₁))
    refine hdist.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (convolutionLp (by simp) (heatKernel t) volume (hg₁_mem.toLp g₁))
        (hg₁_mem.toLp g₁), convolutionLp_ae_eq_convolution (by simp) (integrable_heatKernel ht)
        hg₁_mem, hg₁_mem.coeFn_toLp] with x h1 h2 h3
    rw [Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3]
  have h2_lim : Tendsto (fun t ↦ volume.real K * (M₀ * ∫ z in (ball (0 :
      EuclideanSpace ℝ (Fin N)) 1)ᶜ, heatKernel t z)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_setIntegral_compl_ball_heatKernel
      (E := EuclideanSpace ℝ (Fin N)) one_pos).const_mul M₀).const_mul (volume.real K)
  refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ setIntegral_nonneg hK.measurableSet
    fun x _ ↦ abs_nonneg _) ?_ (by simpa using h1_lim.add h2_lim)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsplit : ∀ x, (heatKernel t ⋆ g) x = (heatKernel t ⋆ g₁) x + (heatKernel t ⋆ g₂) x := by
    intro x; rw [show g = g₁ + g₂ by funext y; by_cases hy : y ∈ B <;> simp [g₁, g₂, hy]]
    exact (convolutionExists_of_integrable_of_ae_norm_le _ (integrable_heatKernel ht) hg₁_m
      (hg_M B) x).distrib_add (convolutionExists_of_integrable_of_ae_norm_le _
        (integrable_heatKernel ht) hg₂_m (hg_M Bᶜ) x)
  have hg₂_bd : ∀ x ∈ K, |(heatKernel t ⋆ g₂) x| ≤
      M₀ * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, heatKernel t z := fun x hx ↦ by
    simpa using norm_heatKernel_convolution_sub_le (r := 1) (ε := 0) ht hg₂_m (hg_M Bᶜ) x 0
      le_rfl fun z hz ↦ by
        have hxz : x - z ∈ B := mem_ball_zero_iff.mpr <| (norm_sub_le x z).trans_lt
          (add_lt_add (mem_ball_zero_iff.mp (hKR' hx)) (mem_ball_zero_iff.mp hz))
        simp [g₂, hxz]
  have hint_g : IntegrableOn (fun x ↦ |(heatKernel t ⋆ g) x - g x|) K :=
    Measure.integrableOn_of_bounded (M := M₀ + M₀) hK.measure_lt_top.ne
      (continuous_abs.comp_aestronglyMeasurable
        ((contDiff_heatKernel_convolution ht hM').continuous.aestronglyMeasurable.sub hg))
      (ae_restrict_of_ae (hM'.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add
          (by simpa using norm_heatKernel_convolution_le ht hM' x) (by simpa using hx))))
  have hint_1 : Integrable (fun x ↦ |(heatKernel t ⋆ g₁) x - g₁ x|) volume :=
    (((L1.integrable_coeFn (convolutionLp (by simp) (heatKernel t) volume (hg₁_mem.toLp g₁))).congr
      (convolutionLp_ae_eq_convolution (by simp) (integrable_heatKernel ht) hg₁_mem)).sub
      (memLp_one_iff_integrable.mp hg₁_mem)).abs
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦
      M₀ * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, heatKernel t z) K :=
    integrableOn_const hK.measure_lt_top.ne
  calc ∫ x in K, |(heatKernel t ⋆ g) x - g x|
      ≤ ∫ x in K, (|(heatKernel t ⋆ g₁) x - g₁ x| +
          M₀ * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, heatKernel t z) := by
        refine setIntegral_mono_on hint_g (hint_1.integrableOn.add hint_c) hK.measurableSet
          fun x hx ↦ ?_
        have hg1x : g₁ x = g x := indicator_of_mem
          (Metric.ball_subset_ball (by linarith : max R 0 ≤ max R 0 + 1) (hKR' hx)) g
        rw [hsplit x, ← hg1x, show (heatKernel t ⋆ g₁) x + (heatKernel t ⋆ g₂) x - g₁ x =
          ((heatKernel t ⋆ g₁) x - g₁ x) + (heatKernel t ⋆ g₂) x by ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (hg₂_bd x hx))
    _ = (∫ x in K, |(heatKernel t ⋆ g₁) x - g₁ x|) + volume.real K *
          (M₀ * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, heatKernel t z) := by
        rw [integral_add hint_1.integrableOn hint_c, setIntegral_const, smul_eq_mul]
    _ ≤ _ := add_le_add
        (setIntegral_le_integral (s := K) hint_1 (ae_of_all _ fun _ ↦ abs_nonneg _)) le_rfl

private theorem tendsto_setIntegral_exp_mul_heatKernel_sub (c : ℝ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : AEStronglyMeasurable g volume)
    (hbd : ∀ y, ‖g y‖ ≤ (1 : ℝ)) (hg_loc : LocallyIntegrable g volume)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, |Real.exp (c * t) * (heatKernel t ⋆ g) x - g x|) (𝓝[>] 0) (𝓝 0) := by
  have hK_heat := tendsto_setIntegral_abs_sub_heatKernel_convolution hg (ae_of_all _ hbd) hK
  have h_err : Tendsto (fun t : ℝ ↦ volume.real K * |Real.exp (c * t) - 1|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦
      volume.real K * |Real.exp (c * t) - 1|).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := 0)))
  refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ setIntegral_nonneg hK.measurableSet
    fun _ _ ↦ abs_nonneg _) ?_ (by simpa only [add_zero] using hK_heat.add h_err)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hc_conv := (contDiff_heatKernel_convolution ht (ae_of_all _ hbd)).continuous
  have hint_l : IntegrableOn (fun x ↦ |Real.exp (c * t) * (heatKernel t ⋆ g) x - g x|) K :=
    integrableOn_abs_sub_of_continuous hK (continuous_const.mul hc_conv) hg_loc
  have hint_k := integrableOn_abs_sub_of_continuous hK hc_conv hg_loc
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ |Real.exp (c * t) - 1|) K :=
    integrableOn_const hK.measure_lt_top.ne
  calc ∫ x in K, |Real.exp (c * t) * (heatKernel t ⋆ g) x - g x|
      ≤ ∫ x in K, (|(heatKernel t ⋆ g) x - g x| + |Real.exp (c * t) - 1|) := by
        refine setIntegral_mono_on hint_l (hint_k.add hint_c) hK.measurableSet fun x _ ↦ ?_
        rw [show Real.exp (c * t) * (heatKernel t ⋆ g) x - g x =
          ((heatKernel t ⋆ g) x - g x) + (Real.exp (c * t) - 1) * (heatKernel t ⋆ g) x by ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
            (by simpa using norm_heatKernel_convolution_le ht (ae_of_all _ hbd) x)))
    _ = (∫ x in K, |(heatKernel t ⋆ g) x - g x|) + volume.real K * |Real.exp (c * t) - 1| := by
        rw [integral_add hint_k hint_c, setIntegral_const, smul_eq_mul]

private theorem wholeSpace_comparison_laplacian {c u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {T γ : ℝ} (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry (u - v) '' (Icc 0 T ×ˢ univ)))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t - (Δ (u t) x + c t x * u t x) ≤
        deriv (fun s ↦ v s x) t - (Δ (v t) x + c t x * v t x))
    (hinit : ∀ x, u 0 x ≤ v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ v t x :=
  le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) (b := fun _ _ ↦ 0) (c := c) (Lam := N)
    (β := 0) (γ := γ) (fun _ _ _ ξ ↦ by
      simp only [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (fun _ _ _ ↦ by
      simp only [Matrix.trace_one, Fintype.card_fin]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
    (fun _ _ _ ↦ by simp) hc hucont hvcont hbdd hucd hvcd hudiff hvdiff (fun s hs x ↦ by
      rw [sum_sum_one_mul_fderiv_fderiv_eq_laplacian, sum_sum_one_mul_fderiv_fderiv_eq_laplacian]
      simpa only [map_zero, add_zero] using hP hs x) hinit

end Helpers

/-! ### Whole-space parabolic comparison principles -/

section Comparison

variable {N : ℕ} {f : ℝ → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}

/-- **Closed-slab comparison principle for Fisher--KPP sub- and supersolutions.** If `f` is
Fisher--KPP, `u` and `v` are continuous on `[t₀, T] × ℝᴺ` with `u - v` bounded above there,
`C²` in space and differentiable in time on `(t₀, T) × ℝᴺ`, and satisfy
`∂ₜ u - Δ u ≤ kppExt f u` and `∂ₜ v - Δ v ≥ kppExt f v` on `(t₀, T) × ℝᴺ` with
`u(t₀, ·) ≤ v(t₀, ·)`, then `u ≤ v` on `[t₀, T] × ℝᴺ`. -/
theorem le_of_classical_subsol_le_supersol_Icc (hf : IsFisherKPP f) {t₀ T : ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry (u - v) '' (Icc t₀ T ×ˢ univ)))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (husub : ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ x, deriv (fun s ↦ u s x) t ≤ Δ (u t) x + kppExt f (u t x))
    (hvsup : ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ x, Δ (v t) x + kppExt f (v t x) ≤ deriv (fun s ↦ v s x) t)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) : ∀ ⦃t⦄, t ∈ Icc t₀ T → ∀ x, u t x ≤ v t x := by
  set u' := fun s x ↦ u (s + t₀) x; set v' := fun s x ↦ v (s + t₀) x
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  obtain ⟨c, hc_le, hc_mul⟩ := exists_kppExt_slope hL u' v'
  have hshift : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.1 + t₀, p.2))
      (Icc 0 (T - t₀) ×ˢ univ) (Icc t₀ T ×ˢ univ) := fun ⟨s, x⟩ ⟨hs, _⟩ ↦
    ⟨⟨by dsimp only at hs; linarith [hs.1], by dsimp only at hs; linarith [hs.2]⟩, mem_univ x⟩
  have hcmp := wholeSpace_comparison_laplacian (c := c) (u := u') (v := v') (T := T - t₀) (γ := L)
    (fun s _ x ↦ hc_le s x)
    (hucont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn hshift)
    (hvcont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn hshift)
    (let ⟨M, hM⟩ := hbdd; ⟨M, fun _ ⟨⟨s, x⟩, hs, h⟩ ↦ h ▸ hM ⟨(s + t₀, x), hshift hs, rfl⟩⟩)
    (fun s hs x ↦ hucd ⟨by linarith [hs.1], by linarith [hs.2]⟩ x)
    (fun s hs x ↦ hvcd ⟨by linarith [hs.1], by linarith [hs.2]⟩ x)
    (fun s hs x ↦ ((hudiff ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).hasDerivAt.comp_add_const
      s t₀).differentiableAt)
    (fun s hs x ↦ ((hvdiff ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).hasDerivAt.comp_add_const
      s t₀).differentiableAt)
    (fun s hs x ↦ by
      have hs' : s + t₀ ∈ Ioo t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [((hudiff hs' x).hasDerivAt.comp_add_const s t₀).deriv,
        ((hvdiff hs' x).hasDerivAt.comp_add_const s t₀).deriv]
      have := husub hs' x; have := hvsup hs' x; have := hc_mul s x
      dsimp only [u', v'] at *; linarith)
    (fun x ↦ by simpa [u', v'] using hinit x)
  intro t ht x; simpa [u', v'] using hcmp (t := t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x

private theorem hasDerivAt_exp_mul_heatCauchyPotential {L : ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) (hφ_bd : ∀ y, ‖φ y‖ ≤ M) {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun r ↦ Real.exp (L * r) * heatCauchyPotential φ r y)
      (Δ (fun z ↦ Real.exp (L * s) * heatCauchyPotential φ s z) y +
        L * (Real.exp (L * s) * heatCauchyPotential φ s y)) s := by
  have hexp : HasDerivAt (fun r ↦ Real.exp (L * r)) (L * Real.exp (L * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp
  have hheat := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hφ_bd) hs y
  have hlap : Δ (fun z ↦ Real.exp (L * s) * heatCauchyPotential φ s z) y =
      Real.exp (L * s) * Δ (heatCauchyPotential φ s) y := by
    change Δ (Real.exp (L * s) • heatCauchyPotential φ s) y = _
    rw [laplacian_smul (Real.exp (L * s)) (contDiffAt_heatCauchyPotential hφ_meas hφ_bd hs y)]; rfl
  refine (hexp.mul hheat).congr_deriv ?_; rw [hlap]; ring

private theorem le_zero_of_le_exp_mul_heatKernel_convolution {a L t M : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : 0 ≤ L) (ht : 0 < t) (hφ_cont : ∀ ε ∈ Ioo (0 : ℝ) t, Continuous (φ ε))
    (hφ_nonneg : ∀ ε ∈ Ioo (0 : ℝ) t, ∀ y, 0 ≤ φ ε y)
    (hφ_le : ∀ ε ∈ Ioo (0 : ℝ) t, ∀ y, φ ε y ≤ M)
    (hinit : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun ε ↦ ∫ y in K, φ ε y) (𝓝[>] 0) (𝓝 0))
    (hstep : ∀ ε ∈ Ioo (0 : ℝ) t,
      a ≤ Real.exp (L * (t - ε)) * (heatKernel (t - ε) ⋆ φ ε) x) : a ≤ 0 := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
  set C_tail := Real.exp (L * t) * M * (2 : ℝ) ^ ((N : ℝ) / 2)
  have htail_lim : Tendsto (fun R : ℝ ↦ ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ,
      heatKernel t z) atTop (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun R : ℝ ↦ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ.indicator (heatKernel t))
      (heatKernel t) (Eventually.of_forall fun _ : ℝ ↦
        ((contDiff_heatKernel (k := 0) t).continuous.aestronglyMeasurable).indicator
          measurableSet_closedBall.compl)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ
        · rw [indicator_of_mem hz, Real.norm_of_nonneg (heatKernel_pos ht z).le]
        · rw [indicator_of_notMem hz, norm_zero]; exact (heatKernel_pos ht z).le)
      (integrable_heatKernel ht) (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_gt_atTop ‖z‖] with R hR
        rw [indicator_of_notMem (by simp [Metric.mem_closedBall, dist_zero_right, hR.le])])
    rw [integral_zero] at hdom
    exact hdom.congr fun R ↦ integral_indicator measurableSet_closedBall.compl
  obtain ⟨R, hR, _⟩ := (((by simpa using htail_lim.const_mul C_tail :
      Tendsto (fun R : ℝ ↦ C_tail * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ,
        heatKernel t z) atTop (𝓝 0)).eventually
    (gt_mem_nhds (half_pos hδ))).and (eventually_gt_atTop (0 : ℝ))).exists
  set C_in := Real.exp (L * t) * (4 * π * (t / 2)) ^ (-(N : ℝ) / 2)
  obtain ⟨ε, ⟨hε_oo, hin_lt⟩⟩ := ((Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos ht))
    fun _ h ↦ h).and ((by simpa using (hinit (closedBall x R)
      (isCompact_closedBall x R)).const_mul C_in :
      Tendsto (fun ε ↦ C_in * ∫ y in closedBall x R, φ ε y) (𝓝[>] 0) (𝓝 0)).eventually
        (gt_mem_nhds (half_pos hδ)))).exists
  have hε_t : ε ∈ Ioo (0 : ℝ) t := ⟨hε_oo.1, hε_oo.2.trans (half_lt_self ht)⟩
  have htε_lo : t / 2 ≤ t - ε := by linarith [hε_oo.2]
  have htε_pos : 0 < t - ε := by linarith [hε_oo.2, ht]
  have hconv_int : Integrable fun z ↦ heatKernel (t - ε) z * φ ε (x - z) :=
    integrable_heatKernel_mul_sub htε_pos (hφ_cont ε hε_t).aestronglyMeasurable
      (fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg ε hε_t y)]; exact hφ_le ε hε_t y) x
  have hin_bound : (∫ z in closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        heatKernel (t - ε) z * φ ε (x - z)) ≤
      (4 * π * (t / 2)) ^ (-(N : ℝ) / 2) * ∫ y in closedBall x R, φ ε y := by
    have h1 := setIntegral_mono_on hconv_int.integrableOn
      ((((hφ_cont ε hε_t).comp (continuous_const.sub continuous_id)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 R)).const_mul
        ((4 * π * (t / 2)) ^ (-(N : ℝ) / 2)))
      measurableSet_closedBall fun z _ ↦ mul_le_mul_of_nonneg_right
        ((heatKernel_le htε_pos z).trans (by
          rw [finrank_euclideanSpace_fin]
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul_of_nonneg_left htε_lo (by positivity))
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))))
        (hφ_nonneg ε hε_t _)
    have h2 : (∫ z in closedBall (0 : EuclideanSpace ℝ (Fin N)) R, φ ε (x - z)) =
        ∫ y in closedBall x R, φ ε y :=
      (show (fun z : EuclideanSpace ℝ (Fin N) ↦ x - z) ⁻¹' closedBall x R = closedBall 0 R by
        ext z; simp [Metric.mem_closedBall, dist_eq_norm]) ▸
        (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
          (Homeomorph.subLeft x).measurableEmbedding (φ ε) (closedBall x R)
    rw [integral_const_mul] at h1
    simpa only [Function.comp_apply, Pi.sub_apply, id_eq, h2] using h1
  have hout_bound : (∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ,
        heatKernel (t - ε) z * φ ε (x - z)) ≤ M * (2 : ℝ) ^ ((N : ℝ) / 2) *
        ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, heatKernel t z := by
    have h1 := setIntegral_mono_on (s := (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ)
      hconv_int.integrableOn
      ((integrable_heatKernel ht).integrableOn.const_mul (M * (2 : ℝ) ^ ((N : ℝ) / 2)))
      measurableSet_closedBall.compl fun z _ ↦ by
        have hK_cmp : heatKernel (t - ε) z ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * heatKernel t z :=
          (heatKernel_le_mul_heatKernel (s' := t) htε_pos (by linarith [hε_t.1]) z).trans <| by
            rw [finrank_euclideanSpace_fin]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
              ((div_le_iff₀ htε_pos).mpr (by linarith)) (by positivity)) (heatKernel_pos ht z).le
        exact (mul_le_mul hK_cmp (hφ_le ε hε_t _) (hφ_nonneg ε hε_t _)
          (mul_nonneg (by positivity) (heatKernel_pos ht z).le)).trans_eq (by ring)
    rwa [integral_const_mul] at h1
  calc a ≤ Real.exp (L * (t - ε)) * (heatKernel (t - ε) ⋆ φ ε) x := hstep ε hε_t
    _ ≤ Real.exp (L * t) * (heatKernel (t - ε) ⋆ φ ε) x := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hε_t.1]) hL))
        (heatKernel_convolution_nonneg_of_ae_nonneg htε_pos (ae_of_all _ (hφ_nonneg ε hε_t)) x)
    _ ≤ C_in * (∫ y in closedBall x R, φ ε y) + C_tail *
          ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, heatKernel t z := by
        rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_add_compl measurableSet_closedBall hconv_int]
        exact (mul_le_mul_of_nonneg_left (add_le_add hin_bound hout_bound)
          (Real.exp_pos _).le).trans_eq (by simp only [C_in, C_tail]; ring)
    _ ≤ δ / 2 + δ / 2 := add_le_add hin_lt.le hR.le
    _ = δ := add_halves δ

/-- **Comparison principle on `(0, ∞) × ℝᴺ` with `L¹_loc` initial trace.** Let `f` be Fisher--KPP,
and let `u, v` be continuous on `(0, ∞) × ℝᴺ`, `C²` in space and differentiable in time there,
with `u - v` bounded above on every bounded slab `(0, T] × ℝᴺ`. If
`∂ₜ u - Δ u ≤ kppExt f u` and `∂ₜ v - Δ v ≥ kppExt f v` on `(0, ∞) × ℝᴺ`, and
`∫_K max (u t x - v t x) 0 dx → 0` as `t → 0⁺` for every compact `K`, then `u t x ≤ v t x` for
all `t > 0` and all `x`. -/
theorem le_of_classical_subsol_le_supersol (hf : IsFisherKPP f)
    (hucont : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ))
    (hbdd : ∀ T > 0, ∃ M, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, u t x - v t x ≤ M)
    (hucd : ∀ t > 0, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ t > 0, ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (husub : ∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t ≤ Δ (u t) x + kppExt f (u t x))
    (hvsup : ∀ t > 0, ∀ x, Δ (v t) x + kppExt f (v t x) ≤ deriv (fun s ↦ v s x) t)
    (hinit : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun t ↦ ∫ x in K, max (u t x - v t x) 0) (𝓝[>] 0) (𝓝 0)) :
    ∀ t > 0, ∀ x, u t x ≤ v t x := by
  intro t ht x; obtain ⟨M₀, hM₀⟩ := hbdd t ht; set M := max M₀ 0
  have hM : ∀ s ∈ Ioc (0 : ℝ) t, ∀ y, u s y - v s y ≤ M := fun s hs y ↦
    (hM₀ s hs y).trans (le_max_left _ _)
  have hφ_cont_of : ∀ ε > 0, Continuous fun y ↦ max (u ε y - v ε y) 0 := fun ε hε ↦
    ((continuous_eval_time hucont hε).sub (continuous_eval_time hvcont hε)).max continuous_const
  obtain ⟨L, hL_exists⟩ := hf.exists_lipschitzWith_kppExt
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) t, u t x - v t x ≤ Real.exp ((L : ℝ) * (t - ε)) *
      (heatKernel (t - ε) ⋆ fun y ↦ max (u ε y - v ε y) 0) x := by
    intro ε hε; set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u ε y - v ε y) 0
    have hφ_cont : Continuous φ := hφ_cont_of ε hε.1
    have hφ_norm : ∀ y, ‖φ y‖ ≤ M := fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hM ε ⟨hε.1, hε.2.le⟩ y) (le_max_right _ _)
    set w := fun s y ↦ u (s + ε) y - v (s + ε) y
    set W := fun s y ↦ Real.exp ((L : ℝ) * s) * heatCauchyPotential φ s y
    obtain ⟨c, hc_le, hc_mul⟩ := exists_kppExt_slope hL_exists
      (fun s y ↦ u (s + ε) y) (fun s y ↦ v (s + ε) y)
    have hW_nonneg : ∀ s y, 0 ≤ W s y := fun s y ↦ mul_nonneg (Real.exp_pos _).le (by
      rw [heatCauchyPotential_def]
      exact integral_nonneg fun z ↦ mul_nonneg (heatKernel_pos one_pos z).le (le_max_right _ _))
    have hshift : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.1 + ε, p.2))
        (Icc 0 (t - ε) ×ˢ univ) (Ioi (0 : ℝ) ×ˢ univ) := fun ⟨s, y⟩ ⟨hs, _⟩ ↦
      ⟨show (0 : ℝ) < s + ε by dsimp only at hs; linarith [hs.1, hε.1], mem_univ y⟩
    have hcmp := wholeSpace_comparison_laplacian (c := c) (u := w) (v := W) (T := t - ε) (γ := L)
      (fun s _ y ↦ hc_le s y)
      ((hucont.sub hvcont).comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn hshift)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (continuous_heatCauchyPotential hφ_cont hφ_norm)).continuousOn)
      ⟨M, by rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; simp only [Function.uncurry_apply_pair, Pi.sub_apply]
             linarith [hM (s + ε) ⟨by linarith [hs.1, hε.1], by linarith [hs.2]⟩ y, hW_nonneg s y]⟩
      (fun s hs y ↦ (hucd (s + ε) (by linarith [hs.1, hε.1]) y).sub
        (hvcd (s + ε) (by linarith [hs.1, hε.1]) y))
      (fun s hs y ↦ contDiffAt_const.mul
        (contDiffAt_heatCauchyPotential hφ_cont.aestronglyMeasurable hφ_norm hs.1 y))
      (fun s hs y ↦
        (((hudiff (s + ε) (by linarith [hs.1, hε.1]) y).hasDerivAt.comp_add_const s ε).sub
          ((hvdiff (s + ε) (by linarith [hs.1, hε.1]) y).hasDerivAt.comp_add_const
            s ε)).differentiableAt)
      (fun s hs y ↦ (hasDerivAt_exp_mul_heatCauchyPotential hφ_cont.aestronglyMeasurable
        hφ_norm hs.1 y).differentiableAt)
      (fun s hs y ↦ by
        have hsε : 0 < s + ε := by linarith [hs.1, hε.1]
        have hdw : deriv (fun r ↦ w r y) s =
            deriv (fun r ↦ u r y) (s + ε) - deriv (fun r ↦ v r y) (s + ε) :=
          (((hudiff (s + ε) hsε y).hasDerivAt.comp_add_const s ε).sub
            ((hvdiff (s + ε) hsε y).hasDerivAt.comp_add_const s ε)).deriv
        rw [(hasDerivAt_exp_mul_heatCauchyPotential hφ_cont.aestronglyMeasurable
            hφ_norm hs.1 y).deriv, hdw,
          (show Δ (w s) y = Δ (u (s + ε)) y - Δ (v (s + ε)) y from
            (hucd (s + ε) hsε y).laplacian_sub (hvcd (s + ε) hsε y))]
        have := husub (s + ε) hsε y; have := hvsup (s + ε) hsε y; have := hc_mul s y
        have := mul_le_mul_of_nonneg_right (hc_le s y) (hW_nonneg s y); linarith)
      (fun y ↦ by simp only [w, W, zero_add, mul_zero, Real.exp_zero, one_mul,
        heatCauchyPotential_zero]; exact le_max_left _ _)
    simpa only [w, W, sub_add_cancel, heatCauchyPotential_eq_convolution φ (sub_pos.mpr hε.2) x]
      using hcmp (t := t - ε) ⟨(sub_pos.mpr hε.2).le, le_rfl⟩ x
  exact sub_nonpos.mp <| le_zero_of_le_exp_mul_heatKernel_convolution L.coe_nonneg ht
    (fun ε hε ↦ hφ_cont_of ε hε.1) (fun _ _ _ ↦ le_max_right _ _)
    (fun ε hε y ↦ max_le (hM ε ⟨hε.1, hε.2.le⟩ y) (le_max_right _ _)) hinit hstep

private theorem tendsto_setIntegral_max_sub_of_tendsto_abs_sub {N : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_c : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ))
    (hv_c : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ))
    (hu₀_loc : LocallyIntegrable u₀ volume) (hv₀_loc : LocallyIntegrable v₀ volume)
    (hle : u₀ ≤ᵐ[volume] v₀)
    (hu_t : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun t ↦ ∫ x in K, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0))
    (hv_t : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun t ↦ ∫ x in K, |v t x - v₀ x|) (𝓝[>] 0) (𝓝 0))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, max (u t x - v t x) 0) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ setIntegral_nonneg hK.measurableSet
    fun x _ ↦ le_max_right _ _) ?_ (by simpa using (hu_t K hK).add (hv_t K hK))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hint_max : IntegrableOn (fun x ↦ max (u t x - v t x) 0) K :=
    (((continuous_eval_time hu_c ht).sub (continuous_eval_time hv_c ht)).max
      continuous_const).continuousOn.integrableOn_compact hK
  have hint_u := integrableOn_abs_sub_of_continuous hK (continuous_eval_time hu_c ht) hu₀_loc
  have hint_v := integrableOn_abs_sub_of_continuous hK (continuous_eval_time hv_c ht) hv₀_loc
  calc ∫ x in K, max (u t x - v t x) 0
      ≤ ∫ x in K, (|u t x - u₀ x| + |v t x - v₀ x|) := by
        refine setIntegral_mono_ae_restrict hint_max (hint_u.add hint_v) ?_
        filter_upwards [ae_restrict_of_ae hle] with x hx
        have h1 : u t x - u₀ x ≤ |u t x - u₀ x| := le_abs_self _
        have h2 : v₀ x - v t x ≤ |v t x - v₀ x| := by rw [abs_sub_comm]; exact le_abs_self _
        exact max_le (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∫ x in K, |u t x - u₀ x|) + ∫ x in K, |v t x - v₀ x| := integral_add hint_u hint_v

/-- Comparison principle for two classical Fisher--KPP solutions whose initial data are ordered
almost everywhere. -/
theorem IsFisherKPPSolution.le_of_le_ae (hf : IsFisherKPP f) {u₀ v₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsFisherKPPSolution f u₀ u) (hv : IsFisherKPPSolution f v₀ v)
    (hle : u₀ ≤ᵐ[volume] v₀) : ∀ t > 0, ∀ x, u t x ≤ v t x :=
  le_of_classical_subsol_le_supersol hf hu.continuousOn hv.continuousOn
    (fun T _ ↦ ⟨1, fun t ht x ↦ by linarith [(hu.mem_Icc ht.1 x).2, (hv.mem_Icc ht.1 x).1]⟩)
    (fun t ht x ↦ hu.contDiffAt_space ht x) (fun t ht x ↦ hv.contDiffAt_space ht x)
    (fun t ht x ↦ hu.differentiableAt_time ht x) (fun t ht x ↦ hv.differentiableAt_time ht x)
    (fun t ht x ↦ (hu.deriv_eq ht x).le) (fun t ht x ↦ (hv.deriv_eq ht x).ge) fun K hK ↦
    tendsto_setIntegral_max_sub_of_tendsto_abs_sub hu.continuousOn hv.continuousOn
      hu.locallyIntegrable hv.locallyIntegrable hle
      (fun K hK ↦ hu.tendsto_setIntegral_abs_sub hK)
      (fun K hK ↦ hv.tendsto_setIntegral_abs_sub hK) hK

/-- Uniqueness for the Fisher--KPP Cauchy problem among classical solutions with almost-everywhere
equal initial data. -/
theorem IsFisherKPPSolution.eq_of_ae_eq (hf : IsFisherKPP f) {u₀ v₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsFisherKPPSolution f u₀ u) (hv : IsFisherKPPSolution f v₀ v)
    (heq : u₀ =ᵐ[volume] v₀) : ∀ t > 0, ∀ x, u t x = v t x := fun t ht x ↦
  le_antisymm (hu.le_of_le_ae hf hv heq.le t ht x) (hv.le_of_le_ae hf hu heq.symm.le t ht x)

end Comparison

/-! ### Global existence via shifted-Duhamel Picard iteration -/

section Existence

variable {N : ℕ}

private theorem heatKernel_convolution_heatDuhamelPotential
    {h : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {ε r M : ℝ}
    (hh : StronglyMeasurable (Function.uncurry h)) (hε : 0 < ε) (hr : 0 < r)
    (hM : ∀ s ∈ Icc (0 : ℝ) ε, ∀ y, ‖h s y‖ ≤ M) (x : EuclideanSpace ℝ (Fin N)) :
    (heatKernel r ⋆ heatDuhamelPotential h ε) x =
      ∫ s in (0 : ℝ)..ε, (heatKernel (r + (ε - s)) ⋆ h s) x := by
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      heatKernel r p.1 * heatCauchyPotential (h p.2) (ε - p.2) (x - p.1))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) ε))) := by
    refine ((integrable_heatKernel hr).mul_prod
      (integrableOn_const (C := M) (by simp : volume (Ioc (0 : ℝ) ε) ≠ ⊤))).mono'
      ((((contDiff_heatKernel (k := 0) r).continuous.comp continuous_fst).stronglyMeasurable).mul
        (stronglyMeasurable_heatCauchyPotential_comp hh measurable_snd
          (measurable_const.sub measurable_snd)
          (measurable_const.sub measurable_fst))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with q hs
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hr q.1).le]
    exact mul_le_mul_of_nonneg_left
      (norm_heatCauchyPotential_le (M := M) (hM q.2 ⟨hs.1.le, hs.2⟩) (ε - q.2) (x - q.1))
      (heatKernel_pos hr q.1).le
  have hduh : ∀ y, heatDuhamelPotential h ε y =
      ∫ s in Ioc (0 : ℝ) ε, heatCauchyPotential (h s) (ε - s) y := fun y ↦ by
    rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le hε.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ ε by simp [ae_iff]] with s hne hs
    exact (heatCauchyPotential_eq_convolution (h s) (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) y).symm
  rw [convolution_def, intervalIntegral.integral_of_le hε.le]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hduh]
  simp_rw [← integral_const_mul]; rw [integral_integral_swap hF_int]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ ε by simp [ae_iff]] with s hne hs
  have hsε : 0 < ε - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  have hassoc := congrFun (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (fun x y z ↦ mul_assoc x y z)
    (integrable_heatKernel hr) (integrable_heatKernel hsε)
    ((hh.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ hM s ⟨hs.1.le, hs.2⟩ y)) x
  rw [heatKernel_convolution_heatKernel hr hsε] at hassoc
  simpa [convolution_def, heatCauchyPotential_eq_convolution (h s) hsε] using hassoc.symm

private theorem continuousOn_heatDuhamelPotential_slab
    {H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {T : ℝ} (hT : 0 < T) {M : ℝ≥0} {Lip : ℝ≥0}
    (hH_meas : StronglyMeasurable (Function.uncurry H))
    (hH_bd : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, ‖H r y‖ ≤ (M : ℝ))
    (hH_holder : ∀ r ∈ Icc (0 : ℝ) T, HolderWith Lip 1 (H r)) :
    ContinuousOn (Function.uncurry (heatDuhamelPotential H)) (Icc (0 : ℝ) T ×ˢ univ) := by
  set Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hH := (holderWith_heatDuhamelPotential (T := Tnn) (M := M) hH_meas hH_bd hH_holder
    zero_lt_one (by norm_num)).continuous zero_lt_one
  rw [continuousOn_iff_continuous_domRestrict]
  let map : (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) →
      ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin N)) 0 Tnn :=
    fun p ↦ ParabolicSpaceTime.slabMk (a := (0 : ℝ)) (b := Tnn) p.1.2 ⟨p.1.1, p.2.1⟩
  have hmap : Continuous map := ParabolicSpaceTime.continuous_slabMk.comp
    ((continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
  convert hH.comp hmap using 1
  ext ⟨⟨t, x⟩, hx⟩
  simp [map, ParabolicSpaceTime.time_slabMk, ParabolicSpaceTime.space_slabMk]

private theorem exists_shifted_duhamel_solution {f : ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsFisherKPP f)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) :
    ∃ K > 0, ∃ u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      StronglyMeasurable (Function.uncurry u) ∧ (∀ t x, u t x ∈ Icc (0 : ℝ) 1) ∧
      (∀ t > 0, ∀ x, u t x = Real.exp (-K * t) * ((heatKernel t ⋆ u₀) x +
        heatDuhamelPotential
          (fun s y ↦ Real.exp (K * s) * (kppExt f (u s y) + K * u s y)) t x)) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  set K := (L : ℝ) + 1; have hK : 0 < K := by positivity
  set g := fun s ↦ kppExt f s + K * s; set C := (L : ℝ) + K; have hC : 0 < C := by positivity
  have hg_cont : Continuous g := hf.continuous_kppExt.add (continuous_const.mul continuous_id)
  have hg_lip : ∀ a b, |g a - g b| ≤ C * |a - b| := kppExt_add_mul_lipschitz hL hK
  have hg_Icc : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) K := fun s hs ↦ by
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [kppExt_of_nonpos hf.map_zero le_rfl]; ring
    have hg1 : g 1 = K := by dsimp only [g]; rw [kppExt_of_one_le hf.map_one le_rfl]; ring
    have hmono : Monotone g := fun a b hab ↦ by
      have h1 := (abs_le.mp (show |kppExt f b - kppExt f a| ≤ (L : ℝ) * (b - a) by
        simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] using hL.dist_le_mul b a)).1
      dsimp only [g]; nlinarith [L.coe_nonneg]
    exact ⟨hg0 ▸ hmono hs.1, hg1 ▸ hmono hs.2⟩
  let u₀' := hu₀_meas.mk u₀
  have hu₀'_eq : ∀ t > 0, heatKernel t ⋆ u₀ = heatKernel t ⋆ u₀' := fun t _ ↦ funext fun x ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      hu₀_meas.ae_eq_mk] with z hz; rw [hz]
  have hu₀_sm : StronglyMeasurable fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      if 0 < p.1 then (heatKernel p.1 ⋆ u₀) p.2 else 0 := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        if 0 < p.1 then (heatKernel p.1 ⋆ u₀) p.2 else 0) =
        fun p ↦ if 0 < p.1 then heatCauchyPotential u₀' p.1 p.2 else 0 := by
      ext ⟨t, x⟩; split_ifs with ht
      · rw [hu₀'_eq t ht, heatCauchyPotential_eq_convolution _ ht x]
      · rfl
    exact heq ▸ (stronglyMeasurable_heatCauchyPotential_comp (α := ℝ × EuclideanSpace ℝ (Fin N))
      (g := fun _ y ↦ u₀' y) (hu₀_meas.stronglyMeasurable_mk.comp_measurable measurable_snd)
      (s := fun _ ↦ (0 : ℝ)) measurable_const measurable_fst measurable_snd).ite
      (measurableSet_lt measurable_const measurable_fst) stronglyMeasurable_const
  let Fof : (ℝ → EuclideanSpace ℝ (Fin N) → ℝ) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun v s y ↦ Real.exp (K * s) * g (v s y)
  let step : (ℝ → EuclideanSpace ℝ (Fin N) → ℝ) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun v t x ↦ if 0 < t then Real.exp (-K * t) * ((heatKernel t ⋆ u₀) x +
      heatDuhamelPotential (Fof v) t x) else 0
  let uSeq : ℕ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ := Nat.rec (fun _ _ ↦ 0) (fun _ v ↦ step v)
  have hF_prop : ∀ {v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ t x, v t x ∈ Icc (0 : ℝ) 1) → StronglyMeasurable (Function.uncurry v) →
      StronglyMeasurable (Function.uncurry (Fof v)) ∧
      (∀ T ≥ 0, ∀ s ∈ Icc (0 : ℝ) T, ∀ y, ‖Fof v s y‖ ≤ Real.exp (K * T) * K) := fun hvIcc hvm ↦
    ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
        (hg_cont.comp_stronglyMeasurable hvm), fun T _ s hs y ↦ by
      have h0 := (hg_Icc _ (hvIcc s y)).1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK.le))
        (hg_Icc _ (hvIcc s y)).2 h0 (Real.exp_pos _).le⟩
  have hF_int : ∀ {v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ t x, v t x ∈ Icc (0 : ℝ) 1) → StronglyMeasurable (Function.uncurry v) →
      ∀ t > 0, ∀ x, IntervalIntegrable (fun s ↦ (heatKernel (t - s) ⋆ Fof v s) x) volume 0 t :=
    fun hvIcc hvm t ht x ↦
      let ⟨hm, hb⟩ := hF_prop hvIcc hvm
      intervalIntegrable_heatKernel_convolution hm (ae_restrict_of_forall_mem measurableSet_Ioo
        fun s hs ↦ ae_of_all _ fun y ↦ hb t ht.le s ⟨hs.1.le, hs.2.le⟩ y) ht x
  have hmem : ∀ n, (∀ t x, uSeq n t x ∈ Icc (0 : ℝ) 1) ∧
      StronglyMeasurable (Function.uncurry (uSeq n)) := by
    intro n; induction n with
    | zero => exact ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, stronglyMeasurable_const⟩
    | succ n ih =>
      obtain ⟨hIcc, hmeas⟩ := ih; obtain ⟨hF_meas, _⟩ := hF_prop hIcc hmeas
      refine ⟨fun t x ↦ ?_, ?_⟩
      · change step (uSeq n) t x ∈ Icc 0 1; dsimp only [step]; split_ifs with ht
        · have hconv0 := heatKernel_convolution_nonneg_of_ae_nonneg ht
            (ae_of_all _ fun y ↦ (hu₀_Icc y).1) x
          have hconv1 := heatKernel_convolution_le_const ht hu₀_meas
            (ae_of_all _ (norm_le_one_of_Icc hu₀_Icc)) (ae_of_all _ fun y ↦ (hu₀_Icc y).2) x
          have hduh0 : 0 ≤ heatDuhamelPotential (Fof (uSeq n)) t x := by
            rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le ht.le]
            refine setIntegral_nonneg_of_ae_restrict ?_
            filter_upwards [ae_restrict_Ioc_sub_pos] with s ⟨_, hst⟩
            exact heatKernel_convolution_nonneg_of_ae_nonneg hst
              (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (hg_Icc _ (hIcc s y)).1) x
          have hduh1 : heatDuhamelPotential (Fof (uSeq n)) t x ≤ Real.exp (K * t) - 1 := by
            have hftc : (∫ s in (0 : ℝ)..t, K * Real.exp (K * s)) = Real.exp (K * t) - 1 := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (K * s))
                (fun s _ ↦ ((hasDerivAt_id s).const_mul K).exp.congr_deriv (by simp [mul_comm]))
                (Continuous.intervalIntegrable (by fun_prop) 0 t)]; simp
            rw [heatDuhamelPotential_def, ← hftc, intervalIntegral.integral_of_le ht.le,
              intervalIntegral.integral_of_le ht.le]
            refine setIntegral_mono_ae_restrict ((intervalIntegrable_iff_integrableOn_Ioc_of_le
              ht.le).mp (hF_int hIcc hmeas t ht x))
              ((Continuous.intervalIntegrable (by fun_prop) 0 t).1) ?_
            filter_upwards [ae_restrict_Ioc_sub_pos] with s ⟨_, hst⟩
            exact (heatKernel_convolution_le_const (g := Fof (uSeq n) s) hst
              (hF_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
                  (hg_Icc _ (hIcc s y)).1)]
                exact mul_le_mul_of_nonneg_left (hg_Icc _ (hIcc s y)).2 (Real.exp_pos _).le)
              (ae_of_all _ fun y ↦ mul_le_mul_of_nonneg_left
                (hg_Icc _ (hIcc s y)).2 (Real.exp_pos _).le) x).trans_eq (mul_comm _ _)
          refine ⟨mul_nonneg (Real.exp_pos _).le (add_nonneg hconv0 hduh0),
            (mul_le_mul_of_nonneg_left (add_le_add hconv1 hduh1) (Real.exp_pos _).le).trans_eq
              (by rw [add_sub_cancel, ← Real.exp_add]; simp)⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · have hduh_sm : StronglyMeasurable fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
            if 0 < p.1 then heatDuhamelPotential (Fof (uSeq n)) p.1 p.2 else 0 := by
          have hind : StronglyMeasurable fun q : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ ↦
              if 0 < q.2 ∧ q.2 ≤ q.1.1 then
                heatCauchyPotential (Fof (uSeq n) q.2) (q.1.1 - q.2) q.1.2 else 0 :=
            (stronglyMeasurable_heatCauchyPotential_comp hF_meas measurable_snd
              (measurable_fst.fst.sub measurable_snd) measurable_fst.snd).ite
              ((measurableSet_lt measurable_const measurable_snd).inter
                (measurableSet_le measurable_snd measurable_fst.fst)) stronglyMeasurable_const
          have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
              if 0 < p.1 then heatDuhamelPotential (Fof (uSeq n)) p.1 p.2 else 0) =
              fun p ↦ if 0 < p.1 then ∫ s : ℝ, (if 0 < s ∧ s ≤ p.1 then
                heatCauchyPotential (Fof (uSeq n) s) (p.1 - s) p.2 else 0) else 0 := by
            ext ⟨t, x⟩; split_ifs with ht
            · rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le ht.le,
                ← integral_indicator measurableSet_Ioc]
              refine integral_congr_ae ?_
              filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff]] with s hne
              split_ifs with hs
              · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t from hs)]
                exact (heatCauchyPotential_eq_convolution (Fof (uSeq n) s)
                  (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) x).symm
              · exact indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t from hs) _
            · rfl
          exact heq ▸ hind.integral_prod_right'.ite
            (measurableSet_lt measurable_const measurable_fst) stronglyMeasurable_const
        have heq_step : Function.uncurry (uSeq (n + 1)) = fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
            Real.exp (-K * p.1) * ((if 0 < p.1 then (heatKernel p.1 ⋆ u₀) p.2 else 0) +
              (if 0 < p.1 then heatDuhamelPotential (Fof (uSeq n)) p.1 p.2 else 0)) := by
          ext ⟨t, x⟩; by_cases ht : 0 < t <;> simp [uSeq, step, ht]
        exact heq_step ▸ ((Real.continuous_exp.comp
          (continuous_const.mul continuous_fst)).stronglyMeasurable).mul (hu₀_sm.add hduh_sm)
  have hdiff_bd : ∀ n, ∀ t > 0, ∀ x,
      |uSeq (n + 1) t x - uSeq n t x| ≤ (C * t) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t _ x; have h1 := (hmem 1).1 t x
      have h0 : uSeq 0 t x = 0 := rfl
      simpa [h0, abs_of_nonneg h1.1] using h1.2
    | succ n ih =>
      intro t ht x
      have hsub : uSeq (n + 2) t x - uSeq (n + 1) t x = Real.exp (-K * t) *
          (heatDuhamelPotential (Fof (uSeq (n + 1))) t x -
            heatDuhamelPotential (Fof (uSeq n)) t x) := by simp [uSeq, step, ht]; ring
      have hbound_int : (∫ s in (0 : ℝ)..t, C * ((C * s) ^ n / (n.factorial : ℝ))) =
          (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ (C * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) (fun s _ ↦
            ((((hasDerivAt_id s).const_mul C).pow (n + 1)).div_const _).congr_deriv (by
              rw [Nat.factorial_succ, id_eq]; push_cast; field_simp))
          (Continuous.intervalIntegrable (by fun_prop) 0 t)]; simp
      rw [hsub, heatDuhamelPotential_def, heatDuhamelPotential_def,
        ← intervalIntegral.integral_sub (hF_int (hmem (n + 1)).1 (hmem (n + 1)).2 t ht x)
          (hF_int (hmem n).1 (hmem n).2 t ht x),
        ← intervalIntegral.integral_const_mul, ← hbound_int, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      refine setIntegral_mono_ae_restrict ((((hF_int (hmem (n + 1)).1 (hmem (n + 1)).2 t ht x).sub
        (hF_int (hmem n).1 (hmem n).2 t ht x)).const_mul _).norm.1)
        ((Continuous.intervalIntegrable (by fun_prop) 0 t).1) ?_
      filter_upwards [ae_restrict_Ioc_sub_pos] with s ⟨hs, hst⟩
      have hdiff_conv : (heatKernel (t - s) ⋆ Fof (uSeq (n + 1)) s) x -
          (heatKernel (t - s) ⋆ Fof (uSeq n) s) x =
          (heatKernel (t - s) ⋆ fun y ↦ Fof (uSeq (n + 1)) s y - Fof (uSeq n) s y) x := by
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        have hi : ∀ k, Integrable (fun z ↦ heatKernel (t - s) z * Fof (uSeq k) s (x - z)) := fun k ↦
          let ⟨hm, hb⟩ := hF_prop (hmem k).1 (hmem k).2
          integrable_heatKernel_mul_sub hst
            (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (hb t ht.le s ⟨hs.1.le, hs.2⟩) x
        rw [← integral_sub (hi (n + 1)) (hi n)]; congr 1; ext z; ring
      rw [hdiff_conv, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnb := norm_heatKernel_convolution_le
        (g := fun y ↦ Fof (uSeq (n + 1)) s y - Fof (uSeq n) s y)
        (M := Real.exp (K * s) * (C * ((C * s) ^ n / (n.factorial : ℝ)))) hst
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, show Fof (uSeq (n + 1)) s y - Fof (uSeq n) s y =
            Real.exp (K * s) * (g (uSeq (n + 1) s y) - g (uSeq n s y)) by simp [Fof]; ring,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left ((hg_lip _ _).trans
            (mul_le_mul_of_nonneg_left (ih s hs.1 y) hC.le)) (Real.exp_pos _).le) x
      calc Real.exp (-K * t) * ‖(heatKernel (t - s) ⋆ _) x‖
          ≤ Real.exp (-K * (t - s)) * (C * ((C * s) ^ n / (n.factorial : ℝ))) :=
            (mul_le_mul_of_nonneg_left hnb (Real.exp_pos _).le).trans_eq
              (by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
        _ ≤ C * ((C * s) ^ n / (n.factorial : ℝ)) := mul_le_of_le_one_left
            (mul_nonneg hC.le (div_nonneg (pow_nonneg (mul_nonneg hC.le hs.1.le) _)
              (Nat.cast_nonneg _))) (Real.exp_le_one_iff.mpr (by nlinarith [hst]))
  set u := fun t x ↦ if 0 < t then limUnder atTop fun n ↦ uSeq n t x else 0
  have htend : ∀ t > 0, ∀ x, Tendsto (fun n ↦ uSeq n t x) atTop (𝓝 (u t x)) := fun t ht x ↦ by
    have hc : CauchySeq fun n ↦ uSeq n t x := cauchySeq_of_summable_dist <|
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
        (fun n ↦ by simpa [Real.dist_eq, abs_sub_comm] using hdiff_bd n t ht x)
        (Real.summable_pow_div_factorial (C * t))
    simpa [u, ht] using hc.tendsto_limUnder
  have hu_meas : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hmem n).2) (tendsto_pi_nhds.mpr fun ⟨t, x⟩ ↦ by
      by_cases ht : 0 < t
      · exact htend t ht x
      · have h0 : ∀ n, uSeq n t x = 0 := fun n ↦ by cases n <;> simp [uSeq, step, ht]
        simp [u, ht, h0])
  have hu_Icc : ∀ t x, u t x ∈ Icc (0 : ℝ) 1 := fun t x ↦ by
    by_cases ht : 0 < t
    · exact isClosed_Icc.mem_of_tendsto (htend t ht x)
        (Filter.Eventually.of_forall fun n ↦ (hmem n).1 t x)
    · simp [u, ht]
  refine ⟨K, hK, u, hu_meas, hu_Icc, fun t ht x ↦ ?_⟩
  have hduh_lim : Tendsto (fun n ↦ heatDuhamelPotential (Fof (uSeq n)) t x) atTop
      (𝓝 (heatDuhamelPotential (Fof u) t x)) := by
    simp_rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le ht.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (K * t) * K)
      (fun n ↦ ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (hF_int (hmem n).1 (hmem n).2 t ht x)).aestronglyMeasurable)
      (integrableOn_const (by simp : volume (Ioc (0 : ℝ) t) ≠ ⊤)) (fun n ↦ by
        filter_upwards [ae_restrict_Ioc_sub_pos] with s ⟨hs, hst⟩
        exact norm_heatKernel_convolution_le hst
          (ae_of_all _ fun y ↦ (hF_prop (hmem n).1 (hmem n).2).2 t ht.le s ⟨hs.1.le, hs.2⟩ y) x) ?_
    filter_upwards [ae_restrict_Ioc_sub_pos] with s ⟨hs, hst⟩
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ heatKernel (t - s) z * (Real.exp (K * t) * K))
      (fun n ↦ ((contDiff_heatKernel (k := 0) (t - s)).continuous.aestronglyMeasurable).mul
        (((hF_prop (hmem n).1 (hmem n).2).1.comp_measurable
          (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable))
      ((integrable_heatKernel hst).mul_const _) (fun n ↦ ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hst z).le]
        exact mul_le_mul_of_nonneg_left ((hF_prop (hmem n).1 (hmem n).2).2 t ht.le s
          ⟨hs.1.le, hs.2⟩ _) (heatKernel_pos hst z).le)
      (ae_of_all _ fun z ↦ tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((hg_cont.tendsto _).comp (htend s hs.1 (x - z)))))
  have hstep_lim : Tendsto (fun n ↦ uSeq (n + 1) t x) atTop
      (𝓝 (Real.exp (-K * t) * ((heatKernel t ⋆ u₀) x + heatDuhamelPotential (Fof u) t x))) := by
    simpa [uSeq, step, ht] using
      ((tendsto_const_nhds (x := (heatKernel t ⋆ u₀) x)).add hduh_lim).const_mul (Real.exp (-K * t))
  exact tendsto_nhds_unique ((htend t ht x).comp (tendsto_add_atTop_nat 1)) hstep_lim

/-- **Global existence for the Fisher--KPP Cauchy problem.** For every Fisher--KPP nonlinearity `f`
and every measurable initial datum `u₀ : ℝᴺ → [0, 1]`, there exists a classical solution
`u : ℝ → ℝᴺ → ℝ` satisfying `IsFisherKPPSolution f u₀ u`. -/
theorem exists_isFisherKPPSolution {f : ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsFisherKPP f) (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, IsFisherKPPSolution f u₀ u := by
  obtain ⟨K, hK, u, hu_meas, hu_Icc, hduh⟩ := exists_shifted_duhamel_solution hf hu₀_meas hu₀_Icc
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  obtain ⟨Cx, hCx0, hCx⟩ := exists_norm_heatKernel_convolution_sub_le_space (N := N)
  obtain ⟨Cd, hCd⟩ :=
    exists_norm_fderiv_heatDuhamelPotential_le (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)
  set g := fun s ↦ kppExt f s + K * s
  set H := fun s y ↦ Real.exp (K * s) * g (u s y); set v := fun t x ↦ Real.exp (K * t) * u t x
  have hu₀_norm : ∀ᵐ y, ‖u₀ y‖ ≤ (1 : ℝ) := ae_of_all _ (norm_le_one_of_Icc hu₀_Icc)
  have hu₀_loc : LocallyIntegrable u₀ volume := locallyIntegrable_of_bounded_Icc hu₀_meas hu₀_Icc
  have hH_meas : StronglyMeasurable (Function.uncurry H) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
      ((hf.continuous_kppExt.add (continuous_const.mul continuous_id)).comp_stronglyMeasurable
        hu_meas)
  have hg_lip : ∀ a b, |g a - g b| ≤ ((L : ℝ) + K) * |a - b| := kppExt_add_mul_lipschitz hL hK
  have hH_bd : ∀ T > 0, ∀ s ∈ Icc (0 : ℝ) T, ∀ y,
      ‖H s y‖ ≤ Real.exp (K * T) * ((L : ℝ) + K) := fun T _ s hs y ↦ by
    have h0 : g 0 = 0 := by dsimp only [g]; rw [kppExt_of_nonpos hf.map_zero le_rfl]; ring
    have hgs : |g (u s y)| ≤ (L : ℝ) + K := by
      simpa [h0, abs_of_nonneg (hu_Icc s y).1] using
        ((hg_lip (u s y) 0).trans (mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonneg (hu_Icc s y).1] using (hu_Icc s y).2) (by positivity))).trans_eq
          (mul_one _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK.le))
      hgs (abs_nonneg _) (Real.exp_pos _).le
  have hv_eq : ∀ t > 0, ∀ x, v t x = (heatKernel t ⋆ u₀) x + heatDuhamelPotential H t x :=
    fun t ht x ↦ by
      rw [show v t x = Real.exp (K * t) * u t x from rfl, hduh t ht x, ← mul_assoc, ← Real.exp_add]
      simp
  have hboot : ∀ ε > 0, ∀ T > 0, ContinuousOn (Function.uncurry u) (Ioo ε (ε + T) ×ˢ univ) ∧
      ∀ r ∈ Ioo (0 : ℝ) T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) (ε + r) ∧
        ContDiffAt ℝ 2 (u (ε + r)) x ∧
        deriv (fun s ↦ u s x) (ε + r) = Δ (u (ε + r)) x + kppExt f (u (ε + r) x) := by
    intro ε hε T hT
    set Hε := fun r y ↦ H (ε + r) y
    have hHε_meas : StronglyMeasurable (Function.uncurry Hε) :=
      hH_meas.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd)
    set M_H : ℝ≥0 := ⟨Real.exp (K * (ε + T)) * ((L : ℝ) + K), by positivity⟩
    have hHε_bd : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, ‖Hε r y‖ ≤ (M_H : ℝ) := fun r hr y ↦
      hH_bd (ε + T) (by linarith) (ε + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ y
    have hH_aeε : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) ε),
        ∀ᵐ w, ‖H s w‖ ≤ Real.exp (K * ε) * ((L : ℝ) + K) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        ae_of_all _ fun w ↦ hH_bd ε hε s ⟨hs.1.le, hs.2.le⟩ w
    have hvε_cont : Continuous (v ε) :=
      (show v ε = (heatKernel ε ⋆ u₀) + heatDuhamelPotential H ε from funext (hv_eq ε hε)) ▸
        (contDiff_heatKernel_convolution hε hu₀_norm).continuous.add
          (contDiff_heatDuhamelPotential hH_meas hH_aeε hε).continuous
    have hvε_bd : ∀ y, ‖v ε y‖ ≤ Real.exp (K * ε) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hu_Icc ε y).1]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hu_Icc ε y).2
    have hv_shift : ∀ r ≥ 0, ∀ y,
        v (ε + r) y = heatCauchyPotential (v ε) r y + heatDuhamelPotential Hε r y := by
      intro r hr y; rcases hr.eq_or_lt with rfl | hrpos
      · simp [heatCauchyPotential_zero, heatDuhamelPotential_zero]
      have hconv_add : (heatKernel r ⋆ v ε) y = (heatKernel r ⋆ (heatKernel ε ⋆ u₀)) y +
          (heatKernel r ⋆ heatDuhamelPotential H ε) y := by
        rw [show v ε = (heatKernel ε ⋆ u₀) + heatDuhamelPotential H ε from funext (hv_eq ε hε),
          convolution_def, convolution_def, convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.add_apply, mul_add]
        exact integral_add
          (integrable_heatKernel_mul_sub hrpos
            (contDiff_heatKernel_convolution hε hu₀_norm).continuous.aestronglyMeasurable
            (fun _ ↦ norm_heatKernel_convolution_le hε hu₀_norm _) y)
          (integrable_heatKernel_mul_sub hrpos
            (contDiff_heatDuhamelPotential hH_meas hH_aeε hε).continuous.aestronglyMeasurable
            (fun _ ↦ norm_heatDuhamelPotential_le hε.le hH_aeε _) y)
      have h1 : (heatKernel r ⋆ (heatKernel ε ⋆ u₀)) y = (heatKernel (ε + r) ⋆ u₀) y := by
        have ha := congrFun (convolution_assoc_of_integrable_of_ae_norm_le
          (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
          (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
          (fun x₁ y₁ z₁ ↦ mul_assoc x₁ y₁ z₁)
          (integrable_heatKernel hrpos) (integrable_heatKernel hε) hu₀_meas hu₀_norm) y
        rw [heatKernel_convolution_heatKernel hrpos hε, add_comm] at ha; exact ha.symm
      have h2 : (heatKernel r ⋆ heatDuhamelPotential H ε) y =
          ∫ s in (0 : ℝ)..ε, (heatKernel (ε + r - s) ⋆ H s) y := by
        simpa [show ∀ s : ℝ, r + (ε - s) = ε + r - s from fun _ ↦ by ring] using
          heatKernel_convolution_heatDuhamelPotential hH_meas hε hrpos (hH_bd ε hε) y
      have h3 : heatDuhamelPotential Hε r y =
          ∫ s in ε..(ε + r), (heatKernel (ε + r - s) ⋆ H s) y := by
        rw [heatDuhamelPotential_def]
        simpa [Hε, add_zero, sub_add_eq_sub_sub, add_sub_cancel_left] using
          intervalIntegral.integral_comp_add_left
            (fun s ↦ (heatKernel (ε + r - s) ⋆ H s) y) ε (a := (0 : ℝ)) (b := r)
      have hint_tot := intervalIntegrable_heatKernel_convolution hH_meas
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          ae_of_all _ fun w ↦ hH_bd (ε + r) (by linarith) s ⟨hs.1.le, hs.2.le⟩ w)
        (by linarith : 0 < ε + r) y
      have hε_uIcc : ε ∈ uIcc (0 : ℝ) (ε + r) := by
        rw [uIcc_of_le (by linarith)]; exact ⟨hε.le, by linarith⟩
      rw [heatCauchyPotential_eq_convolution _ hrpos y, hconv_add, h1, h2, h3, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals
          (hint_tot.mono_set (uIcc_subset_uIcc_left hε_uIcc))
          (hint_tot.mono_set (uIcc_subset_uIcc_right hε_uIcc)),
        ← heatDuhamelPotential_def, ← hv_eq (ε + r) (by linarith) y]
    set LipV := Cx * ε ^ (-(1 : ℝ) / 2) + max Cd 0 * (M_H : ℝ) * Real.sqrt (ε + T)
    set LipH : ℝ≥0 := ⟨Real.exp (K * (ε + T)) * ((L : ℝ) + K) * LipV, by positivity⟩
    have hHε_holder : ∀ r ∈ Icc (0 : ℝ) T, HolderWith LipH 1 (Hε r) := fun r hr ↦ by
      refine (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_).holderWith
      have ht_pos : 0 < ε + r := by linarith [hr.1]
      have hsp1 : |(heatKernel (ε + r) ⋆ u₀) y₁ - (heatKernel (ε + r) ⋆ u₀) y₂| ≤
          Cx * ε ^ (-(1 : ℝ) / 2) * ‖y₁ - y₂‖ :=
        (hCx hu₀_meas hu₀_norm zero_le_one ht_pos y₁ y₂).trans <| by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hε (by linarith [hr.1]) (by norm_num)) hCx0)
            (norm_nonneg _)
      have hsp2 : |heatDuhamelPotential H (ε + r) y₁ - heatDuhamelPotential H (ε + r) y₂| ≤
          max Cd 0 * (M_H : ℝ) * Real.sqrt (ε + T) * ‖y₁ - y₂‖ := by
        have hH_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (ε + r)), ∀ᵐ w, ‖H s w‖ ≤ (M_H : ℝ) :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun w ↦
            hH_bd (ε + T) (by linarith) s ⟨hs.1.le, by linarith [hs.2, hr.2]⟩ w
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦
            (contDiff_heatDuhamelPotential hH_meas hH_ae ht_pos).differentiable one_ne_zero z)
          (fun z _ ↦ (hCd hH_meas hH_ae ht_pos z).trans (mul_le_mul (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity)) (Real.sqrt_le_sqrt (by linarith [hr.2]))
            (Real.sqrt_nonneg _) (by positivity))) (mem_univ y₂) (mem_univ y₁)
      have hv_lip : |v (ε + r) y₁ - v (ε + r) y₂| ≤ LipV * ‖y₁ - y₂‖ := by
        rw [hv_eq _ ht_pos y₁, hv_eq _ ht_pos y₂, add_sub_add_comm]
        exact (abs_add_le _ _).trans ((add_le_add hsp1 hsp2).trans_eq (by ring))
      have hu_lip : |u (ε + r) y₁ - u (ε + r) y₂| ≤ LipV * ‖y₁ - y₂‖ := by
        rw [show u (ε + r) y₁ - u (ε + r) y₂ =
            Real.exp (-K * (ε + r)) * (v (ε + r) y₁ - v (ε + r) y₂) by
          simp only [v]; rw [← mul_sub, ← mul_assoc, ← Real.exp_add]; simp,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos]))).trans hv_lip
      rw [Real.dist_eq, dist_eq_norm]
      change |Real.exp (K * (ε + r)) * g (u (ε + r) y₁) -
        Real.exp (K * (ε + r)) * g (u (ε + r) y₂)| ≤ (LipH : ℝ) * ‖y₁ - y₂‖
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hK_le : K * (ε + r) ≤ K * (ε + T) := mul_le_mul_of_nonneg_left (by linarith [hr.2]) hK.le
      exact (mul_le_mul (Real.exp_le_exp.mpr hK_le)
        ((hg_lip _ _).trans (mul_le_mul_of_nonneg_left hu_lip (by positivity)))
        (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (by change _ = (Real.exp (K * (ε + T)) * ((L : ℝ) + K) * LipV) * _; ring)
    have hu_c_slab : ContinuousOn (Function.uncurry u) (Ioo ε (ε + T) ×ˢ univ) := by
      have hv_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          heatCauchyPotential (v ε) (p.1 - ε) p.2 + heatDuhamelPotential Hε (p.1 - ε) p.2)
          (Icc ε (ε + T) ×ˢ univ) :=
        ((continuous_heatCauchyPotential hvε_cont hvε_bd).comp
          ((continuous_fst.sub continuous_const).prodMk continuous_snd)).continuousOn.add
          ((continuousOn_heatDuhamelPotential_slab hT hHε_meas hHε_bd hHε_holder).comp
            ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
            fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨⟨show (0 : ℝ) ≤ t - ε by dsimp only at ht; linarith [ht.1],
              show t - ε ≤ T by dsimp only at ht; linarith [ht.2]⟩, mem_univ x⟩)
      exact (((Real.continuous_exp.comp
        ((continuous_const (y := -K)).mul continuous_fst)).continuousOn).mul
        (hv_c.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
          have h := hv_shift (t - ε) (by dsimp only at ht; linarith [ht.1]) x
          rw [add_sub_cancel] at h
          dsimp only [Function.uncurry_apply_pair, Pi.mul_apply, Function.comp_apply]
          rw [← h]; simp only [v, ← mul_assoc, ← Real.exp_add]; simp
    refine ⟨hu_c_slab, fun r hr x ↦ ?_⟩
    set t₀ := ε + r
    have hcd_cp := contDiffAt_heatCauchyPotential hvε_cont.aestronglyMeasurable hvε_bd hr.1 x
    have hcd_duh : ContDiff ℝ 2 (heatDuhamelPotential Hε r) :=
      contDiff_heatDuhamelPotential_of_holderWith hHε_meas
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          ae_of_all _ fun y ↦ hHε_bd s ⟨hs.1.le, hs.2.le.trans hr.2.le⟩ y)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          hHε_holder s ⟨hs.1.le, hs.2.le.trans hr.2.le⟩) zero_lt_one hr.1
    have hv_t₀_eq : v t₀ = fun y ↦ heatCauchyPotential (v ε) r y + heatDuhamelPotential Hε r y :=
      funext (hv_shift r hr.1.le)
    have hv_cd : ContDiffAt ℝ 2 (v t₀) x := hv_t₀_eq ▸ hcd_cp.add hcd_duh.contDiffAt
    have hueq : u t₀ = Real.exp (-K * t₀) • v t₀ := funext fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, v, ← mul_assoc, ← Real.exp_add]; simp
    have hmem_r : (ε + r, x) ∈ Ioo ε (ε + T) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
      ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, mem_univ x⟩
    have hHε_contAt : ContinuousAt (fun s ↦ Hε s x) r :=
      (Continuous.continuousAt (by fun_prop)).mul
        ((hf.continuous_kppExt.add (continuous_const.mul continuous_id)).continuousAt.comp <|
          ((hu_c_slab _ hmem_r).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem_r)).comp
            (f := fun s : ℝ ↦ (ε + s, x))
            ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt)
    have hdv_shift : HasDerivAt (fun s ↦ v (ε + s) x) (Δ (v t₀) x + H t₀ x) r := by
      have h1 := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hvε_bd) hr.1 x
      have h2 := hasDerivAt_heatDuhamelPotential hHε_meas
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
          hHε_bd s ⟨hs.1.le, hs.2.le⟩ y)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hHε_holder s ⟨hs.1.le, hs.2.le⟩)
        zero_lt_one (by norm_num) hr hHε_contAt
      refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hr.1) fun s hs ↦ hv_shift s hs.le x)
      rw [show Δ (v t₀) x = Δ (heatCauchyPotential (v ε) r) x + Δ (heatDuhamelPotential Hε r) x by
        rw [hv_t₀_eq]; exact hcd_cp.laplacian_add hcd_duh.contDiffAt]; simp only [Hε, t₀]; ring
    have hdv : HasDerivAt (fun s ↦ v s x) (Δ (v t₀) x + H t₀ x) t₀ := by
      simpa [Function.comp_def] using (show HasDerivAt (fun s ↦ v (ε + s) x) (Δ (v t₀) x + H t₀ x)
        (t₀ - ε) by rwa [show t₀ - ε = r by ring]).comp t₀ ((hasDerivAt_id t₀).sub_const ε)
    have hdu : HasDerivAt (fun s ↦ u s x) (Δ (u t₀) x + kppExt f (u t₀ x)) t₀ := by
      refine ((((hasDerivAt_id t₀).const_mul (-K)).exp.mul hdv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          change u s x = Real.exp (-K * s) * (Real.exp (K * s) * u s x)
          rw [← mul_assoc, ← Real.exp_add]; simp)).congr_deriv ?_
      rw [show Δ (u t₀) x = Real.exp (-K * t₀) * Δ (v t₀) x by
        rw [hueq, laplacian_smul (Real.exp (-K * t₀)) hv_cd]; rfl]
      have he1 : Real.exp (-K * t₀) * Real.exp (K * t₀) = 1 := by rw [← Real.exp_add]; simp
      simp only [v, H, g, id_eq]; linear_combination (kppExt f (u t₀ x)) * he1
    exact ⟨hdu.differentiableAt, hueq ▸ contDiffAt_const.mul hv_cd, hdu.deriv⟩
  have hu_cont : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) := fun ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ↦
    let hm : (t₀, x₀) ∈ Ioo (t₀ / 2) (t₀ / 2 + t₀) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
      ⟨⟨half_lt_self ht₀, by dsimp only at ht₀ ⊢; linarith [mem_Ioi.mp ht₀]⟩, mem_univ x₀⟩
    ((hboot (t₀ / 2) (half_pos ht₀) t₀ ht₀).1 (t₀, x₀) hm).mono_left (nhdsWithin_le_nhds.trans
      (by rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds hm)]))
  refine ⟨u, hu_cont, fun t _ x ↦ hu_Icc t x, fun t₀ ht₀ x ↦ ?_, hu₀_loc, fun Kset hKset ↦ ?_⟩
  · simpa [show t₀ / 2 + t₀ / 2 = t₀ by ring] using
      (hboot (t₀ / 2) (half_pos ht₀) t₀ ht₀).2 (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩ x
  · have hK_exp := tendsto_setIntegral_exp_mul_heatKernel_sub (-K) hu₀_meas
      (norm_le_one_of_Icc hu₀_Icc) hu₀_loc hKset
    set C₁ := Real.exp (K * 1) * ((L : ℝ) + K)
    have h_err : Tendsto (fun t : ℝ ↦ volume.real Kset * (C₁ * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        volume.real Kset * (C₁ * t)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0) (a := 0)))
    refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ setIntegral_nonneg hKset.measurableSet
      fun x _ ↦ abs_nonneg _) ?_ (by simpa only [add_zero] using hK_exp.add h_err)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hint_u :=
      integrableOn_abs_sub_of_continuous hKset (continuous_eval_time hu_cont ht.1) hu₀_loc
    have hint_k : IntegrableOn (fun x ↦ |Real.exp (-K * t) * (heatKernel t ⋆ u₀) x - u₀ x|) Kset :=
      integrableOn_abs_sub_of_continuous hKset
        (continuous_const.mul (contDiff_heatKernel_convolution ht.1 hu₀_norm).continuous)
        hu₀_loc
    have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ C₁ * t) Kset :=
      integrableOn_const hKset.measure_lt_top.ne
    calc ∫ x in Kset, |u t x - u₀ x|
        ≤ ∫ x in Kset, (|Real.exp (-K * t) * (heatKernel t ⋆ u₀) x - u₀ x| + C₁ * t) := by
          refine setIntegral_mono_on hint_u (hint_k.add hint_c) hKset.measurableSet fun x _ ↦ ?_
          rw [hduh t ht.1 x, mul_add, add_sub_right_comm]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans <|
              norm_heatDuhamelPotential_le ht.1.le (ae_restrict_of_forall_mem measurableSet_Ioo
                fun s hs ↦ ae_of_all _ fun y ↦ hH_bd 1 zero_lt_one s
                  ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ y) x))
      _ = (∫ x in Kset, |Real.exp (-K * t) * (heatKernel t ⋆ u₀) x - u₀ x|) +
            volume.real Kset * (C₁ * t) := by
          rw [integral_add hint_k hint_c, setIntegral_const, smul_eq_mul]

end Existence

/-! ### Canonical solution operator `kppSol` -/

section CanonicalSolution

variable {N : ℕ} {f : ℝ → ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The canonical classical solution `u(t, x)` to the Fisher--KPP Cauchy problem `∂ₜ u = Δ u + f(u)`
with initial datum `u₀`. For `t ≤ 0` it returns `u₀ x`; for `t > 0`, when `f` is Fisher--KPP and
`u₀ : ℝᴺ → [0, 1]` is measurable, it agrees with the unique `IsFisherKPPSolution f u₀`. -/
noncomputable def kppSol (f : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if h : ∃ u, IsFisherKPPSolution f u₀ u then
    if t ≤ 0 then u₀ x else Classical.choose h t x
  else u₀ x

/-- At nonpositive times `t ≤ 0`, `kppSol f u₀ t` returns the initial datum `u₀`. -/
theorem kppSol_of_nonpos (f : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin N)) : kppSol f u₀ t x = u₀ x := by
  classical simp [kppSol, ht]

@[simp, grind =]
theorem kppSol_zero (f : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : kppSol f u₀ 0 x = u₀ x := kppSol_of_nonpos f u₀ le_rfl x

/-- The canonical operator `kppSol f u₀` is a classical Fisher--KPP solution whenever `f` is
Fisher--KPP and `u₀` is measurable with values in `[0, 1]`. -/
theorem isFisherKPPSolution_kppSol (hf : IsFisherKPP f) (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) : IsFisherKPPSolution f u₀ (kppSol f u₀) := by
  classical
  have hex := exists_isFisherKPPSolution hf hu₀_meas hu₀_Icc
  refine (Classical.choose_spec hex).congr_pos fun t ht x ↦ ?_
  simp only [kppSol, hex, ↓reduceDIte, not_le_of_gt ht, ↓reduceIte]

/-- Any classical solution to the Fisher--KPP Cauchy problem equals `kppSol f u₀` at all positive
times. -/
theorem eq_kppSol_of_isFisherKPPSolution (hf : IsFisherKPP f) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsFisherKPPSolution f u₀ u) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    u t x = kppSol f u₀ t x := by
  classical
  have hex : ∃ w, IsFisherKPPSolution f u₀ w := ⟨u, hu⟩
  simpa only [kppSol, hex, ↓reduceDIte, not_le_of_gt ht, ↓reduceIte] using
    hu.eq_of_ae_eq hf (Classical.choose_spec hex) EventuallyEq.rfl t ht x

/-- The canonical Fisher--KPP solution takes values in `[0, 1]` at all times. -/
theorem kppSol_mem_Icc (hf : IsFisherKPP f) (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f u₀ t x ∈ Icc (0 : ℝ) 1 := by
  by_cases ht : 0 < t
  · exact (isFisherKPPSolution_kppSol hf hu₀_meas hu₀_Icc).mem_Icc ht x
  · rw [kppSol_of_nonpos f u₀ (le_of_not_gt ht)]; exact hu₀_Icc x

/-- Almost-everywhere equal initial data yield identical `kppSol` values at all positive times. -/
theorem kppSol_congr_ae (hf : IsFisherKPP f) (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀_meas : AEStronglyMeasurable v₀ volume)
    (hv₀_Icc : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) (heq : u₀ =ᵐ[volume] v₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) : kppSol f u₀ t x = kppSol f v₀ t x :=
  (isFisherKPPSolution_kppSol hf hu₀_meas hu₀_Icc).eq_of_ae_eq hf
    (isFisherKPPSolution_kppSol hf hv₀_meas hv₀_Icc) heq t ht x

/-- Monotonicity of `kppSol` in the initial datum under almost-everywhere ordering. -/
theorem kppSol_le_of_le_ae (hf : IsFisherKPP f) (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀_meas : AEStronglyMeasurable v₀ volume)
    (hv₀_Icc : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) (hle : u₀ ≤ᵐ[volume] v₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) : kppSol f u₀ t x ≤ kppSol f v₀ t x :=
  (isFisherKPPSolution_kppSol hf hu₀_meas hu₀_Icc).le_of_le_ae hf
    (isFisherKPPSolution_kppSol hf hv₀_meas hv₀_Icc) hle t ht x

/-- Strict positivity of `kppSol` at all positive times whenever `u₀ ≥ c > 0` almost everywhere on
a nonempty open ball. -/
theorem kppSol_strict_pos_of_pos_on_ball (hf : IsFisherKPP f)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hball : ∀ᵐ y ∂volume.restrict (ball x₀ r), c ≤ u₀ y)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) : 0 < kppSol f u₀ t x := by
  set c₀ := min c 1; have hc₀ : 0 < c₀ := lt_min hc zero_lt_one
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := (ball x₀ r).indicator fun _ ↦ c₀
  have hφ_m : AEStronglyMeasurable φ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  have hφ_Icc : ∀ y, φ y ∈ Icc (0 : ℝ) 1 := fun y ↦ by
    by_cases hy : y ∈ ball x₀ r <;> simp [φ, hy, c₀, hc₀.le]
  have hφ_bd : ∀ y, ‖φ y‖ ≤ 1 := norm_le_one_of_Icc hφ_Icc
  have hφ_le : φ ≤ᵐ[volume] u₀ := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hball] with y hy
    by_cases hmem : y ∈ ball x₀ r
    · simp only [φ, indicator_of_mem hmem, c₀]; exact (min_le_left _ _).trans (hy hmem)
    · simp [φ, hmem, (hu₀_Icc y).1]
  have hu := isFisherKPPSolution_kppSol hf hu₀_meas hu₀_Icc
  have hw_cmp : ∀ t > 0, ∀ x, heatCauchyPotential φ t x ≤ kppSol f u₀ t x :=
    le_of_classical_subsol_le_supersol hf
      (continuousOn_heatCauchyPotential_of_aestronglyMeasurable hφ_m hφ_bd) hu.continuousOn
      (fun T _ ↦ ⟨1, fun s hs y ↦ by
        have h1 : heatCauchyPotential φ s y ≤ 1 := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hφ_bd s y)
        linarith [(hu.mem_Icc hs.1 y).1, h1]⟩)
      (fun s hs y ↦ contDiffAt_heatCauchyPotential hφ_m hφ_bd hs y)
      (fun s hs y ↦ hu.contDiffAt_space hs y)
      (fun s hs y ↦ (hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hφ_bd) hs y).differentiableAt)
      (fun s hs y ↦ hu.differentiableAt_time hs y)
      (fun s hs y ↦ by
        rw [(hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hφ_bd) hs y).deriv]
        exact le_add_of_nonneg_right (kppExt_nonneg hf _))
      (fun s hs y ↦ (hu.deriv_eq hs y).ge)
      (fun K hK ↦ tendsto_setIntegral_max_sub_of_tendsto_abs_sub
        (continuousOn_heatCauchyPotential_of_aestronglyMeasurable hφ_m hφ_bd) hu.continuousOn
        (locallyIntegrable_of_bounded_Icc hφ_m hφ_Icc) hu.locallyIntegrable hφ_le
        (fun K' hK' ↦ (tendsto_setIntegral_abs_sub_heatKernel_convolution hφ_m
          (ae_of_all _ hφ_bd) hK').congr' (by
            filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
            exact setIntegral_congr_fun hK'.measurableSet fun y _ ↦ by
              rw [heatCauchyPotential_eq_convolution φ hs y]))
        (fun K' hK' ↦ hu.tendsto_setIntegral_abs_sub hK') hK)
  have hw_pos : 0 < heatCauchyPotential φ t x := by
    rw [heatCauchyPotential_eq_convolution φ ht x, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hpre : (fun z : EuclideanSpace ℝ (Fin N) ↦ x - z) ⁻¹' ball x₀ r = ball (x - x₀) r := by
      ext z; simp only [mem_preimage, mem_ball, dist_eq_norm]
      rw [show x - z - x₀ = -(z - (x - x₀)) by abel, norm_neg]
    have hint := integrable_heatKernel_mul_sub ht hφ_m hφ_bd x
    have hnn : ∀ z, 0 ≤ heatKernel t z * φ (x - z) := fun z ↦
      mul_nonneg (heatKernel_pos ht z).le (hφ_Icc _).1
    have hset_pos : 0 < ∫ z in ball (x - x₀) r, heatKernel t z * φ (x - z) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae (ae_of_all _ hnn))
        hint.integrableOn]
      refine (Metric.measure_ball_pos volume (x - x₀) hr).trans_le (measure_mono fun z hz ↦ ?_)
      have hzx : x - z ∈ ball x₀ r := by rwa [← mem_preimage, hpre]
      refine ⟨?_, hz⟩
      simp only [Function.mem_support, ne_eq, φ, indicator_of_mem hzx]
      exact mul_ne_zero (heatKernel_pos ht z).ne' hc₀.ne'
    exact hset_pos.trans_le (setIntegral_le_integral hint (ae_of_all _ hnn))
  exact hw_pos.trans_le (hw_cmp t ht x)

/-- **Linearized heat-equation upper bound:** for every Fisher--KPP nonlinearity `f` and
measurable `u₀ : ℝᴺ → [0, 1]`, `kppSol f u₀ t x ≤ exp (kppDerivZero f * t) * (K_t ⋆ u₀) x`
for all `t > 0` and `x ∈ ℝᴺ`. -/
theorem kppSol_le_exp_mul_heatKernel_convolution (hf : IsFisherKPP f)
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f u₀ t x ≤ Real.exp (kppDerivZero f * t) * (heatKernel t ⋆ u₀) x := by
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  have hu₀_bd : ∀ y, ‖u₀ y‖ ≤ (1 : ℝ) := norm_le_one_of_Icc hu₀_I
  set W := fun s y ↦ Real.exp (kppDerivZero f * s) * heatCauchyPotential u₀ s y
  have hW_cont : ContinuousOn (Function.uncurry W) (Ioi (0 : ℝ) ×ˢ univ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      (continuousOn_heatCauchyPotential_of_aestronglyMeasurable hu₀_m hu₀_bd)
  have hW_deriv : ∀ {s}, 0 < s → ∀ y,
      HasDerivAt (fun r ↦ W r y) (Δ (W s) y + kppDerivZero f * W s y) s := fun {s} hs y ↦
    hasDerivAt_exp_mul_heatCauchyPotential (L := kppDerivZero f) hu₀_m hu₀_bd hs y
  have hW_nonneg : ∀ s > 0, ∀ y, 0 ≤ W s y := fun s hs y ↦ mul_nonneg (Real.exp_pos _).le <| by
    rw [heatCauchyPotential_eq_convolution u₀ hs y]
    exact heatKernel_convolution_nonneg_of_ae_nonneg hs (ae_of_all _ fun z ↦ (hu₀_I z).1) y
  have hcmp := le_of_classical_subsol_le_supersol hf hu.continuousOn hW_cont
    (fun T _ ↦ ⟨1, fun s hs y ↦ by linarith [(hu.mem_Icc hs.1 y).2, hW_nonneg s hs.1 y]⟩)
    (fun s hs y ↦ hu.contDiffAt_space hs y)
    (fun s hs y ↦ contDiffAt_const.mul (contDiffAt_heatCauchyPotential hu₀_m hu₀_bd hs y))
    (fun s hs y ↦ hu.differentiableAt_time hs y) (fun s hs y ↦ (hW_deriv hs y).differentiableAt)
    (fun s hs y ↦ (hu.deriv_eq hs y).le)
    (fun s hs y ↦ by
      rw [(hW_deriv hs y).deriv]
      exact add_le_add_right (hf.kppExt_le_mul_derivZero (hW_nonneg s hs y)) _)
    (fun K hK ↦ tendsto_setIntegral_max_sub_of_tendsto_abs_sub hu.continuousOn hW_cont
      hu.locallyIntegrable hu.locallyIntegrable EventuallyLE.rfl
      (fun K' hK' ↦ hu.tendsto_setIntegral_abs_sub hK')
      (fun K' hK' ↦ (tendsto_setIntegral_exp_mul_heatKernel_sub (kppDerivZero f) hu₀_m hu₀_bd
        hu.locallyIntegrable hK').congr' (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact setIntegral_congr_fun hK'.measurableSet fun y _ ↦ by
            simp [W, heatCauchyPotential_eq_convolution u₀ hs y])) hK)
  simpa [W, heatCauchyPotential_eq_convolution u₀ ht x] using hcmp t ht x

end CanonicalSolution
end TauCeti.PDE
