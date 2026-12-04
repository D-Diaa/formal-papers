/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.Wave.AcousticOperator

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Progressing Step-Wave Jump Calculus

This module develops the distributional jump calculus for progressing Heaviside step waves
`stepWaveFun v α` (`(x, t) ↦ 1_{α(x) ≤ t} v(x)`) under the variable-coefficient acoustic wave
operator `acousticWaveOpDist`:

* For smooth spatial amplitude `v` and arrival-time phase `α` on an open set `Ω ⊆ ℝ³`, if a
  distribution `U` agrees with `stepWaveFun v α` against test functions supported in
  `{(x, t) | x ∈ Ω ∧ t < T}` and solves `ℒ_{A,b} U = 0` distributionally there, then at every
  `x ∈ Ω` with `α(x) < T` we have the elliptic equations `ℰ_{A,b} v(x) = 0` and
  `ℰ_{A,b}(α · v)(x) = 0` together with the first-order transport equation
  `2 ⟨∇_A α(x), ∇_A v(x)⟩ + (ℰ_{A,b} α)(x) v(x) = 0`.

## Main declarations

* `TauCeti.stepWaveFun`, `TauCeti.stepWaveFun_def`, `TauCeti.stepWaveFun_apply`,
  `TauCeti.stepWaveFun_of_le`, `TauCeti.stepWaveFun_of_lt`
* `TauCeti.stepWave_elliptic_and_transport_of_isVanishingOn`
-/

@[expose] public section

noncomputable section

open Complex Distribution Filter Function InnerProductSpace LineDeriv MeasureTheory
  Metric PaperLib Set TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. Progressing step-wave jump calculus -/

section StepWaveCalculus

/-- Progressing Heaviside step-wave function `(x, t) ↦ 1_{α(x) ≤ t} v(x)` on `Spacetime 3`. -/
def stepWaveFun (v α : EuclideanSpace ℝ (Fin 3) → ℝ) (z : Spacetime 3) : ℝ :=
  if α z.fst ≤ z.snd then v z.fst else 0

/-- Definitional unfolding of `TauCeti.stepWaveFun`. -/
theorem stepWaveFun_def (v α : EuclideanSpace ℝ (Fin 3) → ℝ) :
    stepWaveFun v α = fun z ↦ if α z.fst ≤ z.snd then v z.fst else 0 := rfl

/-- Pointwise evaluation of `TauCeti.stepWaveFun`. -/
@[simp, grind =]
theorem stepWaveFun_apply (v α : EuclideanSpace ℝ (Fin 3) → ℝ) (z : Spacetime 3) :
    stepWaveFun v α z = if α z.fst ≤ z.snd then v z.fst else 0 := rfl

/-- Evaluating `stepWaveFun` inside the forward arrival cone `{α(x) ≤ t}` returns `v(x)`. -/
theorem stepWaveFun_of_le {v α : EuclideanSpace ℝ (Fin 3) → ℝ} {z : Spacetime 3}
    (h : α z.fst ≤ z.snd) : stepWaveFun v α z = v z.fst := by
  simp [h]

/-- Evaluating `stepWaveFun` before arrival (`t < α(x)`) returns `0`. -/
theorem stepWaveFun_of_lt {v α : EuclideanSpace ℝ (Fin 3) → ℝ} {z : Spacetime 3}
    (h : z.snd < α z.fst) : stepWaveFun v α z = 0 := by
  simp [not_le.mpr h]

/-- Non-vacuity witness: `stepWaveFun 1 0 (0, 1) = 1` whereas `stepWaveFun 1 0 (0, -1) = 0`. -/
theorem stepWaveFun_witness :
    stepWaveFun (fun _ ↦ 1) (fun _ ↦ 0) (toLp 2 (0, (1 : ℝ))) = 1 ∧
      stepWaveFun (fun _ ↦ 1) (fun _ ↦ 0) (toLp 2 (0, (-1 : ℝ))) = 0 := by
  constructor <;> norm_num [stepWaveFun]

private lemma integral_fderiv_mul_eq_neg_on_open {Ω : Set E3} (hΩ : IsOpen Ω)
    {ψ w : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (e : E3) :
    ∫ x : E3, fderiv ℝ ψ x e * w x = -∫ x : E3, ψ x * fderiv ℝ w x e := by
  obtain ⟨w₀, hw₀, -, -, -, hw₀_eq⟩ :=
    hw.exists_contDiff_eventuallyEq_on_isCompact hψc.isCompact hΩ hψs
  have h1 : ∀ x : E3, fderiv ℝ ψ x e * w x = fderiv ℝ ψ x e * w₀ x := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hw₀_eq x hx).self_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have h2 : ∀ x : E3, ψ x * fderiv ℝ w x e = ψ x * fderiv ℝ w₀ x e := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hw₀_eq x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [h1, h2]
  have hψ1 : ContDiff ℝ (1 : ℕ∞) ψ := hψ.of_le (by simp)
  have hw1 : ContDiff ℝ (1 : ℕ∞) w₀ := hw₀.of_le (by simp)
  have hint1 : Integrable (fun x ↦ fderiv ℝ ψ x e * w₀ x) volume :=
    (((hψ1.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hw₀.continuous).integrable_of_hasCompactSupport ((hψc.fderiv_apply (𝕜 := ℝ) e).mul_right)
  have hint2 : Integrable (fun x ↦ ψ x * fderiv ℝ w₀ x e) volume :=
    (hψ.continuous.mul ((hw1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hψc.mul_right
  have hint3 : Integrable (fun x ↦ ψ x * w₀ x) volume :=
    (hψ.continuous.mul hw₀.continuous).integrable_of_hasCompactSupport hψc.mul_right
  exact neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2 hint3
    (fun x _ ↦ hψ.differentiable (by simp) x) (fun x _ ↦ hw₀.differentiable (by simp) x)).symm

private lemma integral_second_fderiv_mul_eq_on_open {Ω : Set E3} (hΩ : IsOpen Ω)
    {ψ w : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (i j : Fin 3) :
    ∫ x : E3,
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) * w x =
      ∫ x : E3, ψ x * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
  set ei : E3 := EuclideanSpace.single i 1
  set ej : E3 := EuclideanSpace.single j 1
  have hψi : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ ψ y ei) :=
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψic : HasCompactSupport (fun y ↦ fderiv ℝ ψ y ei) := hψc.fderiv_apply (𝕜 := ℝ) ei
  have hψis : tsupport (fun y ↦ fderiv ℝ ψ y ei) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ ei).trans hψs
  have hwi : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ w y ej) Ω :=
    (hw.fderiv_of_isOpen hΩ (le_refl (∞ : ℕ∞ω))).clm_apply contDiffOn_const
  rw [integral_fderiv_mul_eq_neg_on_open hΩ hψi hψic hψis hw ej,
    integral_fderiv_mul_eq_neg_on_open hΩ hψ hψc hψs hwi ei, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport ψ
  · have hxΩ : x ∈ Ω := hψs hx
    have hw2 : ContDiffAt ℝ 2 w x := (hw.contDiffAt (hΩ.mem_nhds hxΩ)).of_le (by simp)
    have hdiff_fw : DifferentiableAt ℝ (fderiv ℝ w) x :=
      (hw2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ w y ej) x ei = fderiv ℝ (fderiv ℝ w) x ei ej := by
      rw [fderiv_clm_apply hdiff_fw (differentiableAt_const ej)]; simp
    have hsymm : fderiv ℝ (fderiv ℝ w) x ei ej = fderiv ℝ (fderiv ℝ w) x ej ei :=
      hw2.isSymmSndFDerivAt (by simp) ei ej
    rw [hclm, hsymm]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma nonDivergenceOp_mul_of_contDiffAt
    {A : E3 → M3} (b : E3 → E3) {α v : E3 → ℝ} {x : E3}
    (hAsymm : (A x).IsSymm) (hα : ContDiffAt ℝ ∞ α x) (hv : ContDiffAt ℝ ∞ v x) :
    PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) x =
      α x * PDE.nonDivergenceOp A b 0 v x + PDE.nonDivergenceOp A b 0 α x * v x +
        2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j *
          fderiv ℝ α x (EuclideanSpace.single i 1) *
          fderiv ℝ v x (EuclideanSpace.single j 1) := by
  have hα2 : ContDiffAt ℝ 2 α x := hα.of_le (by simp)
  have hv2 : ContDiffAt ℝ 2 v x := hv.of_le (by simp)
  have hdα1 : DifferentiableAt ℝ α x := hα2.differentiableAt two_ne_zero
  have hdv1 : DifferentiableAt ℝ v x := hv2.differentiableAt two_ne_zero
  have hd_ev : fderiv ℝ (fun y ↦ α y * v y) =ᶠ[𝓝 x]
      fun y ↦ α y • fderiv ℝ v y + v y • fderiv ℝ α y := by
    filter_upwards [hα2.eventually (by simp), hv2.eventually (by simp)] with y hyα hyv
    exact fderiv_mul (hyα.differentiableAt two_ne_zero) (hyv.differentiableAt two_ne_zero)
  have hd1 : fderiv ℝ (fun y ↦ α y * v y) x = α x • fderiv ℝ v x + v x • fderiv ℝ α x :=
    hd_ev.self_of_nhds
  have hdα2 : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hdv2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd2_apply : ∀ i j : Fin 3,
      fderiv ℝ (fderiv ℝ (fun y ↦ α y * v y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      α x * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ α x (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1) +
        v x * fderiv ℝ (fderiv ℝ α) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ v x (EuclideanSpace.single i 1) * fderiv ℝ α x (EuclideanSpace.single j 1) := by
    intro i j
    set ei : E3 := EuclideanSpace.single i 1
    set ej : E3 := EuclideanSpace.single j 1
    have hfd_FG : ∀ {G : E3 → E3 →L[ℝ] ℝ}, DifferentiableAt ℝ G x →
        fderiv ℝ (fun y ↦ G y ej) x ei = fderiv ℝ G x ei ej := fun {G} hG ↦ by
      rw [fderiv_clm_apply hG (differentiableAt_const ej)]; simp
    have hev_ej : (fun y ↦ fderiv ℝ (fun z ↦ α z * v z) y ej) =ᶠ[𝓝 x]
        fun y ↦ α y * fderiv ℝ v y ej + v y * fderiv ℝ α y ej := by
      filter_upwards [hd_ev] with y hy
      simp [hy, smul_eq_mul]
    have hd_fv_ej : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y ej) x :=
      ((ContinuousLinearMap.apply ℝ ℝ ej).differentiableAt.comp x hdv2)
    have hd_fα_ej : DifferentiableAt ℝ (fun y ↦ fderiv ℝ α y ej) x :=
      ((ContinuousLinearMap.apply ℝ ℝ ej).differentiableAt.comp x hdα2)
    have hd_fg : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ α z * v z)) x :=
      (((hα2.mul hv2).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).differentiableAt one_ne_zero
    rw [← hfd_FG hd_fg, hev_ej.fderiv_eq]
    have hsum := ((hdα1.hasFDerivAt.mul hd_fv_ej.hasFDerivAt).add
      (hdv1.hasFDerivAt.mul hd_fα_ej.hasFDerivAt)).fderiv
    change fderiv ℝ ((α * fun y ↦ fderiv ℝ v y ej) + v * fun y ↦ fderiv ℝ α y ej) x ei = _
    rw [hsum]
    simp only [add_apply, smul_apply, smul_eq_mul, hfd_FG hdv2, hfd_FG hdα2]
    ring
  have hcross : (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
        fderiv ℝ v x (EuclideanSpace.single i 1) *
        fderiv ℝ α x (EuclideanSpace.single j 1)) =
      ∑ i : Fin 3, ∑ j : Fin 3, A x i j *
        fderiv ℝ α x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A x j i = A x i j := hAsymm.apply i j
    rw [hij]; ring
  simp only [PDE.nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero, hd1,
    add_apply, smul_apply, smul_eq_mul, hd2_apply]
  have hexp : (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
      (α x * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ α x (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1) +
        v x * fderiv ℝ (fderiv ℝ α) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ v x (EuclideanSpace.single i 1) * fderiv ℝ α x (EuclideanSpace.single j 1))) =
      α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
        fderiv ℝ (fderiv ℝ α) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * v x +
      (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
        fderiv ℝ α x (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1)) +
      (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
        fderiv ℝ v x (EuclideanSpace.single i 1) * fderiv ℝ α x (EuclideanSpace.single j 1)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hcross]
  ring

private def prodTestFun {r : ℝ} {x₀ : E3}
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ ball x₀ r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
  ⟨fun z ↦ ψ z.fst * η z.snd,
    (hψ.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff).mul (hη.comp (WithLp.sndL 2 ℝ E3 ℝ).contDiff),
    HasCompactSupport.of_support_subset_isCompact
      (((isCompact_closedBall x₀ r).prod hηc.isCompact).image
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous)
      (fun z hz ↦ ⟨(z.fst, z.snd), ⟨ball_subset_closedBall (hψs (subset_tsupport _
        fun h0 ↦ hz (by simp [h0]))), subset_tsupport _ fun h0 ↦ hz (by simp [h0])⟩, rfl⟩),
    subset_univ _⟩

@[simp]
private lemma prodTestFun_apply {r : ℝ} {x₀ : E3}
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ ball x₀ r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (z : Spacetime 3) :
    prodTestFun hψ hψs hη hηc z = ψ z.fst * η z.snd := rfl

private lemma tsupport_prodTestFun_subset {Ω : Set E3} {T r : ℝ} {x₀ : E3}
    (hball : closedBall x₀ r ⊆ Ω) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ ball x₀ r) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Iio T) :
    tsupport (prodTestFun hψ hψs hη hηc) ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} := by
  let Φ := prodTestFun hψ hψs hη hηc
  have hsub : Function.support (Φ : Spacetime 3 → ℝ) ⊆
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm '' (tsupport ψ ×ˢ tsupport η) :=
    fun z hz ↦ ⟨(z.fst, z.snd),
      ⟨subset_tsupport _ fun h0 ↦ hz (by simp [Φ, h0]),
        subset_tsupport _ fun h0 ↦ hz (by simp [Φ, h0])⟩, rfl⟩
  have hcl : IsClosed
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm '' (tsupport ψ ×ˢ tsupport η)) :=
    ((IsCompact.of_isClosed_subset (isCompact_closedBall x₀ r) (isClosed_tsupport ψ)
      (hψs.trans ball_subset_closedBall)).prod hηc.isCompact).image
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous |>.isClosed
  intro z hz
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := closure_minimal hsub hcl hz
  exact ⟨hball (ball_subset_closedBall (hψs hx)), hηs ht⟩

private lemma prodTestFun_integral_stepWaveFun {Ω : Set E3} (hΩ : IsOpen Ω)
    {v α : E3 → ℝ} (hv : ContinuousOn v Ω) (hα : ContinuousOn α Ω)
    {r T : ℝ} {x₀ : E3} (hball : closedBall x₀ r ⊆ Ω)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ ball x₀ r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Iio T)
    {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport φ ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} →
        U φ = ∫ z : Spacetime 3, (φ z : ℂ) * (stepWaveFun v α z : ℂ)) :
    U (prodTestFun hψ hψs hη hηc) =
      ((∫ x : E3, ψ x * v x * (∫ t in Ici (α x), η t) : ℝ) : ℂ) := by
  obtain ⟨χ, hχ, -, hχ_one, -, hχs⟩ := (isCompact_closedBall x₀ r).exists_contDiff_cutoff hΩ hball
  have hχ1 : ∀ x ∈ closedBall x₀ r, χ x = 1 :=
    fun x hx ↦ mem_preimage.mp (interior_subset (hχ_one hx))
  rw [hU _ (tsupport_prodTestFun_subset hball hψ hψs hη hηc hηs)]
  have hcast : (∫ z : Spacetime 3,
        (prodTestFun hψ hψs hη hηc z : ℂ) * (stepWaveFun v α z : ℂ)) =
      ((∫ z : Spacetime 3, prodTestFun hψ hψs hη hηc z * stepWaveFun v α z : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [hcast]
  congr 1
  have hψv_cont : Continuous (fun x : E3 ↦ ψ x * v x) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact hψ.continuous.continuousAt.mul (hv.continuousAt (hΩ.mem_nhds hx))
    · refine ContinuousAt.congr (f := 0) continuousAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        fun h ↦ hx (hball (ball_subset_closedBall (hψs h)))] with y hy
      simp [hy]
  have hα_ext : Continuous (fun x : E3 ↦ χ x * α x) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact hχ.continuous.continuousAt.mul (hα.continuousAt (hΩ.mem_nhds hx))
    · refine ContinuousAt.congr (f := 0) continuousAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχs h)] with y hy
      simp [hy]
  let F : E3 × ℝ → ℝ := fun p ↦ if χ p.1 * α p.1 ≤ p.2 then (ψ p.1 * v p.1) * η p.2 else 0
  have hF_eq : ∀ p : E3 × ℝ,
      prodTestFun hψ hψs hη hηc (toLp 2 p) * stepWaveFun v α (toLp 2 p) = F p := fun ⟨x, t⟩ ↦ by
    simp only [prodTestFun_apply, stepWaveFun_apply, WithLp.toLp_fst, WithLp.toLp_snd, F]
    by_cases hx : x ∈ tsupport ψ
    · rw [hχ1 x (ball_subset_closedBall (hψs hx)), one_mul]
      by_cases hle : α x ≤ t <;> simp [hle, mul_right_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  have he_int : (∫ z : Spacetime 3, prodTestFun hψ hψs hη hηc z * stepWaveFun v α z) =
      ∫ p : E3 × ℝ, F p ∂(volume.prod volume) := by
    have hcongr : (fun z : Spacetime 3 ↦ prodTestFun hψ hψs hη hηc z * stepWaveFun v α z) =
        fun z ↦ F (e z) := funext fun z ↦ hF_eq (e z)
    rw [hcongr, (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).integral_comp
      e.measurableEmbedding F]
    rfl
  rw [he_int]
  have hψvc : HasCompactSupport (fun x : E3 ↦ ψ x * v x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) fun x hx ↦
      ball_subset_closedBall (hψs (subset_tsupport _ fun h0 ↦ hx (by simp [h0])))
  have hint_prod : Integrable (fun p : E3 × ℝ ↦ (ψ p.1 * v p.1) * η p.2) (volume.prod volume) :=
    (hψv_cont.integrable_of_hasCompactSupport hψvc).mul_prod
      (hη.continuous.integrable_of_hasCompactSupport hηc)
  have hmeas_S : MeasurableSet {p : E3 × ℝ | χ p.1 * α p.1 ≤ p.2} :=
    isClosed_le (hα_ext.comp continuous_fst) continuous_snd |>.measurableSet
  have hF_ind : F = Set.indicator {p : E3 × ℝ | χ p.1 * α p.1 ≤ p.2}
      (fun p ↦ (ψ p.1 * v p.1) * η p.2) := by
    ext p; simp [F, Set.indicator]
  have hint_F : Integrable F (volume.prod volume) := by
    rw [hF_ind]; exact hint_prod.indicator hmeas_S
  rw [integral_prod F hint_F]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport ψ
  · have hχx : χ x * α x = α x := by
      rw [hχ1 x (ball_subset_closedBall (hψs hx)), one_mul]
    have hslice : (fun t : ℝ ↦ F (x, t)) = Set.indicator (Ici (α x))
        (fun t ↦ (ψ x * v x) * η t) := by
      ext t; simp [F, Set.indicator, hχx]
    rw [hslice, integral_indicator measurableSet_Ici, integral_const_mul]
  · simp [F, image_eq_zero_of_notMem_tsupport hx]

private lemma contDiff_deriv_of_contDiff_top {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (deriv η) := by
  rw [contDiff_infty] at hη ⊢
  intro n
  exact (hη (n + 1)).deriv'

private lemma lineDerivOp_time_prodTestFun {r : ℝ} {x₀ : E3}
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ ball x₀ r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∂_{(spacetimeBasisTime (n := 3))} (prodTestFun hψ hψs hη hηc) =
      prodTestFun hψ hψs (contDiff_deriv_of_contDiff_top hη) hηc.deriv := by
  ext z
  rw [TestFunction.lineDerivOp_apply, prodTestFun_apply]
  have hd : HasLineDerivAt ℝ (fun y : Spacetime 3 ↦ ψ y.fst * η y.snd)
      (ψ z.fst * deriv η z.snd) z spacetimeBasisTime := by
    unfold HasLineDerivAt
    have hfn : (fun s : ℝ ↦ ψ (z + s • (spacetimeBasisTime (n := 3))).fst *
        η (z + s • (spacetimeBasisTime (n := 3))).snd) = fun s ↦ ψ z.fst * η (z.snd + s) := by
      ext s
      simp [spacetimeBasisTime_fst, spacetimeBasisTime_snd]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ ↦ z.snd + s) 1 0 := by
      simpa [zero_add] using (hasDerivAt_id (0 : ℝ)).const_add z.snd
    simpa [mul_one] using
      (((hη.differentiable (by simp) (z.snd + 0)).hasDerivAt.comp (0 : ℝ) h1).const_mul (ψ z.fst))
  exact hd.lineDeriv

private lemma lineDerivOp_spatial_prodTestFun {r : ℝ} {x₀ : E3}
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ ball x₀ r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (i : Fin 3) :
    ∂_{spacetimeBasisSpatial i} (prodTestFun hψ hψs hη hηc) =
      prodTestFun ((hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hψs) hη hηc := by
  ext z
  rw [TestFunction.lineDerivOp_apply, prodTestFun_apply]
  have hd : HasLineDerivAt ℝ (fun y : Spacetime 3 ↦ ψ y.fst * η y.snd)
      (fderiv ℝ ψ z.fst (EuclideanSpace.single i 1) * η z.snd) z (spacetimeBasisSpatial i) := by
    unfold HasLineDerivAt
    have hfn : (fun s : ℝ ↦ ψ (z + s • spacetimeBasisSpatial i).fst *
        η (z + s • spacetimeBasisSpatial i).snd) =
        fun s ↦ ψ (z.fst + s • EuclideanSpace.single i 1) * η z.snd := by
      ext s
      simp [spacetimeBasisSpatial_fst, spacetimeBasisSpatial_snd]
    rw [hfn]
    exact (((hψ.differentiable (by simp) z.fst).hasFDerivAt.hasLineDerivAt
      (EuclideanSpace.single i 1))).mul_const (η z.snd)
  exact hd.lineDeriv

private lemma smulLeft_prodTestFun {r : ℝ} {x₀ : E3}
    {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ ball x₀ r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    TestFunction.smulLeftCLM (hg.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
      (prodTestFun hψ hψs hη hηc) =
      prodTestFun (hg.mul hψ) (tsupport_mul_subset_right.trans hψs) hη hηc := by
  ext z
  simp [TestFunction.smulLeftCLM_apply, mul_assoc]

private lemma integral_Ici_cutoff_plateau {a b_cut c : ℝ} (hc : c ∈ Ioo a b_cut)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_one : ∀ t ∈ Icc a b_cut, η t = 1) :
    ∫ t in Ici c, η t = (b_cut + ∫ t in Ici b_cut, η t) - c := by
  have hint_all : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
  have hsplit : Ici c = Ico c b_cut ∪ Ici b_cut := (Ico_union_Ici_eq_Ici hc.2.le).symm
  have hdisj : Disjoint (Ico c b_cut) (Ici b_cut) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_le.mpr ht1.2 ht2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici hint_all.integrableOn hint_all.integrableOn]
  have h1 : ∫ t in Ico c b_cut, η t = b_cut - c := by
    have hcongr : EqOn η (fun _ ↦ (1 : ℝ)) (Ico c b_cut) :=
      fun t ht ↦ hη_one t ⟨hc.1.le.trans ht.1, ht.2.le⟩
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2.le)]
  rw [h1]; ring

private lemma integral_Ici_second_deriv_eq_neg_deriv {c : ℝ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∫ t in Ici c, deriv (deriv η) t = -deriv η c := by
  have hη' : ContDiff ℝ ∞ (deriv η) := contDiff_deriv_of_contDiff_top hη
  have hsupp' : HasCompactSupport (deriv η) := hηc.deriv
  obtain ⟨R, hR⟩ := hsupp'.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have htend : Tendsto (deriv η) atTop (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop R] with t ht
    by_contra hne
    have hm := hR (subset_tsupport (deriv η) hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    linarith [le_abs_self t]
  have hint : IntegrableOn (deriv (deriv η)) (Ioi c) volume :=
    ((contDiff_deriv_of_contDiff_top hη').continuous.integrable_of_hasCompactSupport
      hsupp'.deriv).integrableOn
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ (hη'.differentiable (by simp) t).hasDerivAt) hint htend]
  ring

private lemma stepWave_elliptic_eq_zero {A : E3 → M3} {b : E3 → E3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    {Ω : Set E3} (hΩ : IsOpen Ω) {T : ℝ} {v α : E3 → ℝ}
    (hv : ContDiffOn ℝ ∞ v Ω) (hα : ContDiffOn ℝ ∞ α Ω)
    {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport φ ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} →
        U φ = ∫ z : Spacetime 3, (φ z : ℂ) * (stepWaveFun v α z : ℂ))
    (hvan : IsVanishingOn (acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U)
      {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T}) :
    ∀ x ∈ Ω, α x < T → PDE.nonDivergenceOp A b 0 v x = 0 := by
  let W : Set (Spacetime 3) := {z : Spacetime 3 | z.fst ∈ Ω ∧ α z.fst < z.snd ∧ z.snd < T}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hxΩ, hαt, htT⟩
    have hfst : Continuous (fun q : Spacetime 3 ↦ q.fst) := (WithLp.fstL 2 ℝ E3 ℝ).continuous
    have hsnd : Continuous (fun q : Spacetime 3 ↦ q.snd) := (WithLp.sndL 2 ℝ E3 ℝ).continuous
    have h1 : ∀ᶠ q : Spacetime 3 in 𝓝 z, q.fst ∈ Ω := hfst.continuousAt (hΩ.mem_nhds hxΩ)
    have h2 : Tendsto (fun q : Spacetime 3 ↦ q.snd - α q.fst) (𝓝 z) (𝓝 (z.snd - α z.fst)) :=
      hsnd.continuousAt.sub
        ((hα.continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).comp hfst.continuousAt)
    have h3 : ∀ᶠ q : Spacetime 3 in 𝓝 z, q.snd < T :=
      hsnd.continuousAt (isOpen_Iio.mem_nhds htT)
    filter_upwards [h1, h2.eventually (lt_mem_nhds (sub_pos.mpr hαt)), h3] with q hq1 hq2 hq3
    exact ⟨hq1, sub_pos.mp hq2, hq3⟩
  have hW_sub : W ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} := fun _ hz ↦ ⟨hz.1, hz.2.2⟩
  have hu_smooth : ContDiffOn ℝ ∞ (fun z : Spacetime 3 ↦ v z.fst) W :=
    hv.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff.contDiffOn fun _ hz ↦ hz.1
  have hU_W : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ), tsupport φ ⊆ W →
      U φ = ∫ z : Spacetime 3, (φ z : ℂ) * ((v z.fst : ℝ) : ℂ) := fun φ hφ ↦ by
    rw [hU φ (hφ.trans hW_sub)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ W
    · rw [stepWaveFun_of_le hz.2.1.le]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ h)]
  have hcl := (isVanishingOn_acousticWaveOpDist_iff_of_eq_integral_contDiffOn hA hb
    (c := fun _ ↦ (0 : ℝ)) contDiff_const hW_open hu_smooth hU_W).mp
    (fun φ hφ ↦ hvan φ (hφ.trans hW_sub))
  intro x hx hαT
  set t₀ : ℝ := (α x + T) / 2
  have hz₀ : toLp 2 (x, t₀) ∈ W := ⟨hx, by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have h0 := hcl (toLp 2 (x, t₀)) hz₀
  rw [acousticWaveOpClassical_apply] at h0
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h0
  rw [show deriv (fun s ↦ deriv (fun r ↦ v x) s) t₀ = 0 by simp, zero_sub, neg_eq_zero] at h0
  exact h0

private lemma integral_mul_nonDivergenceOp_eq_sum {A : E3 → M3} {b : E3 → E3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    {Ω : Set E3} (hΩ : IsOpen Ω) {w ψ : E3 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : E3, ψ x * (A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) +
      (∑ i : Fin 3, ∫ x : E3, ψ x * (b x i * fderiv ℝ w x (EuclideanSpace.single i 1))) =
      ∫ x : E3, ψ x * PDE.nonDivergenceOp A b 0 w x := by
  obtain ⟨w₀, hw₀, -, -, -, hw₀_eq⟩ := hw.exists_contDiff_eventuallyEq_on_isCompact
    hψc.isCompact hΩ hψs
  have hint_A : ∀ i j : Fin 3, Integrable (fun x : E3 ↦ ψ x * (A x i j *
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) volume :=
    fun i j ↦ by
      have heq : (fun x : E3 ↦ ψ x * (A x i j * fderiv ℝ (fderiv ℝ w) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
          fun x ↦ ψ x * (A x i j * fderiv ℝ (fderiv ℝ w₀) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        ext x; by_cases hx : x ∈ tsupport ψ
        · have hfd : fderiv ℝ w₀ =ᶠ[𝓝 x] fderiv ℝ w :=
            (hw₀_eq x hx).eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
          rw [hfd.fderiv_eq]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      rw [heq]
      have hc2 : Continuous (fderiv ℝ (fderiv ℝ w₀)) :=
        (((hw₀.of_le (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num))).continuous_fderiv
          (by norm_num)
      exact (hψ.continuous.mul ((hA i j).continuous.mul
        ((hc2.clm_apply continuous_const).clm_apply continuous_const))
        ).integrable_of_hasCompactSupport hψc.mul_right
  have hint_b : ∀ i : Fin 3, Integrable (fun x : E3 ↦ ψ x * (b x i *
      fderiv ℝ w x (EuclideanSpace.single i 1))) volume := fun i ↦ by
    have heq : (fun x : E3 ↦ ψ x * (b x i * fderiv ℝ w x (EuclideanSpace.single i 1))) =
        fun x ↦ ψ x * (b x i * fderiv ℝ w₀ x (EuclideanSpace.single i 1)) := by
      ext x; by_cases hx : x ∈ tsupport ψ
      · rw [(hw₀_eq x hx).fderiv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [heq]
    exact (hψ.continuous.mul ((hb i).continuous.mul
      (((hw₀.of_le (m := 1) (by simp)).continuous_fderiv (by simp)).clm_apply continuous_const))
      ).integrable_of_hasCompactSupport hψc.mul_right
  have hsumA_int : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : E3, ψ x * (A x i j *
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
      ∫ x : E3, ∑ i : Fin 3, ∑ j : Fin 3, ψ x * (A x i j *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    simp_rw [fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_A i j).symm]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_A i j).symm
  have hsumb_int : (∑ i : Fin 3, ∫ x : E3, ψ x * (b x i *
      fderiv ℝ w x (EuclideanSpace.single i 1))) =
      ∫ x : E3, ∑ i : Fin 3, ψ x * (b x i * fderiv ℝ w x (EuclideanSpace.single i 1)) :=
    (integral_finsetSum Finset.univ fun i _ ↦ hint_b i).symm
  rw [hsumA_int, hsumb_int, ← integral_add
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_A i j)
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_b i)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hb_sum : fderiv ℝ w x (b x) =
      ∑ i : Fin 3, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) := by
    have hbasis : b x = ∑ i : Fin 3, (b x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hbasis]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [PDE.nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero, hb_sum, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm)

private lemma stepWave_mul_elliptic_pairing_zero {A : E3 → M3} {b : E3 → E3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    {Ω : Set E3} (hΩ : IsOpen Ω) {T r₂ : ℝ} {x₀ : E3} (hball_Ω : closedBall x₀ r₂ ⊆ Ω)
    {v α : E3 → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (hα : ContDiffOn ℝ ∞ α Ω)
    (hv_harm : ∀ x ∈ Ω, α x < T → PDE.nonDivergenceOp A b 0 v x = 0)
    {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport φ ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} →
        U φ = ∫ z : Spacetime 3, (φ z : ℂ) * (stepWaveFun v α z : ℂ))
    (hvan : IsVanishingOn (acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U)
      {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T})
    {a b_cut : ℝ} (hb_lt_T : b_cut < T) (hα_ab : ∀ x ∈ ball x₀ r₂, a < α x ∧ α x < b_cut)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball x₀ r₂) :
    ∫ x : E3, ψ x * PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) x = 0 := by
  obtain ⟨η, hη, -, hη_one_int, hηc, hηs⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Iio
      (fun t (ht : t ∈ Icc a b_cut) ↦ ht.2.trans_lt hb_lt_T)
  have hη_one : ∀ t ∈ Icc a b_cut, η t = 1 :=
    fun t ht ↦ mem_preimage.mp (interior_subset (hη_one_int ht))
  have hη'_zero : ∀ t ∈ Ioo a b_cut, deriv η t = 0 := fun t ht ↦ by
    have hev : η =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hη_one s ⟨hs.1.le, hs.2.le⟩
    rw [hev.deriv_eq, deriv_const]
  set Cη : ℝ := b_cut + ∫ t in Ici b_cut, η t
  let Φ := prodTestFun hψ hψs hη hηc
  have h0 : acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U Φ = 0 :=
    hvan Φ (tsupport_prodTestFun_subset hball_Ω hψ hψs hη hηc hηs)
  rw [acousticWaveOpDist_apply] at h0
  have hc_term : Distribution.smulLeftCLM
      ((contDiff_const (c := (0 : ℝ))).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) U Φ = 0 := by
    rw [Distribution.smulLeftCLM_apply]
    have hzero : TestFunction.smulLeftCLM
        ((contDiff_const (c := (0 : ℝ))).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) Φ =
        (0 : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) := by
      ext z
      simp [TestFunction.smulLeftCLM_apply]
    rw [hzero, map_zero]
  rw [hc_term, sub_zero] at h0
  have ht_term : (∂_{(spacetimeBasisTime (n := 3))}
      (∂_{(spacetimeBasisTime (n := 3))} U)) Φ = 0 := by
    rw [lineDerivOp_apply_apply, map_neg, lineDerivOp_apply_apply, map_neg, neg_neg]
    have hdd : ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} Φ) =
        prodTestFun hψ hψs
          (contDiff_deriv_of_contDiff_top (contDiff_deriv_of_contDiff_top hη))
          hηc.deriv.deriv := by
      rw [lineDerivOp_time_prodTestFun, lineDerivOp_time_prodTestFun]
    rw [hdd, prodTestFun_integral_stepWaveFun hΩ hv.continuousOn hα.continuousOn hball_Ω
      hψ hψs _ _ ((tsupport_deriv_subset.trans tsupport_deriv_subset).trans hηs) hU]
    simp only [Complex.ofReal_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport ψ
    · rw [integral_Ici_second_deriv_eq_neg_deriv hη hηc, hη'_zero (α x) (hα_ab x (hψs hx))]; simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let w : E3 → ℝ := fun x ↦ (Cη - α x) * v x
  have hw_smooth : ContDiffOn ℝ ∞ w Ω := (contDiffOn_const.sub hα).mul hv
  have hA_term : ∀ i j : Fin 3,
      Distribution.smulLeftCLM ((hA i j).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U)) Φ =
      ((∫ x : E3, ψ x * (A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) : ℝ) : ℂ) := fun i j ↦ by
    rw [Distribution.smulLeftCLM_apply, lineDerivOp_apply_apply, map_neg,
      lineDerivOp_apply_apply, map_neg, neg_neg, smulLeft_prodTestFun (hA i j),
      lineDerivOp_spatial_prodTestFun, lineDerivOp_spatial_prodTestFun,
      prodTestFun_integral_stepWaveFun hΩ hv.continuousOn hα.continuousOn hball_Ω _ _
        hη hηc hηs hU]
    congr 1
    let ψA : E3 → ℝ := fun x ↦ A x i j * ψ x
    have hψA : ContDiff ℝ ∞ ψA := (hA i j).mul hψ
    have hψAs : tsupport ψA ⊆ ball x₀ r₂ := tsupport_mul_subset_right.trans hψs
    have hcongr : (∫ x : E3,
        fderiv ℝ (fun y ↦ fderiv ℝ ψA y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) * v x * (∫ t in Ici (α x), η t)) =
        ∫ x : E3,
          fderiv ℝ (fun y ↦ fderiv ℝ ψA y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) * w x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ ball x₀ r₂
      · rw [integral_Ici_cutoff_plateau (hα_ab x hx) hη hηc hη_one]; dsimp [w]; ring
      · have hx_not : x ∉ tsupport (fun y ↦ fderiv ℝ ψA y (EuclideanSpace.single i 1)) :=
          fun h ↦ hx (((tsupport_fderiv_apply_subset ℝ _).trans hψAs) h)
        simp [fderiv_of_notMem_tsupport ℝ hx_not]
    rw [hcongr, integral_second_fderiv_mul_eq_on_open hΩ hψA hψc.mul_left
      (hψAs.trans (ball_subset_closedBall.trans hball_Ω)) hw_smooth i j]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [ψA]; ring)
  have hb_term : ∀ i : Fin 3,
      Distribution.smulLeftCLM ((hb i).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
        (∂_{spacetimeBasisSpatial i} U) Φ =
      ((∫ x : E3, ψ x * (b x i * fderiv ℝ w x (EuclideanSpace.single i 1)) : ℝ) : ℂ) := fun i ↦ by
    rw [Distribution.smulLeftCLM_apply, lineDerivOp_apply_apply, map_neg,
      smulLeft_prodTestFun (hb i), lineDerivOp_spatial_prodTestFun,
      prodTestFun_integral_stepWaveFun hΩ hv.continuousOn hα.continuousOn hball_Ω _ _
        hη hηc hηs hU,
      ← Complex.ofReal_neg]
    congr 1
    let ψb : E3 → ℝ := fun x ↦ b x i * ψ x
    have hψbs : tsupport ψb ⊆ ball x₀ r₂ := tsupport_mul_subset_right.trans hψs
    have hcongr : -(∫ x : E3,
        fderiv ℝ ψb x (EuclideanSpace.single i 1) * v x * (∫ t in Ici (α x), η t)) =
        -(∫ x : E3, fderiv ℝ ψb x (EuclideanSpace.single i 1) * w x) := by
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ ball x₀ r₂
      · rw [integral_Ici_cutoff_plateau (hα_ab x hx) hη hηc hη_one]; dsimp [w]; ring
      · simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hψbs h))]
    rw [hcongr, integral_fderiv_mul_eq_neg_on_open hΩ ((hb i).mul hψ) hψc.mul_left
      (hψbs.trans (ball_subset_closedBall.trans hball_Ω)) hw_smooth _, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [ψb]; ring)
  rw [ht_term] at h0
  simp only [hA_term, hb_term] at h0
  have hsumA_cast : (∑ i : Fin 3, ∑ j : Fin 3,
      ((∫ x : E3, ψ x * (A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) : ℝ) : ℂ)) =
      ((∑ i : Fin 3, ∑ j : Fin 3, ∫ x : E3, ψ x * (A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_sum]
  rw [hsumA_cast, ← Complex.ofReal_sum, zero_sub, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
    Complex.ofReal_eq_zero] at h0
  have hcomb := integral_mul_nonDivergenceOp_eq_sum hA hb hΩ hw_smooth hψ hψc
    (hψs.trans (ball_subset_closedBall.trans hball_Ω))
  have hw_eq : -(∫ x : E3, ψ x * PDE.nonDivergenceOp A b 0 w x) = 0 := by linarith
  rw [neg_eq_zero] at hw_eq
  have hlin : ∫ x : E3, ψ x * PDE.nonDivergenceOp A b 0 w x =
      -∫ x : E3, ψ x * PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) x := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ ball x₀ r₂
    · have hxΩ : x ∈ Ω := hball_Ω (ball_subset_closedBall hx)
      have hw_sub : w = Cη • v - (fun y ↦ α y * v y) := by
        ext y; simp [w, sub_mul]
      have hc1 : ContDiffAt ℝ 2 (Cη • v) x :=
        ((hv.contDiffAt (hΩ.mem_nhds hxΩ)).const_smul Cη).of_le (by simp)
      have hc2 : ContDiffAt ℝ 2 (fun y ↦ α y * v y) x :=
        ((hα.mul hv).contDiffAt (hΩ.mem_nhds hxΩ)).of_le (by simp)
      rw [hw_sub, PDE.nonDivergenceOp_sub A b 0 hc1 hc2,
        PDE.nonDivergenceOp_smul A b 0 Cη v x,
        hv_harm x hxΩ ((hα_ab x hx).2.trans hb_lt_T), mul_zero, zero_sub, mul_neg]
    · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)
      rw [hψ0, zero_mul, zero_mul, neg_zero]
  linarith

/-- **Progressing Step-Wave Jump Theorem**: if `U` agrees with the step wave `v(x) H(t - α(x))` on
`{(x, t) | x ∈ Ω ∧ t < T}` and satisfies `ℒ_{A,b} U = 0` there (with symmetric `A`), then at every
`x ∈ Ω` with `α(x) < T`, both `v` and `α · v` are `ℰ_{A,b}`-harmonic and `(v, α)` satisfies the
transport equation `2 ⟨∇_A α, ∇_A v⟩ + (ℰ_{A,b} α) v = 0`. -/
theorem stepWave_elliptic_and_transport_of_isVanishingOn
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hAsymm : ∀ x, (A x).IsSymm)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) {T : ℝ}
    {v α : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (hα : ContDiffOn ℝ ∞ α Ω)
    {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport φ ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} →
        U φ = ∫ z : Spacetime 3, (φ z : ℂ) * (stepWaveFun v α z : ℂ))
    (hvan : IsVanishingOn (acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U)
      {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T}) :
    ∀ x ∈ Ω, α x < T →
      PDE.nonDivergenceOp A b 0 v x = 0 ∧
      PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) x = 0 ∧
      2 * (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
          fderiv ℝ α x (EuclideanSpace.single i 1) *
          fderiv ℝ v x (EuclideanSpace.single j 1)) +
        PDE.nonDivergenceOp A b 0 α x * v x = 0 := by
  have hv_harm := stepWave_elliptic_eq_zero hA hb hΩ hv hα hU hvan
  intro x₀ hx₀ hαx₀
  have hv_x₀ : PDE.nonDivergenceOp A b 0 v x₀ = 0 := hv_harm x₀ hx₀ hαx₀
  set b_cut : ℝ := (α x₀ + T) / 2
  set a : ℝ := α x₀ - 1
  have hb_lt_T : b_cut < T := by dsimp [b_cut]; linarith
  have ha_lt_x₀ : a < α x₀ := by dsimp [a]; linarith
  have hx₀_lt_b : α x₀ < b_cut := by dsimp [b_cut]; linarith
  have hnhds : {x : E3 | x ∈ Ω ∧ a < α x ∧ α x < b_cut} ∈ 𝓝 x₀ := by
    have hcont : ContinuousAt α x₀ := hα.continuousOn.continuousAt (hΩ.mem_nhds hx₀)
    filter_upwards [hΩ.mem_nhds hx₀, hcont (isOpen_Ioi.mem_nhds ha_lt_x₀),
      hcont (isOpen_Iio.mem_nhds hx₀_lt_b)] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set r₂ : ℝ := r / 2
  have hr₂_pos : 0 < r₂ := half_pos hr_pos
  have hcb_sub_r : closedBall x₀ r₂ ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr_pos)
  have hball_Ω : closedBall x₀ r₂ ⊆ Ω := fun x hx ↦ (hr_sub (hcb_sub_r hx)).1
  have hα_ab : ∀ x ∈ ball x₀ r₂, a < α x ∧ α x < b_cut := fun x hx ↦
    ⟨(hr_sub (hcb_sub_r (ball_subset_closedBall hx))).2.1,
      (hr_sub (hcb_sub_r (ball_subset_closedBall hx))).2.2⟩
  obtain ⟨f₀, hf₀, -, -, -, hf₀_eq⟩ :=
    (hα.mul hv).exists_contDiff_eventuallyEq_on_isCompact (isCompact_closedBall x₀ r₂) hΩ hball_Ω
  have hb_cont : Continuous b :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (hb i).continuous)
  have hc1 : Continuous (fderiv ℝ f₀) :=
    (hf₀.of_le (m := 1) (by simp)).continuous_fderiv (by simp)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f₀)) :=
    (((hf₀.of_le (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num))).continuous_fderiv
      (by norm_num)
  have hcont0 : Continuous (PDE.nonDivergenceOp A b 0 f₀) := by
    have hfn : PDE.nonDivergenceOp A b 0 f₀ = fun x ↦
        (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
          fderiv ℝ (fderiv ℝ f₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ f₀ x (b x) := by
      ext x; simp [PDE.nonDivergenceOp_apply]
    rw [hfn]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (hA i j).continuous.mul ((hc2.clm_apply continuous_const).clm_apply continuous_const)).add
      (hc1.clm_apply hb_cont)
  have heq_ball : EqOn (PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y))
      (PDE.nonDivergenceOp A b 0 f₀) (ball x₀ r₂) := fun x hx ↦ by
    have hev := hf₀_eq x (ball_subset_closedBall hx)
    have hfd : fderiv ℝ f₀ =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ α y * v y) :=
      hev.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
    simp only [PDE.nonDivergenceOp_apply, hev.self_of_nhds, hev.fderiv_eq, hfd.fderiv_eq]
  have hcont_op : ContinuousOn (PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y)) (ball x₀ r₂) :=
    hcont0.continuousOn.congr heq_ball
  have hae_imp : ∀ᵐ x : E3 ∂volume,
      x ∈ ball x₀ r₂ → PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) x = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont_op.locallyIntegrableOn isOpen_ball.measurableSet) fun ψ hψ hψc hψs ↦ ?_
    simpa [smul_eq_mul] using stepWave_mul_elliptic_pairing_zero hA hb hΩ hball_Ω hv hα hv_harm
      hU hvan hb_lt_T hα_ab hψ hψc hψs
  have hae_ball : PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) =ᵐ[volume.restrict (ball x₀ r₂)]
      0 := (ae_restrict_iff' isOpen_ball.measurableSet).mpr hae_imp
  have hmul_x₀ : PDE.nonDivergenceOp A b 0 (fun y ↦ α y * v y) x₀ = 0 :=
    Measure.eqOn_open_of_ae_eq hae_ball isOpen_ball hcont_op continuousOn_const
      (mem_ball_self hr₂_pos)
  have hleib := nonDivergenceOp_mul_of_contDiffAt b (hAsymm x₀)
    (hα.contDiffAt (hΩ.mem_nhds hx₀)) (hv.contDiffAt (hΩ.mem_nhds hx₀))
  rw [hmul_x₀, hv_x₀, mul_zero, zero_add] at hleib
  refine ⟨hv_x₀, hmul_x₀, ?_⟩
  linarith

end StepWaveCalculus

end TauCeti

end
