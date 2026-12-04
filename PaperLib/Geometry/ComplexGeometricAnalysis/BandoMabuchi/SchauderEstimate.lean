/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global Interior Schauder A Priori Estimate on Compact Riemannian Manifolds

Building on `ManifoldC0Alpha`, `ManifoldC2Alpha`, `laplaceBeltrami_comp_symm_eq`, and
`laplaceBeltramiCLM` from `HolderAtlas.lean` and `HolderSpaces.lean`, this file establishes the
global interior Schauder a priori estimate for the Laplace–Beltrami operator on a compact smooth
Riemannian manifold `(M, g)`:

* `globalHessianSeminorm`: global `C^{2,α}` Hessian Hölder seminorm
  `max_i [D²(u ∘ e_i⁻¹)]_{α; innerClosedBall i}`.
* `exists_global_schauder_estimate`: for `0 < α < 1`, there exists `C > 0` (depending only on
  `(M, g)`, the atlas `A`, and `α`, independent of `u`) such that
  `‖u‖ ≤ C * (‖Δ_g u‖_{C^{0,α}(M)} + c0Norm u)` for every `u : ManifoldC2Alpha A α`.
* `exists_global_schauder_estimate_toC0Alpha`, `exists_global_schauder_estimate_ofSmooth`, and
  `exists_c2Alpha_bound_of_laplace_c0_bound`: corollaries for the Peetre lemma, smooth functions,
  and uniform a priori `C^{2,α}` bounds.
-/

@[expose] public section

noncomputable section

open scoped Manifold Topology NNReal ENNReal ContDiff Matrix BoundedContinuousFunction
open Metric Set Filter Topology MeasureTheory Bundle

namespace TauCeti
namespace BandoMabuchi

/-! ### Global Hessian Seminorm and Chart-Transition Interpolation / Hölder Transfer -/

section GlobalSchauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Global `C^{2,α}` Hessian Hölder seminorm `max_i [D²(u ∘ e_i⁻¹)]_{α; innerClosedBall i}`. -/
def globalHessianSeminorm (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin A.N ↦
    nnHolderNorm α (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → (E →L[ℝ] E →L[ℝ] ℝ))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem nnHolderNorm_chartSecondFDeriv_le_globalHessianSeminorm
    (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    nnHolderNorm α (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → (E →L[ℝ] E →L[ℝ] ℝ)) ≤
      globalHessianSeminorm A α u :=
  Finset.le_sup (f := fun j : Fin A.N ↦
    nnHolderNorm α (u.chartSecondFDeriv j : ↥(A.innerClosedBall j) → (E →L[ℝ] E →L[ℝ] ℝ)))
    (Finset.mem_univ i)

omit [FiniteDimensional ℝ E] in
theorem holderOnWith_iteratedFDeriv_two_of_globalHessianSeminorm
    (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    HolderOnWith (globalHessianSeminorm A α u) α
      (iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm)) (A.innerClosedBall i) :=
  (u.holderOnWith_iteratedFDeriv_two_chart i).mono_const
    (nnHolderNorm_chartSecondFDeriv_le_globalHessianSeminorm A α u i)

omit [FiniteDimensional ℝ E] in
theorem globalHessianSeminorm_le_of_forall_holderOnWith
    (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) {B : ℝ≥0}
    (hB : ∀ i : Fin A.N, HolderOnWith B α (iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm))
      (A.innerClosedBall i)) :
    globalHessianSeminorm A α u ≤ B := by
  refine Finset.sup_le fun i _ ↦ ?_
  have h1 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2 (hB i)
  have h2 : HolderWith B α (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → _) := fun y z ↦ by
    change edist (u.chartSecondFDeriv i y) (u.chartSecondFDeriv i z) ≤ _
    rw [u.chartSecondFDeriv_apply, u.chartSecondFDeriv_apply, Subtype.edist_eq]
    exact h1 y.1 y.2 z.1 z.2
  exact h2.nnholderNorm_le

private theorem holderOnWith_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s) (hfg : EqOn f g s) :
    HolderOnWith C r g s := fun x hx y hy ↦ by
  rw [← hfg hx, ← hfg hy]; exact hf x hx y hy

private theorem holderOnWith_sum {ι X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] {s : Finset ι} {t : Set X} {r : ℝ≥0} {C : ι → ℝ≥0} {f : ι → X → F}
    (hf : ∀ i ∈ s, HolderOnWith (C i) r (f i) t) :
    HolderOnWith (∑ i ∈ s, C i) r (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine HolderOnWith.of_dist_le fun _ _ _ _ ↦ ?_
      simp
  | insert a s ha ih =>
      have h1 := (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha]
      exact holderOnWith_congr h1 fun x _ ↦ by
        rw [Pi.add_apply, Finset.sum_insert ha]

private theorem continuousOn_finset_sum_aux {ι X F : Type*} [TopologicalSpace X]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F] {s : Finset ι} {t : Set X}
    {f : ι → X → F} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem exists_norm_bilinear_le_sum_finBasis :
    ∃ C : ℝ≥0, ∀ B : E →L[ℝ] E →L[ℝ] ℝ,
      ‖B‖ ≤ C * ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        ‖B (Module.finBasis ℝ E k) (Module.finBasis ℝ E l)‖ := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun.toContinuousLinearEquiv
  let K : ℝ≥0 := ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖₊
  refine ⟨K ^ 2, fun B ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_⟩
  have hcoord : ∀ (x : E) (k : Fin (Module.finrank ℝ E)), |b.repr x k| ≤ (K : ℝ) * ‖x‖ :=
    fun x k ↦ by
      have h1 : |e x k| ≤ ‖e x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (e x) k
      exact h1.trans ((e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm x)
  have hexp : B v w = ∑ k, ∑ l, b.repr v k * b.repr w l * B (b k) (b l) := by
    conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp]
  calc ‖∑ k, ∑ l, b.repr v k * b.repr w l * B (b k) (b l)‖
      ≤ ∑ k, ∑ l, ‖b.repr v k * b.repr w l * B (b k) (b l)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ k, ∑ l, ((K : ℝ) * ‖v‖) * ((K : ℝ) * ‖w‖) * ‖B (b k) (b l)‖ := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        · exact hcoord v k
        · exact hcoord w l
    _ = ((K ^ 2 : ℝ≥0) : ℝ) * (∑ k, ∑ l, ‖B (b k) (b l)‖) * ‖v‖ * ‖w‖ := by
        simp_rw [← Finset.mul_sum]; push_cast; ring

/-- **Global chart-transition interpolation and local Hessian-Hölder transfer** on
`outerClosedBall`. -/
private theorem exists_outerClosedBall_interp_and_holder (A : PrecompactAtlas E M) {α : ℝ≥0}
    (hα1 : α ≤ 1) :
    ∃ (δ₀ δ_Leb : ℝ) (T : ℝ≥0), 0 < δ₀ ∧ 0 < δ_Leb ∧
      (∀ (u : ManifoldC2Alpha A α) (ε : ℝ), 0 < ε → ε ≤ min δ₀ 1 →
        ∀ (i : Fin A.N) (y : E), y ∈ A.outerClosedBall i →
          ‖fderiv ℝ (u ∘ (A.chart i).symm) y‖ ≤
            T * (c0Norm u / ε ^ 2 + (globalHessianSeminorm A α u : ℝ) * ε ^ (α : ℝ)) ∧
          ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm) y‖ ≤
            T * (c0Norm u / ε ^ 2 + (globalHessianSeminorm A α u : ℝ) * ε ^ (α : ℝ))) ∧
      (∀ (u : ManifoldC2Alpha A α) (N : ℝ≥0),
        (∀ (j : Fin A.N) (z : E), z ∈ A.innerClosedBall j →
          ‖fderiv ℝ (u ∘ (A.chart j).symm) z‖ ≤ N ∧
          ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart j).symm) z‖ ≤ N) →
        ∀ (i : Fin A.N) (y₀ : E), y₀ ∈ A.outerClosedBall i →
          HolderOnWith (T * (globalHessianSeminorm A α u + N)) α
            (iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm))
            (ball y₀ δ_Leb ∩ A.outerClosedBall i)) := by
  obtain ⟨Cb, hCb⟩ := exists_norm_bilinear_le_sum_finBasis (E := E)
  have hchart : ∀ i : Fin A.N,
      ∃ (δi δLi : ℝ) (Ti : ℝ≥0), 0 < δi ∧ 0 < δLi ∧
        (∀ (u : ManifoldC2Alpha A α) (ε : ℝ), 0 < ε → ε ≤ min δi 1 →
          ∀ y ∈ A.outerClosedBall i,
            ‖fderiv ℝ (u ∘ (A.chart i).symm) y‖ ≤
              Ti * (c0Norm u / ε ^ 2 + (globalHessianSeminorm A α u : ℝ) * ε ^ (α : ℝ)) ∧
            ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm) y‖ ≤
              Ti * (c0Norm u / ε ^ 2 + (globalHessianSeminorm A α u : ℝ) * ε ^ (α : ℝ))) ∧
        (∀ (u : ManifoldC2Alpha A α) (N : ℝ≥0),
          (∀ (j : Fin A.N) (z : E), z ∈ A.innerClosedBall j →
            ‖fderiv ℝ (u ∘ (A.chart j).symm) z‖ ≤ N ∧
            ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart j).symm) z‖ ≤ N) →
          ∀ y₀ ∈ A.outerClosedBall i,
            HolderOnWith (Ti * (globalHessianSeminorm A α u + N)) α
              (iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm))
              (ball y₀ δLi ∩ A.outerClosedBall i)) := by
    intro i
    obtain ⟨t, j, r, δi, δLi, B₁, B₂, L₁, L₂, _, hδi, hδLi, _, hLeb, hdata⟩ :=
      exists_outerClosedBall_transition_cover A hα1 i
    let Bbas : ℝ≥0 := Finset.univ.sup fun k : Fin (Module.finrank ℝ E) ↦ ‖Module.finBasis ℝ E k‖₊
    have hBbas : ∀ k : Fin (Module.finrank ℝ E), ‖Module.finBasis ℝ E k‖₊ ≤ Bbas := fun k ↦
      Finset.le_sup (f := fun k : Fin (Module.finrank ℝ E) ↦ ‖Module.finBasis ℝ E k‖₊)
        (Finset.mem_univ k)
    let Bdiam : ℝ≥0 := (4 * A.rad i).toNNReal
    let Cinterp : ℝ≥0 := 3 * (B₁ ^ 2 + B₁ + B₂) + 1
    let Ctr : ℝ≥0 := B₁ ^ 2 * Bbas ^ 2 * B₁ ^ (α : ℝ) + 2 * B₁ * L₁ * Bbas ^ 2 +
      B₂ * Bbas ^ 2 * Bdiam ^ (1 - (α : ℝ)) * B₁ + L₂ * Bbas ^ 2
    let Ti : ℝ≥0 := max Cinterp (Cb * ((Module.finrank ℝ E : ℝ≥0) ^ 2) * Ctr + 1)
    refine ⟨δi, δLi, Ti, hδi, hδLi, ?_, ?_⟩
    · intro u ε hε hεle y hy
      obtain ⟨y₀, hy₀t, hyball_sub⟩ := hLeb y hy
      have hyball : y ∈ ball y₀ (r y₀) := hyball_sub (mem_ball_self hδLi)
      have ⟨_, hsrc, hball, hcd, _, hM₁, hM₂, _, _⟩ := hdata y₀ hy₀t
      let j₀ := j y₀
      let ψ := A.chart j₀ ∘ (A.chart i).symm
      have hψ_at : ContDiffAt ℝ 2 ψ y := hcd.contDiffAt (isOpen_ball.mem_nhds hyball)
      have h2ε_sub : closedBall (ψ y) (2 * ε) ⊆ A.innerClosedBall j₀ :=
        (closedBall_subset_closedBall (by linarith [hεle.trans (min_le_left _ _)])).trans
          (hball y hyball)
      have hε_sub : closedBall (ψ y) ε ⊆ A.innerClosedBall j₀ :=
        (closedBall_subset_closedBall (by linarith)).trans h2ε_sub
      have hM₀ : ∀ w ∈ A.innerClosedBall j₀, ‖(u ∘ (A.chart j₀).symm) w‖ ≤ c0Norm u :=
        fun w _ ↦ by rw [Function.comp_apply, Real.norm_eq_abs]; exact abs_apply_le_c0Norm_c2 u _
      have hH := holderOnWith_iteratedFDeriv_two_of_globalHessianSeminorm A α u j₀
      have hDu_j := hH.norm_fderiv_le_of_contDiffOn (isOpen_extChartAt_target _)
        (u.contDiffOn_chart j₀) (A.innerClosedBall_subset_target j₀) hM₀ hε hε_sub
      have hD2u_j := hH.norm_iteratedFDeriv_two_le_of_contDiffOn (isOpen_extChartAt_target _)
        (u.contDiffOn_chart j₀) (A.innerClosedBall_subset_target j₀) hM₀ hε h2ε_sub
      rw [← LinearIsometryEquiv.norm_map (TauCeti.continuousMultilinearCurryFin2 ℝ E ℝ),
        TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two] at hD2u_j
      set S : ℝ := c0Norm u / ε ^ 2 + (globalHessianSeminorm A α u : ℝ) * ε ^ (α : ℝ)
      have hS0 : 0 ≤ S := by positivity [c0Norm_nonneg u]
      have hDu_S : ‖fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ y)‖ ≤ S := by
        have hsq : c0Norm u / ε ≤ c0Norm u / ε ^ 2 :=
          div_le_div_of_nonneg_left (c0Norm_nonneg u) (by positivity)
            (by nlinarith [hεle.trans (min_le_right _ _)])
        have hpow : ε ^ (1 + (α : ℝ)) ≤ ε ^ (α : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε (hεle.trans (min_le_right _ _)) (by linarith)
        nlinarith [NNReal.coe_nonneg (globalHessianSeminorm A α u)]
      have hD2u_S : ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ y)‖ ≤ 3 * S := by
        have hdiv : 2 * c0Norm u / ε ^ 2 = 2 * (c0Norm u / ε ^ 2) := mul_div_assoc _ _ _
        have hnn : 0 ≤ c0Norm u / ε ^ 2 := by positivity [c0Norm_nonneg u]
        linarith
      have hev : (u ∘ (A.chart i).symm) =ᶠ[𝓝 y] (u ∘ (A.chart j₀).symm) ∘ ψ := by
        filter_upwards [isOpen_ball.mem_nhds hyball] with z hz
        change (u : M → ℝ) ((A.chart i).symm z) =
          (u : M → ℝ) ((A.chart j₀).symm (A.chart j₀ ((A.chart i).symm z)))
        rw [(A.chart j₀).left_inv (hsrc z hz)]
      have huf_at : ContDiffAt ℝ 2 (u ∘ (A.chart j₀).symm) (ψ y) :=
        (u.contDiffOn_chart j₀).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
          (A.innerClosedBall_subset_target j₀ (hε_sub (mem_closedBall_self hε.le))))
      have hCi_le : (Cinterp : ℝ) ≤ Ti := NNReal.coe_le_coe.2 (le_max_left _ _)
      constructor
      · rw [hev.fderiv_eq, fderiv_comp y (huf_at.differentiableAt (by norm_num))
          (hψ_at.differentiableAt (by norm_num))]
        calc ‖(fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ y)).comp (fderiv ℝ ψ y)‖
            ≤ ‖fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ y)‖ * ‖fderiv ℝ ψ y‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ S * B₁ := by gcongr; exact hM₁ y hyball
          _ ≤ Ti * S := by
              have : (B₁ : ℝ) ≤ Cinterp := by
                simp only [Cinterp]; push_cast; nlinarith [B₁.coe_nonneg, B₂.coe_nonneg]
              nlinarith
      · rw [← LinearIsometryEquiv.norm_map (TauCeti.continuousMultilinearCurryFin2 ℝ E ℝ),
          TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, hev.fderiv.fderiv_eq]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        rw [TauCeti.fderiv_fderiv_comp_apply huf_at hψ_at v w]
        have h1 : ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ y)
              (fderiv ℝ ψ y v) (fderiv ℝ ψ y w)‖ ≤ (3 * S) * (B₁ * ‖v‖) * (B₁ * ‖w‖) :=
          (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by
            have hDψ := hM₁ y hyball
            gcongr
            · exact ((fderiv ℝ ψ y).le_opNorm v).trans (by gcongr)
            · exact ((fderiv ℝ ψ y).le_opNorm w).trans (by gcongr))
        have h2 : ‖fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ y) (fderiv ℝ (fderiv ℝ ψ) y v w)‖ ≤
            S * (B₂ * ‖v‖ * ‖w‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            have hD2ψ := hM₂ y hyball
            gcongr; exact (ContinuousLinearMap.le_opNorm₂ _ v w).trans (by gcongr))
        have hle : (3 * (B₁ : ℝ) ^ 2 + B₂) ≤ Ti := by
          have : (3 * (B₁ : ℝ) ^ 2 + B₂) ≤ Cinterp := by
            simp only [Cinterp]; push_cast; nlinarith [B₁.coe_nonneg, B₂.coe_nonneg]
          linarith
        calc ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ y)
                (fderiv ℝ ψ y v) (fderiv ℝ ψ y w) +
              fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ y) (fderiv ℝ (fderiv ℝ ψ) y v w)‖
            ≤ (3 * S) * (B₁ * ‖v‖) * (B₁ * ‖w‖) + S * (B₂ * ‖v‖ * ‖w‖) :=
              (norm_add_le _ _).trans (add_le_add h1 h2)
          _ = (3 * (B₁ : ℝ) ^ 2 + B₂) * (S * ‖v‖ * ‖w‖) := by ring
          _ ≤ (Ti : ℝ) * (S * ‖v‖ * ‖w‖) := by gcongr
          _ = (Ti : ℝ) * S * ‖v‖ * ‖w‖ := by ring
    · intro u N hN y₀ hy₀
      obtain ⟨ym, hymt, hball_sub⟩ := hLeb y₀ hy₀
      have ⟨_, hsrc, hball, hcd, hlip, hM₁, hM₂, hL₁, hL₂⟩ := hdata ym hymt
      let j₀ := j ym
      let ψ := A.chart j₀ ∘ (A.chart i).symm
      let Sset : Set E := ball y₀ δLi ∩ A.outerClosedBall i
      have hSsub : Sset ⊆ ball ym (r ym) := inter_subset_left.trans hball_sub
      have hψ_maps : MapsTo ψ Sset (A.innerClosedBall j₀) := fun z hz ↦
        hball z (hSsub hz) (mem_closedBall_self (by linarith))
      let H : ℝ≥0 := globalHessianSeminorm A α u
      have hD2_hol : HolderOnWith (H * B₁ ^ (α : ℝ)) α
          (fun z ↦ fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ z)) Sset := by
        have hH2 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2
          (holderOnWith_iteratedFDeriv_two_of_globalHessianSeminorm A α u j₀)
        have hcomp := hH2.comp ((hlip.mono hSsub).holderOnWith) hψ_maps
        rw [mul_one] at hcomp; exact hcomp
      have hD2_norm : ∀ z ∈ Sset, ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ z)‖ ≤ N :=
        fun z hz ↦ by
          rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
            LinearIsometryEquiv.norm_map]
          exact (hN j₀ (ψ z) (hψ_maps hz)).2
      have hD1_norm : ∀ z ∈ Sset, ‖fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ z)‖ ≤ N :=
        fun z hz ↦ (hN j₀ (ψ z) (hψ_maps hz)).1
      have hD1_hol : HolderOnWith (Bdiam ^ (1 - (α : ℝ)) * (N * B₁)) α
          (fun z ↦ fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ z)) Sset := by
        have hlipD1 := lipschitzOnWith_of_contDiffOn_bound (isOpen_extChartAt_target _)
          (A.innerClosedBall_subset_target j₀) (convex_closedBall _ _)
          (uniqueDiffOn_closedBall_pos _ (A.rad_pos j₀))
          ((u.contDiffOn_chart j₀).fderiv_of_isOpen (isOpen_extChartAt_target _) (by norm_num))
          fun w hw ↦ by
            rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
              LinearIsometryEquiv.norm_map]
            exact (hN j₀ w hw).2
        exact holderOnWith_of_lipschitzOnWith_diam hα1
          (hlipD1.comp (hlip.mono hSsub) hψ_maps) fun z hz w hw ↦
            (by linarith [mem_closedBall.1 hz.2, mem_closedBall.1 hw.2,
              dist_triangle_right z w (A.center i)] : dist z w ≤ 4 * A.rad i).trans
              (Real.le_coe_toNNReal _)
      have hDψ_hol : ∀ k : Fin (Module.finrank ℝ E),
          HolderOnWith (L₁ * Bbas) α (fun z ↦ fderiv ℝ ψ z (Module.finBasis ℝ E k)) Sset :=
        fun k ↦ (holderOnWith_clm_apply (hL₁.mono hSsub) (Module.finBasis ℝ E k)).mono_const
          (by have := hBbas k; gcongr)
      have hDψ_norm : ∀ (k : Fin (Module.finrank ℝ E)) (z : E), z ∈ Sset →
          ‖fderiv ℝ ψ z (Module.finBasis ℝ E k)‖ ≤ ((B₁ * Bbas : ℝ≥0) : ℝ) := fun k z hz ↦
        ((fderiv ℝ ψ z).le_opNorm _).trans (by
          have h1 := hM₁ z (hSsub hz)
          have h2 : ‖Module.finBasis ℝ E k‖ ≤ Bbas := NNReal.coe_le_coe.2 (hBbas k)
          push_cast; gcongr)
      have hcoord : ∀ k l : Fin (Module.finrank ℝ E),
          HolderOnWith (Ctr * (H + N)) α (fun z ↦ fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z
            (Module.finBasis ℝ E k) (Module.finBasis ℝ E l)) Sset := fun k l ↦ by
        let bk := Module.finBasis ℝ E k
        let bl := Module.finBasis ℝ E l
        have hD2ψ_hol : HolderOnWith (L₂ * Bbas ^ 2) α
            (fun z ↦ fderiv ℝ (fderiv ℝ ψ) z bk bl) Sset := by
          refine (holderOnWith_clm_apply (holderOnWith_clm_apply (hL₂.mono hSsub) bk) bl).mono_const
            ?_
          have hk := hBbas k; have hl := hBbas l; rw [mul_assoc, sq]; gcongr
        have hD2ψ_norm : ∀ z ∈ Sset,
            ‖fderiv ℝ (fderiv ℝ ψ) z bk bl‖ ≤ ((B₂ * Bbas ^ 2 : ℝ≥0) : ℝ) :=
          fun z hz ↦ (ContinuousLinearMap.le_opNorm₂ _ bk bl).trans (by
            have h1 := hM₂ z (hSsub hz)
            have hk : ‖bk‖ ≤ Bbas := NNReal.coe_le_coe.2 (hBbas k)
            have hl : ‖bl‖ ≤ Bbas := NNReal.coe_le_coe.2 (hBbas l)
            push_cast; rw [sq, ← mul_assoc]; gcongr)
        have hstep1 := (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).holderOnWith_comp₂
          hD2_hol (hDψ_hol k) hD2_norm (hDψ_norm k)
        simp only [ContinuousLinearMap.id_apply] at hstep1
        have hstep1_norm : ∀ z ∈ Sset,
            ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ z) (fderiv ℝ ψ z bk)‖ ≤
              ((N * (B₁ * Bbas) : ℝ≥0) : ℝ) := fun z hz ↦
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            have h1 := hD2_norm z hz; have h2 := hDψ_norm k z hz
            push_cast at h2 ⊢; gcongr)
        have hterm1 := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).holderOnWith_comp₂
          hstep1 (hDψ_hol l) hstep1_norm (hDψ_norm l)
        have hterm2 := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).holderOnWith_comp₂
          hD1_hol hD2ψ_hol hD1_norm hD2ψ_norm
        simp only [ContinuousLinearMap.id_apply] at hterm1 hterm2
        have hcongr : EqOn (fun z ↦ fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z bk bl)
            (fun z ↦ fderiv ℝ (fderiv ℝ (u ∘ (A.chart j₀).symm)) (ψ z)
                (fderiv ℝ ψ z bk) (fderiv ℝ ψ z bl) +
              fderiv ℝ (u ∘ (A.chart j₀).symm) (ψ z) (fderiv ℝ (fderiv ℝ ψ) z bk bl)) Sset := by
          intro z hz
          have hev : (u ∘ (A.chart i).symm) =ᶠ[𝓝 z] (u ∘ (A.chart j₀).symm) ∘ ψ := by
            filter_upwards [isOpen_ball.mem_nhds (hSsub hz)] with w hw
            change (u : M → ℝ) ((A.chart i).symm w) =
              (u : M → ℝ) ((A.chart j₀).symm (A.chart j₀ ((A.chart i).symm w)))
            rw [(A.chart j₀).left_inv (hsrc w hw)]
          have huf_at : ContDiffAt ℝ 2 (u ∘ (A.chart j₀).symm) (ψ z) :=
            (u.contDiffOn_chart j₀).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
              (A.innerClosedBall_subset_target j₀ (hψ_maps hz)))
          dsimp only
          rw [hev.fderiv.fderiv_eq, TauCeti.fderiv_fderiv_comp_apply huf_at
            (hcd.contDiffAt (isOpen_ball.mem_nhds (hSsub hz))) bk bl]
        have hid1 : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact ContinuousLinearMap.norm_id_le
        have hid2 : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact ContinuousLinearMap.norm_id_le
        refine (holderOnWith_congr (hterm1.add hterm2) hcongr.symm).mono_const ?_
        calc _ ≤ 1 * (N * (B₁ * Bbas) * (L₁ * Bbas) +
                (B₁ * Bbas) * (1 * (N * (L₁ * Bbas) + (B₁ * Bbas) * (H * B₁ ^ (α : ℝ))))) +
              1 * (N * (L₂ * Bbas ^ 2) +
                (B₂ * Bbas ^ 2) * (Bdiam ^ (1 - (α : ℝ)) * (N * B₁))) := by gcongr
          _ ≤ Ctr * (H + N) := by
              have hle1 : (B₁ ^ 2 * Bbas ^ 2 * B₁ ^ (α : ℝ)) * H +
                  (2 * B₁ * L₁ * Bbas ^ 2 + B₂ * Bbas ^ 2 * Bdiam ^ (1 - (α : ℝ)) * B₁ +
                    L₂ * Bbas ^ 2) * N ≤ Ctr * (H + N) := by
                simp only [Ctr]
                have : (B₁ ^ 2 * Bbas ^ 2 * B₁ ^ (α : ℝ) + 2 * B₁ * L₁ * Bbas ^ 2 +
                    B₂ * Bbas ^ 2 * Bdiam ^ (1 - (α : ℝ)) * B₁ + L₂ * Bbas ^ 2) * (H + N) =
                  (B₁ ^ 2 * Bbas ^ 2 * B₁ ^ (α : ℝ)) * H +
                  (2 * B₁ * L₁ * Bbas ^ 2 + B₂ * Bbas ^ 2 * Bdiam ^ (1 - (α : ℝ)) * B₁ +
                    L₂ * Bbas ^ 2) * N +
                  ((B₁ ^ 2 * Bbas ^ 2 * B₁ ^ (α : ℝ)) * N +
                   (2 * B₁ * L₁ * Bbas ^ 2 + B₂ * Bbas ^ 2 * Bdiam ^ (1 - (α : ℝ)) * B₁ +
                    L₂ * Bbas ^ 2) * H) := by ring
                rw [this]; exact le_self_add
              refine le_trans (le_of_eq ?_) hle1
              ring
      rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
      refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
      rw [dist_eq_norm]
      calc ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z -
              fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) w‖
          ≤ (Cb : ℝ) * ∑ k, ∑ l, ‖(fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z -
              fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) w)
                (Module.finBasis ℝ E k) (Module.finBasis ℝ E l)‖ := hCb _
        _ ≤ (Cb : ℝ) * ∑ _k : Fin (Module.finrank ℝ E), ∑ _l : Fin (Module.finrank ℝ E),
              ((Ctr * (H + N) : ℝ≥0) : ℝ) * dist z w ^ (α : ℝ) := by
            gcongr with k _ l _
            simpa only [sub_apply, ← dist_eq_norm] using (hcoord k l).dist_le hz hw
        _ ≤ ((Ti * (H + N) : ℝ≥0) : ℝ) * dist z w ^ (α : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hle : (Cb * ((Module.finrank ℝ E : ℝ≥0) ^ 2) * Ctr : ℝ≥0) ≤ Ti :=
              le_self_add.trans
                (le_max_right Cinterp (Cb * ((Module.finrank ℝ E : ℝ≥0) ^ 2) * Ctr + 1))
            have hle' : ((Cb : ℝ) * (Module.finrank ℝ E : ℝ) ^ 2 * (Ctr : ℝ)) ≤ Ti := by
              exact_mod_cast hle
            have hrew : (Cb : ℝ) * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
                (((Ctr * (H + N) : ℝ≥0) : ℝ) * dist z w ^ (α : ℝ)))) =
                ((Cb : ℝ) * (Module.finrank ℝ E : ℝ) ^ 2 * (Ctr : ℝ)) *
                  (((H + N : ℝ≥0) : ℝ) * dist z w ^ (α : ℝ)) := by push_cast; ring
            rw [hrew]; push_cast
            have hnn : 0 ≤ ((H : ℝ) + N) * dist z w ^ (α : ℝ) := by positivity
            push_cast at hrew ⊢; nlinarith
  choose δi δLi Ti hδi hδLi hinterp hhol using hchart
  by_cases hN0 : A.N = 0
  · exact ⟨1, 1, 1, one_pos, one_pos, fun _ _ _ _ i ↦ Fin.elim0 (hN0 ▸ i),
      fun _ _ _ i ↦ Fin.elim0 (hN0 ▸ i)⟩
  · let _ : Nonempty (Fin A.N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
    have hfinne : (Finset.univ : Finset (Fin A.N)).Nonempty := Finset.univ_nonempty
    let δ₀ : ℝ := Finset.univ.inf' hfinne δi
    let δ_Leb : ℝ := Finset.univ.inf' hfinne δLi
    let T : ℝ≥0 := Finset.univ.sup Ti
    refine ⟨δ₀, δ_Leb, T, (Finset.lt_inf'_iff hfinne).2 fun i _ ↦ hδi i,
      (Finset.lt_inf'_iff hfinne).2 fun i _ ↦ hδLi i,
      fun u ε hε hεle i y hy ↦ ?_, fun u N hN i y₀ hy₀ ↦ ?_⟩
    · have ⟨h1, h2⟩ := hinterp i u ε hε
        (hεle.trans (min_le_min_right 1 (Finset.inf'_le _ (Finset.mem_univ i)))) y hy
      have hTi : (Ti i : ℝ) ≤ T := NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i))
      have hnn : 0 ≤ c0Norm u / ε ^ 2 + (globalHessianSeminorm A α u : ℝ) * ε ^ (α : ℝ) := by
        positivity [c0Norm_nonneg u]
      exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
    · exact ((hhol i u N hN y₀ hy₀).mono (inter_subset_inter_left _
        (ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ i))))).mono_const
          (by gcongr; exact Finset.le_sup (Finset.mem_univ i))

end GlobalSchauder

/-! ### Frozen-Coefficient Schauder Bound and Main Global A Priori Estimate -/

section GlobalSchauderMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

private theorem thickening_closedBall_subset_ball {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (R : ℝ) : thickening R (closedBall x₀ R) ⊆ ball x₀ (2 * R) := fun y hy ↦ by
  obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.1 hy
  rw [mem_ball]; rw [mem_closedBall] at hz; linarith [dist_triangle y z x₀]

private theorem cthickening_closedBall_subset_closedBall {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) {R : ℝ} (hR : 0 < R) : cthickening R (closedBall x₀ R) ⊆ closedBall x₀ (2 * R) :=
  fun y hy ↦ mem_closedBall.2 <| le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.1
      (cthickening_subset_thickening' (by linarith : 0 < R + ε) (by linarith : R < R + ε)
        (closedBall x₀ R) hy)
    rw [mem_closedBall] at hz; linarith [dist_triangle y z x₀]

/-- Uniform ellipticity of a continuous positive-definite matrix field on a compact set. -/
private theorem exists_uniform_ellipticity_on_compact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_cont : ∀ k j, ContinuousOn (fun ξ ↦ a ξ k j) K)
    (ha_pos : ∀ ξ ∈ K, (a ξ).PosDef) :
    ∃ lam Lam : ℝ, 0 < lam ∧
      ∀ ξ ∈ K, (∀ v : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖v‖ ^ 2 ≤ (a ξ).toQuadraticForm' v) ∧
        (∀ v : EuclideanSpace ℝ (Fin (n + 1)), (a ξ).toQuadraticForm' v ≤ Lam * ‖v‖ ^ 2) := by
  let E' := EuclideanSpace ℝ (Fin (n + 1))
  let S : Set E' := Metric.sphere (0 : E') 1
  have hSc : IsCompact S := isCompact_sphere 0 1
  have hSne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, one_pos, fun _ h ↦ h.elim⟩
  let q : E' × E' → ℝ := fun p ↦ (a p.1).toQuadraticForm' p.2.ofLp
  have hq_cont : ContinuousOn q (K ×ˢ S) := by
    have hq_eq : q = fun p : E' × E' ↦ ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
        a p.1 k j * (p.2.ofLp k * p.2.ofLp j) := by
      funext p
      simp only [q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq_eq]
    refine continuousOn_finset_sum_aux (t := K ×ˢ S) fun k _ ↦
      continuousOn_finset_sum_aux (t := K ×ˢ S) fun j _ ↦
        ((ha_cont k j).comp continuousOn_fst (fun _ (hp : _ ∈ K ×ˢ S) ↦ hp.1)).mul
          (((EuclideanSpace.proj k).continuous.comp continuous_snd).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_snd)).continuousOn
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := (hK.prod hSc).exists_isMinOn (hKne.prod hSne) hq_cont
  obtain ⟨pmax, _, hpmax⟩ := (hK.prod hSc).exists_isMaxOn (hKne.prod hSne) hq_cont
  have hlam : 0 < q pmin := by
    have hne : pmin.2.ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖pmin.2‖ = 1 := by simpa [S] using hpmin_mem.2
      have hp0 : pmin.2 = 0 := by ext k; exact congrFun h0 k
      rw [hp0, norm_zero] at hnorm; norm_num at hnorm
    simpa [q, Matrix.toQuadraticForm'_apply, star_trivial] using
      (ha_pos pmin.1 hpmin_mem.1).dotProduct_mulVec_pos hne
  have hscale : ∀ (ξ : E') (v : E'), v ≠ 0 →
      (a ξ).toQuadraticForm' v.ofLp = ‖v‖ ^ 2 * q (ξ, ‖v‖⁻¹ • v) := fun ξ v hv ↦ by
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hmul : v.ofLp = ‖v‖ • (‖v‖⁻¹ • v).ofLp := by
      ext k; change v.ofLp k = ‖v‖ * (‖v‖⁻¹ * v.ofLp k); rw [mul_inv_cancel_left₀ hvn]
    conv_lhs => rw [hmul]
    rw [QuadraticMap.map_smul, smul_eq_mul, sq]
  refine ⟨q pmin, q pmax, hlam, fun ξ hξ ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · by_cases hv : v = 0
    · subst hv; simp [Matrix.toQuadraticForm'_apply]
    · have huS : ‖v‖⁻¹ • v ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      rw [hscale ξ v hv, mul_comm]
      exact mul_le_mul_of_nonneg_left (hpmin ⟨hξ, huS⟩) (sq_nonneg _)
  · by_cases hv : v = 0
    · subst hv; simp [Matrix.toQuadraticForm'_apply]
    · have huS : ‖v‖⁻¹ • v ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      rw [hscale ξ v hv, mul_comm (q pmax)]
      exact mul_le_mul_of_nonneg_left (hpmax ⟨hξ, huS⟩) (sq_nonneg _)

/-- Scale-invariant `L²` bound on `thickening R (closedBall ξ₀ R)` in `ℝ^{n+1}`. -/
private theorem rpow_mul_toReal_eLpNorm_thickening_le {n : ℕ} {α : ℝ≥0}
    (ξ₀ : EuclideanSpace ℝ (Fin (n + 1))) {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) [×2]→L[ℝ] ℝ}
    (hFm : AEStronglyMeasurable F (volume.restrict (thickening R (closedBall ξ₀ R))))
    (hF : ∀ ξ ∈ ball ξ₀ (2 * R), ‖F ξ‖ ≤ N) :
    R ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) *
      (eLpNorm F 2 (volume.restrict (thickening R (closedBall ξ₀ R)))).toReal ≤
      (2 ^ (((n : ℝ) + 1) / 2) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal ^ (1 / 2 : ℝ)) *
        R ^ (-(α : ℝ)) * N := by
  let E' := EuclideanSpace ℝ (Fin (n + 1))
  let B : Set E' := thickening R (closedBall ξ₀ R)
  have hvol_eq : volume (closedBall ξ₀ (2 * R)) =
      ENNReal.ofReal (2 * R) ^ (n + 1) * volume (ball (0 : E') 1) := by
    rw [Measure.addHaar_closedBall volume ξ₀ (by linarith), finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by linarith)]
  have hlp : eLpNorm F 2 (volume.restrict B) ≤
      ENNReal.ofReal N *
        (ENNReal.ofReal (2 * R) ^ (n + 1) * volume (ball (0 : E') 1)) ^ (1 / 2 : ℝ) := by
    have h1 : eLpNorm F 2 (volume.restrict B) ≤ ENNReal.ofReal N * (volume B) ^ (1 / 2 : ℝ) := by
      rw [mul_comm]
      simpa [Measure.restrict_apply_univ] using
        eLpNorm_le_of_ae_bound (μ := volume.restrict B) (p := 2) (f := F) (C := N) hFm
          (by filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with ξ hξ
              exact hF ξ (thickening_closedBall_subset_ball ξ₀ R hξ))
    refine h1.trans ?_
    rw [← hvol_eq]
    have hsub : B ⊆ closedBall ξ₀ (2 * R) :=
      (thickening_closedBall_subset_ball ξ₀ R).trans ball_subset_closedBall
    gcongr
  have hne : ENNReal.ofReal N *
      (ENNReal.ofReal (2 * R) ^ (n + 1) * volume (ball (0 : E') 1)) ^ (1 / 2 : ℝ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne))
  have htoReal : (eLpNorm F 2 (volume.restrict B)).toReal ≤
      N * ((2 * R) ^ (((n : ℝ) + 1) / 2) * (volume (ball (0 : E') 1)).toReal ^ (1 / 2 : ℝ)) := by
    refine (ENNReal.toReal_mono hne hlp).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN, ← ENNReal.toReal_rpow,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast (2 * R) (n + 1), ← Real.rpow_mul (by linarith)]
    push_cast; ring_nf
  calc R ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * (eLpNorm F 2 (volume.restrict B)).toReal
      ≤ R ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) *
          (N * ((2 * R) ^ (((n : ℝ) + 1) / 2) *
            (volume (ball (0 : E') 1)).toReal ^ (1 / 2 : ℝ))) := by gcongr
    _ = (2 ^ (((n : ℝ) + 1) / 2) * (volume (ball (0 : E') 1)).toReal ^ (1 / 2 : ℝ)) *
          (R ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * R ^ (((n : ℝ) + 1) / 2)) * N := by
        rw [Real.mul_rpow (by positivity) hR.le]; ring
    _ = _ := by
        rw [← Real.rpow_add hR,
          show -(((n : ℝ) + 1) / 2 + (α : ℝ)) + ((n : ℝ) + 1) / 2 = -(α : ℝ) by ring]

/-- **Per-chart frozen-coefficient Schauder inequality** in positive dimension `n + 1`. -/
private theorem exists_globalHessianSeminorm_le_of_pos_finrank
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) :
    ∃ (Rmax : ℝ) (C₁ C₂ : ℝ≥0), 0 < Rmax ∧
      ∀ (R : ℝ), 0 < R → R ≤ Rmax →
        ∃ C₃ : ℝ≥0, ∀ (u : ManifoldC2Alpha A α) (N : ℝ≥0),
          (∀ (j : Fin A.N) (z : E), z ∈ A.outerClosedBall j →
            ‖fderiv ℝ (u ∘ (A.chart j).symm) z‖ ≤ N ∧
            ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart j).symm) z‖ ≤ N) →
          (globalHessianSeminorm A α u : ℝ) ≤
            C₁ * ‖laplaceBeltramiCLM A α hα1.le u‖ +
              C₂ * R ^ (α : ℝ) * (globalHessianSeminorm A α u : ℝ) + C₃ * (N : ℝ) := by
  let E' := EuclideanSpace ℝ (Fin (n + 1))
  let eFin : Fin (n + 1) ≃ Fin (Module.finrank ℝ E) := finCongr hdim.symm
  let Φ : E' ≃L[ℝ] E :=
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.equiv
      ((Module.finBasis ℝ E).reindex eFin.symm) (Equiv.refl _)).toContinuousLinearEquiv
  have hΦ_single : ∀ k : Fin (n + 1), Φ (EuclideanSpace.single k 1) =
      Module.finBasis ℝ E (eFin k) := fun k ↦ by
    have h1 : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis k =
        EuclideanSpace.single k 1 := by simp [EuclideanSpace.basisFun_apply]
    rw [← h1]
    change ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.equiv
      ((Module.finBasis ℝ E).reindex eFin.symm) (Equiv.refl _))
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis k) = _
    rw [Module.Basis.equiv_apply]
    simp
  obtain ⟨_, δ_Leb, Ttr, _, hδL, _, hhol_tr⟩ :=
    exists_outerClosedBall_interp_and_holder A hα1.le
  obtain ⟨CS0, hCS0, hSchauder⟩ :=
    TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv
      (n := n) hα0 hα1
  have hchart : ∀ i : Fin A.N,
      ∃ (Rmi : ℝ) (C1i C2i : ℝ≥0), 0 < Rmi ∧
        ∀ (R : ℝ), 0 < R → R ≤ Rmi →
          ∃ C3i : ℝ≥0, ∀ (u : ManifoldC2Alpha A α) (N : ℝ≥0),
            (∀ (j : Fin A.N) (z : E), z ∈ A.outerClosedBall j →
              ‖fderiv ℝ (u ∘ (A.chart j).symm) z‖ ≤ N ∧
              ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart j).symm) z‖ ≤ N) →
            HolderOnWith (C1i * ‖laplaceBeltramiCLM A α hα1.le u‖₊ +
              (C2i * (R ^ (α : ℝ)).toNNReal) * globalHessianSeminorm A α u + C3i * N) α
              (iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm)) (A.innerClosedBall i) := by
    intro i
    let Ki : Set E' := Φ ⁻¹' A.innerClosedBall i
    let Ωi : Set E' := Φ ⁻¹' A.outerBall i
    let Kout : Set E' := Φ ⁻¹' A.outerClosedBall i
    let Utar : Set E' := Φ ⁻¹' (A.chart i).target
    have hKi_comp : IsCompact Ki := by
      dsimp only [Ki]; rw [← Φ.image_symm_eq_preimage]
      exact (isCompact_closedBall _ _).image Φ.symm.continuous
    have hKout_comp : IsCompact Kout := by
      dsimp only [Kout]; rw [← Φ.image_symm_eq_preimage]
      exact (isCompact_closedBall _ _).image Φ.symm.continuous
    have hΩi_open : IsOpen Ωi := isOpen_ball.preimage Φ.continuous
    have hKi_sub_Ωi : Ki ⊆ Ωi := preimage_mono (A.innerClosedBall_subset_outerBall i)
    obtain ⟨Rdist, hRdist, hcthick_sub⟩ :=
      hKi_comp.exists_cthickening_subset_open hΩi_open hKi_sub_Ωi
    let a : E' → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun ξ k j ↦
      laplaceCoeffA (E := E) (A.pt i) (Φ ξ) (eFin k) (eFin j)
    let b : E' → Fin (n + 1) → ℝ := fun ξ j ↦
      laplaceCoeffB (E := E) (A.pt i) (Φ ξ) (eFin j)
    have hKout_sub_Utar : Kout ⊆ Utar := preimage_mono (A.closedBall_two_subset_target i)
    have hpull_hol : ∀ {g : E → ℝ}, ContDiffOn ℝ 1 g (A.chart i).target →
        ∃ L : ℝ≥0, HolderOnWith L α (fun ξ ↦ g (Φ ξ)) Kout := fun hg ↦ by
      obtain ⟨L, hL⟩ := exists_holderOnWith_of_contDiffOn_closedBall
        (isOpen_extChartAt_target (A.pt i)) (by linarith [A.rad_pos i])
        (A.closedBall_two_subset_target i) hg hα1.le
      have hcomp := hL.comp ((Φ : E' →L[ℝ] E).lipschitzWith.holderWith.holderOnWith Kout)
        (mapsTo_preimage _ _)
      rw [mul_one] at hcomp
      exact ⟨_, hcomp⟩
    have ha_cd : ∀ k j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ k j) Utar := fun k j ↦
      ((contDiffOn_laplaceCoeffA (E := E) (A.pt i) (eFin k) (eFin j)).of_le
        (WithTop.coe_le_coe.2 le_top)).comp (Φ : E' →L[ℝ] E).contDiff.contDiffOn
        (mapsTo_preimage _ _)
    have hb_cd : ∀ j, ContDiffOn ℝ 1 (fun ξ ↦ b ξ j) Utar := fun j ↦
      ((contDiffOn_laplaceCoeffB (E := E) (A.pt i) (eFin j)).of_le
        (WithTop.coe_le_coe.2 le_top)).comp (Φ : E' →L[ℝ] E).contDiff.contDiffOn
        (mapsTo_preimage _ _)
    obtain ⟨lam, Lam, hlam, hell⟩ := exists_uniform_ellipticity_on_compact hKi_comp
      (fun k j ↦ (ha_cd k j).continuousOn.mono
        (hKi_sub_Ωi.trans ((preimage_mono ball_subset_closedBall).trans hKout_sub_Utar)))
      fun ξ hξ ↦ by
        have hpd : (Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
            ((A.chart i).symm (Φ ξ))).PosDef := by
          rw [Riemannian.Tensor.chartInvGramMatrix_def]
          exact (Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
            (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i hξ))).inv
        exact hpd.submatrix eFin.injective
    choose La hLa using fun k j ↦ hpull_hol
      ((contDiffOn_laplaceCoeffA (E := E) (A.pt i) (eFin k) (eFin j)).of_le
        (WithTop.coe_le_coe.2 le_top))
    let LaMax : ℝ≥0 := Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) ↦ La p.1 p.2
    choose Lb hLb using fun j ↦ hpull_hol
      ((contDiffOn_laplaceCoeffB (E := E) (A.pt i) (eFin j)).of_le (WithTop.coe_le_coe.2 le_top))
    let LbMax : ℝ≥0 := Finset.univ.sup Lb
    choose Mb hMb using fun j ↦
      hKout_comp.exists_bound_of_continuousOn ((hb_cd j).continuousOn.mono hKout_sub_Utar)
    let MbMax : ℝ≥0 := Finset.univ.sup fun j ↦ (Mb j).toNNReal
    obtain ⟨KΔ, hKΔ⟩ := ManifoldC0Alpha.exists_holderOnWith_outerClosedBall A hα1.le i
    let Rmi : ℝ := min (Rdist / 2) (min (δ_Leb / (4 * (‖(Φ : E' →L[ℝ] E)‖ + 1))) 1)
    let Φn : ℝ≥0 := ‖(Φ : E' →L[ℝ] E)‖₊
    let Φin : ℝ≥0 := ‖(Φ.symm : E →L[ℝ] E')‖₊
    let Ctrans : ℝ≥0 := Φin ^ 2 * Φin ^ (α : ℝ)
    let Csch : ℝ≥0 := (CS0 * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2)).toNNReal
    let n2 : ℝ≥0 := ((n + 1 : ℝ≥0) ^ 2)
    let Cvol : ℝ≥0 := (2 ^ (((n : ℝ) + 1) / 2) *
      (volume (ball (0 : E') 1)).toReal ^ (1 / 2 : ℝ)).toNNReal
    let lamInv : ℝ≥0 := lam⁻¹.toNNReal
    let C1i : ℝ≥0 := Ctrans * Csch * lamInv * (KΔ * Φn ^ (α : ℝ))
    let C2i : ℝ≥0 := Ctrans * Csch * lamInv *
      (n2 * (LaMax * (2 : ℝ≥0) ^ (α : ℝ)) * (Ttr * Φn ^ 2 * Φn ^ (α : ℝ)))
    refine ⟨Rmi, C1i, C2i, lt_min (half_pos hRdist) (lt_min (by positivity) one_pos),
      fun R hR hRle ↦ ?_⟩
    have hR_le_Rdist : 2 * R ≤ Rdist := by linarith [hRle.trans (min_le_left _ _)]
    have hR_le_δL : 2 * R * (‖(Φ : E' →L[ℝ] E)‖ + 1) ≤ δ_Leb / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (‖(Φ : E' →L[ℝ] E)‖ + 1))).1
        (hRle.trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    let Rnn : ℝ≥0 := ⟨R, hR.le⟩
    let C3_rhs : ℝ≥0 :=
      n2 * (LaMax * (2 * Rnn) ^ (α : ℝ) * (Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) + LaMax * Φn ^ 2) +
      ((n + 1 : ℝ≥0)) * (LbMax * Φn + MbMax * ((4 * Rnn) ^ (1 - (α : ℝ)) * Φn ^ 2))
    let C3i : ℝ≥0 := Ctrans *
      (Csch * (lamInv * C3_rhs + Rnn ^ (-(α : ℝ)) * Cvol * Φn ^ 2) +
        (2 * Φn ^ 2) * Rnn ^ (-(α : ℝ)))
    refine ⟨C3i, fun u N hN ↦ ?_⟩
    let v : E' → ℝ := (u ∘ (A.chart i).symm) ∘ Φ
    have hv_cd : ContDiffOn ℝ 2 v Ωi :=
      ((u.contDiffOn_chart i).comp (Φ : E' →L[ℝ] E).contDiff.contDiffOn
        (mapsTo_preimage _ _)).mono (preimage_mono (A.outerBall_subset_target i))
    have hN_in : ∀ (j : Fin A.N) (z : E), z ∈ A.innerClosedBall j →
        ‖fderiv ℝ (u ∘ (A.chart j).symm) z‖ ≤ N ∧
        ‖iteratedFDeriv ℝ 2 (u ∘ (A.chart j).symm) z‖ ≤ N := fun j z hz ↦
      hN j z (ball_subset_closedBall (A.innerClosedBall_subset_outerBall j hz))
    have hv_D1 : ∀ ξ ∈ Kout, ‖fderiv ℝ v ξ‖ ≤ (Φn * N : ℝ≥0) := fun ξ hξ ↦ by
      have hfd : fderiv ℝ v ξ =
          (fderiv ℝ (u ∘ (A.chart i).symm) (Φ ξ)).comp (Φ : E' →L[ℝ] E) :=
        ((((u.contDiffOn_chart i).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
          (A.closedBall_two_subset_target i hξ))).differentiableAt (by norm_num)).hasFDerivAt.comp
          ξ (Φ : E' →L[ℝ] E).hasFDerivAt).fderiv
      rw [hfd]
      calc ‖(fderiv ℝ (u ∘ (A.chart i).symm) (Φ ξ)).comp (Φ : E' →L[ℝ] E)‖
          ≤ ‖fderiv ℝ (u ∘ (A.chart i).symm) (Φ ξ)‖ * ‖(Φ : E' →L[ℝ] E)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (N : ℝ) * (Φn : ℝ) := by
            have h1 := (hN i (Φ ξ) hξ).1
            have h2 : ‖(Φ : E' →L[ℝ] E)‖ = (Φn : ℝ) := rfl
            rw [h2]; gcongr
        _ = ((Φn * N : ℝ≥0) : ℝ) := by push_cast; ring
    have hv_D2 : ∀ ξ ∈ Kout, ‖iteratedFDeriv ℝ 2 v ξ‖ ≤ (Φn ^ 2 * N : ℝ≥0) := fun ξ hξ ↦
      (Φ.norm_iteratedFDeriv_comp_right_le (u ∘ (A.chart i).symm) ξ 2).trans (by
        have h1 := (hN i (Φ ξ) hξ).2
        have h2 : ‖(Φ : E' →L[ℝ] E)‖ = (Φn : ℝ) := rfl
        rw [h2]; push_cast; gcongr)
    let Bball : ℝ≥0 := Csch * (lamInv *
      (KΔ * Φn ^ (α : ℝ) * ‖laplaceBeltramiCLM A α hα1.le u‖₊ +
       n2 * (LaMax * (2 * Rnn) ^ (α : ℝ)) * (Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) *
         globalHessianSeminorm A α u + C3_rhs * N) +
      Rnn ^ (-(α : ℝ)) * Cvol * Φn ^ 2 * N)
    have hlocal_ball :
        ∀ ξ₀ ∈ Ki, HolderOnWith Bball α (iteratedFDeriv ℝ 2 v) (closedBall ξ₀ R) := by
      intro ξ₀ hξ₀
      let S : Set E' := closedBall ξ₀ R
      let B : Set E' := thickening R S
      have hB_sub_2R : B ⊆ ball ξ₀ (2 * R) := thickening_closedBall_subset_ball ξ₀ R
      have h2Rc_sub_Ωi : closedBall ξ₀ (2 * R) ⊆ Ωi := fun ξ hξ ↦ hcthick_sub <|
        cthickening_mono hR_le_Rdist Ki <| mem_cthickening_iff.2 <| by
          refine (Metric.infEDist_le_edist_of_mem hξ₀).trans ?_
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (mem_closedBall.1 hξ)
      have hcthick_S : cthickening R S ⊆ Ωi :=
        (cthickening_closedBall_subset_closedBall ξ₀ hR).trans h2Rc_sub_Ωi
      have h2R_sub_Kout : ball ξ₀ (2 * R) ⊆ Kout :=
        ball_subset_closedBall.trans (h2Rc_sub_Ωi.trans (preimage_mono ball_subset_closedBall))
      have hB_sub_Kout : B ⊆ Kout := hB_sub_2R.trans h2R_sub_Kout
      have hD2v_hol_B : HolderOnWith
          ((Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) * (globalHessianSeminorm A α u + N)) α
          (iteratedFDeriv ℝ 2 v) B := by
        have htr := hhol_tr u N hN_in i (Φ ξ₀)
          (ball_subset_closedBall (A.innerClosedBall_subset_outerBall i hξ₀))
        have h1 := Φ.symm.holderOnWith_iteratedFDeriv_of_comp_right (i := 2) (s := B) (f := v)
          (C := Ttr * (globalHessianSeminorm A α u + N)) (r := α) (by
            have heq : v ∘ Φ.symm = u ∘ (A.chart i).symm := by funext y; simp [v]
            rw [heq]
            refine htr.mono fun y hy ↦ ⟨?_, ?_⟩
            · rw [mem_ball, dist_eq_norm, ← Φ.apply_symm_apply y, ← map_sub]
              have hlt : ‖Φ.symm y - ξ₀‖ < 2 * R := by
                simpa [mem_ball, dist_eq_norm] using hB_sub_2R hy
              have hle : ‖Φ (Φ.symm y - ξ₀)‖ ≤ ‖(Φ : E' →L[ℝ] E)‖ * ‖Φ.symm y - ξ₀‖ :=
                (Φ : E' →L[ℝ] E).le_opNorm (Φ.symm y - ξ₀)
              have hle2 : ‖(Φ : E' →L[ℝ] E)‖ * ‖Φ.symm y - ξ₀‖ ≤ ‖(Φ : E' →L[ℝ] E)‖ * (2 * R) :=
                mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
              have hbound : ‖(Φ : E' →L[ℝ] E)‖ * (2 * R) < δ_Leb := by nlinarith
              exact hle.trans_lt (hle2.trans_lt hbound)
            · have hmem : Φ (Φ.symm y) ∈ A.outerClosedBall i := hB_sub_Kout hy
              rwa [Φ.apply_symm_apply] at hmem)
        refine h1.mono_const (le_of_eq ?_)
        have hsymm : ‖(Φ.symm.symm : E' →L[ℝ] E)‖₊ = Φn := rfl
        rw [hsymm]; ring
      have hfroz_eq : ∀ ξ ∈ B,
          ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), a ξ₀ k j •
            fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
          laplaceBeltramiCLM A α hα1.le u ((A.chart i).symm (Φ ξ)) +
            ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), (a ξ₀ k j - a ξ k j) *
              fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) -
            ∑ j : Fin (n + 1), b ξ j * fderiv ℝ v ξ (EuclideanSpace.single j 1) := by
        intro ξ hξ
        have htar : Φ ξ ∈ (A.chart i).target := hKout_sub_Utar (hB_sub_Kout hξ)
        rw [laplaceBeltramiCLM_apply, laplaceBeltrami_comp_symm_eq (A.pt i) u.contMDiff_two htar]
        have hD1 : ∀ j : Fin (n + 1), fderiv ℝ v ξ (EuclideanSpace.single j 1) =
            fderiv ℝ (u ∘ (A.chart i).symm) (Φ ξ) (Module.finBasis ℝ E (eFin j)) := fun j ↦ by
          have hfd : fderiv ℝ v ξ =
              (fderiv ℝ (u ∘ (A.chart i).symm) (Φ ξ)).comp (Φ : E' →L[ℝ] E) :=
            ((((u.contDiffOn_chart i).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
              htar)).differentiableAt (by norm_num)).hasFDerivAt.comp
              ξ (Φ : E' →L[ℝ] E).hasFDerivAt).fderiv
          rw [hfd, ContinuousLinearMap.comp_apply]
          exact congr_arg _ (hΦ_single j)
        have hD2 : ∀ k j : Fin (n + 1),
            fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (Φ ξ)
                (Module.finBasis ℝ E (eFin k)) (Module.finBasis ℝ E (eFin j)) := fun k j ↦ by
          rw [Φ.fderiv_fderiv_comp_right_apply_apply, hΦ_single, hΦ_single]
        simp_rw [hD1, hD2, smul_eq_mul]
        rw [← eFin.sum_comp (fun k ↦ ∑ j : Fin (Module.finrank ℝ E),
            laplaceCoeffA (E := E) (A.pt i) (Φ ξ) k j *
              fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (Φ ξ)
                (Module.finBasis ℝ E k) (Module.finBasis ℝ E j)),
          ← eFin.sum_comp (fun j ↦ laplaceCoeffB (E := E) (A.pt i) (Φ ξ) j *
            fderiv ℝ (u ∘ (A.chart i).symm) (Φ ξ) (Module.finBasis ℝ E j))]
        simp_rw [← eFin.sum_comp (fun j ↦ laplaceCoeffA (E := E) (A.pt i) (Φ ξ) (eFin _) j *
          fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (Φ ξ)
            (Module.finBasis ℝ E (eFin _)) (Module.finBasis ℝ E j))]
        change _ = (∑ k, ∑ j, a ξ k j * _ + ∑ j, b ξ j * _) + _ - ∑ j, b ξ j * _
        rw [add_assoc, add_comm (∑ j, b ξ j * _), ← add_assoc, add_sub_cancel_right]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have htermΔ : HolderOnWith (KΔ * Φn ^ (α : ℝ) * ‖laplaceBeltramiCLM A α hα1.le u‖₊) α
          (fun ξ ↦ laplaceBeltramiCLM A α hα1.le u ((A.chart i).symm (Φ ξ))) B := by
        have h1 := (hKΔ (laplaceBeltramiCLM A α hα1.le u)).comp
          ((Φ : E' →L[ℝ] E).lipschitzWith.holderWith.holderOnWith Kout) (mapsTo_preimage _ _)
        rw [mul_one] at h1; exact (h1.mono hB_sub_Kout).mono_const (le_of_eq (by ring))
      have htermErr : HolderOnWith
          (n2 * (LaMax * (2 * Rnn) ^ (α : ℝ) *
            ((Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) * (globalHessianSeminorm A α u + N)) +
            LaMax * (Φn ^ 2 * N))) α
          (fun ξ ↦ ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), (a ξ₀ k j - a ξ k j) *
            fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) B := by
        have heach : ∀ k j : Fin (n + 1),
            HolderOnWith (LaMax * (2 * Rnn) ^ (α : ℝ) *
                ((Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) * (globalHessianSeminorm A α u + N)) +
                LaMax * (Φn ^ 2 * N)) α
              (fun ξ ↦ (a ξ₀ k j - a ξ k j) *
                fderiv ℝ (fderiv ℝ v) ξ
                  (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) B :=
          fun k j ↦ by
            have hLa_le : La k j ≤ LaMax := Finset.le_sup
              (f := fun p : Fin (n + 1) × Fin (n + 1) ↦ La p.1 p.2) (Finset.mem_univ (k, j))
            have ha_hol : HolderOnWith LaMax α (fun ξ ↦ a ξ₀ k j - a ξ k j) B :=
              HolderOnWith.of_dist_le fun ξ hξ ζ hζ ↦ by
                simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using
                  ((hLa k j).mono_const hLa_le).dist_le (hB_sub_Kout hξ) (hB_sub_Kout hζ)
            have ha_norm : ∀ ξ ∈ B,
                ‖a ξ₀ k j - a ξ k j‖ ≤ ((LaMax * (2 * Rnn) ^ (α : ℝ) : ℝ≥0) : ℝ) :=
              fun ξ hξ ↦ by
                have hd := ((hLa k j).mono_const hLa_le).dist_le
                  (ball_subset_closedBall (A.innerClosedBall_subset_outerBall i hξ₀))
                  (hB_sub_Kout hξ)
                have hdist : dist ξ₀ ξ ≤ ((2 * Rnn : ℝ≥0) : ℝ) := by
                  rw [dist_comm, NNReal.coe_mul, NNReal.coe_ofNat]
                  exact (mem_ball.1 (hB_sub_2R hξ)).le
                rw [Real.norm_eq_abs, ← Real.dist_eq, NNReal.coe_mul, NNReal.coe_rpow]
                exact hd.trans (by gcongr)
            have hh_hol : HolderOnWith
                ((Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) * (globalHessianSeminorm A α u + N)) α
                (fun ξ ↦ fderiv ℝ (fderiv ℝ v) ξ
                  (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) B := by
              have h1 := holderOnWith_clm_apply (holderOnWith_clm_apply
                ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two v).2 hD2v_hol_B)
                (EuclideanSpace.single k 1)) (EuclideanSpace.single j 1)
              have hsk : ‖EuclideanSpace.single k (1 : ℝ)‖₊ = 1 := by
                rw [EuclideanSpace.single, PiLp.nnNorm_single, nnNorm_one]
              have hsj : ‖EuclideanSpace.single j (1 : ℝ)‖₊ = 1 := by
                rw [EuclideanSpace.single, PiLp.nnNorm_single, nnNorm_one]
              simpa only [hsk, hsj, mul_one] using h1
            have hh_norm : ∀ ξ ∈ B,
                ‖fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)‖ ≤
                  ((Φn ^ 2 * N : ℝ≥0) : ℝ) :=
              fun ξ hξ ↦ (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by
                have hsk : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
                  rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
                have hsj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
                  rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
                rw [hsk, hsj, mul_one, mul_one,
                  ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
                  LinearIsometryEquiv.norm_map]
                exact hv_D2 ξ (hB_sub_Kout hξ))
            simpa only [ContinuousLinearMap.opNNNorm_mul, one_mul,
              ContinuousLinearMap.mul_apply', mul_comm (Φn ^ 2 * N) LaMax] using
              (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ ha_hol hh_hol ha_norm hh_norm
        refine (holderOnWith_sum fun k _ ↦ holderOnWith_sum fun j _ ↦ heach k j).mono_const ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n2]
        exact le_of_eq (by push_cast; ring)
      have htermDrift : HolderOnWith
          (((n + 1 : ℝ≥0)) * (LbMax * (Φn * N) +
            MbMax * ((4 * Rnn) ^ (1 - (α : ℝ)) * (Φn ^ 2 * N)))) α
          (fun ξ ↦ ∑ j : Fin (n + 1), b ξ j * fderiv ℝ v ξ (EuclideanSpace.single j 1)) B := by
        have hD1v_lip := lipschitzOnWith_of_contDiffOn_bound hΩi_open
          (ball_subset_closedBall.trans h2Rc_sub_Ωi) (convex_ball ξ₀ (2 * R))
          isOpen_ball.uniqueDiffOn (hv_cd.fderiv_of_isOpen hΩi_open (by norm_num)) fun ξ hξ ↦ by
            rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
              LinearIsometryEquiv.norm_map]
            exact hv_D2 ξ (h2R_sub_Kout hξ)
        have hD1v_hol : HolderOnWith ((4 * Rnn) ^ (1 - (α : ℝ)) * (Φn ^ 2 * N)) α
            (fderiv ℝ v) B :=
          holderOnWith_of_lipschitzOnWith_diam hα1.le (hD1v_lip.mono hB_sub_2R) fun ξ hξ ζ hζ ↦ by
            have h4 : ((4 * Rnn : ℝ≥0) : ℝ) = 4 * R := by
              rw [NNReal.coe_mul, NNReal.coe_ofNat]; rfl
            rw [h4]
            linarith [(mem_ball.1 (hB_sub_2R hξ)).le, (mem_ball.1 (hB_sub_2R hζ)).le,
              dist_triangle_right ξ ζ ξ₀]
        have heach : ∀ j : Fin (n + 1),
            HolderOnWith (LbMax * (Φn * N) + MbMax * ((4 * Rnn) ^ (1 - (α : ℝ)) * (Φn ^ 2 * N))) α
              (fun ξ ↦ b ξ j * fderiv ℝ v ξ (EuclideanSpace.single j 1)) B := fun j ↦ by
          have hb_hol : HolderOnWith LbMax α (fun ξ ↦ b ξ j) B :=
            ((hLb j).mono hB_sub_Kout).mono_const (Finset.le_sup (Finset.mem_univ j))
          have hb_norm : ∀ ξ ∈ B, ‖b ξ j‖ ≤ MbMax := fun ξ hξ ↦ by
            rw [Real.norm_eq_abs]
            exact ((hMb j ξ (hB_sub_Kout hξ)).trans (Real.le_coe_toNNReal _)).trans
              (NNReal.coe_le_coe.2
                (Finset.le_sup (f := fun j ↦ (Mb j).toNNReal) (Finset.mem_univ j)))
          have hdv_hol : HolderOnWith ((4 * Rnn) ^ (1 - (α : ℝ)) * (Φn ^ 2 * N)) α
              (fun ξ ↦ fderiv ℝ v ξ (EuclideanSpace.single j 1)) B := by
            have hsj : ‖EuclideanSpace.single j (1 : ℝ)‖₊ = 1 := by
              rw [EuclideanSpace.single, PiLp.nnNorm_single, nnNorm_one]
            simpa only [hsj, mul_one] using
              holderOnWith_clm_apply hD1v_hol (EuclideanSpace.single j 1)
          have hdv_norm : ∀ ξ ∈ B,
              ‖fderiv ℝ v ξ (EuclideanSpace.single j 1)‖ ≤ ((Φn * N : ℝ≥0) : ℝ) :=
            fun ξ hξ ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
              have hsj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
                rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
              rw [hsj, mul_one]; exact hv_D1 ξ (hB_sub_Kout hξ))
          simpa only [ContinuousLinearMap.opNNNorm_mul, one_mul,
            ContinuousLinearMap.mul_apply', add_comm, mul_comm (Φn * N) LbMax] using
            (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ hb_hol hdv_hol hb_norm hdv_norm
        refine (holderOnWith_sum fun j _ ↦ heach j).mono_const ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by push_cast; ring)
      have hfroz_hol : HolderOnWith
          (KΔ * Φn ^ (α : ℝ) * ‖laplaceBeltramiCLM A α hα1.le u‖₊ +
           n2 * (LaMax * (2 * Rnn) ^ (α : ℝ)) * (Ttr * Φn ^ 2 * Φn ^ (α : ℝ)) *
             globalHessianSeminorm A α u + C3_rhs * N) α
          (fun ξ ↦ ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), a ξ₀ k j •
            fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) B :=
        (holderOnWith_congr ((htermΔ.add htermErr).sub htermDrift)
          (fun ξ hξ ↦ (hfroz_eq ξ hξ).symm)).mono_const (le_of_eq (by simp only [C3_rhs]; ring))
      have hsch := hSchauder hlam (hell ξ₀ hξ₀).1 (hell ξ₀ hξ₀).2 hΩi_open hv_cd
        isBounded_closedBall hR hcthick_S hfroz_hol
      have hFm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 v) (volume.restrict B) :=
        ((hv_cd.continuousOn_iteratedFDerivWithin le_rfl hΩi_open.uniqueDiffOn).congr
          fun ξ hξ ↦ (iteratedFDerivWithin_of_isOpen _ hΩi_open hξ).symm).mono
          (hB_sub_2R.trans (ball_subset_closedBall.trans h2Rc_sub_Ωi))
          |>.aestronglyMeasurable isOpen_thickening.measurableSet
      have hlp_bd := rpow_mul_toReal_eLpNorm_thickening_le (α := α) ξ₀ hR
        (show (0 : ℝ) ≤ (Φn ^ 2 * N : ℝ≥0) from NNReal.coe_nonneg _) hFm
        (fun ξ hξ ↦ hv_D2 ξ (h2R_sub_Kout hξ))
      refine hsch.mono_const ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have hLam_pos : 0 < Lam := hlam.trans_le (by
        have h1 := ((hell ξ₀ hξ₀).1 (EuclideanSpace.single 0 1)).trans
          ((hell ξ₀ hξ₀).2 (EuclideanSpace.single 0 1))
        have hs0 : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
        simpa only [hs0, one_pow, mul_one] using h1)
      have hCS_eq : CS0 * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2) = (Csch : ℝ) :=
        (Real.coe_toNNReal _ (by positivity)).symm
      have hlam_eq : lam⁻¹ = (lamInv : ℝ) := (Real.coe_toNNReal _ (by positivity)).symm
      have hvol_eq : 2 ^ (((n : ℝ) + 1) / 2) *
          (volume (ball (0 : E') 1)).toReal ^ (1 / 2 : ℝ) = (Cvol : ℝ) :=
        (Real.coe_toNNReal _ (by positivity)).symm
      have hRnn : (Rnn : ℝ) = R := rfl
      rw [hCS_eq, div_eq_mul_inv, mul_comm _ lam⁻¹, hlam_eq]; rw [hvol_eq] at hlp_bd
      simp only [Bball]; push_cast at hlp_bd ⊢; rw [hRnn]
      nlinarith [NNReal.coe_nonneg Csch]
    have hKi_hol : HolderOnWith (Bball + (2 * (Φn ^ 2 * N)) * Rnn ^ (-(α : ℝ))) α
        (iteratedFDeriv ℝ 2 v) Ki :=
      HolderOnWith.of_dist_lt_of_dist_le (show (0 : ℝ≥0) < Rnn from hR)
        (fun ξ hξ ζ hζ hlt ↦ (hlocal_ball ξ hξ).dist_le (mem_closedBall_self hR.le)
          (by rw [mem_closedBall, dist_comm]; exact hlt.le))
        (fun ξ hξ ζ hζ ↦ by
          rw [dist_eq_norm]
          calc ‖iteratedFDeriv ℝ 2 v ξ - iteratedFDeriv ℝ 2 v ζ‖
              ≤ ‖iteratedFDeriv ℝ 2 v ξ‖ + ‖iteratedFDeriv ℝ 2 v ζ‖ := norm_sub_le _ _
            _ ≤ (Φn ^ 2 * N : ℝ≥0) + (Φn ^ 2 * N : ℝ≥0) := add_le_add
                (hv_D2 ξ (ball_subset_closedBall (A.innerClosedBall_subset_outerBall i hξ)))
                (hv_D2 ζ (ball_subset_closedBall (A.innerClosedBall_subset_outerBall i hζ)))
            _ = ((2 * (Φn ^ 2 * N) : ℝ≥0) : ℝ) := by push_cast; ring)
    refine (Φ.holderOnWith_iteratedFDeriv_of_comp_right hKi_hol).mono_const ?_
    have h2R : (2 * Rnn) ^ (α : ℝ) = (2 : ℝ≥0) ^ (α : ℝ) * (R ^ (α : ℝ)).toNNReal := by
      apply NNReal.eq
      have hRnn : (Rnn : ℝ) = R := rfl
      rw [NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow,
        Real.coe_toNNReal _ (Real.rpow_nonneg hR.le _), NNReal.coe_ofNat, hRnn,
        Real.mul_rpow (by positivity) hR.le]
    simp only [Bball, C1i, C2i, C3i, Ctrans, Φin]; rw [h2R]
    exact le_of_eq (by ring)
  choose Rmi C1i C2i hRmi hchart_est using hchart
  by_cases hN0 : A.N = 0
  · refine ⟨1, 1, 1, one_pos, fun _ _ _ ↦ ⟨1, fun u _ _ ↦ ?_⟩⟩
    have hH0 : globalHessianSeminorm A α u = 0 :=
      le_zero_iff.1 (Finset.sup_le fun i _ ↦ Fin.elim0 (hN0 ▸ i))
    rw [hH0]
    simp only [NNReal.coe_zero, NNReal.coe_one, one_mul, mul_zero, add_zero]
    positivity
  · let _ : Nonempty (Fin A.N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
    have hfinne : (Finset.univ : Finset (Fin A.N)).Nonempty := Finset.univ_nonempty
    let Rmax : ℝ := Finset.univ.inf' hfinne Rmi
    let C₁ : ℝ≥0 := Finset.univ.sup C1i
    let C₂ : ℝ≥0 := Finset.univ.sup C2i
    refine ⟨Rmax, C₁, C₂, (Finset.lt_inf'_iff hfinne).2 fun i _ ↦ hRmi i, fun R hR hRle ↦ ?_⟩
    choose C3i hC3i using fun i : Fin A.N ↦
      hchart_est i R hR (hRle.trans (Finset.inf'_le _ (Finset.mem_univ i)))
    let C₃ : ℝ≥0 := Finset.univ.sup C3i
    refine ⟨C₃, fun u N hN ↦ ?_⟩
    have hB : globalHessianSeminorm A α u ≤
        C₁ * ‖laplaceBeltramiCLM A α hα1.le u‖₊ +
        (C₂ * (R ^ (α : ℝ)).toNNReal) * globalHessianSeminorm A α u + C₃ * N :=
      globalHessianSeminorm_le_of_forall_holderOnWith A α u fun i ↦
        (hC3i i u N hN).mono_const (by
          have := Finset.le_sup (f := C1i) (Finset.mem_univ i)
          have := Finset.le_sup (f := C2i) (Finset.mem_univ i)
          have := Finset.le_sup (f := C3i) (Finset.mem_univ i)
          gcongr)
    have hB_real := NNReal.coe_le_coe.2 hB
    push_cast at hB_real
    rwa [Real.coe_toNNReal _ (Real.rpow_nonneg hR.le _)] at hB_real

/-- **Global Interior Schauder A Priori Estimate on a Compact Riemannian Manifold.**
For `0 < α < 1`, there exists `C > 0` (independent of `u`) such that for every
`u : ManifoldC2Alpha A α`, `‖u‖ ≤ C * (‖Δ_g u‖_{C^{0,α}(M)} + c0Norm u)`. -/
theorem exists_global_schauder_estimate (A : PrecompactAtlas E M) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ManifoldC2Alpha A α,
      ‖u‖ ≤ C * (‖laplaceBeltramiCLM A α hα1.le u‖ + c0Norm u) := by
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have _ : Subsingleton E := Module.finrank_zero_iff.1 hdim0
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [one_mul]
    refine (ManifoldC2Alpha.norm_le_iff (by positivity [c0Norm_nonneg u])).2 fun i ↦ ⟨?_, ?_, ?_⟩
    · exact (BoundedContinuousFunction.norm_le (by positivity [c0Norm_nonneg u])).2 fun y ↦ by
        rw [ManifoldC2Alpha.chartVal_apply, Real.norm_eq_abs]
        exact (abs_apply_le_c0Norm_c2 u _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · have hz : u.chartFDeriv i = 0 := by ext y v; rw [Subsingleton.elim v 0]; simp
      rw [hz, norm_zero]; positivity [c0Norm_nonneg u]
    · have hz : u.chartSecondFDeriv i = 0 :=
        HolderSpace.ext fun _ ↦ by ext v w; rw [Subsingleton.elim v 0]; simp
      rw [hz, norm_zero]; positivity [c0Norm_nonneg u]
  · obtain ⟨n, hdim⟩ := Nat.exists_eq_succ_of_ne_zero hdim0
    obtain ⟨δ₀, _, T, hδ₀, _, hinterp, _⟩ := exists_outerClosedBall_interp_and_holder A hα1.le
    obtain ⟨Rmax, C₁, C₂, hRmax, hSchauder⟩ :=
      exists_globalHessianSeminorm_le_of_pos_finrank A hα0 hα1 hdim
    obtain ⟨R₀, hR₀_pos, _, hR₀_small⟩ :=
      Real.exists_pos_le_one_mul_rpow_le (C₂ : ℝ) (show (0 : ℝ) < α from hα0)
        (by norm_num : (0 : ℝ) < 1 / 4)
    let R : ℝ := min R₀ Rmax
    have hR_pos : 0 < R := lt_min hR₀_pos hRmax
    have hC2R : (C₂ : ℝ) * R ^ (α : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR_pos.le (min_le_left _ _) α.coe_nonneg)
        C₂.coe_nonneg).trans hR₀_small
    obtain ⟨C₃, hC₃⟩ := hSchauder R hR_pos (min_le_right _ _)
    obtain ⟨ε₀, hε₀_pos, _, hε₀_small⟩ :=
      Real.exists_pos_le_one_mul_rpow_le ((C₃ : ℝ) * (T : ℝ)) (show (0 : ℝ) < α from hα0)
        (by norm_num : (0 : ℝ) < 1 / 4)
    let ε : ℝ := min ε₀ (min δ₀ 1)
    have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min hδ₀ one_pos)
    have hε_le : ε ≤ min δ₀ 1 := min_le_right _ _
    have hC3Tε : (C₃ : ℝ) * (T : ℝ) * ε ^ (α : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε_pos.le (min_le_left _ _) α.coe_nonneg)
        (by positivity)).trans hε₀_small
    let CH : ℝ := max (2 * (C₁ : ℝ)) (2 * ((C₃ : ℝ) * (T : ℝ) / ε ^ 2)) + 1
    let Cfinal : ℝ := max 1 ((T : ℝ) / ε ^ 2 + ((T : ℝ) * ε ^ (α : ℝ) + 1) * CH) + 1
    refine ⟨Cfinal, by positivity, fun u ↦ ?_⟩
    set L : ℝ := ‖laplaceBeltramiCLM A α hα1.le u‖
    set M₀ : ℝ := c0Norm u
    set H : ℝ := (globalHessianSeminorm A α u : ℝ)
    have hL0 : 0 ≤ L := norm_nonneg _
    have hM0 : 0 ≤ M₀ := c0Norm_nonneg u
    have hH0 : 0 ≤ H := NNReal.coe_nonneg _
    set Nreal : ℝ := (T : ℝ) * (M₀ / ε ^ 2 + H * ε ^ (α : ℝ))
    have hNreal0 : 0 ≤ Nreal := by positivity
    let N : ℝ≥0 := Nreal.toNNReal
    have hNcoe : (N : ℝ) = Nreal := Real.coe_toNNReal Nreal hNreal0
    have hH_ineq : H ≤ (C₁ : ℝ) * L + (C₂ : ℝ) * R ^ (α : ℝ) * H + (C₃ : ℝ) * Nreal := by
      simpa only [L, H, hNcoe] using hC₃ u N fun j z hz ↦ by
        rw [hNcoe]; exact hinterp u ε hε_pos hε_le j z hz
    have hH_abs : H ≤ 2 * (C₁ : ℝ) * L + 2 * ((C₃ : ℝ) * (T : ℝ) / ε ^ 2) * M₀ := by
      have h1 : (C₂ : ℝ) * R ^ (α : ℝ) * H ≤ (1 / 4) * H := mul_le_mul_of_nonneg_right hC2R hH0
      have h2 : (C₃ : ℝ) * Nreal =
          ((C₃ : ℝ) * (T : ℝ) / ε ^ 2) * M₀ + ((C₃ : ℝ) * (T : ℝ) * ε ^ (α : ℝ)) * H := by
        simp only [Nreal]; ring
      have h3 : ((C₃ : ℝ) * (T : ℝ) * ε ^ (α : ℝ)) * H ≤ (1 / 4) * H :=
        mul_le_mul_of_nonneg_right hC3Tε hH0
      linarith
    have hH_le : H ≤ CH * (L + M₀) := by
      have h1 : 2 * (C₁ : ℝ) ≤ CH := (le_max_left _ _).trans (by linarith)
      have h2 : 2 * ((C₃ : ℝ) * (T : ℝ) / ε ^ 2) ≤ CH := (le_max_right _ _).trans (by linarith)
      nlinarith
    have hN_le : Nreal ≤ ((T : ℝ) / ε ^ 2 + (T : ℝ) * ε ^ (α : ℝ) * CH) * (L + M₀) := by
      have h1 : (T : ℝ) * (M₀ / ε ^ 2) = ((T : ℝ) / ε ^ 2) * M₀ := by ring
      have h2 : ((T : ℝ) / ε ^ 2) * M₀ ≤ ((T : ℝ) / ε ^ 2) * (L + M₀) := by
        have : 0 ≤ (T : ℝ) / ε ^ 2 := by positivity
        nlinarith
      have h3 : (T : ℝ) * (H * ε ^ (α : ℝ)) ≤ (T : ℝ) * ε ^ (α : ℝ) * (CH * (L + M₀)) := by
        have : 0 ≤ (T : ℝ) * ε ^ (α : ℝ) := by positivity
        nlinarith
      simp only [Nreal]; nlinarith
    have hNH_le : Nreal + H ≤ Cfinal * (L + M₀) := by
      have hle : (T : ℝ) / ε ^ 2 + ((T : ℝ) * ε ^ (α : ℝ) + 1) * CH ≤ Cfinal :=
        (le_max_right 1 _).trans (by linarith)
      nlinarith
    refine (ManifoldC2Alpha.norm_le_iff (by positivity)).2 fun i ↦ ⟨?_, ?_, ?_⟩
    · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun y ↦ by
        rw [ManifoldC2Alpha.chartVal_apply, Real.norm_eq_abs]
        have h1 : |u ((A.chart i).symm y)| ≤ M₀ := abs_apply_le_c0Norm_c2 u _
        have hC1 : 1 ≤ Cfinal := (le_max_left 1 _).trans (by linarith)
        nlinarith
    · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun y ↦ by
        rw [ManifoldC2Alpha.chartFDeriv_apply]
        have h1 := (hinterp u ε hε_pos hε_le i y (ball_subset_closedBall
          (A.innerClosedBall_subset_outerBall i y.2))).1
        linarith
    · rw [HolderSpace.norm_def]
      have hsup : ‖(u.chartSecondFDeriv i).toBoundedContinuousFunction‖ ≤ Nreal :=
        (BoundedContinuousFunction.norm_le hNreal0).2 fun y ↦ by
          rw [HolderSpace.toBoundedContinuousFunction_apply,
            ManifoldC2Alpha.chartSecondFDeriv_apply,
            ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
            LinearIsometryEquiv.norm_map]
          exact (hinterp u ε hε_pos hε_le i y (ball_subset_closedBall
            (A.innerClosedBall_subset_outerBall i y.2))).2
      have hfn_eq : (u.chartSecondFDeriv i).toBoundedContinuousFunction.toFun =
          (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → (E →L[ℝ] E →L[ℝ] ℝ)) :=
        funext fun y ↦ HolderSpace.toBoundedContinuousFunction_apply _ y
      have hsem : (nnHolderNorm α (u.chartSecondFDeriv i).toBoundedContinuousFunction : ℝ) ≤ H := by
        have h1 : nnHolderNorm α (u.chartSecondFDeriv i).toBoundedContinuousFunction =
            nnHolderNorm α
              (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → (E →L[ℝ] E →L[ℝ] ℝ)) :=
          congr_arg (nnHolderNorm α) hfn_eq
        rw [h1]
        exact NNReal.coe_le_coe.2 (nnHolderNorm_chartSecondFDeriv_le_globalHessianSeminorm A α u i)
      linarith

/-- Global Schauder estimate with `toC0Alpha` on the right-hand side (Peetre-lemma form). -/
theorem exists_global_schauder_estimate_toC0Alpha (A : PrecompactAtlas E M) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ManifoldC2Alpha A α,
      ‖u‖ ≤ C * (‖laplaceBeltramiCLM A α hα1.le u‖ +
        ‖ManifoldC2Alpha.toC0Alpha A α hα1.le u‖) := by
  obtain ⟨C, hC, hEst⟩ := exists_global_schauder_estimate A hα0 hα1
  refine ⟨C, hC, fun u ↦ (hEst u).trans ?_⟩
  have hc0 : c0Norm u ≤ ‖ManifoldC2Alpha.toC0Alpha A α hα1.le u‖ := by
    have heq : (u : M → ℝ) = (ManifoldC2Alpha.toC0Alpha A α hα1.le u : M → ℝ) :=
      funext fun x ↦ (ManifoldC2Alpha.toC0Alpha_apply A α hα1.le u x).symm
    rw [heq]; exact (ManifoldC2Alpha.toC0Alpha A α hα1.le u).c0Norm_le_norm
  gcongr

/-- Global Schauder estimate specialized to smooth functions `u ∈ C^∞(M, ℝ)`. -/
theorem exists_global_schauder_estimate_ofSmooth (A : PrecompactAtlas E M) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ‖ManifoldC2Alpha.ofSmooth A α hα1.le u‖ ≤
        C * (‖laplaceBeltramiCLM A α hα1.le (ManifoldC2Alpha.ofSmooth A α hα1.le u)‖ +
          c0Norm u) := by
  obtain ⟨C, hC, hEst⟩ := exists_global_schauder_estimate A hα0 hα1
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hc0 : c0Norm (ManifoldC2Alpha.ofSmooth A α hα1.le u : M → ℝ) = c0Norm u := by
    congr 1; funext x; exact ManifoldC2Alpha.ofSmooth_apply A α hα1.le u x
  simpa only [hc0] using hEst (ManifoldC2Alpha.ofSmooth A α hα1.le u)

/-- Uniform `C^{2,α}(M)` a priori bound from uniform `C^0` and `C^{0,α}(Δ_g u)` bounds. -/
theorem exists_c2Alpha_bound_of_laplace_c0_bound (A : PrecompactAtlas E M) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) (B₀ B₁ : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ManifoldC2Alpha A α,
      c0Norm u ≤ B₀ → ‖laplaceBeltramiCLM A α hα1.le u‖ ≤ B₁ → ‖u‖ ≤ C₂ := by
  obtain ⟨C, hC, hEst⟩ := exists_global_schauder_estimate A hα0 hα1
  refine ⟨C * (max B₁ 0 + max B₀ 0) + 1, by positivity, fun u h0 h1 ↦ ?_⟩
  have hle := hEst u
  have h0' : c0Norm u ≤ max B₀ 0 := h0.trans (le_max_left _ _)
  have h1' : ‖laplaceBeltramiCLM A α hα1.le u‖ ≤ max B₁ 0 := h1.trans (le_max_left _ _)
  nlinarith

end GlobalSchauderMain

end BandoMabuchi
end TauCeti
