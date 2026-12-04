/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.AubinEnergy
public import TauCeti.Geometry.Diffeomorphism.Topology

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Compactness of Biholomorphisms and Continuity of Aubin's `J`-Functional

Under standard Lean axioms, compactness and continuity engine for the Bando–Mabuchi continuity
method:
1. Multivariate Cauchy estimates and Weierstrass `C^∞` convergence of holomorphic maps.
2. Riemannian bi-Lipschitz bounds and Arzelà–Ascoli sequential compactness in
   `TauCeti.DiffeomorphWeakWhitney` (`exists_subseq_tendsto_of_metric_bounds`,
   `exists_subseq_mem_identityComponent_of_metric_bounds`).
3. Continuity of Aubin's `J`-functional along `DiffeomorphWeakWhitney`-convergent sequences
   (`tendsto_archimedeanAubinJ_neg_logVolumeRatio_of_tendsto_diffeomorph`).
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Real UniformConvergence
  TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 0: General Uniform-Convergence Helpers -/

section UniformHelpers

private theorem tendstoUniformlyOn_biUnion_aux {ι X Y : Type*} [UniformSpace Y]
    {F : ℕ → X → Y} {f : X → Y} {s : ι → Set X} (t : Finset ι)
    (hs : ∀ i ∈ t, TendstoUniformlyOn F f atTop (s i)) :
    TendstoUniformlyOn F f atTop (⋃ i ∈ t, s i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [tendstoUniformlyOn_empty]
  | @insert a t _ ih =>
    rw [Finset.set_biUnion_insert]; intro u hu
    filter_upwards [hs a (Finset.mem_insert_self a t) u hu,
      ih (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)) u hu] with k hka hkt x hx
    exact hx.elim (hka x) (hkt x)

private theorem tendstoUniformlyOn_const_aux {X Y : Type*} [MetricSpace Y]
    (f : X → Y) (s : Set X) : TendstoUniformlyOn (fun _ : ℕ ↦ f) f atTop s :=
  Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private theorem tendstoUniformlyOn_comp_continuousOn {X Y Z : Type*}
    [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    {K : Set X} {V : Set Y} {w : ℕ → X → Y} {w₀ : X → Y} {Φ : Y → Z}
    (hK : IsCompact K) (hV : IsOpen V) (hw₀_cont : ContinuousOn w₀ K) (hw₀_V : MapsTo w₀ K V)
    (hw_unif : TendstoUniformlyOn w w₀ atTop K) (hΦ : ContinuousOn Φ V) :
    TendstoUniformlyOn (fun k x ↦ Φ (w k x)) (fun x ↦ Φ (w₀ x)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hw_unif ⊢; intro ε hε
  by_cases hKne : K.Nonempty
  · have hrad : ∀ y ∈ w₀ '' K, ∃ r : ℝ, 0 < r ∧ ball y (2 * r) ⊆ V ∧
        ∀ y' ∈ ball y (2 * r), dist (Φ y) (Φ y') < ε / 2 := fun y hy ↦ by
      have hyV : y ∈ V := (image_subset_iff.2 hw₀_V) hy
      obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.1 hV y hyV
      obtain ⟨r₂, hr₂, hcont₂⟩ := Metric.continuousAt_iff.1
        (hΦ.continuousAt (hV.mem_nhds hyV)) (ε / 2) (by positivity)
      let r : ℝ := min r₁ r₂ / 2
      have hsub : ball y (2 * r) ⊆ V :=
        (ball_subset_ball (by dsimp only [r]; linarith [min_le_left r₁ r₂])).trans hsub₁
      refine ⟨r, by positivity, hsub, fun y' hy' ↦ ?_⟩
      rw [dist_comm]
      exact hcont₂ (lt_of_lt_of_le (mem_ball.1 hy')
        (by dsimp only [r]; linarith [min_le_right r₁ r₂]))
    choose rad hrad_pos hrad_V hrad_osc using fun y : w₀ '' K ↦ hrad y.1 y.2
    obtain ⟨t, ht⟩ := (hK.image_of_continuousOn hw₀_cont).elim_finite_subcover
      (fun y : w₀ '' K ↦ ball y.1 (rad y)) (fun _ ↦ isOpen_ball)
      fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
    have ht_ne : t.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem w₀ hx₀)); exact ⟨y, hy⟩
    let η : ℝ := t.inf' ht_ne rad
    have hη : 0 < η := (Finset.lt_inf'_iff ht_ne).2 fun y _ ↦ hrad_pos y
    filter_upwards [hw_unif η hη] with k hk x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem w₀ hx))
    have hη_le : η ≤ rad y := Finset.inf'_le rad hyt
    have hx_in : w₀ x ∈ ball y.1 (2 * rad y) := ball_subset_ball (by linarith [hrad_pos y]) hxy
    have hkx_in : w k x ∈ ball y.1 (2 * rad y) := by
      rw [mem_ball] at hxy ⊢
      calc dist (w k x) y.1 ≤ dist (w k x) (w₀ x) + dist (w₀ x) y.1 := dist_triangle _ _ _
        _ < η + rad y := by rw [dist_comm (w k x)]; exact add_lt_add (hk x hx) hxy
        _ ≤ 2 * rad y := by linarith
    calc dist (Φ (w₀ x)) (Φ (w k x))
        ≤ dist (Φ (w₀ x)) (Φ y.1) + dist (Φ y.1) (Φ (w k x)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm (Φ (w₀ x))]; exact add_lt_add (hrad_osc y _ hx_in) (hrad_osc y _ hkx_in)
      _ = ε := add_halves ε
  · rw [not_nonempty_iff_eq_empty] at hKne
    exact Eventually.of_forall fun _ _ hx ↦ False.elim (by rwa [hKne] at hx)

private theorem tendstoUniformlyOn_prodMk {X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {K : Set X} {u : ℕ → X → Y} {u₀ : X → Y} {v : ℕ → X → Z} {v₀ : X → Z}
    (hu : TendstoUniformlyOn u u₀ atTop K) (hv : TendstoUniformlyOn v v₀ atTop K) :
    TendstoUniformlyOn (fun k x ↦ (u k x, v k x)) (fun x ↦ (u₀ x, v₀ x)) atTop K :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε,
      Metric.tendstoUniformlyOn_iff.1 hv ε hε] with k hku hkv x hx
    exact max_lt (hku x hx) (hkv x hx)

private theorem tendstoUniformlyOn_comp_tendsto {α β γ ι : Type*} [UniformSpace β]
    {F : γ → α → β} {f : α → β} {s : Set α} {l : Filter γ} {l' : Filter ι} {φ : ι → γ}
    (hF : TendstoUniformlyOn F f l s) (hφ : Tendsto φ l' l) :
    TendstoUniformlyOn (fun i ↦ F (φ i)) f l' s := fun u hu ↦ hφ.eventually (hF u hu)

private theorem tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end UniformHelpers

/-! ### Part 1: Multivariate Cauchy Estimates and Weierstrass `C^∞` Convergence -/

section HolomorphicWeierstrass

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem holomorphic_norm_fderiv_le_exists_const {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set E} {G : E → F} {z : E} {r M : ℝ},
        IsOpen U → DifferentiableOn ℂ G U → 0 < r → 0 ≤ M →
        closedBall z r ⊆ U → (∀ w ∈ closedBall z r, ‖G w‖ ≤ M) →
        ‖fderiv ℂ G z‖ ≤ C * M / r := by
  set n : ℕ := Module.finrank ℂ E
  by_cases hn0 : n = 0
  · let _ : Subsingleton E := Module.finrank_zero_iff.1 hn0
    refine ⟨0, le_rfl, fun {U G z r M} _ _ _ _ _ _ ↦ ?_⟩
    have h0 : fderiv ℂ G z = 0 := by ext v; rw [Subsingleton.elim v 0]; simp
    rw [h0, norm_zero, zero_mul, zero_div]
  · let b : Module.Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E rfl
    let L : E ≃L[ℂ] (Fin n → ℂ) := b.equivFun.toContinuousLinearEquiv
    refine ⟨‖(L : E →L[ℂ] (Fin n → ℂ))‖ * ∑ j : Fin n, ‖b j‖,
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ?_⟩
    intro U G z r M hU hG hr hM hsub hbound
    have hGz : HasFDerivAt G (fderiv ℂ G z) z :=
      ((hG z (hsub (mem_closedBall_self hr.le))).differentiableAt
        (hU.mem_nhds (hsub (mem_closedBall_self hr.le)))).hasFDerivAt
    have hdir (j : Fin n) : ‖fderiv ℂ G z (b j)‖ ≤ ‖b j‖ * M / r := by
      have hbj_pos : 0 < ‖b j‖ := norm_pos_iff.2 (b.ne_zero j)
      let rj : ℝ := r / ‖b j‖
      have hrj : 0 < rj := div_pos hr hbj_pos
      let γ : ℂ → E := fun ζ ↦ z + ζ • b j
      have hUj : IsOpen (γ ⁻¹' U) :=
        hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hsub_j : closedBall (0 : ℂ) rj ⊆ γ ⁻¹' U := fun ζ hζ ↦ hsub <| by
        rw [mem_closedBall, dist_eq_norm]
        have hζ' : ‖ζ‖ ≤ r / ‖b j‖ := mem_closedBall_zero_iff.1 hζ
        have hnorm : ‖γ ζ - z‖ = ‖ζ‖ * ‖b j‖ := by simp [γ, norm_smul]
        rw [hnorm]
        exact (mul_le_mul_of_nonneg_right hζ' hbj_pos.le).trans_eq (div_mul_cancel₀ r hbj_pos.ne')
      have hgj_diff : DifferentiableOn ℂ (G ∘ γ) (γ ⁻¹' U) :=
        hG.comp ((differentiable_const z).add (differentiable_id.smul_const (b j))).differentiableOn
          (mapsTo_preimage _ _)
      have hderiv_eq : deriv (G ∘ γ) 0 = fderiv ℂ G z (b j) := by
        have hγ0 : HasDerivAt γ (b j) 0 := by
          simpa only [γ, id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℂ)).smul_const (b j)).const_add z
        exact ((by simpa [γ] using hGz : HasFDerivAt G (fderiv ℂ G z) (γ 0)).comp_hasDerivAt 0
          hγ0).deriv
      have hsphere : ∀ ζ ∈ sphere (0 : ℂ) rj, ‖(G ∘ γ) ζ‖ ≤ M := fun ζ hζ ↦ hbound _ <| by
        rw [mem_closedBall, dist_eq_norm]
        have hζ' : ‖ζ‖ = r / ‖b j‖ := by simpa only [mem_sphere_zero_iff_norm] using hζ
        have hnorm : ‖γ ζ - z‖ = ‖ζ‖ * ‖b j‖ := by simp [γ, norm_smul]
        rw [hnorm, hζ', div_mul_cancel₀ r hbj_pos.ne']
      rw [← hderiv_eq, ← Complex.cderiv_eq_deriv hUj hgj_diff hrj hsub_j]
      calc ‖Complex.cderiv rj (G ∘ γ) 0‖ ≤ M / rj := Complex.norm_cderiv_le hrj hsphere
        _ = ‖b j‖ * M / r := by dsimp only [rj]; field_simp [hbj_pos.ne', hr.ne']
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hcoord (j : Fin n) : ‖b.repr v j‖ ≤ ‖(L : E →L[ℂ] (Fin n → ℂ))‖ * ‖v‖ :=
      (norm_le_pi_norm (L v) j).trans ((L : E →L[ℂ] (Fin n → ℂ)).le_opNorm v)
    have hlin_sum : fderiv ℂ G z v = ∑ j : Fin n, (b.repr v j) • fderiv ℂ G z (b j) := by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    calc ‖fderiv ℂ G z v‖
        = ‖∑ j : Fin n, (b.repr v j) • fderiv ℂ G z (b j)‖ := congrArg norm hlin_sum
      _ ≤ ∑ j : Fin n, ‖b.repr v j‖ * ‖fderiv ℂ G z (b j)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _)
      _ ≤ ∑ j : Fin n, (‖(L : E →L[ℂ] (Fin n → ℂ))‖ * ‖v‖) * (‖b j‖ * M / r) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hcoord j) (hdir j) (norm_nonneg _) (by positivity)
      _ = (‖(L : E →L[ℂ] (Fin n → ℂ))‖ * ∑ j : Fin n, ‖b j‖) * M / r * ‖v‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]; ring

private theorem holomorphic_fderiv_tendstoLocallyUniformlyOn {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {U : Set E} {G : ℕ → E → F} {Glim : E → F}
    (hU : IsOpen U) (hG_diff : ∀ k, DifferentiableOn ℂ (G k) U)
    (hG_lim : TendstoLocallyUniformlyOn G Glim atTop U) :
    DifferentiableOn ℂ Glim U ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv ℂ (G k)) (fderiv ℂ Glim) atTop U := by
  obtain ⟨C, hC_nn, hC_bound⟩ := holomorphic_norm_fderiv_le_exists_const (E := E) (F := F)
  have hlocal : ∀ x₀ ∈ U, ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ U ∧
      (∀ z ∈ ball x₀ r, DifferentiableAt ℂ Glim z) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℂ (G k)) (fderiv ℂ Glim) atTop (ball x₀ r) := by
    intro x₀ hx₀
    obtain ⟨ρ, hρ, hsubρ⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    set r : ℝ := ρ / 3
    have hr : 0 < r := by positivity
    have hcb2 : closedBall x₀ (2 * r) ⊆ U :=
      (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hsubρ
    have hunif2 : TendstoUniformlyOn G Glim atTop (closedBall x₀ (2 * r)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hG_lim (closedBall x₀ (2 * r)) hcb2
        (isCompact_closedBall x₀ (2 * r))
    have hcauchy_fd : UniformCauchySeqOn (fun k ↦ fderiv ℂ (G k)) atTop (ball x₀ r) := by
      have hcauchy2 := Metric.uniformCauchySeqOn_iff.1 hunif2.uniformCauchySeqOn
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      let δ : ℝ := ε * r / (C + 1)
      have hδ : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := hcauchy2 δ hδ
      refine ⟨N, fun k hk l hl z hz ↦ ?_⟩
      have hcb_z : closedBall z r ⊆ closedBall x₀ (2 * r) := fun w hw ↦ by
        rw [mem_closedBall, dist_eq_norm] at hw ⊢
        have hz' : ‖z - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
        calc ‖w - x₀‖ ≤ ‖w - z‖ + ‖z - x₀‖ := norm_sub_le_norm_sub_add_norm_sub w z x₀
          _ ≤ r + r := add_le_add hw hz'.le
          _ = 2 * r := by ring
      have hzU : z ∈ U := hcb2 (hcb_z (mem_closedBall_self hr.le))
      have hfd_sub : fderiv ℂ (G k) z - fderiv ℂ (G l) z = fderiv ℂ (G k - G l) z :=
        (fderiv_sub ((hG_diff k z hzU).differentiableAt (hU.mem_nhds hzU))
          ((hG_diff l z hzU).differentiableAt (hU.mem_nhds hzU))).symm
      rw [dist_eq_norm, hfd_sub]
      calc ‖fderiv ℂ (G k - G l) z‖ ≤ C * δ / r :=
            hC_bound hU ((hG_diff k).sub (hG_diff l)) hr hδ.le (hcb_z.trans hcb2)
              fun w hw ↦ by
                simpa only [Pi.sub_apply, dist_eq_norm] using (hN k hk l hl w (hcb_z hw)).le
        _ = C / (C + 1) * ε := by dsimp only [δ]; field_simp [hr.ne']
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).2 (by linarith)) hε
        _ = ε := one_mul ε
    choose L hL using fun z : ball x₀ r ↦ cauchySeq_tendsto_of_complete (hcauchy_fd.cauchySeq z.2)
    classical
    let Lext : E → E →L[ℂ] F := fun z ↦ if hz : z ∈ ball x₀ r then L ⟨z, hz⟩ else 0
    have hunif_L : TendstoUniformlyOn (fun k ↦ fderiv ℂ (G k)) Lext atTop (ball x₀ r) :=
      hcauchy_fd.tendstoUniformlyOn_of_tendsto fun z hz ↦ by
        simpa only [Lext, hz, ↓reduceDIte] using hL ⟨z, hz⟩
    have hsub_r : ball x₀ r ⊆ U := (ball_subset_ball (by dsimp only [r]; linarith)).trans hsubρ
    have hhas : ∀ z ∈ ball x₀ r, HasFDerivAt Glim (Lext z) z := fun z hz ↦
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hunif_L
        (fun k w hw ↦ ((hG_diff k w (hsub_r hw)).differentiableAt
          (hU.mem_nhds (hsub_r hw))).hasFDerivAt)
        (fun w hw ↦ hunif2.tendsto_at (ball_subset_closedBall (ball_subset_ball (by linarith) hw)))
        hz
    exact ⟨r, hr, hsub_r, fun z hz ↦ (hhas z hz).differentiableAt,
      hunif_L.congr_right fun z hz ↦ (hhas z hz).fderiv.symm⟩
  refine ⟨fun z hz ↦ ?_, (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK ↦ ?_⟩
  · obtain ⟨r, hr, _, hdiff, _⟩ := hlocal z hz
    exact (hdiff z (mem_ball_self hr)).differentiableWithinAt
  · choose rad hrad_pos _ _ hrad_unif using fun x : K ↦ hlocal x.1 (hKU x.2)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (rad x))
      (fun _ ↦ isOpen_ball) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
    exact (tendstoUniformlyOn_biUnion_aux t fun a _ ↦ hrad_unif a).mono ht

private theorem holomorphic_iteratedFDeriv_tendstoLocallyUniformlyOn :
    ∀ (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set E} {G : ℕ → E → F} {Glim : E → F},
      IsOpen U → (∀ k, ContDiffOn ℂ ∞ (G k) U) →
      TendstoLocallyUniformlyOn G Glim atTop U →
      ContDiffOn ℂ m Glim U ∧
        TendstoLocallyUniformlyOn (fun k ↦ iteratedFDeriv ℂ m (G k))
          (iteratedFDeriv ℂ m Glim) atTop U := by
  intro m
  induction m with
  | zero =>
    intro F _ _ _ U G Glim hU hG hlim
    refine ⟨contDiffOn_zero.2
      (hlim.continuousOn (Eventually.of_forall fun k ↦ (hG k).continuousOn).frequently), ?_⟩
    let e0 := (continuousMultilinearCurryFin0 ℂ E F).symm
    have hrew : (fun k ↦ iteratedFDeriv ℂ 0 (G k)) = fun k z ↦ e0 (G k z) := by
      funext k z; ext v; simp [e0, iteratedFDeriv_zero_apply]
    have hrew0 : iteratedFDeriv ℂ 0 Glim = fun z ↦ e0 (Glim z) := by
      funext z; ext v; simp [e0, iteratedFDeriv_zero_apply]
    rw [hrew, hrew0]
    exact e0.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn hlim
  | succ m ih =>
    intro F _ _ _ U G Glim hU hG hlim
    obtain ⟨hGlim_diff, hfd_lim⟩ := holomorphic_fderiv_tendstoLocallyUniformlyOn hU
      (fun k ↦ (hG k).differentiableOn (by simp)) hlim
    obtain ⟨hfd_cm, hit_lim⟩ := ih hU
      (fun k ↦ ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hG k)).2) hfd_lim
    refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨hGlim_diff, fun h ↦ by simp at h, hfd_cm⟩, ?_⟩
    let er := (continuousMultilinearCurryRightEquiv' ℂ m E F).symm
    have hrew : (fun k ↦ iteratedFDeriv ℂ (m + 1) (G k)) =
        fun k z ↦ er (iteratedFDeriv ℂ m (fderiv ℂ (G k)) z) := by
      funext k z; exact iteratedFDeriv_succ_eq_comp_right
    have hrew0 : iteratedFDeriv ℂ (m + 1) Glim =
        fun z ↦ er (iteratedFDeriv ℂ m (fderiv ℂ Glim) z) := by
      funext z; exact iteratedFDeriv_succ_eq_comp_right
    rw [hrew, hrew0]
    exact er.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn hit_lim

private theorem holomorphic_contDiffOn_infty_of_tendstoLocallyUniformlyOn {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E}
    {G : ℕ → E → F} {Glim : E → F} (hU : IsOpen U) (hG : ∀ k, ContDiffOn ℂ ∞ (G k) U)
    (hlim : TendstoLocallyUniformlyOn G Glim atTop U) :
    ContDiffOn ℂ ∞ Glim U ∧
      ∀ m : ℕ, TendstoLocallyUniformlyOn (fun k ↦ iteratedFDeriv ℂ m (G k))
        (iteratedFDeriv ℂ m Glim) atTop U :=
  ⟨contDiffOn_infty.2 fun m ↦
      (holomorphic_iteratedFDeriv_tendstoLocallyUniformlyOn m hU hG hlim).1,
    fun m ↦ (holomorphic_iteratedFDeriv_tendstoLocallyUniformlyOn m hU hG hlim).2⟩

end HolomorphicWeierstrass

/-! ### Part 2: Riemannian Lipschitz Bounds and Arzelà–Ascoli Compactness -/

section RiemannianLipschitzAscoli

private theorem exists_subseq_tendstoUniformly_of_lipschitzWith {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {K : ℝ≥0} (f : ℕ → X → Y) (hlip : ∀ k, LipschitzWith K (f k)) :
    ∃ (ψ : ℕ → ℕ) (flim : C(X, Y)), StrictMono ψ ∧
      TendstoUniformly (fun k ↦ f (ψ k)) flim atTop := by
  let F : ℕ → C(X, Y) := fun k ↦ ⟨f k, (hlip k).continuous⟩
  let 𝔖 : Set (Set X) := {Set.univ}
  let ιMap : C(X, Y) → (X →ᵤ[𝔖] Y) := UniformOnFun.ofFun 𝔖 ∘ (fun g : C(X, Y) ↦ (g : X → Y))
  have hclemb : IsClosedEmbedding ιMap := by
    have hemb : IsEmbedding ιMap := by
      let e := UniformOnFun.uniformEquivUniformFun (α := X) (β := Y) (𝔖 := 𝔖)
        (mem_singleton Set.univ)
      exact e.symm.isUniformEmbedding.isEmbedding.comp
        ContinuousMap.isUniformEmbedding_uniformFunOfFun.isEmbedding
    refine ⟨hemb, ?_⟩
    rw [← closure_subset_iff_isClosed]
    intro u hu
    rw [mem_closure_iff_clusterPt] at hu
    have hne : (𝓝 u ⊓ 𝓟 (Set.range ιMap)).NeBot := hu
    have hcont_u : Continuous (UniformOnFun.toFun 𝔖 u) := by
      have htend : TendstoUniformly (fun p : Set.range ιMap ↦ UniformOnFun.toFun 𝔖 p.1)
          (UniformOnFun.toFun 𝔖 u)
          (Filter.comap Subtype.val (𝓝 u ⊓ 𝓟 (Set.range ιMap))) := by
        have h1 : Tendsto (fun p : Set.range ιMap ↦ p.1)
            (Filter.comap Subtype.val (𝓝 u ⊓ 𝓟 (Set.range ιMap))) (𝓝 u) :=
          (tendsto_inf_left tendsto_id).comp tendsto_comap
        exact tendstoUniformlyOn_univ.1
          ((UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h1) Set.univ (mem_singleton _))
      have hne_sub : (Filter.comap (Subtype.val : Set.range ιMap → (X →ᵤ[𝔖] Y))
          (𝓝 u ⊓ 𝓟 (Set.range ιMap))).NeBot := by
        rw [Filter.comap_neBot_iff]
        intro t ht
        obtain ⟨y, hy⟩ := hne.nonempty_of_mem
          (Filter.inter_mem ht (Filter.mem_inf_of_right (Filter.mem_principal_self _)))
        exact ⟨⟨y, hy.2⟩, hy.1⟩
      exact htend.continuous ((Eventually.of_forall fun p : Set.range ιMap ↦ by
        rcases p.2 with ⟨g, hg⟩
        have heq : UniformOnFun.toFun 𝔖 p.1 = g := by rw [← hg]; rfl
        rw [heq]; exact g.continuous).frequently)
    exact ⟨⟨UniformOnFun.toFun 𝔖 u, hcont_u⟩, rfl⟩
  have heqcont : ∀ S ∈ 𝔖, EquicontinuousOn (fun g : Set.range F ↦ (g.1 : X → Y)) S := by
    intro S hS; rw [mem_singleton_iff] at hS; subst hS; rw [equicontinuousOn_univ]
    intro x; rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]; intro ε hε
    refine Metric.nhds_basis_ball.mem_iff.2 ⟨ε / ((K : ℝ) + 1), by positivity, fun y hy g ↦ ?_⟩
    rcases g.2 with ⟨k, hk⟩
    have hgk : (g.1 : X → Y) = f k := by rw [← hk]; rfl
    rw [hgk]; change dist (f k x) (f k y) < ε; rw [dist_comm]
    calc dist (f k y) (f k x) ≤ (K : ℝ) * dist y x := (hlip k).dist_le_mul y x
      _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mem_ball.1 hy).le K.coe_nonneg
      _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hcomp : IsCompact (closure (Set.range F)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := 𝔖)
      (fun S hS ↦ by rw [mem_singleton_iff] at hS; subst hS; exact isCompact_univ)
      hclemb heqcont (fun _ _ _ _ ↦ ⟨Set.univ, isCompact_univ, fun _ _ ↦ mem_univ _⟩)
  obtain ⟨flim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self k)
  exact ⟨ψ, flim, hψ_mono, ContinuousMap.tendsto_iff_tendstoUniformly.1 hψ_lim⟩

private theorem comp_eq_id_of_tendstoUniformly {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : ℝ≥0} {A : ℕ → X → Y} {B : ℕ → Y → X} {A0 : X → Y} {B0 : Y → X}
    (hA_lip : ∀ k, LipschitzWith K (A k)) (hA_lim : TendstoUniformly A A0 atTop)
    (hB_lim : TendstoUniformly B B0 atTop) (hAB : ∀ k y, A k (B k y) = y) (y : Y) :
    A0 (B0 y) = y := by
  have h2 : Tendsto (fun k ↦ dist (A k (B0 y)) y) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (K : ℝ) * dist (B0 y) (B k y)) atTop (𝓝 0) := by
      simpa only [mul_zero, dist_comm] using
        (tendsto_iff_dist_tendsto_zero.1 (hB_lim.tendsto_at y)).const_mul (K : ℝ)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hsq
    calc dist (A k (B0 y)) y = dist (A k (B0 y)) (A k (B k y)) := by rw [hAB k y]
      _ ≤ (K : ℝ) * dist (B0 y) (B k y) := (hA_lip k).dist_le_mul (B0 y) (B k y)
  exact tendsto_nhds_unique (hA_lim.tendsto_at (B0 y)) (tendsto_iff_dist_tendsto_zero.2 h2)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem riemannianEDist_le_of_metric_upper_bound
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {C : ℝ} (hC : 0 < C) {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hbound : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      hσ₂.toContMDiffRiemannianMetric.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) ≤
        C * hσ₁.toContMDiffRiemannianMetric.inner x v v)
    (x y : KahlerSpace hσ₁) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    Manifold.riemannianEDist 𝓘(ℝ, E)
        (WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f x.ofWithMetric))
        (WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f y.ofWithMetric)) ≤
      ENNReal.ofReal (Real.sqrt C) * Manifold.riemannianEDist 𝓘(ℝ, E) x y := by
  intro _
  let F : KahlerSpace hσ₁ → KahlerSpace hσ₂ := fun z ↦
    WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f z.ofWithMetric)
  have hF_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F :=
    (WithMetric.contMDiff_toWithMetric.comp hf).comp WithMetric.contMDiff_ofWithMetric
  have hpath_le : ∀ {γ : ℝ → KahlerSpace hσ₁}, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc (0 : ℝ) 1) →
      Manifold.pathELength 𝓘(ℝ, E) (F ∘ γ) 0 1 ≤
        ENNReal.ofReal (Real.sqrt C) * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := fun {γ} hγ_c1 ↦ by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
      (hγ_c1.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hF_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F (γ t) :=
      hF_smooth.mdifferentiableAt (by simp)
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      (x := t) hF_md hγ_md
    let v₁ : TangentSpace 𝓘(ℝ, E) (γ t) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1
    let v₂ : TangentSpace 𝓘(ℝ, E) (F (γ t)) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (F ∘ γ) t 1
    have hv2_eq : v₂ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (γ t) v₁ :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, E) (F (γ t)) ↦ L 1) hchain
    have hnorm_sq : ‖v₂‖ ^ 2 ≤ C * ‖v₁‖ ^ 2 := by
      have h1 : ‖v₁‖ ^ 2 = hσ₁.toContMDiffRiemannianMetric.inner (γ t).ofWithMetric
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (γ t) v₁)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (γ t) v₁) := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
      have h2 : ‖v₂‖ ^ 2 = hσ₂.toContMDiffRiemannianMetric.inner (F (γ t)).ofWithMetric
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (F (γ t)) v₂)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (F (γ t)) v₂) := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
      have hof_F : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (F (γ t)) v₂ =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (γ t).ofWithMetric
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (γ t) v₁) := by
        rw [hv2_eq]
        have hcomp_id : (WithMetric.ofWithMetric ∘ F) =
            f ∘ (WithMetric.ofWithMetric : KahlerSpace hσ₁ → M) := by funext a; simp [F]
        have hL := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := γ t)
          ((WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiableAt (by simp)) hF_md
        have hR := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := γ t)
          (hf.mdifferentiableAt (by simp))
          ((WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiableAt (by simp))
        have heq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (F (γ t))).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (γ t)) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (γ t).ofWithMetric).comp
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (γ t)) := by
          rw [← hL, ← hR, hcomp_id]
        exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) (γ t) →L[ℝ]
            TangentSpace 𝓘(ℝ, E) (f (γ t).ofWithMetric) ↦ L v₁) heq
      rw [h1, h2, hof_F]
      simpa only [F, WithMetric.ofWithMetric_toWithMetric] using
        hbound (γ t).ofWithMetric (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (γ t) v₁)
    have hnorm_le : ‖v₂‖ ≤ Real.sqrt C * ‖v₁‖ := by
      have hsq : ‖v₂‖ ^ 2 ≤ (Real.sqrt C * ‖v₁‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC.le]; exact hnorm_sq
      by_contra hlt
      push Not at hlt
      have hgt : (Real.sqrt C * ‖v₁‖) ^ 2 < ‖v₂‖ ^ 2 :=
        sq_lt_sq' (by
          linarith [norm_nonneg v₂, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg v₁)]) hlt
      exact absurd hsq (not_le_of_gt hgt)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg C)]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hpos : ENNReal.ofReal (Real.sqrt C) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hC)).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)]
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ_c1 ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hFγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (F ∘ γ) (Icc (0 : ℝ) 1) :=
    (hF_smooth.of_le (by simp)).comp_contMDiffOn hγ_c1
  calc Manifold.riemannianEDist 𝓘(ℝ, E) (F x) (F y)
      ≤ Manifold.pathELength 𝓘(ℝ, E) (F ∘ γ) 0 1 :=
        Manifold.riemannianEDist_le_pathELength hFγ_c1 (by simp [hγ0]) (by simp [hγ1]) zero_le_one
    _ ≤ ENNReal.ofReal (Real.sqrt C) * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := hpath_le hγ_c1

private theorem metric_upper_bound_symm_of_lower
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (g : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (hlow : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      c₁ * hσ₁.toContMDiffRiemannianMetric.inner x v v ≤
        hσ₂.toContMDiffRiemannianMetric.inner (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v)) :
    ∀ (y : M) (w : TangentSpace 𝓘(ℝ, E) y),
      hσ₁.toContMDiffRiemannianMetric.inner (g.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g.symm y w)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g.symm y w) ≤
        c₁⁻¹ * hσ₂.toContMDiffRiemannianMetric.inner y w w := by
  intro y w
  let x : M := g.symm y
  let v : TangentSpace 𝓘(ℝ, E) x := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g.symm y w
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using g.contMDiff.restrictScalars ℝ
  have hgsR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g.symm := by
    simpa only [modelWithCornersSelf_restrictScalars] using g.symm.contMDiff.restrictScalars ℝ
  have hcomp_id : (g : M → M) ∘ (g.symm : M → M) = id := funext g.apply_symm_apply
  have hchain := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := y)
    (hgR.mdifferentiableAt (by simp)) (hgsR.mdifferentiableAt (by simp))
  have hgv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v = w := by
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) (g (g.symm y)) ↦
      L w) hchain
    have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g ∘ g.symm) y w = w := by rw [hcomp_id, mfderiv_id]; rfl
    exact h1.symm.trans hid
  have h1 := hlow x v
  have hinner_eq : hσ₂.toContMDiffRiemannianMetric.inner (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v) = hσ₂.toContMDiffRiemannianMetric.inner y w w := by
    rw [hgv, g.apply_symm_apply y]
  rw [hinner_eq] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc₁.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at h2

end RiemannianLipschitzAscoli

/-! ### Part 3: Sequential Compactness in `DiffeomorphWeakWhitney` -/

section MetricWeakWhitneyLimit

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem contMDiff_and_tendsto_weakWhitney_of_tendstoUniformly
    (f : ℕ → C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, E), M⟯) (flim : C(M, M))
    (hunif : TendstoUniformly (fun k x ↦ f k x) flim atTop) :
    ∃ hsm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ flim,
      Tendsto f atTop (𝓝 (⟨flim, hsm⟩ : C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, E), M⟯)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hchart_lim : ∀ (x y : M) (K : Set E), IsCompact K → K ⊆ (extChartAt 𝓘(ℂ, E) x).target →
      (∀ z ∈ K, flim ((extChartAt 𝓘(ℂ, E) x).symm z) ∈ (extChartAt 𝓘(ℂ, E) y).source) →
      ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ (extChartAt 𝓘(ℂ, E) x).target ∧
        ContDiffOn ℂ ∞ (extChartAt 𝓘(ℂ, E) y ∘ flim ∘ (extChartAt 𝓘(ℂ, E) x).symm) W ∧
        (∀ᶠ k in atTop, ∀ z ∈ K,
          f k ((extChartAt 𝓘(ℂ, E) x).symm z) ∈ (extChartAt 𝓘(ℂ, E) y).source) ∧
        ∀ m : ℕ, TendstoUniformlyOn
          (fun k ↦ iteratedFDerivWithin ℂ m
            (extChartAt 𝓘(ℂ, E) y ∘ f k ∘ (extChartAt 𝓘(ℂ, E) x).symm)
            (extChartAt 𝓘(ℂ, E) x).target)
          (iteratedFDerivWithin ℂ m
            (extChartAt 𝓘(ℂ, E) y ∘ flim ∘ (extChartAt 𝓘(ℂ, E) x).symm)
            (extChartAt 𝓘(ℂ, E) x).target) atTop K := by
    intro x y K hK hK_tgt hK_src
    let ex := extChartAt 𝓘(ℂ, E) x
    let ey := extChartAt 𝓘(ℂ, E) y
    let U : Set E := ex.target ∩ (flim ∘ ex.symm) ⁻¹' ey.source
    have hU_open : IsOpen U :=
      (flim.continuous.comp_continuousOn
        (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x)).isOpen_inter_preimage
        (isOpen_extChartAt_target x) (isOpen_extChartAt_source y)
    obtain ⟨δ₁, hδ₁, hcthick_U⟩ := hK.exists_cthickening_subset_open hU_open
      fun z hz ↦ ⟨hK_tgt hz, hK_src z hz⟩
    let K' : Set E := cthickening (δ₁ / 2) K
    have hK'_comp : IsCompact K' :=
      isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
    have hK'_subU : K' ⊆ U := (cthickening_mono (by linarith) K).trans hcthick_U
    let W : Set E := thickening (δ₁ / 2) K
    have hK_in_W : K ⊆ W := self_subset_thickening (by positivity) K
    have hW_subK' : W ⊆ K' := thickening_subset_cthickening _ _
    have hW_subU : W ⊆ U := hW_subK'.trans hK'_subU
    have hK'_cont : ContinuousOn (flim ∘ ex.symm) K' :=
      (flim.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)).mono
        (hK'_subU.trans inter_subset_left)
    obtain ⟨δ₂, hδ₂, hthick_src⟩ :=
      (hK'_comp.image_of_continuousOn hK'_cont).exists_thickening_subset_open
        (isOpen_extChartAt_source y) (by rintro _ ⟨z, hz, rfl⟩; exact (hK'_subU hz).2)
    have hfk_src : ∀ᶠ k in atTop, ∀ z ∈ K', f k (ex.symm z) ∈ ey.source := by
      filter_upwards [Metric.tendstoUniformly_iff.1 hunif δ₂ hδ₂] with k hk z hz
      exact hthick_src (mem_thickening_iff.2 ⟨flim (ex.symm z), mem_image_of_mem _ hz,
        by rw [dist_comm]; exact hk (ex.symm z)⟩)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hfk_src
    let G : ℕ → E → E := fun j z ↦ ey (f (j + k₀) (ex.symm z))
    let Glim : E → E := fun z ↦ ey (flim (ex.symm z))
    have hG_cinf : ∀ j, ContDiffOn ℂ ∞ (G j) W := fun j ↦
      contMDiffOn_iff_contDiffOn.1 <|
        (contMDiffOn_extChartAt (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) (x := y)).comp
          (((f (j + k₀)).contMDiff.contMDiffOn (s := Set.univ)).comp
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) x).mono
              (hW_subU.trans inter_subset_left)) (fun _ _ ↦ mem_univ _))
          fun z hz ↦ by
            rw [mem_preimage, ← extChartAt_source (I := 𝓘(ℂ, E)) y]
            exact hk₀ (j + k₀) (Nat.le_add_left k₀ j) z (hW_subK' hz)
    have hG_unif_K' : TendstoUniformlyOn G Glim atTop K' := by
      have hw_unif : TendstoUniformlyOn (fun j z ↦ f (j + k₀) (ex.symm z)) (flim ∘ ex.symm)
          atTop K' := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif ε hε)
        exact eventually_atTop.2
          ⟨N, fun j hj z _ ↦ hN (j + k₀) (hj.trans (Nat.le_add_right j k₀)) _⟩
      exact tendstoUniformlyOn_comp_continuousOn hK'_comp (isOpen_extChartAt_source y)
        hK'_cont (fun z hz ↦ (hK'_subU hz).2) hw_unif (continuousOn_extChartAt y)
    obtain ⟨hGlim_cinf, hG_iter⟩ := holomorphic_contDiffOn_infty_of_tendstoLocallyUniformlyOn
      isOpen_thickening hG_cinf (hG_unif_K'.mono hW_subK').tendstoLocallyUniformlyOn
    refine ⟨W, isOpen_thickening, hK_in_W, hW_subU.trans inter_subset_left, hGlim_cinf,
      hfk_src.mono fun k hk z hz ↦ hk z (hW_subK' (hK_in_W hz)), fun m ↦ ?_⟩
    have hm_K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_thickening).1 (hG_iter m) K hK_in_W hK
    have hm_shift : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℂ m (ey ∘ f k ∘ ex.symm))
        (iteratedFDeriv ℂ m Glim) atTop K := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hm_K ε hε)
      refine eventually_atTop.2 ⟨N + k₀, fun k hk z hz ↦ ?_⟩
      have hfun : G (k - k₀) = ey ∘ f k ∘ ex.symm := by
        funext w; dsimp only [G]; rw [Nat.sub_add_cancel (by omega)]; rfl
      rw [← hfun]; exact hN (k - k₀) (by omega) z hz
    exact (hm_shift.congr (Eventually.of_forall fun _ z hz ↦
      (iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x) (hK_tgt hz)).symm)).congr_right
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x) (hK_tgt hz)).symm
  have hsm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ flim := fun x ↦ by
    rw [contMDiffAt_iff]
    refine ⟨flim.continuous.continuousAt, ?_⟩
    obtain ⟨W, hW_open, hmem, _, hW_cinf, _, _⟩ := hchart_lim x (flim x) {extChartAt 𝓘(ℂ, E) x x}
      isCompact_singleton (singleton_subset_iff.2 (mem_extChartAt_target x))
      fun z hz ↦ by
        rw [mem_singleton_iff] at hz; subst hz
        rw [(extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x)]
        exact mem_extChartAt_source (flim x)
    exact (hW_cinf.contDiffAt (hW_open.mem_nhds (singleton_subset_iff.1 hmem))).contDiffWithinAt
  refine ⟨hsm, ContMDiffMap.tendsto_manifoldWeakWhitney_iff.2 fun x y m _ K hK V hV hflim_mem ↦ ?_⟩
  have hflim_mem' := ContMDiffMap.mem_chartJetSet.1 hflim_mem
  have hK_comp : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  have hK_tgt : Subtype.val '' K ⊆ (extChartAt 𝓘(ℂ, E) x).target := by
    rintro _ ⟨z, _, rfl⟩; exact z.2
  obtain ⟨W, hW_open, hK_subW, _, hW_cinf, hfk_src, hm_unif⟩ :=
    hchart_lim x y (Subtype.val '' K) hK_comp hK_tgt
      (by rintro _ ⟨z, hz, rfl⟩; exact (hflim_mem' z hz).1)
  let D0 : E → E [×m]→L[ℂ] E :=
    iteratedFDerivWithin ℂ m (extChartAt 𝓘(ℂ, E) y ∘ flim ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x).target
  have hD0_cont : ContinuousOn D0 (Subtype.val '' K) :=
    ((hW_cinf.continuousOn_iteratedFDerivWithin (by simp) hW_open.uniqueDiffOn).mono hK_subW).congr
      fun z hz ↦ by
        dsimp only [D0]
        rw [iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x) (hK_tgt hz),
          iteratedFDerivWithin_of_isOpen m hW_open (hK_subW hz)]
  obtain ⟨ε, hε, hthickV⟩ := (hK_comp.image_of_continuousOn hD0_cont).exists_thickening_subset_open
    hV (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (hflim_mem' z hz).2)
  filter_upwards [hfk_src, (Metric.tendstoUniformlyOn_iff.1 (hm_unif m)) ε hε] with k hk_src hk_unif
  rw [ContMDiffMap.mem_chartJetSet]
  intro z hz
  have hz_im : (z : E) ∈ Subtype.val '' K := ⟨z, hz, rfl⟩
  refine ⟨hk_src z hz_im, hthickV (mem_thickening_iff.2 ⟨D0 z, mem_image_of_mem _ hz_im, ?_⟩)⟩
  rw [dist_comm]; exact hk_unif z hz_im

end MetricWeakWhitneyLimit

section BiholomorphismCompactness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Sequential compactness of uniformly bi-Lipschitz biholomorphisms** in
`DiffeomorphWeakWhitney`: on a compact connected Hausdorff complex manifold `M`, any sequence of
biholomorphisms whose differentials are uniformly bounded above and below between two Kähler
metrics `σ₁` and `σ₂` admits a subsequence converging in `TauCeti.DiffeomorphWeakWhitney` to a
biholomorphism `g₀`. -/
theorem exists_subseq_tendsto_of_metric_bounds
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {c₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (g : ℕ → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (hmet : ∀ (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      c₁ * hσ₁.toContMDiffRiemannianMetric.inner x v v ≤
        hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) ∧
      hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) ≤
        C₂ * hσ₁.toContMDiffRiemannianMetric.inner x v v) :
    ∃ (ψ : ℕ → ℕ) (g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M),
      StrictMono ψ ∧ Filter.Tendsto (g ∘ ψ) Filter.atTop (nhds g₀) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hpre {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E) :
      PreconnectedSpace (KahlerSpace hτ) := ⟨by
    rw [← (WithMetric.homeomorph hτ.toContMDiffRiemannianMetric).symm.surjective.range_eq]
    simpa only [image_univ, WithMetric.coe_homeomorph_symm] using
      isPreconnected_univ.image (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric)
        WithMetric.continuous_toWithMetric.continuousOn⟩
  let _ : T3Space (KahlerSpace hσ₁) :=
    (WithMetric.homeomorph hσ₁.toContMDiffRiemannianMetric).symm.t3Space
  let _ : T3Space (KahlerSpace hσ₂) :=
    (WithMetric.homeomorph hσ₂.toContMDiffRiemannianMetric).symm.t3Space
  let _ := hpre hσ₁
  let _ := hpre hσ₂
  let _ : MetricSpace (KahlerSpace hσ₁) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (KahlerSpace hσ₁)
  let _ : MetricSpace (KahlerSpace hσ₂) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (KahlerSpace hσ₂)
  let F : ℕ → KahlerSpace hσ₁ → KahlerSpace hσ₂ := fun k x ↦
    WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (g k x.ofWithMetric)
  let H : ℕ → KahlerSpace hσ₂ → KahlerSpace hσ₁ := fun k y ↦
    WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric ((g k).symm y.ofWithMetric)
  let K₁ : ℝ≥0 := NNReal.mk (Real.sqrt C₂) (Real.sqrt_nonneg C₂)
  let K₂ : ℝ≥0 := NNReal.mk (Real.sqrt c₁⁻¹) (Real.sqrt_nonneg c₁⁻¹)
  have hF_lip : ∀ k, LipschitzWith K₁ (F k) := fun k x y ↦ by
    have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (g k) := by
      simpa only [modelWithCornersSelf_restrictScalars] using (g k).contMDiff.restrictScalars ℝ
    have h1 := riemannianEDist_le_of_metric_upper_bound hσ₁ hσ₂ hC₂ hgR
      (fun z v ↦ (hmet k z v).2) x y
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg C₂)] at h1
    simpa only [IsRiemannianManifold.out (I := 𝓘(ℝ, E)), K₁] using h1
  have hH_lip : ∀ k, LipschitzWith K₂ (H k) := fun k x y ↦ by
    have hgsR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (g k).symm := by
      simpa only [modelWithCornersSelf_restrictScalars] using (g k).symm.contMDiff.restrictScalars ℝ
    have h1 := riemannianEDist_le_of_metric_upper_bound hσ₂ hσ₁ (inv_pos.2 hc₁) hgsR
      (metric_upper_bound_symm_of_lower hσ₁ hσ₂ hc₁ (g k) fun z v ↦ (hmet k z v).1) x y
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg c₁⁻¹)] at h1
    simpa only [IsRiemannianManifold.out (I := 𝓘(ℝ, E)), K₂] using h1
  obtain ⟨ψ₁, F0, hψ₁_mono, hF_unif⟩ := exists_subseq_tendstoUniformly_of_lipschitzWith F hF_lip
  obtain ⟨ψ₂, H0, hψ₂_mono, hH_unif⟩ :=
    exists_subseq_tendstoUniformly_of_lipschitzWith (fun k ↦ H (ψ₁ k)) (fun k ↦ hH_lip (ψ₁ k))
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hF_unif2 : TendstoUniformly (fun k ↦ F (ψ k)) F0 atTop := fun u hu ↦
    hψ₂_mono.tendsto_atTop.eventually (hF_unif u hu)
  have hFH : ∀ y : KahlerSpace hσ₂, F0 (H0 y) = y := fun y ↦
    comp_eq_id_of_tendstoUniformly (fun k ↦ hF_lip (ψ k)) hF_unif2 hH_unif
      (fun k w ↦ by simp [F, H, ψ, Diffeomorph.apply_symm_apply]) y
  have hHF : ∀ x : KahlerSpace hσ₁, H0 (F0 x) = x := fun x ↦
    comp_eq_id_of_tendstoUniformly (fun k ↦ hH_lip (ψ k)) hH_unif hF_unif2
      (fun k w ↦ by simp [F, H, ψ, Diffeomorph.symm_apply_apply]) x
  let f0M : C(M, M) :=
    ⟨fun x ↦ (F0 (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x)).ofWithMetric,
      WithMetric.continuous_ofWithMetric.comp
        (F0.continuous.comp WithMetric.continuous_toWithMetric)⟩
  let h0M : C(M, M) :=
    ⟨fun y ↦ (H0 (WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric y)).ofWithMetric,
      WithMetric.continuous_ofWithMetric.comp
        (H0.continuous.comp WithMetric.continuous_toWithMetric)⟩
  have hleft : Function.LeftInverse h0M f0M := fun x ↦ by
    dsimp only [f0M, h0M, ContinuousMap.coe_mk]
    rw [WithMetric.toWithMetric_ofWithMetric, hHF, WithMetric.ofWithMetric_toWithMetric]
  have hright : Function.RightInverse h0M f0M := fun y ↦ by
    dsimp only [f0M, h0M, ContinuousMap.coe_mk]
    rw [WithMetric.toWithMetric_ofWithMetric, hFH, WithMetric.ofWithMetric_toWithMetric]
  have hlift {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ₁ : τ₁.IsKahler E) (hτ₂ : τ₂.IsKahler E)
      [hm : MetricSpace (KahlerSpace hτ₂)]
      (htop : hm.toUniformSpace.toTopologicalSpace =
        WithMetric.instTopologicalSpace hτ₂.toContMDiffRiemannianMetric)
      (φ : ℕ → C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, E), M⟯) (φ0 : C(M, M))
      (hu : TendstoUniformly
        (fun k (x : KahlerSpace hτ₁) ↦
          WithMetric.toWithMetric hτ₂.toContMDiffRiemannianMetric (φ k x.ofWithMetric))
        (fun x : KahlerSpace hτ₁ ↦
          WithMetric.toWithMetric hτ₂.toContMDiffRiemannianMetric (φ0 x.ofWithMetric)) atTop) :
      ∃ hsm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ0,
        Tendsto φ atTop (𝓝 (⟨φ0, hsm⟩ : C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, E), M⟯)) := by
    let mInd := MetricSpace.induced (WithMetric.toWithMetric hτ₂.toContMDiffRiemannianMetric)
      (WithMetric.toWithMetric_injective hτ₂.toContMDiffRiemannianMetric) hm
    have htopM : (inferInstance : TopologicalSpace M) = mInd.toUniformSpace.toTopologicalSpace := by
      have hind : (inferInstance : TopologicalSpace M) = TopologicalSpace.induced
          (WithMetric.toWithMetric hτ₂.toContMDiffRiemannianMetric)
          (WithMetric.instTopologicalSpace hτ₂.toContMDiffRiemannianMetric) := by
        simpa only [WithMetric.coe_homeomorph_symm] using
          (WithMetric.homeomorph hτ₂.toContMDiffRiemannianMetric).symm.isInducing.eq_induced
      exact hind.trans (congrArg (TopologicalSpace.induced _) htop.symm)
    let _ : MetricSpace M := mInd.replaceTopology htopM
    have hunifM : TendstoUniformly (fun k x ↦ φ k x) φ0 atTop := by
      rw [Metric.tendstoUniformly_iff] at hu ⊢
      exact fun ε hε ↦ (hu ε hε).mono fun _ hk x ↦
        hk (WithMetric.toWithMetric hτ₁.toContMDiffRiemannianMetric x)
    exact contMDiff_and_tendsto_weakWhitney_of_tendstoUniformly φ φ0 hunifM
  obtain ⟨hf0_sm, hf0_lim⟩ :=
    hlift hσ₁ hσ₂ rfl (fun k ↦ (g (ψ k)).toContMDiffMap) f0M hF_unif2
  obtain ⟨hh0_sm, _⟩ :=
    hlift hσ₂ hσ₁ rfl (fun k ↦ (g (ψ k)).symm.toContMDiffMap) h0M hH_unif
  let g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M :=
    { toEquiv := ⟨f0M, h0M, hleft, hright⟩
      contMDiff_toFun := hf0_sm
      contMDiff_invFun := hh0_sm }
  exact ⟨ψ, g₀, hψ₁_mono.comp hψ₂_mono,
    Diffeomorph.isEmbedding_toContMDiffMap.tendsto_nhds_iff.2 hf0_lim⟩

/-- **Sequential compactness in `PaperLib.Diffeomorph.identityComponent E M`**:
if the uniformly bi-Lipschitz biholomorphisms `g k` lie in the identity component, then the
weak-Whitney subsequential limit `g₀` also lies in `PaperLib.Diffeomorph.identityComponent E M`. -/
theorem exists_subseq_mem_identityComponent_of_metric_bounds
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {c₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (g : ℕ → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (hmem : ∀ k : ℕ, g k ∈ PaperLib.Diffeomorph.identityComponent E M)
    (hmet : ∀ (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      c₁ * hσ₁.toContMDiffRiemannianMetric.inner x v v ≤
        hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) ∧
      hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) ≤
        C₂ * hσ₁.toContMDiffRiemannianMetric.inner x v v) :
    ∃ (ψ : ℕ → ℕ) (g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M),
      StrictMono ψ ∧ g₀ ∈ PaperLib.Diffeomorph.identityComponent E M ∧
      Filter.Tendsto (g ∘ ψ) Filter.atTop (nhds g₀) := by
  obtain ⟨ψ, g₀, hψ, hlim⟩ := exists_subseq_tendsto_of_metric_bounds hσ₁ hσ₂ hc₁ hC₂ g hmet
  exact ⟨ψ, g₀, hψ,
    (PaperLib.Diffeomorph.isClosed_identityComponent (E := E) (M := M)).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ hmem (ψ k)), hlim⟩

end BiholomorphismCompactness

/-! ### Part 4: Continuity of Aubin's `J`-Functional along `DiffeomorphWeakWhitney` -/

section AubinJContinuity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private def evalAltCLM {d : ℕ} (v : Fin d → E) : (E [⋀^Fin d]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun A ↦ A v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (∏ i : Fin d, ‖v i‖) fun A ↦ by
    change |A v| ≤ (∏ i : Fin d, ‖v i‖) * ‖A‖; rw [mul_comm]; exact A.le_opNorm v

private def toRealFin1 (A : E [×1]→L[ℂ] E) : E →L[ℝ] E :=
  ((continuousMultilinearCurryFin1 ℂ E E) A).restrictScalars ℝ

omit [FiniteDimensional ℂ E] in
private theorem norm_toRealFin1_sub_le (A B : E [×1]→L[ℂ] E) :
    ‖toRealFin1 A - toRealFin1 B‖ ≤ ‖A - B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    change ‖(A - B) (fun _ ↦ v)‖ ≤ ‖A - B‖ * ‖v‖
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] using
      (A - B).le_opNorm (fun _ : Fin 1 ↦ v)

/-- Local uniform convergence in chart coordinates around every point of `M`. -/
private def LocallyUniformChartLim {d : ℕ}
    (α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ d) (α₀ : SmoothForm 𝓘(ℝ, E) M ℝ d) : Prop :=
  ∀ p : M, ∃ r : ℝ, 0 < r ∧ closedBall (extChartAt 𝓘(ℝ, E) p p) r ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
    TendstoUniformlyOn (fun k z ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (α k).1 p z)
      (RoughForm.inChartAt (I := 𝓘(ℝ, E)) α₀.1 p) atTop (closedBall (extChartAt 𝓘(ℝ, E) p p) r)

private theorem locallyUniformChartLim_mpullback [CompactSpace M]
    {g : ℕ → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M} {g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M}
    (hg : Tendsto g atTop (𝓝 g₀)) {d : ℕ} (η : SmoothForm 𝓘(ℝ, E) M ℝ d) :
    LocallyUniformChartLim
      (fun k ↦ SmoothForm.mpullback (g k) ((g k).isLocalDiffeomorph.restrictScalars ℝ).contMDiff η)
      (SmoothForm.mpullback g₀ (g₀.isLocalDiffeomorph.restrictScalars ℝ).contMDiff η) := fun p ↦ by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let ep := extChartAt 𝓘(ℂ, E) p
  let eq := extChartAt 𝓘(ℂ, E) (g₀ p)
  let U : Set E := ep.target ∩ (g₀ ∘ ep.symm) ⁻¹' eq.source
  have hU_open : IsOpen U :=
    (g₀.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) p)).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source (g₀ p))
  have hp_U : ep p ∈ U := ⟨mem_extChartAt_target p, by
    rw [mem_preimage, Function.comp_apply, ep.left_inv (mem_extChartAt_source p)]
    exact mem_extChartAt_source (g₀ p)⟩
  obtain ⟨ε, hε, hsubε⟩ := Metric.isOpen_iff.1 hU_open (ep p) hp_U
  set r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  let K : Set E := closedBall (ep p) r
  have hK_comp : IsCompact K := isCompact_closedBall (ep p) r
  have hK_U : K ⊆ U := (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hsubε
  have hK_tgt : K ⊆ ep.target := hK_U.trans inter_subset_left
  have hK_src : ∀ z ∈ K, g₀.toContMDiffMap (ep.symm z) ∈ eq.source := fun z hz ↦ (hK_U hz).2
  have hlim_map : Tendsto (fun k ↦ (g k).toContMDiffMap) atTop (𝓝 g₀.toContMDiffMap) :=
    (Diffeomorph.continuous_toContMDiffMap.tendsto g₀).comp hg
  have h0_nhds := ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt
    (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E)) (f₀ := g₀.toContMDiffMap) (x := p) (y := g₀ p)
    hK_comp hK_tgt hK_src (m := 0) (by simp)
  have h1_nhds := ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt
    (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E)) (f₀ := g₀.toContMDiffMap) (x := p) (y := g₀ p)
    hK_comp hK_tgt hK_src (m := 1) (by simp)
  have h0_unif : TendstoUniformlyOn
      (fun k z ↦ eq (g k (ep.symm z))) (fun z ↦ eq (g₀ (ep.symm z))) atTop K := by
    let e0 := (continuousMultilinearCurryFin0 ℂ E E).toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp := e0.uniformContinuous.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_comp_tendsto h0_nhds hlim_map)
    exact (hcomp.congr (Eventually.of_forall fun k z _ ↦
      iteratedFDerivWithin_zero_apply (𝕜 := ℂ) (s := ep.target) (f := eq ∘ (g k) ∘ ep.symm)
        Fin.elim0)).congr_right fun z _ ↦
      iteratedFDerivWithin_zero_apply (𝕜 := ℂ) (s := ep.target) (f := eq ∘ g₀ ∘ ep.symm)
        Fin.elim0
  have hsrc_ev : ∀ᶠ k in atTop, ∀ z ∈ K, g k (ep.symm z) ∈ eq.source := by
    let Ksub : Set ep.target := (Subtype.val : ep.target → E) ⁻¹' K
    have hKsub_comp : IsCompact Ksub := Topology.IsInducing.subtypeVal.isCompact_iff.2
      (by rw [Subtype.image_preimage_coe, inter_eq_right.2 hK_tgt]; exact hK_comp)
    have hev := (ContMDiffMap.tendsto_manifoldWeakWhitney_iff.1 hlim_map) p (g₀ p) 0 (by simp)
      Ksub hKsub_comp Set.univ isOpen_univ
      (ContMDiffMap.mem_chartJetSet.2 fun z hz ↦ ⟨hK_src z hz, mem_univ _⟩)
    exact hev.mono fun _ hk z hz ↦ ((ContMDiffMap.mem_chartJetSet.1 hk) ⟨z, hK_tgt hz⟩ hz).1
  have hmatch (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) {z : E} (hz : z ∈ K)
      (hΦsrc : Φ (ep.symm z) ∈ eq.source) :
      toRealFin1 (iteratedFDerivWithin ℂ 1 (eq ∘ Φ ∘ ep.symm) ep.target z) =
        fderivWithin ℝ (eq ∘ Φ ∘ ep.symm) (range (𝓘(ℝ, E) : E → E)) z := by
    have hdiffC : DifferentiableAt ℂ (eq ∘ Φ ∘ ep.symm) z := by
      have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hK_tgt hz))
      have hΦsrc' : Φ (ep.symm z) ∈ (chartAt E (g₀ p)).source := by
        rwa [← extChartAt_source (I := 𝓘(ℂ, E)) (g₀ p)]
      have h2 := ((contMDiffOn_extChartAt (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞))
        (x := g₀ p)).contMDiffAt ((chartAt E (g₀ p)).open_source.mem_nhds hΦsrc')).comp z
        (Φ.contMDiff.contMDiffAt.comp z h1)
      exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
    rw [show range (𝓘(ℝ, E) : E → E) = Set.univ from Set.range_id, fderivWithin_univ,
      iteratedFDerivWithin_of_isOpen 1 (isOpen_extChartAt_target p) (hK_tgt hz)]
    ext v; rw [(hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact iteratedFDeriv_one_apply (fun _ ↦ v)
  have hL_unif : TendstoUniformlyOn
      (fun k z ↦ fderivWithin ℝ (eq ∘ g k ∘ ep.symm) (range (𝓘(ℝ, E) : E → E)) z)
      (fun z ↦ fderivWithin ℝ (eq ∘ g₀ ∘ ep.symm) (range (𝓘(ℝ, E) : E → E)) z) atTop K := by
    have h1 : TendstoUniformlyOn
        (fun k z ↦ toRealFin1 (iteratedFDerivWithin ℂ 1 (eq ∘ g k ∘ ep.symm) ep.target z))
        (fun z ↦ toRealFin1 (iteratedFDerivWithin ℂ 1 (eq ∘ g₀ ∘ ep.symm) ep.target z))
        atTop K := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_comp_tendsto h1_nhds hlim_map)
        ε hε).mono fun _ hk z hz ↦ by
          rw [dist_eq_norm]
          exact (norm_toRealFin1_sub_le _ _).trans_lt (by rw [← dist_eq_norm]; exact hk z hz)
    exact (h1.congr (hsrc_ev.mono fun k hk z hz ↦ hmatch (g k) hz (hk z hz))).congr_right
      fun z hz ↦ hmatch g₀ hz (hK_src z hz)
  have hw₀_cont : ContinuousOn (fun z ↦ eq (g₀ (ep.symm z))) K :=
    (continuousOn_extChartAt (I := 𝓘(ℂ, E)) (g₀ p)).comp
      ((g₀.continuous.comp_continuousOn (continuousOn_extChartAt_symm p)).mono hK_tgt)
      (fun z hz ↦ hK_src z hz)
  have hA_unif := tendstoUniformlyOn_comp_continuousOn hK_comp (isOpen_extChartAt_target (g₀ p))
    hw₀_cont (fun z hz ↦ eq.map_source (hK_src z hz)) h0_unif
    (η.isSmoothForm.continuousOn_inChartAt (g₀ p))
  have hL₀_cont : ContinuousOn
      (fun z ↦ fderivWithin ℝ (eq ∘ g₀ ∘ ep.symm) (range (𝓘(ℝ, E) : E → E)) z) K := by
    have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (eq ∘ g₀ ∘ ep.symm) U :=
      (contMDiffOn_extChartAt (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) (x := g₀ p)).comp
        ((g₀.contMDiff.contMDiffOn (s := Set.univ)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) p).mono
            inter_subset_left) (fun _ _ ↦ mem_univ _))
        (fun _ hz ↦ by rw [mem_preimage, ← extChartAt_source (I := 𝓘(ℂ, E)) (g₀ p)]; exact hz.2)
    have hfd_cont : ContinuousOn (fderiv ℝ (eq ∘ g₀ ∘ ep.symm)) U :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).1
        ((contMDiffOn_iff_contDiffOn.1 h1).restrict_scalars ℝ)).2.continuousOn
    simpa only [show range (𝓘(ℝ, E) : E → E) = Set.univ from Set.range_id, fderivWithin_univ] using
      hfd_cont.mono hK_U
  have hA₀_cont := (η.isSmoothForm.continuousOn_inChartAt (g₀ p)).comp hw₀_cont
    (fun z hz ↦ eq.map_source (hK_src z hz))
  have hpair_cont : Continuous (fun q : (E →L[ℝ] E) × (E [⋀^Fin d]→L[ℝ] ℝ) ↦
      ContinuousAlternatingMap.compContinuousLinearMapCLM q.1 q.2) :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_fst).clm_apply
      continuous_snd
  have hcomp_unif := tendstoUniformlyOn_comp_continuousOn hK_comp isOpen_univ
    (hL₀_cont.prodMk hA₀_cont) (fun _ _ ↦ mem_univ _) (tendstoUniformlyOn_prodMk hL_unif hA_unif)
    hpair_cont.continuousOn
  have hpb_eq (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) {z : E} (hz : z ∈ K)
      (hΦsrc : Φ (ep.symm z) ∈ eq.source) :
      ContinuousAlternatingMap.compContinuousLinearMapCLM
          (fderivWithin ℝ (eq ∘ Φ ∘ ep.symm) (range (𝓘(ℝ, E) : E → E)) z)
          (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 (g₀ p) (eq (Φ (ep.symm z)))) =
        RoughForm.inChartAt (I := 𝓘(ℝ, E))
          (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff η).1 p z := by
    have hΦR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ep.symm z) :=
      (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff.mdifferentiableAt (by simp)
    rw [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, SmoothForm.coe_mpullback]
    exact (RoughForm.inChartAt_mpullback_eq_compContinuousLinearMap (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      η.1 p (g₀ p) (hK_tgt hz) hΦR hΦsrc).symm
  exact ⟨r, hr, hK_tgt,
    (hcomp_unif.congr (hsrc_ev.mono fun k hk z hz ↦ hpb_eq (g k) hz (hk z hz))).congr_right
      fun z hz ↦ hpb_eq g₀ hz (hK_src z hz)⟩

omit [FiniteDimensional ℂ E] in
private theorem locallyUniformChartLim_const {d : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ d) :
    LocallyUniformChartLim (fun _ ↦ α) α := fun p ↦ by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p)
    (extChartAt 𝓘(ℝ, E) p p) (mem_extChartAt_target p)
  exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub,
    tendstoUniformlyOn_const_aux _ _⟩

private theorem locallyUniformChartLim_binop {k₁ k₂ k₃ : ℕ}
    (op : SmoothForm 𝓘(ℝ, E) M ℝ k₁ → SmoothForm 𝓘(ℝ, E) M ℝ k₂ → SmoothForm 𝓘(ℝ, E) M ℝ k₃)
    (Φ : (E [⋀^Fin k₁]→L[ℝ] ℝ) × (E [⋀^Fin k₂]→L[ℝ] ℝ) → (E [⋀^Fin k₃]→L[ℝ] ℝ))
    (hΦ : Continuous Φ)
    (hchart : ∀ (a : SmoothForm 𝓘(ℝ, E) M ℝ k₁) (b : SmoothForm 𝓘(ℝ, E) M ℝ k₂) (p : M) (z : E),
      Φ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) a.1 p z, RoughForm.inChartAt (I := 𝓘(ℝ, E)) b.1 p z) =
        RoughForm.inChartAt (I := 𝓘(ℝ, E)) (op a b).1 p z)
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ k₁} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ k₁}
    {β : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ k₂} {β₀ : SmoothForm 𝓘(ℝ, E) M ℝ k₂}
    (hα : LocallyUniformChartLim α α₀) (hβ : LocallyUniformChartLim β β₀) :
    LocallyUniformChartLim (fun k ↦ op (α k) (β k)) (op α₀ β₀) := fun p ↦ by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨r₁, hr₁, hsub₁, hu₁⟩ := hα p
  obtain ⟨r₂, hr₂, _, hu₂⟩ := hβ p
  let r : ℝ := min r₁ r₂
  let K : Set E := closedBall (extChartAt 𝓘(ℝ, E) p p) r
  have hsub : K ⊆ (extChartAt 𝓘(ℝ, E) p).target :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁
  have hprod := tendstoUniformlyOn_prodMk
    (hu₁.mono (closedBall_subset_closedBall (min_le_left _ _)))
    (hu₂.mono (closedBall_subset_closedBall (min_le_right _ _)))
  have hcont : ContinuousOn (fun z ↦ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) α₀.1 p z,
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) β₀.1 p z)) K :=
    ((α₀.isSmoothForm.continuousOn_inChartAt p).mono hsub).prodMk
      ((β₀.isSmoothForm.continuousOn_inChartAt p).mono hsub)
  have hres := tendstoUniformlyOn_comp_continuousOn (isCompact_closedBall _ _) isOpen_univ
    hcont (fun _ _ ↦ mem_univ _) hprod hΦ.continuousOn
  exact ⟨r, lt_min hr₁ hr₂, hsub,
    (hres.congr (Eventually.of_forall fun k z _ ↦ hchart (α k) (β k) p z)).congr_right
      fun z _ ↦ hchart α₀ β₀ p z⟩

private theorem locallyUniformChartLim_add {d : ℕ}
    {α β : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ d} {α₀ β₀ : SmoothForm 𝓘(ℝ, E) M ℝ d}
    (hα : LocallyUniformChartLim α α₀) (hβ : LocallyUniformChartLim β β₀) :
    LocallyUniformChartLim (fun k ↦ α k + β k) (α₀ + β₀) :=
  locallyUniformChartLim_binop (· + ·) (fun q ↦ q.1 + q.2) continuous_add
    (fun a b p z ↦ congrFun (RoughForm.inChartAt_add a.1 b.1 p).symm z) hα hβ

private theorem locallyUniformChartLim_wedge {k₁ k₂ : ℕ}
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ k₁} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ k₁}
    {β : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ k₂} {β₀ : SmoothForm 𝓘(ℝ, E) M ℝ k₂}
    (hα : LocallyUniformChartLim α α₀) (hβ : LocallyUniformChartLim β β₀) :
    LocallyUniformChartLim (fun k ↦ SmoothForm.wedge (α k) (β k)) (SmoothForm.wedge α₀ β₀) :=
  locallyUniformChartLim_binop (fun a b ↦ SmoothForm.wedge a b)
    (fun q ↦ ContinuousAlternatingMap.pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ) q.1 q.2)
    (ContinuousAlternatingMap.pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).continuous₂
    (fun a b p z ↦ by
      dsimp only
      rw [ContinuousAlternatingMap.pairedWedgeCLM_apply, SmoothForm.coe_wedge, RoughForm.wedge_def]
      exact (RoughForm.inChartAt_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) a.1 b.1 p z).symm)
    hα hβ

private theorem locallyUniformChartLim_smul {d : ℕ} (c : ℝ)
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ d} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ d}
    (hα : LocallyUniformChartLim α α₀) :
    LocallyUniformChartLim (fun k ↦ c • α k) (c • α₀) := fun p ↦ by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨r, hr, hsub, hu⟩ := hα p
  have hsm := tendstoUniformlyOn_comp_continuousOn (isCompact_closedBall _ _) isOpen_univ
    ((α₀.isSmoothForm.continuousOn_inChartAt p).mono hsub) (fun _ _ ↦ mem_univ _) hu
    (continuous_const_smul c).continuousOn
  have hpt (β : SmoothForm 𝓘(ℝ, E) M ℝ d) (z : E) :
      c • RoughForm.inChartAt (I := 𝓘(ℝ, E)) β.1 p z =
        RoughForm.inChartAt (I := 𝓘(ℝ, E)) (c • β).1 p z := by
    ext v; simp [RoughForm.inChartAt_apply]
  exact ⟨r, hr, hsub,
    (hsm.congr (Eventually.of_forall fun k z _ ↦ hpt (α k) z)).congr_right fun z _ ↦ hpt α₀ z⟩

private theorem locallyUniformChartLim_wedgePow {d : ℕ}
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ d} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ d}
    (hα : LocallyUniformChartLim α α₀) :
    ∀ m : ℕ, LocallyUniformChartLim (fun k ↦ (α k).wedgePow m) (α₀.wedgePow m) := fun m ↦ by
  induction m with
  | zero =>
    have h0 (k : ℕ) : (α k).wedgePow 0 = α₀.wedgePow 0 := by
      ext x v; simp [SmoothForm.wedgePow_apply]
    simpa only [h0] using locallyUniformChartLim_const (α₀.wedgePow 0)
  | succ m ih =>
    simpa only [SmoothForm.wedgePow_succ] using locallyUniformChartLim_wedge ih hα

omit [FiniteDimensional ℂ E] in
private theorem locallyUniformChartLim_cast {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ d₁} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ d₁}
    (hα : LocallyUniformChartLim α α₀) :
    LocallyUniformChartLim
      (fun k ↦ LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd (α k))
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd α₀) := by subst hd; exact hα

private theorem locallyUniformChartLim_funSMul {d : ℕ}
    {f : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ d} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ d}
    (hf : TendstoUniformly (fun k x ↦ f k x) f₀ atTop) (hα : LocallyUniformChartLim α α₀) :
    LocallyUniformChartLim
      (fun k ↦ SmoothForm.funSMulₗ (f k) (α k)) (SmoothForm.funSMulₗ f₀ α₀) := fun p ↦ by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨r, hr, hsub, hu⟩ := hα p
  let K : Set E := closedBall (extChartAt 𝓘(ℝ, E) p p) r
  have hfK : TendstoUniformlyOn (fun k z ↦ f k ((extChartAt 𝓘(ℝ, E) p).symm z))
      (fun z ↦ f₀ ((extChartAt 𝓘(ℝ, E) p).symm z)) atTop K :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (Metric.tendstoUniformly_iff.1 hf ε hε).mono fun _ hk z _ ↦ hk _
  have hf₀_cont : ContinuousOn (fun z ↦ f₀ ((extChartAt 𝓘(ℝ, E) p).symm z)) K :=
    f₀.contMDiff.continuous.comp_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).mono hsub)
  have hsm := tendstoUniformlyOn_comp_continuousOn (isCompact_closedBall _ _) isOpen_univ
    (hf₀_cont.prodMk ((α₀.isSmoothForm.continuousOn_inChartAt p).mono hsub))
    (fun _ _ ↦ mem_univ _) (tendstoUniformlyOn_prodMk hfK hu) continuous_smul.continuousOn
  have hpt (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β : SmoothForm 𝓘(ℝ, E) M ℝ d) (z : E) :
      u ((extChartAt 𝓘(ℝ, E) p).symm z) • RoughForm.inChartAt (I := 𝓘(ℝ, E)) β.1 p z =
        RoughForm.inChartAt (I := 𝓘(ℝ, E)) (SmoothForm.funSMulₗ u β).1 p z := by
    ext v; rw [ContinuousAlternatingMap.smul_apply, RoughForm.inChartAt_apply,
      RoughForm.inChartAt_apply, SmoothForm.coe_funSMulₗ]; rfl
  exact ⟨r, hr, hsub,
    (hsm.congr (Eventually.of_forall fun k z _ ↦ hpt (f k) (α k) z)).congr_right
      fun z _ ↦ hpt f₀ α₀ z⟩

private def realFinBasis {n : ℕ} (hn : Module.finrank ℂ E = n) :
    Module.Basis (Fin (2 * n)) ℝ E :=
  Module.finBasisOfFinrankEq ℝ E ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn))

/-- Scalar ratio `β / (σ₁^n / n!)` of any smooth top-degree form relative to a Kähler form `σ₁`. -/
private def topFormRatio (σ₁ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) : ℝ :=
  β.1 x (realFinBasis hn) / (σ₁.volumeForm n).1 x (realFinBasis hn)

private theorem volumeForm_apply_realFinBasis_ne_zero {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    (σ₁.volumeForm n).1 x (realFinBasis hn) ≠ 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  intro h0
  have hzero : (σ₁.volumeForm n).1 x = 0 := by
    ext v
    have hv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v)
      (((σ₁.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det (realFinBasis hn))
    change (σ₁.volumeForm n).1 x v =
      (σ₁.volumeForm n).1 x (realFinBasis hn) * (realFinBasis hn).det v at hv
    rw [hv, h0, zero_mul]; rfl
  exact hσ₁.isNondegenerate.volumeForm_apply_ne_zero hnR x hzero

private theorem topForm_eq_topFormRatio_smul {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    β.1 x = topFormRatio σ₁ hn β x • (σ₁.volumeForm n).1 x := by
  have hne := volumeForm_apply_realFinBasis_ne_zero hσ₁ hn x
  let b := realFinBasis hn
  ext v
  have hβv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v)
    ((β.1 x).toAlternatingMap.eq_smul_basis_det b)
  have hσv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v)
    (((σ₁.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b)
  change β.1 x v = β.1 x b * b.det v at hβv
  change (σ₁.volumeForm n).1 x v = (σ₁.volumeForm n).1 x b * b.det v at hσv
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hβv, hσv]
  change β.1 x b * b.det v =
    (β.1 x b / (σ₁.volumeForm n).1 x b) * ((σ₁.volumeForm n).1 x b * b.det v)
  rw [← mul_assoc, div_mul_cancel₀ _ hne]

private theorem inChartAt_volumeForm_ne_zero {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p z (realFinBasis hn) ≠ 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let ep := extChartAt 𝓘(ℝ, E) p
  let x : M := ep.symm z
  intro h0
  rw [RoughForm.inChartAt_apply, show range (𝓘(ℝ, E) : E → E) = Set.univ from Set.range_id,
    mfderivWithin_univ] at h0
  have hx_src : x ∈ (chartAt E p).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E)) p]; exact ep.map_target hz
  have hmd_e : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ep x :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) (x := p)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hx_src)).mdifferentiableAt (by simp)
  have hmd_s : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ep.symm (ep x) := by
    rw [ep.right_inv hz]
    exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hev : (ep.symm ∘ ep) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono ((isOpen_extChartAt_source p).mem_nhds (ep.map_target hz))
      fun _ hw ↦ ep.left_inv hw
  have hcomp_id : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep.symm (ep x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (hmd_s.hasMFDerivAt.comp x hmd_e.hasMFDerivAt).mfderiv.symm.trans
      ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) (x := x)).congr_of_eventuallyEq hev).mfderiv
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep.symm z) := fun w ↦ by
    refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep x w, ?_⟩
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L w)
      hcomp_id
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep.symm (ep x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep x w) = w at h1
    have hepx : ep x = z := ep.right_inv hz
    revert h1; rw [hepx]; exact id
  let eqv : E ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ep.symm z).toLinearMap
      ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let bx : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := (realFinBasis hn).map eqv
  have hzero : (σ₁.volumeForm n).1 x = 0 := by
    ext v
    have hv := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v)
      (((σ₁.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det bx)
    change (σ₁.volumeForm n).1 x v = (σ₁.volumeForm n).1 x bx * bx.det v at hv
    have hbx : (σ₁.volumeForm n).1 x bx = 0 := h0
    rw [hv, hbx, zero_mul]; rfl
  exact hσ₁.isNondegenerate.volumeForm_apply_ne_zero hnR x hzero

private theorem topFormRatio_inChartAt_eq {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n))
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    topFormRatio σ₁ hn β ((extChartAt 𝓘(ℝ, E) p).symm z) =
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) β.1 p z (realFinBasis hn) /
        RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p z (realFinBasis hn) := by
  have heval : RoughForm.inChartAt (I := 𝓘(ℝ, E)) β.1 p z (realFinBasis hn) =
      topFormRatio σ₁ hn β ((extChartAt 𝓘(ℝ, E) p).symm z) *
        RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p z (realFinBasis hn) := by
    rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply,
      topForm_eq_topFormRatio_smul hσ₁ hn β ((extChartAt 𝓘(ℝ, E) p).symm z),
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [heval, mul_div_cancel_right₀ _ (inChartAt_volumeForm_ne_zero hσ₁ hn p hz)]

private theorem continuous_topFormRatio {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    Continuous (topFormRatio σ₁ hn β) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := realFinBasis hn
  rw [continuous_iff_continuousAt]; intro p
  let ep := extChartAt 𝓘(ℝ, E) p
  have hnum := (evalAltCLM b).continuous.comp_continuousOn (β.isSmoothForm.continuousOn_inChartAt p)
  have hden := (evalAltCLM b).continuous.comp_continuousOn
    ((σ₁.volumeForm n).isSmoothForm.continuousOn_inChartAt p)
  have hquot_at :=
    (hnum.continuousAt ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))).div
      (hden.continuousAt ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)))
      (inChartAt_volumeForm_ne_zero hσ₁ hn p (mem_extChartAt_target p))
  refine (hquot_at.comp (continuousAt_extChartAt (H := E) (I := 𝓘(ℝ, E)) p)).congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, E)) p)] with x hx
  have h := topFormRatio_inChartAt_eq hσ₁ hn β p (ep.map_source hx)
  rw [ep.left_inv hx] at h; exact h.symm

private theorem tendstoUniformly_topFormRatio_of_locallyUniformChartLim [CompactSpace M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)}
    (hα : LocallyUniformChartLim α α₀) :
    TendstoUniformly (fun k ↦ topFormRatio σ₁ hn (α k)) (topFormRatio σ₁ hn α₀) atTop := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := realFinBasis hn
  have hloc : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      TendstoUniformlyOn (fun k ↦ topFormRatio σ₁ hn (α k)) (topFormRatio σ₁ hn α₀) atTop U :=
    fun p ↦ by
      obtain ⟨r, hr, hsub, hu⟩ := hα p
      let ep := extChartAt 𝓘(ℝ, E) p
      let K : Set E := closedBall (ep p) r
      let U : Set M := ep.source ∩ ep ⁻¹' ball (ep p) r
      have hU_open : IsOpen U := (continuousOn_extChartAt (I := 𝓘(ℝ, E)) p).isOpen_inter_preimage
        (isOpen_extChartAt_source p) isOpen_ball
      have hnum_unif := (evalAltCLM b).uniformContinuous.comp_tendstoUniformlyOn hu
      have hden_cont := ((evalAltCLM b).continuous.comp_continuousOn
        ((σ₁.volumeForm n).isSmoothForm.continuousOn_inChartAt p)).mono hsub
      have hquot_unif := tendstoUniformlyOn_comp_continuousOn (isCompact_closedBall _ _)
        (isOpen_ne.preimage continuous_snd)
        ((((evalAltCLM b).continuous.comp_continuousOn
          (α₀.isSmoothForm.continuousOn_inChartAt p)).mono hsub).prodMk hden_cont)
        (fun z hz ↦ inChartAt_volumeForm_ne_zero hσ₁ hn p (hsub hz))
        (tendstoUniformlyOn_prodMk hnum_unif
          (tendstoUniformlyOn_const_aux
            (fun z ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p z b) K))
        (continuousOn_fst.div continuousOn_snd fun _ hq ↦ hq)
      refine ⟨U, hU_open, ⟨mem_extChartAt_source p, mem_ball_self hr⟩,
        Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hquot_unif ε hε] with k hk x hx
      have hmemK : ep x ∈ K := ball_subset_closedBall hx.2
      have hreq (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
          topFormRatio σ₁ hn β x =
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) β.1 p (ep x) b /
              RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p (ep x) b := by
        have h := topFormRatio_inChartAt_eq hσ₁ hn β p (hsub hmemK); rwa [ep.left_inv hx.1] at h
      have hhk : dist
          (RoughForm.inChartAt (I := 𝓘(ℝ, E)) α₀.1 p (ep x) b /
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p (ep x) b)
          (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (α k).1 p (ep x) b /
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ₁.volumeForm n).1 p (ep x) b) < ε :=
        hk (ep x) hmemK
      simpa only [← hreq α₀, ← hreq (α k)] using hhk
  choose U hU_open hpU hU_unif using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  exact tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_biUnion_aux t fun a _ ↦ hU_unif a).mono ht)

private theorem tendsto_integralTopForm_of_locallyUniformChartLim [CompactSpace M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {α : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)} {α₀ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)}
    (hα : LocallyUniformChartLim α α₀) :
    Tendsto (fun k ↦ integralTopForm (complexOrientationFin E M hn) (α k).1)
      atTop (𝓝 (integralTopForm (complexOrientationFin E M hn) α₀.1)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hrewrite (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
      integralTopForm (complexOrientationFin E M hn) β.1 =
        ∫ x : KahlerSpace hσ₁, topFormRatio σ₁ hn β x.ofWithMetric ∂kahlerVolume hσ₁ := by
    rw [show β.1 = fun x ↦ topFormRatio σ₁ hn β x • (σ₁.volumeForm n).1 x from
      funext (topForm_eq_topFormRatio_smul hσ₁ hn β)]
    exact integralTopForm_smul_volumeForm_eq_integral_withMetric hσ₁ hn
      (continuous_topFormRatio hσ₁ hn β)
  simp_rw [hrewrite]
  have hunif := Metric.tendstoUniformly_iff.1
    (tendstoUniformly_topFormRatio_of_locallyUniformChartLim hσ₁ hn hα)
  rw [Metric.tendsto_atTop]; intro ε hε
  let V : ℝ := (kahlerVolume hσ₁).real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif (ε / (V + 1)) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hint (β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) : Integrable
      (fun x : KahlerSpace hσ₁ ↦ topFormRatio σ₁ hn β x.ofWithMetric) (kahlerVolume hσ₁) :=
    ((continuous_topFormRatio hσ₁ hn β).comp
      WithMetric.continuous_ofWithMetric).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hint (α k)) (hint α₀), ← Real.norm_eq_abs]
  have hbound (x : KahlerSpace hσ₁) :
      ‖topFormRatio σ₁ hn (α k) x.ofWithMetric - topFormRatio σ₁ hn α₀ x.ofWithMetric‖ ≤
        ε / (V + 1) := by
    have h1 := hN k hk x.ofWithMetric; rw [Real.dist_eq, abs_sub_comm] at h1
    simpa only [Real.norm_eq_abs] using h1.le
  calc ‖∫ x : KahlerSpace hσ₁,
        (topFormRatio σ₁ hn (α k) x.ofWithMetric - topFormRatio σ₁ hn α₀ x.ofWithMetric)
        ∂kahlerVolume hσ₁‖
      ≤ (ε / (V + 1)) * V := by
        simpa only [V, Measure.real_def] using
          norm_integral_le_of_norm_le_const (ae_of_all _ hbound)
    _ < (ε / (V + 1)) * (V + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Continuity of Aubin's `J`-functional along a `DiffeomorphWeakWhitney`-convergent sequence
of biholomorphisms**: if `g k → g₀` in `TauCeti.DiffeomorphWeakWhitney`, then
`σ₁.archimedeanAubinJ hn 0 (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph (g k)) hn)` converges
to its value at `g₀`. -/
theorem tendsto_archimedeanAubinJ_neg_logVolumeRatio_of_tendsto_diffeomorph
    [CompactSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {g : ℕ → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M} {g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M}
    (hg : Filter.Tendsto g Filter.atTop (nhds g₀)) :
    Filter.Tendsto
      (fun k ↦ σ₁.archimedeanAubinJ hn 0
        (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph (g k)) hn))
      Filter.atTop
      (nhds (σ₁.archimedeanAubinJ hn 0
        (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn))) := by
  let φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦
    -logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph (g k)) hn
  let φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    -logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn
  have hτ_lim := locallyUniformChartLim_mpullback hg σ₂
  have hvol_lim : LocallyUniformChartLim
      (fun k ↦ SmoothTwoForm.volumeForm
        (SmoothForm.mpullback (g k) ((g k).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂) n)
      (SmoothTwoForm.volumeForm
        (SmoothForm.mpullback g₀ (g₀.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂) n) := by
    have hvf (τ : SmoothTwoForm 𝓘(ℝ, E) M) : τ.volumeForm n = (n.factorial : ℝ)⁻¹ • τ.wedgePow n :=
      by ext x v; simp [SmoothTwoForm.volumeForm_apply]
    simp_rw [hvf]; exact locallyUniformChartLim_smul _ (locallyUniformChartLim_wedgePow hτ_lim n)
  have hvr_unif : TendstoUniformly
      (fun k ↦ volumeRatioFun σ₁
        (SmoothForm.mpullback (g k) ((g k).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂) hn)
      (volumeRatioFun σ₁
        (SmoothForm.mpullback g₀ (g₀.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂) hn)
      atTop := tendstoUniformly_topFormRatio_of_locallyUniformChartLim hσ₁ hn hvol_lim
  have hφ_unif : TendstoUniformly (fun k x ↦ φ k x) φ₀ atTop :=
    tendstoUniformlyOn_univ.1 <| tendstoUniformlyOn_comp_continuousOn (Φ := fun t : ℝ ↦ -Real.log t)
      isCompact_univ isOpen_Ioi
      (contMDiff_volumeRatioFun hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn).continuous.continuousOn
      (fun x _ ↦ volumeRatioFun_pos hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn x)
      (tendstoUniformlyOn_univ.2 hvr_unif) (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).neg
  have hpert_eq (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
      σ₁.perturbedForm (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph Φ) hn) =
        (σ₁ - hσ₁.ricciForm) +
          SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
            hσ₂.ricciForm := by
    rw [SmoothTwoForm.perturbedForm_def, map_neg,
      ← ricciForm_sub_eq_neg_realIDelDelBar_logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph Φ) hn,
      hσ₂.ricciForm_mpullback Φ]; abel
  have hpert_lim :
      LocallyUniformChartLim (fun k ↦ σ₁.perturbedForm (φ k)) (σ₁.perturbedForm φ₀) := by
    dsimp only [φ, φ₀]; simp_rw [hpert_eq]
    exact locallyUniformChartLim_add (locallyUniformChartLim_const _)
      (locallyUniformChartLim_mpullback hg hσ₂.ricciForm)
  simp_rw [SmoothTwoForm.archimedeanAubinJ_def, SmoothTwoForm.archimedeanMongeAmpereEnergy_def]
  have hneg_φ_unif : TendstoUniformly (fun k x ↦ ((0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) - φ k) x)
      (fun x ↦ ((0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) - φ₀) x) atTop := by
    have h1 := Metric.tendstoUniformlyOn_iff.1 <| tendstoUniformlyOn_comp_continuousOn
      (Φ := fun t : ℝ ↦ -t) isCompact_univ isOpen_univ φ₀.contMDiff.continuous.continuousOn
      (fun _ _ ↦ mem_univ _) (tendstoUniformlyOn_univ.2 hφ_unif) continuous_neg.continuousOn
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ (h1 ε hε).mono fun _ hk x ↦ ?_
    simpa only [ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, ContMDiffMap.coe_neg,
      Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, zero_sub] using hk x (mem_univ x)
  have hterm1 := tendsto_integralTopForm_of_locallyUniformChartLim hσ₁ hn
    (locallyUniformChartLim_funSMul (f := fun k ↦ 0 - φ k) (f₀ := 0 - φ₀) hneg_φ_unif
      (locallyUniformChartLim_wedgePow hpert_lim n))
  have hdeg (j : Fin (n + 1)) : 2 * j.val + 2 * (n - j.val) = 2 * n := by omega
  have hterm_j (j : Fin (n + 1)) := tendsto_integralTopForm_of_locallyUniformChartLim hσ₁ hn
    (locallyUniformChartLim_cast (hdeg j)
      (locallyUniformChartLim_funSMul hφ_unif
        (locallyUniformChartLim_wedge (locallyUniformChartLim_wedgePow hpert_lim j.val)
          (locallyUniformChartLim_const (σ₁.wedgePow (n - j.val))))))
  have hsum_tend := tendsto_finset_sum_aux Finset.univ fun j _ ↦ hterm_j j
  exact (hterm1.const_mul _).sub (tendsto_const_nhds.sub (hsum_tend.const_mul _))

end AubinJContinuity
end BandoMabuchi
end TauCeti
end
