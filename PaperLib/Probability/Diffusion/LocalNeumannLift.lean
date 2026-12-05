/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannWeak

import Mathlib.MeasureTheory.Measure.OpenPos
import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryCutoff
import PaperLib.Analysis.ParabolicEllipticSchauder.ChartAssembly
import PaperLib.Probability.Diffusion.DefiningGraphBridge
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Screened Neumann $C^2_c$ Lifts on Possibly Unbounded $C^{2,\alpha}$ Domains

This module establishes the elliptic boundary-regularity and test-function lifting infrastructure
for the Stroock–Varadhan reflected Brownian submartingale problem on general (possibly unbounded)
open Euclidean domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with uniformly $C^{2,\alpha}$
defining-function boundaries ($\alpha \in (0, 1)$):

1. **Global $H^1(\Omega)$ Lax–Milgram weak solution on possibly unbounded domains**: proves
   existence, uniqueness, and $\|u\|_{L^\infty(\Omega)} \le M_g / \lambda$ for weak solutions of
   $-\Delta u + 2\lambda u = 2 g$ with compactly supported forcing $g$.
2. **Consistent compact-ball $C^2_c(\mathbb{R}^d)$ lifts**: glues interior smooth representatives
   and even-reflected conormal boundary Schauder lifts to a continuous representative
   $u_{\mathrm{cl}}$ on $\overline{\Omega}$ bounded by $M_g / \lambda$, and builds for each $R > 0$
   a lift $V_R \in C^2_c(\mathbb{R}^d)$ agreeing with $u_{\mathrm{cl}}$ on $\overline{\Omega} \cap
   B(0, R + 3/2)$ and solving the screened Neumann problem on $\overline{\Omega} \cap
   \overline{B(0, R + 1)}$.
3. **Outer-annulus defining-function barrier and global test pairs**: adds a nonnegative defining
   barrier $\Phi_R$ supported outside $\overline{B(0, R)}$ to produce globally admissible test
   pairs $\psi_R^\pm \in C^2_c(\mathbb{R}^d)$ with $\langle \nabla\psi_R^\pm, \mathbf{n}_\Omega
   \rangle \ge 0$ across all of $\partial\Omega$.

## Main results

* `PaperLib.ProbabilityTheory.exists_weakScreenedNeumann_unbounded`
* `PaperLib.ProbabilityTheory.exists_compactBall_neumann_lift`
* `PaperLib.ProbabilityTheory.exists_screenedNeumann_testPair`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, Berlin, reprint of the 1998 edition, 2001.
* D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary conditions*, Comm. Pure
  Appl. Math. **24** (1971), 147–225.

## Tags

reflected Brownian motion, Neumann problem, Schauder regularity, conormal chart, submartingale
problem
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open _root_.ProbabilityTheory TauCeti TauCeti.PDE
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal
open scoped Gradient InnerProductSpace Laplacian Matrix NNReal

namespace PaperLib.ProbabilityTheory

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Global $H^1(\Omega)$ Weak Screened Neumann Solution on Arbitrary Open Domains -/

section UnboundedWeakNeumann

private noncomputable local instance instNormedAddCommGroupW1pOpen {d : ℕ} {Ω : Opens (Euc d)} :
  NormedAddCommGroup (W1p volume Ω 2) := inferInstance

private noncomputable local instance instInnerProductSpaceW1pOpen {d : ℕ} {Ω : Opens (Euc d)} :
  InnerProductSpace ℝ (W1p volume Ω 2) := inferInstance

/-- On any (possibly unbounded) open domain $\Omega \subseteq \mathbb{R}^d$, for $\lambda > 0$
and any compactly supported continuous forcing $g$ bounded by $M_g \ge 0$, there exists a unique
weak solution $u \in H^1(\Omega)$ of $-\Delta u + 2\lambda u = 2 g$, and $|u| \le M_g / \lambda$
almost everywhere on $\Omega$. -/
theorem exists_weakScreenedNeumann_unbounded {d : ℕ} {lam Mg : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin
  d))} (hΩ : IsOpen Ω) (hlam : 0 < lam) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
  (hg_cpt : HasCompactSupport g) (hMg : 0 ≤ Mg) (hg_bd : ∀ x, |g x| ≤ Mg) : ∃ u : W1p volume ⟨Ω,
  hΩ⟩ 2, IsWeakScreenedNeumannSolution (2 * lam) (fun x ↦ 2 * g x) u ∧ (∀ v : W1p volume ⟨Ω, hΩ⟩ 2,
  IsWeakScreenedNeumannSolution (2 * lam) (fun x ↦ 2 * g x) v → v = u) ∧ (∀ᵐ x ∂volume.restrict Ω,
  |W1p.value u x| ≤ Mg / lam) := by
  let Ω_op : Opens (Euc d) := ⟨Ω, hΩ⟩
  let g₂ : Euc d → ℝ := fun x ↦ 2 * g x
  have h2lam : 0 < 2 * lam := by positivity
  have hg₂_memLp : MemLp g₂ 2 (volume.restrict (Ω_op : Set (Euc d))) := ((continuous_const.mul
    hg_cont).memLp_of_hasCompactSupport (hg_cpt.comp_left (mul_zero 2))).restrict Ω
  set gL2 : Lp ℝ 2 (volume.restrict (Ω_op : Set (Euc d))) := hg₂_memLp.toLp g₂
  let ell : StrongDual ℝ (W1p volume Ω_op 2) := (innerSL ℝ gL2).comp W1p.valueL
  have hmem_top : MemLp (fun _ : Euc d ↦ energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) 0 (2 *
    lam)) ⊤ (volume.restrict (Ω_op : Set (Euc d))) := memLp_top_const _
  have hcoer : IsCoercive (energyFormH1L (mu := volume) (Omega := Ω_op) (a := fun _ ↦ (1 : Matrix
    (Fin d) (Fin d) ℝ)) (b := 0) (c := fun _ ↦ 2 * lam) hmem_top) := by
    refine ⟨min 1 (2 * lam), lt_min zero_lt_one h2lam, fun w ↦ ?_⟩
    rw [energyFormH1L_apply, energyFormH1_def]; simp only [Pi.zero_apply]
    have h1 : Integrable (fun x ↦ ‖W1p.gradient w x‖ ^ 2) (volume.restrict (Ω_op : Set (Euc d))) :=
      (Lp.memLp (W1p.gradient w)).norm.integrable_sq
    have h2 : Integrable (fun x ↦ (2 * lam) * (W1p.value w x) ^ 2) (volume.restrict (Ω_op : Set
      (Euc d))) := by
      have hv := (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.value w)).aestronglyMeasurable).1
        (Lp.memLp (W1p.value w))
      exact (hv.congr (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, sq_abs])).const_mul (2 * lam)
    have hself : (∫ x in (Ω_op : Set (Euc d)), energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) 0 (2
      * lam) (jetField w x) (jetField w x)) = ‖W1p.gradient w‖ ^ 2 + (2 * lam) * ‖W1p.value w‖ ^ 2
      := by
      calc _ = ∫ x in (Ω_op : Set (Euc d)), (‖W1p.gradient w x‖ ^ 2 + (2 * lam) * (W1p.value w x) ^
          2) := integral_congr_ae (Eventually.of_forall fun x ↦ by
              simpa [jetField_apply] using energyIntegrand_one_zero_mass_self (2 * lam) (jetField w
                x))
        _ = (∫ x in (Ω_op : Set (Euc d)), ‖W1p.gradient w x‖ ^ 2) + (2 * lam) * ∫ x in (Ω_op : Set
          (Euc d)), (W1p.value w x) ^ 2 := by rw [integral_add h1 h2, integral_const_mul]
        _ = ‖W1p.gradient w‖ ^ 2 + (2 * lam) * ‖W1p.value w‖ ^ 2 := by
            rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
              W1p.integral_value_sq_eq_norm_value_sq]
    rw [hself]; have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
    have hg1 := mul_le_mul_of_nonneg_right (min_le_left 1 (2 * lam)) (sq_nonneg ‖W1p.gradient w‖)
    have hg2 := mul_le_mul_of_nonneg_right (min_le_right 1 (2 * lam)) (sq_nonneg ‖W1p.value w‖)
    have hexp : min 1 (2 * lam) * ‖w‖ * ‖w‖ = min 1 (2 * lam) * ‖W1p.value w‖ ^ 2 + min 1 (2 * lam)
      * ‖W1p.gradient w‖ ^ 2 := by linear_combination min 1 (2 * lam) * hsq
    linarith [hexp, hg1, hg2]
  let u : W1p volume Ω_op 2 := hcoer.solutionOfFunctional ell
  have hu_sol : IsWeakScreenedNeumannSolution (2 * lam) g₂ u := by
    refine isWeakScreenedNeumannSolution_iff.mpr fun v ↦ ?_
    have h := hcoer.apply_solutionOfFunctional_eq ell v; rw [energyFormH1L_apply] at h; rw [h]
    simp only [ell, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply]
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg₂_memLp.coeFn_toLp] with x hgx
    have hgx' : gL2 x = g₂ x := hgx; rw [hgx']; simp [RCLike.inner_apply, mul_comm]
  have hg₂_abs : ∀ᵐ x ∂volume.restrict (Ω_op : Set (Euc d)), |g₂ x| ≤ 2 * Mg :=
    Eventually.of_forall fun x ↦ by
      dsimp only [g₂]; rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (hg_bd x) zero_le_two
  have hlinf := ae_abs_value_le_of_isWeakScreenedNeumannSolution h2lam (mul_nonneg zero_le_two hMg)
    hg₂_memLp hg₂_abs hu_sol
  refine ⟨u, hu_sol, fun v hv ↦ eq_of_isWeakScreenedNeumannSolution h2lam hv hu_sol, ?_⟩
  change ∀ᵐ x ∂volume.restrict (Ω_op : Set (Euc d)), |W1p.value u x| ≤ Mg / lam
  simpa only [mul_div_mul_left Mg lam two_ne_zero] using hlinf

end UnboundedWeakNeumann

/-! ### 2. Interior Smoothness and Open-to-Closure Extension Helpers -/

section InteriorAndClosureHelpers

private lemma le_zero_on_closure_inter_open {E : Type*} [TopologicalSpace E] {Ω U : Set E} (hU :
  IsOpen U) {h : E → ℝ} (hh : ContinuousOn h U) (hΩ : ∀ x ∈ Ω ∩ U, h x ≤ 0) : ∀ x ∈ closure Ω ∩ U,
  h x ≤ 0 := fun x ⟨hx_cl, hx_U⟩ ↦ by
  by_contra hnot
  obtain ⟨w, hw_UO, hw_Ω⟩ := mem_closure_iff.mp hx_cl _ (hh.isOpen_inter_preimage hU isOpen_Ioi)
    ⟨hx_U, lt_of_not_ge hnot⟩
  linarith [hΩ w ⟨hw_Ω, hw_UO.1⟩, show 0 < h w from hw_UO.2]

private lemma eqOn_closure_inter_open {E : Type*} [TopologicalSpace E] {Ω U : Set E} (hU : IsOpen
  U) {f₁ f₂ : E → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U) (hΩ : ∀ x ∈ Ω ∩ U, f₁ x =
  f₂ x) : ∀ x ∈ closure Ω ∩ U, f₁ x = f₂ x := fun x hx ↦ sub_eq_zero.mp <| abs_nonpos_iff.mp <|
  le_zero_on_closure_inter_open hU (continuous_abs.comp_continuousOn (hf₁.sub hf₂))
      (fun w hw ↦ by simp [hΩ w hw]) x hx

private lemma exists_interior_smooth_rep {d : ℕ} {lam Mu : ℝ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
  (_hlam : 0 < lam) {g : Euc d → ℝ} (hg_cd : ContDiff ℝ ∞ g) {u : W1p volume ⟨Ω, hΩ⟩ 2} (hu :
  IsWeakScreenedNeumannSolution (2 * lam) (fun x ↦ 2 * g x) u) (hu_linf : ∀ᵐ x ∂volume.restrict Ω,
  |W1p.value u x| ≤ Mu) : ∃ u_int : Euc d → ℝ, ContDiffOn ℝ ∞ u_int Ω ∧ W1p.value u
  =ᵐ[volume.restrict Ω] u_int ∧ (∀ x ∈ Ω, |u_int x| ≤ Mu) := by
  let Ω_op : Opens (Euc d) := ⟨Ω, hΩ⟩
  let g₂ : Euc d → ℝ := fun x ↦ 2 * g x
  have hg₂_cd : ContDiff ℝ ∞ g₂ := contDiff_const.mul hg_cd
  obtain ⟨u_int, hu_cd, hu_ae⟩ := UniformlyEllipticOn.exists_contDiffOn_ae_eq (Omega := Ω_op) (A :=
    (1 : Matrix (Fin d) (Fin d) ℝ)) (lam := 1) zero_lt_one (fun ξ ↦ by
      rw [Matrix.one_mulVec, one_mul, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
    (contDiffOn_const (c := (0 : Euc d))) contDiffOn_const (f := g₂)
    (fun x hx ↦ ⟨⟨ball x 1 ∩ Ω, isOpen_ball.inter hΩ⟩, ⟨mem_ball_self zero_lt_one, hx⟩, fun k ↦
      Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ (hg₂_cd.of_le (by simp)
      ).contDiffOn (isCompact_closedBall x 1) (inter_subset_left.trans ball_subset_closedBall)
      (subset_univ _)⟩)
    (fun v ↦ (isWeakScreenedNeumannSolution_iff.mp hu) (v : W1p volume Ω_op 2))
  refine ⟨u_int, hu_cd, hu_ae, fun x hx ↦ ?_⟩
  by_contra hnot
  let U_gt : Set (Euc d) := Ω ∩ (fun w ↦ |u_int w|) ⁻¹' Ioi Mu
  have hpos : 0 < volume U_gt := ((continuous_abs.comp_continuousOn
    hu_cd.continuousOn).isOpen_inter_preimage hΩ isOpen_Ioi).measure_pos volume ⟨x, hx,
    lt_of_not_ge hnot⟩
  have hae_int : ∀ᵐ w ∂volume.restrict Ω, |u_int w| ≤ Mu := by
    filter_upwards [hu_ae, hu_linf] with w h1 h2; rw [← h1]; exact h2
  rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet] at hae_int
  have hsub : U_gt ⊆ {w | ¬ |u_int w| ≤ Mu} ∩ Ω := fun w hw ↦ ⟨not_le.mpr hw.2, hw.1⟩
  exact hpos.ne' (measure_mono_null hsub hae_int)

private lemma hasCompactSupport_sum_univ {d : ℕ} {ι : Type*} [Fintype ι] {f : ι → Euc d → ℝ} (hf :
  ∀ i, HasCompactSupport (f i)) : HasCompactSupport (fun x ↦ ∑ i : ι, f i x) :=
  HasCompactSupport.of_support_subset_isCompact (Finset.univ.isCompact_biUnion fun i _ ↦ (hf
  i).isCompact) fun x hx ↦ by
      by_contra hnot
      exact hx (Finset.sum_eq_zero fun i _ ↦ image_eq_zero_of_notMem_tsupport fun hi ↦ hnot
        (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩))

end InteriorAndClosureHelpers

/-! ### 3. Conormal Reflection and Boundary $C^{2,\alpha}$ Lift on Unbounded Domains -/

section UnboundedConormalLift

private lemma continuous_verticalCoord_succ (m : ℕ) : Continuous (verticalCoord (n := m + 1)) := by
  rw [show (verticalCoord (n := m + 1)) = ⇑(verticalCLM m) from funext fun y ↦ (verticalCLM_apply m
    y).symm]
  exact (verticalCLM m).continuous

private lemma measurePreserving_vertReflect_restrict_local (m : ℕ) {s t : Set (Euc (m + 1))} (hpre
  : s = scrVertRefl m ⁻¹' t) : MeasurePreserving (scrVertRefl m) (volume.restrict s)
  (volume.restrict t) := hpre ▸ (scr_mp_vertReflect m).restrict_preimage_emb (scrVertRefl
  m).toHomeomorph.measurableEmbedding t

private lemma measurePreserving_vertReflect_pos_neg_local (m : ℕ) (r : ℝ) : MeasurePreserving
  (scrVertRefl m) (volume.restrict (ball (0 : Euc (m + 1)) r ∩ {y | 0 < verticalCoord y}))
  (volume.restrict (ball (0 : Euc (m + 1)) r ∩ {y | verticalCoord y < 0})) :=
  measurePreserving_vertReflect_restrict_local m (by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, verticalCoord_vertReflect]
    exact ⟨fun ⟨hB, hP⟩ ↦ ⟨mem_ball_vertReflect.mpr hB, by linarith⟩,
      fun ⟨hB, hN⟩ ↦ ⟨mem_ball_vertReflect.mp hB, by linarith⟩⟩)

private lemma measurePreserving_vertReflect_neg_pos_local (m : ℕ) (r : ℝ) : MeasurePreserving
  (scrVertRefl m) (volume.restrict (ball (0 : Euc (m + 1)) r ∩ {y | verticalCoord y < 0}))
  (volume.restrict (ball (0 : Euc (m + 1)) r ∩ {y | 0 < verticalCoord y})) :=
  measurePreserving_vertReflect_restrict_local m (by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, verticalCoord_vertReflect]
    exact ⟨fun ⟨hB, hN⟩ ↦ ⟨mem_ball_vertReflect.mpr hB, by linarith⟩,
      fun ⟨hB, hP⟩ ↦ ⟨mem_ball_vertReflect.mp hB, by linarith⟩⟩)

private lemma upper_union_lower_ae_eq_ball_local (m : ℕ) (r : ℝ) : ((ball (0 : Euc (m + 1)) r ∩ {y
  | 0 < verticalCoord y}) ∪ (ball (0 : Euc (m + 1)) r ∩ {y | verticalCoord y < 0})) =ᵐ[volume] ball
  (0 : Euc (m + 1)) r := by
  have hdiff : ball (0 : Euc (m + 1)) r \ ((ball 0 r ∩ {y | 0 < verticalCoord y}) ∪ (ball 0 r ∩ {y
    | verticalCoord y < 0})) ⊆ {y | verticalCoord y = 0} := fun y ⟨hyB, hnot⟩ ↦ by
    rcases lt_trichotomy (verticalCoord y) 0 with hlt | heq | hgt
    · exact absurd (Or.inr ⟨hyB, hlt⟩) hnot
    · exact heq
    · exact absurd (Or.inl ⟨hyB, hgt⟩) hnot
  exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (union_subset inter_subset_left
    inter_subset_left), measure_empty], measure_mono_null hdiff (volume_verticalCoord_eq_zero m)⟩

private lemma evenReflected_pos_identity_unbounded {m : ℕ} {θ lam₂ : ℝ} {Ω : Set (Euc (m + 1))} (hΩ
  : IsOpen Ω) {z : Euc (m + 1)} (χ : ConormalChart m θ Ω z) {f_rhs : Euc (m + 1) → ℝ} {u : W1p
  volume ⟨Ω, hΩ⟩ 2} (hu : IsWeakScreenedNeumannSolution lam₂ f_rhs u) {u_hat : W1p volume ⟨ball (0
  : Euc (m + 1)) (3 / 4 * χ.radius), isOpen_ball⟩ 2} (hv_pos : W1p.value u_hat =ᵐ[volume.restrict
  (ball (0 : Euc (m + 1)) (3 / 4 * χ.radius) ∩ {y | 0 < verticalCoord y})] fun y ↦ W1p.value u
  (χ.map y)) (hg_pos : W1p.gradient u_hat =ᵐ[volume.restrict (ball (0 : Euc (m + 1)) (3 / 4 *
  χ.radius) ∩ {y | 0 < verticalCoord y})] fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map
  y))) (φ : 𝓓(⟨ball (0 : Euc (m + 1)) (3 / 4 * χ.radius), isOpen_ball⟩, ℝ)) : ∫ y in ball (0 : Euc
  (m + 1)) (3 / 4 * χ.radius) ∩ {y | 0 < verticalCoord y}, (matrixBilinearForm
  (χ.reflectedPrincipal y) (∇ (fun w ↦ (φ : Euc (m + 1) → ℝ) w + (φ : Euc (m + 1) → ℝ) (scrVertRefl
  m w)) y) (W1p.gradient u_hat y) + lam₂ * χ.reflectedJacobian y * W1p.value u_hat y * ((φ : Euc (m
  + 1) → ℝ) y + (φ : Euc (m + 1) → ℝ) (scrVertRefl m y))) = ∫ y in ball (0 : Euc (m + 1)) (3 / 4 *
  χ.radius) ∩ {y | 0 < verticalCoord y}, (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) * ((φ
  : Euc (m + 1) → ℝ) y + (φ : Euc (m + 1) → ℝ) (scrVertRefl m y)) := by
  let r₁ : ℝ := χ.radius; let r₂ : ℝ := 3 / 4 * r₁
  have hr₂_lt : r₂ < r₁ := by dsimp only [r₂]; linarith [χ.radius_pos]
  let B₂_pos : Set (Euc (m + 1)) := ball (0 : Euc (m + 1)) r₂ ∩ {y | 0 < verticalCoord y}
  have hpos_open : IsOpen B₂_pos := isOpen_ball.inter (isOpen_lt continuous_const
    (continuous_verticalCoord_succ m))
  have hpos_meas : MeasurableSet B₂_pos := hpos_open.measurableSet
  have hpos_cball : B₂_pos ⊆ closedBall (0 : Euc (m + 1)) r₁ := inter_subset_left.trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂_lt.le))
  have hpos_maps : MapsTo χ.map B₂_pos Ω := fun y hy ↦ (χ.mem_domain_iff y (hpos_cball hy)).mpr
    hy.2
  have hpos_inj : InjOn χ.map B₂_pos := by
    rw [← χ.coe_homeomorph]; exact χ.homeomorph.injOn.mono (hpos_cball.trans
      χ.closedBall_subset_source)
  let ψ : Euc (m + 1) → ℝ := fun y ↦ φ y + φ (scrVertRefl m y)
  obtain ⟨v, hv_cd2, hv_cpt, hv_off, hv_on⟩ := exists_symmetrized_pushforward_cpt χ hr₂_lt φ
  obtain ⟨v_top, hv_top_val, hv_top_grad, -, -⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2) (hv_cd2.of_le
    one_le_two) hv_cpt
  let Ω_op : Opens (Euc (m + 1)) := ⟨Ω, hΩ⟩
  let v_sob : W1p volume Ω_op 2 := W1p.restrictL (le_top : Ω_op ≤ ⊤) v_top
  have hv_val : W1p.value v_sob =ᵐ[volume.restrict Ω] v := (W1p.value_restrictL_ae (le_top : Ω_op ≤
    ⊤) v_top).trans (ae_restrict_of_ae hv_top_val)
  have hv_grad : W1p.gradient v_sob =ᵐ[volume.restrict Ω] ∇ v := (W1p.gradient_restrictL_ae (le_top
    : Ω_op ≤ ⊤) v_top).trans (ae_restrict_of_ae hv_top_grad)
  have hweak := (isWeakScreenedNeumannSolution_iff.mp hu) v_sob
  have himg_open : IsOpen (χ.map '' B₂_pos) := by
    rw [← χ.coe_homeomorph]
    exact χ.homeomorph.isOpen_image_of_subset_source hpos_open (hpos_cball.trans
      χ.closedBall_subset_source)
  have hpull_int : ∀ (F₁ F₂ : Euc (m + 1) → ℝ), (∀ᵐ x ∂volume.restrict Ω, F₁ x = F₂ x) → (∀ x ∈ Ω,
    x ∉ χ.map '' B₂_pos → F₂ x = 0) → ∫ x in Ω, F₁ x = ∫ y in B₂_pos, |(fderiv ℝ χ.map y).det| * F₂
    (χ.map y) := fun F₁ F₂ hae hoff ↦ by
      have hcongr : ∀ᵐ x ∂volume.restrict Ω, F₁ x = (χ.map '' B₂_pos).indicator F₂ x := by
        filter_upwards [hae, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
        rw [hx]; by_cases hxi : x ∈ χ.map '' B₂_pos
        · exact (indicator_of_mem hxi _).symm
        · rw [indicator_of_notMem hxi, hoff x hxΩ hxi]
      rw [integral_congr_ae hcongr, setIntegral_indicator himg_open.measurableSet,
        inter_eq_self_of_subset_right hpos_maps.image_subset,
        integral_image_eq_integral_abs_det_fderiv_smul volume hpos_meas (fun y _ ↦
        (χ.contDiff_map.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt) hpos_inj F₂]
      simp only [smul_eq_mul]
  have hlhs_pos : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 (fun _ ↦
    lam₂) u v_sob = ∫ y in B₂_pos, (matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y)
    (W1p.gradient u_hat y) + lam₂ * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) := by
    rw [energyFormH1_def]; change ∫ x in Ω, _ = _
    rw [hpull_int _ (fun w ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (∇ v w)
      (W1p.gradient u w) + lam₂ * W1p.value u w * v w)
      (by filter_upwards [hv_val, hv_grad] with x hxv hxg; simp [hxv, hxg])
      (fun x hxΩ hxi ↦ by rw [(hv_off x hxΩ hxi).1, (hv_off x hxΩ hxi).2]; simp)]
    refine setIntegral_congr_ae hpos_meas ?_
    filter_upwards [ae_restrict_iff' hpos_meas |>.mp hv_pos, ae_restrict_iff' hpos_meas |>.mp
      hg_pos] with y hvy hgy hy
    have hbil := matrixBilinearForm_pullbackPrincipal (Φ := χ.map) (fun _ ↦ (1 : Matrix (Fin (m +
      1)) (Fin (m + 1)) ℝ)) (χ.det_ne_zero_of_mem_closedBall (hpos_cball hy)) (∇ v (χ.map y))
      (W1p.gradient u (χ.map y))
    rw [mul_add, ← hbil, (hv_on y hy.1).1, (hv_on y hy.1).2, ← hvy hy, ← hgy hy, ←
      χ.reflectedPrincipal_of_nonneg hy.2.le,
      show |(fderiv ℝ χ.map y).det| = χ.reflectedJacobian y by
        rw [χ.reflectedJacobian_apply, vertFold_of_nonneg hy.2.le]]; ring
  have hrhs_pos : ∫ x in Ω, f_rhs x * W1p.value v_sob x = ∫ y in B₂_pos, (χ.reflectedJacobian y *
    χ.reflectedForcing f_rhs y) * ψ y := by
    rw [hpull_int _ (fun w ↦ f_rhs w * v w) (by filter_upwards [hv_val] with x hxv; rw [hxv])
      (fun x hxΩ hxi ↦ by rw [(hv_off x hxΩ hxi).1, mul_zero])]
    refine setIntegral_congr_fun hpos_meas fun y hy ↦ ?_
    rw [(hv_on y hy.1).1,
      show |(fderiv ℝ χ.map y).det| = χ.reflectedJacobian y by
        rw [χ.reflectedJacobian_apply, vertFold_of_nonneg hy.2.le],
      show f_rhs (χ.map y) = χ.reflectedForcing f_rhs y by
        rw [χ.reflectedForcing_apply, vertFold_of_nonneg hy.2.le]]; ring
  rw [← hlhs_pos, ← hrhs_pos]; exact hweak

private lemma exists_evenReflected_weakSolution_unbounded {m : ℕ} {θ lam₂ Mu : ℝ} {Ω : Set (Euc (m
  + 1))} (hΩ : IsOpen Ω) (hθ : 0 < θ ∧ θ < 1) {z : Euc (m + 1)} (χ : ConormalChart m θ Ω z) {f_rhs
  : Euc (m + 1) → ℝ} (hf_rhs : MemSpatialHolder θ Ω f_rhs) {u : W1p volume ⟨Ω, hΩ⟩ 2} (hu :
  IsWeakScreenedNeumannSolution lam₂ f_rhs u) (hu_linf : ∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤
  Mu) : ∃ u_hat : W1p volume ⟨ball (0 : Euc (m + 1)) (3 / 4 * χ.radius), isOpen_ball⟩ 2, (W1p.value
  u_hat =ᵐ[volume.restrict (ball (0 : Euc (m + 1)) (3 / 4 * χ.radius) ∩ {y | 0 < verticalCoord y})]
  fun y ↦ W1p.value u (χ.map y)) ∧ (W1p.value u_hat ∘ scrVertRefl m =ᵐ[volume.restrict (ball (0 :
  Euc (m + 1)) (3 / 4 * χ.radius))] W1p.value u_hat) ∧ (∀ᵐ y ∂volume.restrict (ball (0 : Euc (m +
  1)) (3 / 4 * χ.radius)),
        |W1p.value u_hat y| ≤ Mu) ∧
      (∀ φ : 𝓓(⟨ball (0 : Euc (m + 1)) (3 / 4 * χ.radius), isOpen_ball⟩, ℝ), energyFormH1
        χ.reflectedPrincipal 0 0 u_hat (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ y in ball (0 : Euc (m
        + 1)) (3 / 4 * χ.radius), (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y - (lam₂ *
        χ.reflectedJacobian y) * W1p.value u_hat y) * φ y) := by
  let r₁ : ℝ := χ.radius; let r₂ : ℝ := 3 / 4 * r₁
  have hr₂_lt : r₂ < r₁ := by dsimp only [r₂]; linarith [χ.radius_pos]
  let B₂ : Opens (Euc (m + 1)) := ⟨ball (0 : Euc (m + 1)) r₂, isOpen_ball⟩
  let B₂_pos : Set (Euc (m + 1)) := ball (0 : Euc (m + 1)) r₂ ∩ {y | 0 < verticalCoord y}
  let B₂_neg : Set (Euc (m + 1)) := ball (0 : Euc (m + 1)) r₂ ∩ {y | verticalCoord y < 0}
  have hpos_open : IsOpen B₂_pos := isOpen_ball.inter (isOpen_lt continuous_const
    (continuous_verticalCoord_succ m))
  have hneg_open : IsOpen B₂_neg := isOpen_ball.inter (isOpen_lt (continuous_verticalCoord_succ m)
    continuous_const)
  have hpos_meas : MeasurableSet B₂_pos := hpos_open.measurableSet
  have hneg_meas : MeasurableSet B₂_neg := hneg_open.measurableSet
  have hdisj : Disjoint B₂_pos B₂_neg := Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ ↦ lt_asymm (show 0 <
    verticalCoord y from hy1.2) (show verticalCoord y < 0 from hy2.2)
  have hunion_ae := upper_union_lower_ae_eq_ball_local m r₂
  have hmp_pos_neg := measurePreserving_vertReflect_pos_neg_local m r₂
  have hmp_neg_pos := measurePreserving_vertReflect_neg_pos_local m r₂
  have hB₂_cball : ball (0 : Euc (m + 1)) r₂ ⊆ closedBall (0 : Euc (m + 1)) r₁ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂_lt.le)
  have hpos_cball : B₂_pos ⊆ closedBall (0 : Euc (m + 1)) r₁ := inter_subset_left.trans hB₂_cball
  have hpos_maps : MapsTo χ.map B₂_pos Ω := fun y hy ↦ (χ.mem_domain_iff y (hpos_cball hy)).mpr
    hy.2
  have hpos_inj : InjOn χ.map B₂_pos := by
    rw [← χ.coe_homeomorph]; exact χ.homeomorph.injOn.mono (hpos_cball.trans
      χ.closedBall_subset_source)
  have hpos_diff : DifferentiableOn ℝ χ.map B₂_pos := (χ.contDiff_map.differentiable (by norm_num)
    ).differentiableOn
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower
  obtain ⟨u_hat, hv_pos, hg_pos, hv_neg, hg_neg⟩ := exists_evenReflected_sob_unbounded hΩ χ u
  let u_val : Euc (m + 1) → ℝ := W1p.value u_hat
  have heven_u : u_val ∘ scrVertRefl m =ᵐ[volume.restrict (ball (0 : Euc (m + 1)) r₂)] u_val := by
    change ∀ᵐ y ∂volume.restrict (ball (0 : Euc (m + 1)) r₂), u_val (scrVertRefl m y) = u_val y
    rw [← Measure.restrict_congr_set hunion_ae, Measure.restrict_union hdisj hneg_meas,
      ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hv_pos, hmp_pos_neg.quasiMeasurePreserving.ae hv_neg] with y h1 h2
      exact (show u_val (scrVertRefl m y) = W1p.value u (χ.map y) by
        simpa only [Function.comp_apply, scrVertRefl_scrVertRefl] using h2).trans h1.symm
    · filter_upwards [hv_neg, hmp_neg_pos.quasiMeasurePreserving.ae hv_pos] with y h1 h2
      exact h2.trans h1.symm
  have hmap_ac : Measure.map χ.map (volume.restrict B₂_pos) ≪ volume.restrict Ω :=
    Measure.absolutelyContinuous_of_le_smul (map_restrict_le_smul_restrict_of_differentiableOn
    volume hpos_open hpos_diff hpos_inj hpos_maps hc₀ (fun y hy ↦ hdet y (hpos_cball hy)))
  have hlinf_pos : ∀ᵐ y ∂volume.restrict B₂_pos, |u_val y| ≤ Mu := by
    filter_upwards [hv_pos, ae_comp_of_map_absolutelyContinuous
      (hpos_diff.continuousOn.aemeasurable hpos_meas) hmap_ac hu_linf] with y hvy hbd
    have hvy' : u_val y = W1p.value u (χ.map y) := hvy; rw [hvy']; exact hbd
  have hlinf_hat : ∀ᵐ y ∂volume.restrict (ball (0 : Euc (m + 1)) r₂), |u_val y| ≤ Mu := by
    rw [← Measure.restrict_congr_set hunion_ae, Measure.restrict_union hdisj hneg_meas,
      ae_add_measure_iff]
    refine ⟨hlinf_pos, ?_⟩
    filter_upwards [hv_neg, hmp_neg_pos.quasiMeasurePreserving.ae hv_pos,
      hmp_neg_pos.quasiMeasurePreserving.ae hlinf_pos] with y h1 h2 h3
    dsimp only [Function.comp_apply, u_val] at h2 h3 ⊢; rw [h1, ← h2]; exact h3
  refine ⟨u_hat, hv_pos, heven_u, hlinf_hat, fun φ ↦ ?_⟩
  let ψ : Euc (m + 1) → ℝ := fun y ↦ φ y + φ (scrVertRefl m y)
  have hψ_cd : ContDiff ℝ ∞ ψ := φ.contDiff.add (φ.contDiff.comp (scrVertRefl
    m).toContinuousLinearMap.contDiff)
  have hpos_id := evenReflected_pos_identity_unbounded hΩ χ hu hv_pos hg_pos φ
  obtain ⟨lam_A, Lam_A, hEll⟩ := χ.uniformlyEllipticOn_reflectedPrincipal
  have hA_meas : AEStronglyMeasurable χ.reflectedPrincipal (volume.restrict (ball (0 : Euc (m + 1))
    r₂)) := by
    have hcont_pi : ContinuousOn (fun y (i j : Fin (m + 1)) ↦ χ.reflectedPrincipal y i j) (ball (0
      : Euc (m + 1)) r₂) := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply i j).comp_continuousOn ((χ.continuousOn_reflectedPrincipal hθ.1.le
      hθ.2.le).mono hB₂_cball)
    exact continuous_id.comp_aestronglyMeasurable (hcont_pi.aestronglyMeasurable
      measurableSet_ball)
  obtain ⟨-, -, L_J, hLJ⟩ := χ.lipschitzOnWith_reflectedJacobian hθ.1.le hθ.2.le
  obtain ⟨_, _, hCg⟩ := χ.holderOnWith_reflectedForcing hθ.1.le hθ.2.le
  have hcont_Jg := (hCg f_rhs hf_rhs).2.continuousOn (Real.toNNReal_pos.mpr hθ.1)
  have hgrad_ψ : ∀ y, ∇ ψ y = ∇ (φ : Euc (m + 1) → ℝ) y + scrVertRefl m (∇ (φ : Euc (m + 1) → ℝ)
    (scrVertRefl m y)) := fun y ↦ by
    have hd1 := (φ.contDiff.differentiable (by norm_num) y).hasFDerivAt
    have hd2 := (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp y (scrVertRefl
      m).toContinuousLinearMap.hasFDerivAt
    have hdψ : HasFDerivAt ψ (fderiv ℝ (φ : Euc (m + 1) → ℝ) y +
      (fderiv ℝ (φ : Euc (m + 1) → ℝ) (scrVertRefl m y)).comp
        (scrVertRefl m).toContinuousLinearMap) y := hd1.add hd2
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hdψ.fderiv, add_apply,
      ContinuousLinearMap.comp_apply, inner_add_left,
      show (fderiv ℝ (φ : Euc (m + 1) → ℝ) y) w = ⟪∇ (φ : Euc (m + 1) → ℝ) y, w⟫_ℝ by
        simp [gradient, InnerProductSpace.toDual_symm_apply],
      show (fderiv ℝ (φ : Euc (m + 1) → ℝ) (scrVertRefl m y)) ((scrVertRefl
        m).toContinuousLinearMap w) =
        ⟪scrVertRefl m (∇ (φ : Euc (m + 1) → ℝ) (scrVertRefl m y)), w⟫_ℝ by
        rw [← (scrVertRefl m).inner_map_map, scrVertRefl_scrVertRefl]
        simp [gradient, InnerProductSpace.toDual_symm_apply]]
  have hae_A : ∀ᵐ y ∂volume.restrict (ball (0 : Euc (m + 1)) r₂), energyIntegrand
    (χ.reflectedPrincipal y) (0 : Euc (m + 1)) (0 : ℝ) (jetField u_hat y) (jetField
    (W1p.ofTestFunctionₗ volume B₂ 2 φ) y) = matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ :
    Euc (m + 1) → ℝ) y) (W1p.gradient u_hat y) := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with y hgy
    have hgy' : gradientTestFunctionLp (mu := volume) 2 φ y = ∇ (φ : Euc (m + 1) → ℝ) y := hgy
    simp only [jetField_apply, energyIntegrand_apply, matrixBilinearForm_apply, driftForm_apply,
      inner_zero_left, zero_mul, add_zero, massForm_apply]
    rw [W1p.gradient_ofTestFunctionₗ, hgy']
  have hint_A_B₂ : IntegrableOn (fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ : Euc (m
    + 1) → ℝ) y) (W1p.gradient u_hat y)) (ball (0 : Euc (m + 1)) r₂) volume := ((hEll.mono_set
    hB₂_cball).integrable_energyIntegrand_jetField hA_meas (b := 0) (c := 0) (beta := 0) (gamma :=
    0) aestronglyMeasurable_zero
      aestronglyMeasurable_zero (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u_hat
      (W1p.ofTestFunctionₗ volume B₂ 2 φ)).congr hae_A
  have hint_mass_B₂ : IntegrableOn (fun y ↦ (lam₂ * χ.reflectedJacobian y) * W1p.value u_hat y * (φ
    : Euc (m + 1) → ℝ) y) (ball (0 : Euc (m + 1)) r₂) volume := by
    have hmem2 := (((continuousOn_const (c := lam₂)).mul
      (hLJ.continuousOn.mono (closedBall_subset_closedBall hr₂_lt.le))).mul
      φ.contDiff.continuous.continuousOn).memLp_restrict_of_subset_isCompact (μ := volume)
      (isCompact_closedBall (0 : Euc (m + 1)) r₂) measurableSet_ball ball_subset_closedBall 2
    exact ((Lp.memLp (W1p.value u_hat)).integrable_mul hmem2).congr
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint_rhs_B₂ : IntegrableOn (fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) *
    (φ : Euc (m + 1) → ℝ) y) (ball (0 : Euc (m + 1)) r₂) volume := (((hcont_Jg.mono
    (closedBall_subset_closedBall hr₂_lt.le)).mul
    φ.contDiff.continuous.continuousOn).integrableOn_compact (isCompact_closedBall (0 : Euc (m +
    1)) r₂)).mono_set ball_subset_closedBall
  let G : Euc (m + 1) → ℝ := fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ : Euc (m +
    1) → ℝ) y) (W1p.gradient u_hat y) + (lam₂ * χ.reflectedJacobian y) * W1p.value u_hat y * (φ :
    Euc (m + 1) → ℝ) y - (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) * (φ : Euc (m + 1) →
    ℝ) y
  let G_refl : Euc (m + 1) → ℝ := fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y) (scrVertRefl
    m (∇ (φ : Euc (m + 1) → ℝ) (scrVertRefl m y))) (W1p.gradient u_hat y) + (lam₂ *
    χ.reflectedJacobian y) * W1p.value u_hat y * (φ : Euc (m + 1) → ℝ) (scrVertRefl m y) -
    (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) * (φ : Euc (m + 1) → ℝ) (scrVertRefl m y)
  have hint_AM : IntegrableOn (fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y)
    (∇ (φ : Euc (m + 1) → ℝ) y) (W1p.gradient u_hat y) +
    (lam₂ * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : Euc (m + 1) → ℝ) y)
    (ball (0 : Euc (m + 1)) r₂) volume := hint_A_B₂.add hint_mass_B₂
  have hint_G : IntegrableOn G (ball (0 : Euc (m + 1)) r₂) volume := hint_AM.sub hint_rhs_B₂
  have hG_congr : (fun y ↦ G (scrVertRefl m y)) =ᵐ[volume.restrict B₂_pos] G_refl := by
    filter_upwards [hv_pos, hmp_pos_neg.quasiMeasurePreserving.ae hv_neg, hg_pos,
      hmp_pos_neg.quasiMeasurePreserving.ae hg_neg, ae_restrict_mem hpos_meas] with y hvp hvn hgp
      hgn hy
    have hρN : verticalCoord (scrVertRefl m y) < 0 := by
      rw [verticalCoord_vertReflect]; linarith [show 0 < verticalCoord y from hy.2]
    have hvn' : W1p.value u_hat (scrVertRefl m y) = W1p.value u_hat y := by
      have h : W1p.value u_hat (scrVertRefl m y) = W1p.value u (χ.map (scrVertRefl m (scrVertRefl m
        y))) := hvn
      rw [scrVertRefl_scrVertRefl] at h; exact h.trans hvp.symm
    have hgn' : W1p.gradient u_hat (scrVertRefl m y) = scrVertRefl m (W1p.gradient u_hat y) := by
      have h : W1p.gradient u_hat (scrVertRefl m y) = scrVertRefl m ((fderiv ℝ χ.map (scrVertRefl m
        (scrVertRefl m y))).adjoint (W1p.gradient u (χ.map (scrVertRefl m (scrVertRefl m y))))) :=
        hgn
      rw [scrVertRefl_scrVertRefl] at h; rw [h, hgp]
    dsimp only [G, G_refl]
    rw [χ.reflectedPrincipal_of_neg hρN, scrVertRefl_scrVertRefl,
      matrixBilinearForm_conj_reflectMat, hgn', scrVertRefl_scrVertRefl, ←
      χ.reflectedPrincipal_of_nonneg hy.2.le, χ.reflectedJacobian_vertReflect,
      χ.reflectedForcing_vertReflect, hvn']
  have hint_Grefl : IntegrableOn G_refl B₂_pos volume := ((hmp_pos_neg.integrable_comp_emb
    (scrVertRefl m).toHomeomorph.measurableEmbedding).mpr (hint_G.mono_set
    inter_subset_left)).congr hG_congr
  have hint_rhs_ψ : IntegrableOn (fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) * ψ
    y) B₂_pos volume := (((hcont_Jg.mono (closedBall_subset_closedBall hr₂_lt.le)).mul
    hψ_cd.continuous.continuousOn).integrableOn_compact (isCompact_closedBall (0 : Euc (m + 1))
    r₂)).mono_set (inter_subset_left.trans ball_subset_closedBall)
  have hsum_G_eq : ∀ y, G y + G_refl y = (matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y)
    (W1p.gradient u_hat y) + lam₂ * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) -
    (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) * ψ y := fun y ↦ by
    dsimp only [G, G_refl]; rw [hgrad_ψ y, map_add, add_apply]; dsimp only [ψ]; ring
  have hint_lhs_ψ : IntegrableOn (fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y)
    (W1p.gradient u_hat y) + lam₂ * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) B₂_pos volume
    := (Integrable.add (Integrable.add (hint_G.mono_set inter_subset_left) hint_Grefl)
    hint_rhs_ψ).congr (Eventually.of_forall fun y ↦ by
        simp only [Pi.add_apply]; linarith [hsum_G_eq y])
  have hG_int_zero : ∫ y in ball (0 : Euc (m + 1)) r₂, G y = 0 := by
    rw [← setIntegral_congr_set hunion_ae, setIntegral_union hdisj hneg_meas (hint_G.mono_set
      inter_subset_left) (hint_G.mono_set inter_subset_left), ← hmp_pos_neg.integral_comp
      (scrVertRefl m).toHomeomorph.measurableEmbedding G, integral_congr_ae hG_congr, ←
      integral_add (hint_G.mono_set inter_subset_left) hint_Grefl]
    simp_rw [hsum_G_eq]; rw [integral_sub hint_lhs_ψ hint_rhs_ψ, hpos_id, sub_self]
  change ∫ y in ball (0 : Euc (m + 1)) r₂, ((matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ :
    Euc (m + 1) → ℝ) y) (W1p.gradient u_hat y) + (lam₂ * χ.reflectedJacobian y) * W1p.value u_hat y
    * (φ : Euc (m + 1) → ℝ) y) - (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) * (φ : Euc (m
    + 1) → ℝ) y) = 0 at hG_int_zero
  rw [integral_sub hint_AM hint_rhs_B₂, integral_add hint_A_B₂ hint_mass_B₂] at hG_int_zero
  change energyFormH1 χ.reflectedPrincipal 0 0 u_hat (W1p.ofTestFunctionₗ volume B₂ 2 φ) = ∫ y in
    ball (0 : Euc (m + 1)) r₂, (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y - (lam₂ *
    χ.reflectedJacobian y) * W1p.value u_hat y) * (φ : Euc (m + 1) → ℝ) y
  rw [energyFormH1_def]; simp only [Pi.zero_apply]
  change (∫ y in ball (0 : Euc (m + 1)) r₂, _) = _
  rw [integral_congr_ae hae_A,
    show (fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y - (lam₂ * χ.reflectedJacobian
    y) * W1p.value u_hat y) * (φ : Euc (m + 1) → ℝ) y) = fun y ↦ (χ.reflectedJacobian y *
    χ.reflectedForcing f_rhs y) * (φ : Euc (m + 1) → ℝ) y - (lam₂ * χ.reflectedJacobian y) *
    W1p.value u_hat y * (φ : Euc (m + 1) → ℝ) y
      by funext y; ring,
    integral_sub hint_rhs_B₂ hint_mass_B₂]; linarith

private def IsLocHolder {m : ℕ} (θnn : ℝ≥0) (r : ℝ) (f : Euc (m + 1) → ℝ) : Prop := ∃ M K : ℝ, 0 ≤
  M ∧ 0 ≤ K ∧ (∀ y ∈ ball 0 r, |f y| ≤ M) ∧ (∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, |f x - f y| ≤ K * ‖x -
  y‖ ^ (θnn : ℝ))

private lemma isLocHolder_of_holderOnWith {m : ℕ} {θnn K : ℝ≥0} {r M : ℝ} (hM : 0 ≤ M) {f : Euc (m
  + 1) → ℝ} (hbd : ∀ y ∈ ball 0 r, |f y| ≤ M) (hK : HolderOnWith K θnn f (ball 0 r)) : IsLocHolder
  θnn r f := ⟨M, K, hM, K.coe_nonneg, hbd, fun x hx y hy ↦ by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hK.dist_le hx hy⟩

private lemma isLocHolder_const {m : ℕ} (θnn : ℝ≥0) (r c : ℝ) : IsLocHolder (m := m) θnn r (fun _ ↦
  c) :=
  ⟨|c|, 0, abs_nonneg c, le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩

private lemma IsLocHolder.neg {m : ℕ} {θnn : ℝ≥0} {r : ℝ} {f : Euc (m + 1) → ℝ} (hf : IsLocHolder
  θnn r f) : IsLocHolder θnn r (fun y ↦ -f y) := by
  rcases hf with ⟨M, K, hM, hK, hbd, hhold⟩
  refine ⟨M, K, hM, hK, fun y hy ↦ by rw [abs_neg]; exact hbd y hy, fun x hx y hy ↦ ?_⟩
  rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact hhold x hx y hy

private lemma IsLocHolder.add {m : ℕ} {θnn : ℝ≥0} {r : ℝ} {f g : Euc (m + 1) → ℝ} (hf : IsLocHolder
  θnn r f) (hg : IsLocHolder θnn r g) : IsLocHolder θnn r (fun y ↦ f y + g y) := by
  rcases hf with ⟨Mf, Kf, hMf, hKf, hfbd, hfh⟩; rcases hg with ⟨Mg, Kg, hMg, hKg, hgbd, hgh⟩
  refine ⟨Mf + Mg, Kf + Kg, add_nonneg hMf hMg, add_nonneg hKf hKg, fun y hy ↦ (abs_add_le _
    _).trans (add_le_add (hfbd y hy) (hgbd y hy)), fun x hx y hy ↦ ?_⟩
  rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  linarith [abs_add_le (f x - f y) (g x - g y), hfh x hx y hy, hgh x hx y hy]

private lemma IsLocHolder.sub {m : ℕ} {θnn : ℝ≥0} {r : ℝ} {f g : Euc (m + 1) → ℝ} (hf : IsLocHolder
  θnn r f) (hg : IsLocHolder θnn r g) :
    IsLocHolder θnn r (fun y ↦ f y - g y) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma IsLocHolder.mul {m : ℕ} {θnn : ℝ≥0} {r : ℝ} {f g : Euc (m + 1) → ℝ} (hf : IsLocHolder
  θnn r f) (hg : IsLocHolder θnn r g) : IsLocHolder θnn r (fun y ↦ f y * g y) := by
  rcases hf with ⟨Mf, Kf, hMf, hKf, hfbd, hfh⟩; rcases hg with ⟨Mg, Kg, hMg, hKg, hgbd, hgh⟩
  refine ⟨Mf * Mg, Kf * Mg + Mf * Kg, mul_nonneg hMf hMg, add_nonneg (mul_nonneg hKf hMg)
    (mul_nonneg hMf hKg),
    fun y hy ↦ by rw [abs_mul]; exact mul_le_mul (hfbd y hy) (hgbd y hy) (abs_nonneg _) hMf,
    fun x hx y hy ↦ ?_⟩
  rw [show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  have h1 : |(f x - f y) * g x| ≤ (Kf * ‖x - y‖ ^ (θnn : ℝ)) * Mg := by
    rw [abs_mul]
    exact mul_le_mul (hfh x hx y hy) (hgbd x hx) (abs_nonneg _) (mul_nonneg hKf (Real.rpow_nonneg
      (norm_nonneg _) _))
  have h2 : |f y * (g x - g y)| ≤ Mf * (Kg * ‖x - y‖ ^ (θnn : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul (hfbd y hy) (hgh x hx y hy) (abs_nonneg _) hMf
  linarith [abs_add_le ((f x - f y) * g x) (f y * (g x - g y)), h1, h2]

private lemma isLocHolder_sum {m : ℕ} {ι : Type*} {θnn : ℝ≥0} {r : ℝ} (s : Finset ι) {f : ι → Euc
  (m + 1) → ℝ} (hf : ∀ i ∈ s, IsLocHolder θnn r (f i)) : IsLocHolder θnn r (fun y ↦ ∑ i ∈ s, f i y)
  := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isLocHolder_const θnn r 0
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))

private lemma isLocHolder_of_contDiff_cpt {m : ℕ} {θnn : ℝ≥0} (hθnn1 : θnn ≤ 1) (r : ℝ) {f : Euc (m
  + 1) → ℝ} (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) : IsLocHolder θnn r f := by
  obtain ⟨M, K, hM, hbd, hK⟩ := holderWith_of_contDiff_hasCompactSupport hθnn1 hf hcpt
  exact isLocHolder_of_holderOnWith hM (fun y _ ↦ hbd y) (hK.holderOnWith _)

private lemma exists_boundary_c2_lift_unbounded {m : ℕ} {θ lam₂ Mu : ℝ} {Ω : Set (Euc (m + 1))} (hΩ
  : IsOpen Ω) (hθ : 0 < θ ∧ θ < 1) (hlam₂ : 0 < lam₂) (hMu : 0 ≤ Mu) {z : Euc (m + 1)} (χ :
  ConormalChart m θ Ω z) {f_rhs : Euc (m + 1) → ℝ} (hf_rhs : MemSpatialHolder θ Ω f_rhs) {u : W1p
  volume ⟨Ω, hΩ⟩ 2} (hu : IsWeakScreenedNeumannSolution lam₂ f_rhs u) (hu_linf : ∀ᵐ x
  ∂volume.restrict Ω, |W1p.value u x| ≤ Mu) : ∃ w : C2HolderSpace θ.toNNReal (Euc (m + 1)) ℝ, (∀ y
  ∈ ball (0 : Euc (m + 1)) (3 / 16 * χ.radius), verticalCoord y = 0 → fderiv ℝ (w : Euc (m + 1) →
  ℝ) y (eLast m) = 0) ∧ W1p.value u =ᵐ[volume.restrict (χ.homeomorph '' (ball (0 : Euc (m + 1)) (3
  / 16 * χ.radius) ∩ {y | 0 < verticalCoord y}))] fun x ↦ w (χ.homeomorph.symm x) := by
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ.1
  have hθnn1 : θnn < 1 := by
    change θ.toNNReal < 1; rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr hθ.2
  let r₂ : ℝ := 3 / 4 * χ.radius
  let r₆ : ℝ := 3 / 8 * χ.radius
  have hr₂ : 0 < r₂ := by dsimp only [r₂]; linarith [χ.radius_pos]
  have hr₆ : 0 < r₆ := by dsimp only [r₆]; linarith [χ.radius_pos]
  have hr₆_eq : r₂ / 2 = r₆ := by dsimp only [r₂, r₆]; ring
  have hr_inner_eq : 1 / 2 * r₆ = 3 / 16 * χ.radius := by dsimp only [r₆]; ring
  have hB₂_sub_cball : ball (0 : Euc (m + 1)) r₂ ⊆ closedBall (0 : Euc (m + 1)) χ.radius :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
    (by dsimp only [r₂]; linarith [χ.radius_pos]) )
  have hB₆_sub_B₂ : ball (0 : Euc (m + 1)) r₆ ⊆ ball (0 : Euc (m + 1)) r₂ := ball_subset_ball
    (by dsimp only [r₂, r₆]; linarith [χ.radius_pos])
  have hB₆_sub_rad : ball (0 : Euc (m + 1)) r₆ ⊆ ball (0 : Euc (m + 1)) χ.radius :=
    ball_subset_ball (by dsimp only [r₆]; linarith [χ.radius_pos])
  have hB₆_sub_cball : ball (0 : Euc (m + 1)) r₆ ⊆ closedBall (0 : Euc (m + 1)) χ.radius :=
    hB₆_sub_B₂.trans hB₂_sub_cball
  have hsub_78 : closedBall (0 : Euc (m + 1)) (7 / 8 * r₆) ⊆ ball (0 : Euc (m + 1)) r₆ :=
    closedBall_subset_ball (by linarith)
  obtain ⟨u_hat, huhat_pos, huhat_even, huhat_linf, huhat_weak⟩ :=
    exists_evenReflected_weakSolution_unbounded hΩ hθ χ hf_rhs hu hu_linf
  obtain ⟨lam_A, Lam_A, hEllA⟩ := χ.uniformlyEllipticOn_reflectedPrincipal
  have hEllA_B₂ : UniformlyEllipticOn (ball (0 : Euc (m + 1)) r₂) χ.reflectedPrincipal lam_A Lam_A
    := uniformlyEllipticOn_iff.mpr ⟨hEllA.pos, hEllA.le, fun _ hy ↦ (uniformlyEllipticOn_iff.mp
    hEllA).2.2 (hB₂_sub_cball hy)⟩
  obtain ⟨K_A, hKA⟩ := χ.holderOnWith_matrixBilinearForm_reflectedPrincipal hθ.1.le hθ.2.le
  obtain ⟨-, ⟨c₀, M_J, hc₀, hMJ_nn, hJ_bd⟩, L_J, hLJ⟩ := χ.lipschitzOnWith_reflectedJacobian
    hθ.1.le hθ.2.le
  obtain ⟨K_J, hKJ⟩ := holderOnWith_of_lipschitzOnWith hLJ isBounded_closedBall
    (by exact_mod_cast Real.toNNReal_le_one.mpr hθ.2.le)
  obtain ⟨C_g, hCg_nn, hCg⟩ := χ.holderOnWith_reflectedForcing hθ.1.le hθ.2.le
  obtain ⟨hg_ref_bd, hg_ref_hold⟩ := hCg f_rhs hf_rhs
  let Mf_norm : ℝ := spatialHolderNorm θ Ω f_rhs
  have hMf_nn : 0 ≤ Mf_norm := by
    dsimp only [Mf_norm]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hlamJ_bd : ∀ y ∈ ball (0 : Euc (m + 1)) r₂,
      |lam₂ * χ.reflectedJacobian y| ≤ lam₂ * M_J := fun y hy ↦ by
    have h1 := hJ_bd y (hB₂_sub_cball hy)
    rw [abs_mul, abs_of_pos hlam₂, abs_of_nonneg (hc₀.trans_le h1.1).le]
    exact mul_le_mul_of_nonneg_left h1.2 hlam₂.le
  have hlamJ_hold : HolderOnWith (lam₂ * (K_J : ℝ)).toNNReal θnn (fun y ↦ lam₂ *
    χ.reflectedJacobian y) (ball (0 : Euc (m + 1)) r₂) := holderOnWith_of_norm_sub_le (mul_nonneg
    hlam₂.le K_J.coe_nonneg) fun x hx y hy ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hlam₂, mul_assoc]
      have hd : |χ.reflectedJacobian x - χ.reflectedJacobian y| ≤ (K_J : ℝ) * ‖x - y‖ ^ (θnn : ℝ)
        := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hKJ.dist_le (hB₂_sub_cball
          hx) (hB₂_sub_cball hy)
      exact mul_le_mul_of_nonneg_left hd hlam₂.le
  obtain ⟨C_grad, hC_grad_nn, hgrad_lift⟩ := exists_c1Holder_representative_of_weakPDE hθ.1 hθ.2
    hr₂ hEllA_B₂ (hKA.mono hB₂_sub_cball) (mul_nonneg hlam₂.le hMJ_nn) hlamJ_bd hlamJ_hold
  obtain ⟨u_rep, hu_cd1, hu_val, hu_grad, hu_bd, hu_fderiv_bd, hu_fderiv_hold⟩ := hgrad_lift (f₀ :=
    fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing f_rhs y) (M_f := C_g * Mf_norm) (M_u := Mu)
    (Kf := (C_g * Mf_norm).toNNReal) (u := u_hat) (mul_nonneg hCg_nn hMf_nn) hMu (fun y hy ↦
    (hg_ref_bd y (hB₂_sub_cball hy)).2) (hg_ref_hold.mono hB₂_sub_cball) huhat_linf huhat_weak
  rw [hr₆_eq] at hu_cd1 hu_val hu_grad hu_bd hu_fderiv_bd hu_fderiv_hold
  let M_du : ℝ := C_grad * (‖u_hat‖ + Mu + C_g * Mf_norm + ((C_g * Mf_norm).toNNReal : ℝ))
  have hM_du_nn : 0 ≤ M_du := mul_nonneg hC_grad_nn (add_nonneg (add_nonneg (add_nonneg
    (norm_nonneg _) hMu) (mul_nonneg hCg_nn hMf_nn)) (NNReal.coe_nonneg _))
  have hu_hold := holderOnWith_of_norm_fderiv_le_on_ball (R := r₆) (M := M_du) hr₆ hM_du_nn hθ.1.le
    hθ.2.le hu_cd1 hu_fderiv_bd
  have hu_norm_zero : ∀ y ∈ ball (0 : Euc (m + 1)) r₆, verticalCoord y = 0 → fderiv ℝ u_rep y
    (EuclideanSpace.single (Fin.last m) 1) = 0 := by
    have hnd := (even_and_normalDeriv_zero_of_ae_even hu_cd1 hu_val
      (ae_restrict_of_ae_restrict_of_subset hB₆_sub_B₂ huhat_even)).2
    intro y hy hy0; simpa only [eLast_def] using hnd y hy hy0
  have hdu_lh : ∀ j : Fin (m + 1), IsLocHolder θnn r₆ (fun y ↦ fderiv ℝ u_rep y
    (EuclideanSpace.single j 1)) := fun j ↦ by
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hL : ‖ContinuousLinearMap.apply ℝ ℝ ej‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
        have hej : ‖ej‖ = 1 := by simp [ej, EuclideanSpace.single, PiLp.norm_single]
        simpa [hej] using L.le_opNorm ej
    have hc := holderOnWith_clm_comp (ContinuousLinearMap.apply ℝ ℝ ej) hu_fderiv_hold
    refine isLocHolder_of_holderOnWith hM_du_nn (fun y hy ↦ ?_) (fun x hx y hy ↦ (hc x hx y
      hy).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (mul_le_of_le_one_left bot_le
      hL)) bot_le))
    have h1 := (fderiv ℝ u_rep y).le_opNorm ej
    have hej : ‖ej‖ = 1 := by simp [ej, EuclideanSpace.single, PiLp.norm_single]
    rw [hej, mul_one, Real.norm_eq_abs] at h1; exact h1.trans (hu_fderiv_bd y hy)
  obtain ⟨η, hη_cd, _, hη_one, _, hη_tsupp, hη_cpt, _, _⟩ := exists_radialSmoothCutoff (m := m) (a
    := 1 / 2 * r₆) (b := 3 / 4 * r₆) (by linarith) (by linarith)
  obtain ⟨ζ₀, hζ₀_cd, _, hζ₀_one, hζ₀_zero, _, hζ₀_cpt, _, _⟩ := exists_radialSmoothCutoff (m := m)
    (a := 3 / 4 * r₆) (b := 7 / 8 * r₆) (by linarith) (by linarith)
  have hη_zero_out : ∀ y ∉ closedBall (0 : Euc (m + 1)) (3 / 4 * r₆), η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_tsupp hm))
  have hζ₀_zero6 : ∀ y ∉ ball (0 : Euc (m + 1)) r₆, ζ₀ y = 0 := fun y hy ↦
    hζ₀_zero y (by
      have hnot : y ∉ closedBall (0 : Euc (m + 1)) (7 / 8 * r₆) := fun hm ↦ hy (hsub_78 hm)
      rw [mem_closedBall_zero_iff, not_le] at hnot; exact hnot.le)
  obtain ⟨Mζ₀, Kζ₀, hMζ₀_nn, hMζ₀_bd, hKζ₀⟩ := holderWith_of_contDiff_hasCompactSupport hθnn1.le
    (hζ₀_cd.of_le (by simp) ) hζ₀_cpt
  obtain ⟨d, p_pos, p_neg, Md, Kd, hMd_nn, hd_def, hd_diff_eq, hd_bd, hp_pos_hold, hp_neg_hold,
    hd_tan_hold⟩ := PaperLib.PDE.ConormalChart.reflectedPrincipal_deriv_data χ hθ.1 hθ.2
  obtain ⟨A_bar, a_hs, lam_bar, Lam_bar, B_A, ha_hs, hEll_bar, hA_agree, hA_lip, hA_diff_off,
    hA_diff_ae, hBA_nn, hbA_aesm, hbA_bd⟩ :=
    PaperLib.PDE.ConormalChart.exists_global_reflectedPrincipal_ext χ hθ.1 hθ.2 (r := 13 / 16 * r₆)
      (by linarith) (by dsimp only [r₆]; linarith [χ.radius_pos])
  let γ : ℝ := B_A ^ 2 / (2 * lam_bar) + 1
  have hγ_pos : 0 < γ := by
    have hnn : 0 ≤ B_A ^ 2 / (2 * lam_bar) := div_nonneg (sq_nonneg _) (by linarith [hEll_bar.pos])
    dsimp only [γ]; linarith
  let b_zero : Fin (m + 1) → HolderSpace θnn (Euc (m + 1)) ℝ := fun _ ↦ 0
  let c_negγ : HolderSpace θnn (Euc (m + 1)) ℝ := HolderSpace.const (-γ)
  have hEll_univ : UniformlyEllipticOn univ (fun y : Euc (m + 1) ↦ Matrix.of fun i j ↦ a_hs i j y)
    lam_bar Lam_bar := by
    have hEq : (fun y : Euc (m + 1) ↦ Matrix.of fun i j ↦ a_hs i j y) = A_bar := by
      funext y; ext i j; exact ha_hs i j y
    rw [hEq]; exact hEll_bar
  let e := c2HolderEllipticOperatorCLE hθnn0 hθnn1 hγ_pos a_hs b_zero c_negγ hEll_univ
    (fun y ↦ by rw [HolderSpace.const_apply])
  have hη_lh : IsLocHolder θnn r₆ η := isLocHolder_of_contDiff_cpt hθnn1.le r₆ (hη_cd.of_le
    (by simp) ) hη_cpt
  have hu_lh : IsLocHolder θnn r₆ u_rep := isLocHolder_of_holderOnWith hMu hu_bd hu_hold
  have hAij_lh : ∀ i j : Fin (m + 1), IsLocHolder θnn r₆ (fun y ↦ χ.reflectedPrincipal y i j) :=
    fun i j ↦ by
    obtain ⟨LA, hLA⟩ := χ.lipschitzOnWith_reflectedPrincipal_entry hθ.1.le hθ.2.le i j
    obtain ⟨KA, hKAij⟩ := holderOnWith_of_lipschitzOnWith hLA isBounded_closedBall
      (by exact_mod_cast Real.toNNReal_le_one.mpr hθ.2.le)
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Euc (m + 1))
      χ.radius).exists_bound_of_continuousOn hLA.continuousOn
    exact isLocHolder_of_holderOnWith (le_max_left 0 M0) (fun y hy ↦ (Real.norm_eq_abs _ ▸ hM0 y
      (hB₆_sub_cball hy)).trans (le_max_right _ _)) (hKAij.mono hB₆_sub_cball)
  have hdη_lh : ∀ i : Fin (m + 1), IsLocHolder θnn r₆
      (fun y ↦ fderiv ℝ η y (EuclideanSpace.single i (1 : ℝ))) := fun i ↦ by
    let L₁ : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    exact isLocHolder_of_contDiff_cpt hθnn1.le r₆
      (L₁.contDiff.comp (hη_cd.fderiv_right (m := 1) (by simp)))
      ((hη_cpt.fderiv ℝ).comp_left (map_zero L₁))
  have hd2η_lh : ∀ i j : Fin (m + 1), IsLocHolder θnn r₆ (fun y ↦ fderiv ℝ (fderiv ℝ η) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) := fun i j ↦ by
    let L₁ : (Euc (m + 1) →L[ℝ] (Euc (m + 1) →L[ℝ] ℝ)) →L[ℝ] (Euc (m + 1) →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (Euc (m + 1) →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
    let L₂ : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
    exact isLocHolder_of_contDiff_cpt hθnn1.le r₆
      (L₂.contDiff.comp (L₁.contDiff.comp
        ((hη_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp))))
      ((((hη_cpt.fderiv ℝ).fderiv ℝ).comp_left (map_zero L₁)).comp_left (map_zero L₂))
  have hd5_lh : ∀ i j : Fin (m + 1), IsLocHolder θnn r₆ (fun y ↦ d i j y * (η y * fderiv ℝ u_rep y
    (EuclideanSpace.single j 1))) := fun i j ↦ by
    by_cases hj : j = Fin.last m
    · subst hj
      rcases hη_lh.mul (hdu_lh (Fin.last m)) with ⟨MQ, KQ, hMQ, hKQ, hQbd, hQhold⟩
      have hQ_hon : HolderOnWith KQ.toNNReal θnn (fun y ↦ η y * fderiv ℝ u_rep y
        (EuclideanSpace.single (Fin.last m) 1)) (ball 0 r₆) := holderOnWith_of_norm_sub_le hKQ fun
        x hx y hy ↦ by rw [Real.norm_eq_abs]; exact hQhold x hx y hy
      have hpw_hold := PaperLib.PDE.holderOnWith_piecewise_mul_of_zero_hyperplane hMd_nn hMQ
        (fun y hy ↦ (hd_bd i (Fin.last m) y (hB₆_sub_rad hy)).1)
        (fun y hy ↦ (hd_bd i (Fin.last m) y (hB₆_sub_rad hy)).2.1)
        ((hp_pos_hold i (Fin.last m)).mono hB₆_sub_rad)
        ((hp_neg_hold i (Fin.last m)).mono hB₆_sub_rad) hQbd hQ_hon
        (fun y hy hy0 ↦ by rw [hu_norm_zero y hy hy0, mul_zero])
      have hfn_eq : (fun y ↦ (if 0 ≤ verticalCoord y then p_pos i (Fin.last m) y else p_neg i
        (Fin.last m) y) * (η y * fderiv ℝ u_rep y (EuclideanSpace.single (Fin.last m) 1))) = fun y
        ↦ d i (Fin.last m) y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single (Fin.last m) 1)) :=
        by
        funext y; rw [← hd_def i (Fin.last m) y]
      rw [hfn_eq] at hpw_hold
      exact isLocHolder_of_holderOnWith (mul_nonneg hMd_nn hMQ) (fun y hy ↦ by
        rw [abs_mul]
        exact mul_le_mul (hd_bd i (Fin.last m) y (hB₆_sub_rad hy)).2.2 (hQbd y hy) (abs_nonneg _)
          hMd_nn) hpw_hold
    · exact (isLocHolder_of_holderOnWith hMd_nn
        (fun y hy ↦ (hd_bd i j y (hB₆_sub_rad hy)).2.2)
        ((hd_tan_hold i j hj).mono hB₆_sub_rad)).mul (hη_lh.mul (hdu_lh j))
  let H_raw : Euc (m + 1) → ℝ := fun y ↦ η y * (χ.reflectedJacobian y * χ.reflectedForcing f_rhs y)
    + η y * (γ - lam₂ * χ.reflectedJacobian y) * u_rep y - 2 * (∑ i : Fin (m + 1), ∑ j : Fin (m +
    1), χ.reflectedPrincipal y i j * fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ u_rep y
    (EuclideanSpace.single j 1)) - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), χ.reflectedPrincipal y i
    j * fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * u_rep y
    + (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d i j y * (η y * fderiv ℝ u_rep y
    (EuclideanSpace.single j 1)))
  have hHraw_lh : IsLocHolder θnn r₆ H_raw := by
    have hJg_lh := isLocHolder_of_holderOnWith (mul_nonneg hCg_nn hMf_nn) (fun y hy ↦ (hg_ref_bd y
      (hB₆_sub_cball hy)).2) (hg_ref_hold.mono hB₆_sub_cball)
    have hc2_lh := (isLocHolder_const θnn r₆ γ).sub (isLocHolder_of_holderOnWith (mul_nonneg
      hlam₂.le hMJ_nn) (fun y hy ↦ hlamJ_bd y (hB₆_sub_B₂ hy)) (hlamJ_hold.mono hB₆_sub_B₂))
    have h3_lh := (isLocHolder_const θnn r₆ 2).mul <| isLocHolder_sum Finset.univ fun i _ ↦
      isLocHolder_sum Finset.univ fun j _ ↦ ((hAij_lh i j).mul (hdη_lh i)).mul (hdu_lh j)
    have h4_lh := (isLocHolder_sum Finset.univ fun i _ ↦ isLocHolder_sum Finset.univ fun j _ ↦
      (hAij_lh i j).mul (hd2η_lh i j)).mul hu_lh
    have h5_lh := isLocHolder_sum Finset.univ fun i _ ↦ isLocHolder_sum Finset.univ fun j _ ↦
      hd5_lh i j
    exact ((((hη_lh.mul hJg_lh).add ((hη_lh.mul hc2_lh).mul hu_lh)).sub h3_lh).sub h4_lh).add h5_lh
  have hHraw_zero_out : ∀ y ∉ closedBall (0 : Euc (m + 1)) (3 / 4 * r₆), H_raw y = 0 := fun y hnot
    ↦ by
      have hf_η : fderiv ℝ η y = 0 := fderiv_of_notMem_tsupport ℝ (fun hm ↦ hnot (hη_tsupp hm))
      have hf_η2 : fderiv ℝ (fderiv ℝ η) y = 0 := fderiv_of_notMem_tsupport ℝ (fun hm ↦ hnot
        (hη_tsupp (tsupport_fderiv_subset ℝ hm)))
      dsimp only [H_raw]; rw [hη_zero_out y hnot, hf_η, hf_η2]; simp
  rcases hHraw_lh with ⟨MH, KH, hMH, hKH, hHbd, hHhold⟩
  obtain ⟨H_hs, hH_eq0, -⟩ := holderSpace_mul_of_eq_zero hθnn0 hMζ₀_nn hMH hMζ₀_bd hKζ₀ hζ₀_zero6
    hHbd (holderOnWith_of_norm_sub_le hKH fun x hx y hy ↦ by
      rw [Real.norm_eq_abs]; exact hHhold x hx y hy)
  have hH_apply : ∀ y, H_hs y = H_raw y := fun y ↦ by
    rw [hH_eq0 y]
    by_cases hy : y ∈ closedBall (0 : Euc (m + 1)) (3 / 4 * r₆)
    · rw [hζ₀_one y hy, one_mul]
    · rw [hHraw_zero_out y hy, mul_zero]
  have hH_supp : ∀ y, y ∉ ball (0 : Euc (m + 1)) r₆ → H_hs y = 0 := fun y hy ↦ by
    rw [hH_eq0 y, hζ₀_zero6 y hy, zero_mul]
  let w : C2HolderSpace θnn (Euc (m + 1)) ℝ := e.symm (-H_hs)
  have hw_pde : ∀ y, (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A_bar y i j * fderiv ℝ (fderiv ℝ (w :
    Euc (m + 1) → ℝ)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) - γ * w y = -H_hs
    y := fun y ↦ by
    have happ := congrArg (fun f : HolderSpace θnn (Euc (m + 1)) ℝ ↦ f y) (e.apply_symm_apply
      (-H_hs))
    rw [c2HolderEllipticOperatorCLE_apply, c2HolderEllipticOperatorL_apply, HolderSpace.neg_apply]
      at happ
    have h2 : ∑ i : Fin (m + 1), b_zero i y *
        fderiv ℝ (w : Euc (m + 1) → ℝ) y (EuclideanSpace.single i 1) = 0 := by simp [b_zero]
    simp_rw [ha_hs] at happ; rw [h2, add_zero, HolderSpace.const_apply (-γ) y] at happ; linarith
  obtain ⟨hw₀_cd1, hw₀_cpt, hw₀_weak⟩ :=
    PaperLib.Analysis.ParabolicEllipticSchauder.boundary_cutoff_weak_pde χ
      (by linarith) (by linarith) (by dsimp only [r₆]; linarith [χ.radius_pos])
      (by linarith [χ.radius_pos])
      hA_agree hA_lip hA_diff_off hbA_aesm hd_def
      (fun i j y hy hy0 ↦ (hd_diff_eq i j y hy hy0).2)
      (fun i j ↦ (hp_pos_hold i j).continuousOn hθnn0)
      (fun i j ↦ (hp_neg_hold i j).continuousOn hθnn0)
      ((hg_ref_hold.continuousOn hθnn0).mono hB₆_sub_cball) (hLJ.continuousOn.mono hB₆_sub_cball)
      huhat_weak hu_cd1 hu_val hu_grad hη_cd hη_tsupp
  let w₀ : Euc (m + 1) → ℝ := fun y ↦ η y * u_rep y
  have hw₀_weak' : ∀ φ : 𝓓((⊤ : Opens (Euc (m + 1))), ℝ), ∫ y : Euc (m + 1), (matrixBilinearForm
    (A_bar y) (∇ (φ : Euc (m + 1) → ℝ) y) (∇ w₀ y) + ⟪WithLp.toLp 2 (fun j : Fin (m + 1) ↦ ∑ i :
    Fin (m + 1), fderiv ℝ (fun w' ↦ A_bar w' i j) y (EuclideanSpace.single i 1)), ∇ w₀ y⟫_ℝ * (φ :
    Euc (m + 1) → ℝ) y + γ * w₀ y * (φ : Euc (m + 1) → ℝ) y) = ∫ y : Euc (m + 1), H_hs y * (φ : Euc
    (m + 1) → ℝ) y := fun φ ↦ (hw₀_weak φ).trans (by congr 1; funext y; rw [hH_apply y])
  have hw_eq := PaperLib.Analysis.ParabolicEllipticSchauder.boundary_c2_eq_cutoff
    hEll_bar hA_lip hA_diff_ae hbA_aesm hBA_nn hbA_bd
    (le_rfl : B_A ^ 2 / (2 * lam_bar) + 1 ≤ γ) w H_hs w₀ hw₀_cd1 hw₀_cpt hH_supp hw_pde hw₀_weak'
  refine ⟨w, fun y hy hy0 ↦ ?_, ?_⟩
  · have hev : (w : Euc (m + 1) → ℝ) =ᶠ[𝓝 y] u_rep := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      have hy'_half : y' ∈ closedBall (0 : Euc (m + 1)) (1 / 2 * r₆) := by
        rw [hr_inner_eq]; exact ball_subset_closedBall hy'
      rw [hw_eq y', show w₀ y' = u_rep y' by simp [w₀, hη_one y' hy'_half]]
    rw [hev.fderiv_eq, eLast_def]
    exact hu_norm_zero y (ball_subset_ball (by dsimp only [r₆]; linarith [χ.radius_pos]) hy) hy0
  · let S_in : Set (Euc (m + 1)) :=
      ball (0 : Euc (m + 1)) (3 / 16 * χ.radius) ∩ {y | 0 < verticalCoord y}
    have hSin_sub6 : S_in ⊆ ball (0 : Euc (m + 1)) r₆ := inter_subset_left.trans (ball_subset_ball
      (by dsimp only [r₆]; linarith [χ.radius_pos]) )
    have hSin_sub2 : S_in ⊆ ball (0 : Euc (m + 1)) r₂ ∩ {y | 0 < verticalCoord y} :=
      inter_subset_inter_left _ (ball_subset_ball (by dsimp only [r₂]; linarith [χ.radius_pos]) )
    have hSin_open : IsOpen S_in := isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_verticalCoord_succ m))
    have hw_ae_in : (w : Euc (m + 1) → ℝ) =ᵐ[volume.restrict S_in] fun y ↦ W1p.value u (χ.map y) :=
      by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSin_sub6 hu_val,
        ae_restrict_of_ae_restrict_of_subset hSin_sub2 huhat_pos, ae_restrict_mem
        hSin_open.measurableSet] with y hy1 hy2 hyS
      have hy_half : y ∈ closedBall (0 : Euc (m + 1)) (1 / 2 * r₆) := by
        rw [hr_inner_eq]; exact ball_subset_closedBall hyS.1
      rw [hw_eq y, show w₀ y = u_rep y by simp [w₀, hη_one y hy_half], ← hy1, hy2]
    exact PaperLib.Analysis.ParabolicEllipticSchauder.ae_pushforward_along_conormalChart
      χ (by linarith [χ.radius_pos]) hw_ae_in

end UnboundedConormalLift

/-! ### 4. Consistent Closure Representative and Compact-Ball $C^2_c$ Neumann Lift -/

section CompactBallLift

private lemma divMatrixGradient_one_eq_laplacian_local {d : ℕ} {V : Euc d → ℝ} (hV : ContDiff ℝ 2
  V) {Ω_op : Opens (Euc d)} {x : Euc d} (hx : x ∈ Ω_op) : divMatrixGradient (fun _ ↦ (1 : Matrix
  (Fin d) (Fin d) ℝ)) V x = Δ V x := by
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hV.contDiffOn hx]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ V) x := (hV.fderiv_right (m := 1) (le_rfl : (1 :
    WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Matrix.one_apply_ne hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma interior_pde_on_open_subset {d : ℕ} {lam : ℝ} {Ω W_sub : Set (Euc d)} (hΩ : IsOpen Ω)
  (hW_open : IsOpen W_sub) (hW_sub : W_sub ⊆ Ω) {g V : Euc d → ℝ} (hg : Continuous g) {u : W1p
  volume ⟨Ω, hΩ⟩ 2} (hu : IsWeakScreenedNeumannSolution (2 * lam) (fun x ↦ 2 * g x) u) (hV :
  ContDiff ℝ 2 V) (hVu : W1p.value u =ᵐ[volume.restrict W_sub] V) : ∀ x ∈ W_sub, (1 / 2 : ℝ) * Δ V
  x - lam * V x = -g x := by
  let Ω_op : Opens (Euc d) := ⟨Ω, hΩ⟩
  let W_op : Opens (Euc d) := ⟨W_sub, hW_open⟩
  have hW_le : W_op ≤ Ω_op := hW_sub; let u_W : W1p volume W_op 2 := W1p.restrictL hW_le u
  have huW_val : W1p.value u_W =ᵐ[volume.restrict W_sub] V := (W1p.value_restrictL_ae hW_le
    u).trans hVu
  let g₂ : Euc d → ℝ := fun x ↦ 2 * g x
  have htest : ∀ φ : 𝓓(W_op, ℝ), energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 u_W
    (W1p.ofTestFunctionₗ volume W_op 2 φ) = ∫ x in W_sub, (g₂ x - (2 * lam) * V x) * φ x := by
    intro φ; let v_W : W1p volume W_op 2 := W1p.ofTestFunctionₗ volume W_op 2 φ
    have hu_w1p0 : ∀ w : W1p0 volume Ω_op 2, energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      0 (fun _ ↦ 2 * lam) u (w : W1p volume Ω_op 2) = ∫ x in Ω, g₂ x * W1p.value (w : W1p volume
      Ω_op 2) x := fun w ↦ (isWeakScreenedNeumannSolution_iff.mp hu) (w : W1p volume Ω_op 2)
    have hweak := energyFormH1_restrictL_eq_setIntegral hW_le hu_w1p0 ⟨v_W,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    dsimp only at hweak
    change energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 (fun _ ↦ 2 * lam) u_W v_W = ∫ x
      in W_sub, g₂ x * W1p.value v_W x at hweak
    have hweak_int : (∫ x in W_sub, (W1p.gradient v_W x ⬝ᵥ W1p.gradient u_W x + (2 * lam) *
      W1p.value u_W x * W1p.value v_W x)) = ∫ x in W_sub, g₂ x * W1p.value v_W x := by
      rw [← hweak, energyFormH1_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    have h0_eq : energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 u_W v_W = ∫ x in W_sub,
      W1p.gradient v_W x ⬝ᵥ W1p.gradient u_W x := by
      rw [energyFormH1_def]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    have hphi_ae : W1p.value v_W =ᵐ[volume.restrict W_sub] φ := by
      dsimp only [v_W]; rw [W1p.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 φ
    have hint_grad : Integrable (fun x ↦ W1p.gradient v_W x ⬝ᵥ W1p.gradient u_W x) (volume.restrict
      W_sub) := (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u_W) (W1p.gradient v_W)).congr
      (Eventually.of_forall fun x ↦ by
          dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
    have hint_mass : Integrable (fun x ↦ (2 * lam) * W1p.value u_W x * W1p.value v_W x)
      (volume.restrict W_sub) := by
      have h' : Integrable (fun x ↦ W1p.value u_W x * W1p.value v_W x) (volume.restrict W_sub) :=
        (L2.integrable_inner (𝕜 := ℝ) (W1p.value v_W) (W1p.value u_W)).congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial])
      exact (h'.const_mul (2 * lam)).congr (Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hint_gv : Integrable (fun x ↦ g₂ x * W1p.value v_W x) (volume.restrict W_sub) := by
      have hloc : LocallyIntegrableOn g₂ W_sub volume := (continuous_const.mul
        hg).continuousOn.locallyIntegrableOn hW_open.measurableSet
      refine ((φ.integrable_smul hloc).integrableOn (s := W_sub)).congr ?_
      filter_upwards [hphi_ae] with x hpx
      dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hpx, mul_comm]
    rw [integral_add hint_grad hint_mass] at hweak_int
    rw [h0_eq, show (∫ x in W_sub, W1p.gradient v_W x ⬝ᵥ W1p.gradient u_W x) = (∫ x in W_sub, g₂ x
      * W1p.value v_W x) -
          ∫ x in W_sub, (2 * lam) * W1p.value u_W x * W1p.value v_W x by linarith,
      ← integral_sub hint_gv hint_mass]
    refine integral_congr_ae ?_
    filter_upwards [huW_val, hphi_ae] with x hVx hpx
    rw [hpx, hVx]; ring
  have hdiv := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq (mu := volume) (Omega := W_op) (A
    := (1 : Matrix (Fin d) (Fin d) ℝ)) (f := fun x ↦ g₂ x - (2 * lam) * V x) hV.contDiffOn
    ((continuous_const.mul hg).continuousOn.sub (continuousOn_const.mul
    hV.continuous.continuousOn)) huW_val htest
  intro x hx; have h1 := hdiv x hx
  rw [divMatrixGradient_one_eq_laplacian_local (Ω_op := W_op) hV hx] at h1
  dsimp only [g₂] at h1; linarith

/-- On any (possibly unbounded) open domain $\Omega \subseteq \mathbb{R}^d$ satisfying
`HasCkHolderDefiningBoundary 2 α r₀ M Ω` ($\alpha \in (0, 1)$), the unique weak screened Neumann
solution of $-\frac{1}{2}\Delta u + \lambda u = g$ ($\lambda > 0$, $g \in C^\infty_c(\mathbb{R}^d)$,
$|g| \le M_g$) admits a continuous closure representative $u_{\mathrm{cl}}$ on $\overline{\Omega}$
bounded by $M_g / \lambda$ such that for every $R > 0$, $u_{\mathrm{cl}}$ extends to a compactly
supported $V_R \in C^2_c(\mathbb{R}^d)$ solving the classical PDE and homogeneous Neumann condition
on $\overline{\Omega} \cap \overline{B(0, R + 1)}$. -/
theorem exists_compactBall_neumann_lift {d : ℕ} {α r₀ M lam Mg : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin
  d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) (hlam : 0 < lam) {g :
  EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g) (hMg : 0 ≤
  Mg) (hg_bd : ∀ x, |g x| ≤ Mg) : ∃ u_cl : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn u_cl (closure
  Ω) ∧ (∀ x ∈ closure Ω, |u_cl x| ≤ Mg / lam) ∧ ∀ R : ℝ, 0 < R → ∃ V_R : EuclideanSpace ℝ (Fin d) →
  ℝ, ContDiff ℝ 2 V_R ∧ HasCompactSupport V_R ∧ (∀ x ∈ closure Ω ∩ ball 0 (R + 3 / 2), V_R x = u_cl
  x) ∧ (∀ x ∈ closure Ω ∩ closedBall 0 (R + 1), (1 / 2 : ℝ) * Δ V_R x - lam * V_R x = -g x) ∧ (∀ q
  ∈ frontier Ω ∩ closedBall 0 (R + 1), ⟪gradient V_R q, inwardUnitNormal Ω q⟫_ℝ = 0) := by
  rcases d with _ | m
  · exact absurd hΩ.one_le_dim (by omega)
  have hopen : IsOpen Ω := hΩ.isOpen
  have h2lam : 0 < 2 * lam := by positivity
  have hMu_nn : 0 ≤ Mg / lam := div_nonneg hMg hlam.le
  obtain ⟨u, hu_sol, _, hu_linf⟩ := exists_weakScreenedNeumann_unbounded hopen hlam
    hg_cd.continuous hg_cpt hMg hg_bd
  obtain ⟨u_int, huint_cd, huint_ae, huint_bd⟩ := exists_interior_smooth_rep hopen hlam hg_cd
    hu_sol hu_linf
  let g₂ : Euc (m + 1) → ℝ := fun x ↦ 2 * g x
  have hg₂_cd : ContDiff ℝ ∞ g₂ := contDiff_const.mul hg_cd
  obtain ⟨Mg₂, Kg₂, _, hMg₂_bd, hKg₂⟩ := holderWith_of_contDiff_hasCompactSupport
    (Real.toNNReal_le_one.mpr hα.2.le) (hg₂_cd.of_le (by simp) ) (hg_cpt.comp_left (mul_zero 2))
  let g₂_bcf : Euc (m + 1) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g₂
    hg₂_cd.continuous Mg₂ fun x ↦ by rw [Real.norm_eq_abs]; exact hMg₂_bd x
  let g₂_hs : HolderSpace α.toNNReal (Euc (m + 1)) ℝ := HolderSpace.ofBoundedContinuousFunction
    g₂_bcf hKg₂.memHolder
  have hg₂_mem_sh : MemSpatialHolder α Ω g₂ := memSpatialHolder_iff.mpr ⟨hα.1, hα.2,
    hg₂_cd.continuous.continuousOn,
    lt_of_le_of_lt
      (PaperLib.Analysis.ParabolicEllipticSchauder.spatialHolderENorm_le_of_holderSpace hα.1 Ω
        g₂_hs fun x ↦ (HolderSpace.ofBoundedContinuousFunction_apply g₂_bcf hKg₂.memHolder x).symm)
      ENNReal.ofReal_lt_top⟩
  have hchart_ex : ∀ q : frontier Ω, ∃ (U_q : Set (Euc (m + 1))) (f_q : Euc (m + 1) → ℝ), IsOpen
    U_q ∧ (q : Euc (m + 1)) ∈ U_q ∧ ContDiffOn ℝ 2 f_q U_q ∧ (∀ x ∈ Ω ∩ U_q, f_q x = u_int x) ∧ (∀
    p ∈ frontier Ω ∩ U_q, ⟪gradient f_q p, inwardUnitNormal Ω p⟫_ℝ = 0) := by
    rintro ⟨q, hq⟩; obtain ⟨χ⟩ := exists_conormalChart_of_defining hΩ hα hq
    obtain ⟨w, hw_norm, hw_ae⟩ := exists_boundary_c2_lift_unbounded hopen hα h2lam hMu_nn χ
      hg₂_mem_sh hu_sol hu_linf
    let r_in : ℝ := 3 / 16 * χ.radius
    have hr_in : 0 < r_in := by dsimp only [r_in]; linarith [χ.radius_pos]
    have hball_src : ball (0 : Euc (m + 1)) r_in ⊆ χ.homeomorph.source :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by dsimp only [r_in]; linarith [χ.radius_pos]) )).trans χ.closedBall_subset_source
    let U_q : Set (Euc (m + 1)) := χ.homeomorph '' ball (0 : Euc (m + 1)) r_in
    have hUq_open : IsOpen U_q := χ.homeomorph.isOpen_image_of_subset_source isOpen_ball hball_src
    have hq_mem : q ∈ U_q := ⟨0, mem_ball_self hr_in, by rw [χ.coe_homeomorph, χ.map_zero]⟩
    have hUq_tgt : U_q ⊆ χ.homeomorph.target := by
      rintro x ⟨y, hy, rfl⟩; exact χ.homeomorph.map_source (hball_src hy)
    let f_q : Euc (m + 1) → ℝ := fun x ↦ w (χ.homeomorph.symm x)
    have hfq_cd : ContDiffOn ℝ 2 f_q U_q := w.contDiff_two.comp_contDiffOn (χ.contDiffOn_symm.mono
      hUq_tgt)
    have hΩUq_eq : Ω ∩ U_q = χ.homeomorph '' (ball (0 : Euc (m + 1)) r_in ∩ {y | 0 < verticalCoord
      y}) := by
      ext x; constructor
      · rintro ⟨hxΩ, y, hyB, rfl⟩
        refine ⟨y, ⟨hyB, ?_⟩, rfl⟩
        change 0 < verticalCoord y
        rw [← χ.mem_domain_iff y (closedBall_subset_closedBall
          (by dsimp only [r_in]; linarith [χ.radius_pos]) (ball_subset_closedBall hyB)), ←
          χ.coe_homeomorph]; exact hxΩ
      · rintro ⟨y, ⟨hyB, hyP⟩, rfl⟩
        refine ⟨?_, y, hyB, rfl⟩
        rw [χ.coe_homeomorph, χ.mem_domain_iff y (closedBall_subset_closedBall
          (by dsimp only [r_in]; linarith [χ.radius_pos]) (ball_subset_closedBall hyB))]; exact hyP
    have hae_int_fq : u_int =ᵐ[volume.restrict (Ω ∩ U_q)] f_q := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : Ω ∩ U_q ⊆ Ω) huint_ae
      have h2 : W1p.value u =ᵐ[volume.restrict (Ω ∩ U_q)] f_q := by rw [hΩUq_eq]; exact hw_ae
      exact (Filter.EventuallyEq.symm h1).trans h2
    have heq_int : ∀ x ∈ Ω ∩ U_q, f_q x = u_int x := fun x hx ↦ (Measure.eqOn_open_of_ae_eq
      hae_int_fq (hopen.inter hUq_open) (huint_cd.continuousOn.mono inter_subset_left)
      (hfq_cd.continuousOn.mono inter_subset_right) hx).symm
    exact ⟨U_q, f_q, hUq_open, hq_mem, hfq_cd, heq_int, normalDeriv_zero_on_conormalChart_frontier
      hΩ χ w.contDiff_two hw_norm⟩
  choose U_b f_b hUb_open hUb_mem hfb_cd hfb_eq_int hfb_norm using hchart_ex
  have hfb_overlap : ∀ (q₁ q₂ : frontier Ω), ∀ x ∈ closure Ω ∩ (U_b q₁ ∩ U_b q₂), f_b q₁ x = f_b q₂
    x := fun q₁ q₂ ↦ eqOn_closure_inter_open ((hUb_open q₁).inter (hUb_open q₂)) ((hfb_cd
    q₁).continuousOn.mono inter_subset_left) ((hfb_cd q₂).continuousOn.mono inter_subset_right) fun
    x ⟨hxΩ, hx1, hx2⟩ ↦ (hfb_eq_int q₁ x ⟨hxΩ, hx1⟩).trans (hfb_eq_int q₂ x ⟨hxΩ, hx2⟩).symm
  have hfb_bd : ∀ (q : frontier Ω), ∀ x ∈ closure Ω ∩ U_b q, |f_b q x| ≤ Mg / lam := fun q x hx ↦
    by
      have hle : |f_b q x| - Mg / lam ≤ 0 := le_zero_on_closure_inter_open (hUb_open q)
        ((continuous_abs.comp_continuousOn (hfb_cd q).continuousOn).sub continuousOn_const) (fun w
        ⟨hwΩ, hwU⟩ ↦ by
          change |f_b q w| - Mg / lam ≤ 0
          rw [hfb_eq_int q w ⟨hwΩ, hwU⟩]; linarith [huint_bd w hwΩ]) x hx
      linarith
  classical
  let u_cl : Euc (m + 1) → ℝ := fun x ↦ if x ∈ Ω then u_int x else if hxf : x ∈ frontier Ω then f_b
    ⟨x, hxf⟩ x else 0
  have hucl_eq_int : ∀ x ∈ Ω, u_cl x = u_int x := fun x hx ↦ by simp only [u_cl, hx, ↓reduceIte]
  have hucl_eq_fb : ∀ (q : frontier Ω), ∀ x ∈ closure Ω ∩ U_b q, u_cl x = f_b q x := by
    rintro q x ⟨hx_cl, hx_U⟩
    dsimp only [u_cl]; split_ifs with hxΩ hxf
    · exact (hfb_eq_int q x ⟨hxΩ, hx_U⟩).symm
    · exact hfb_overlap ⟨x, hxf⟩ q x ⟨hx_cl, hUb_mem ⟨x, hxf⟩, hx_U⟩
    · exfalso; rw [closure_eq_interior_union_frontier, hopen.interior_eq] at hx_cl
      exact hx_cl.elim hxΩ hxf
  have hucl_cont : ContinuousOn u_cl (closure Ω) := by
    intro x hx_cl; have hx_split := hx_cl
    rw [closure_eq_interior_union_frontier, hopen.interior_eq] at hx_split
    rcases hx_split with hxΩ | hxf
    · have hev : u_cl =ᶠ[𝓝[closure Ω] x] u_int :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hxΩ)) fun w hwΩ ↦ hucl_eq_int
          w hwΩ
      exact (huint_cd.continuousOn.continuousAt (hopen.mem_nhds
        hxΩ)).continuousWithinAt.congr_of_eventuallyEq hev (hucl_eq_int x hxΩ)
    · let q₀ : frontier Ω := ⟨x, hxf⟩
      have hev : u_cl =ᶠ[𝓝[closure Ω] x] f_b q₀ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hUb_open q₀).mem_nhds (hUb_mem
          q₀))] with w hw_cl hw_U
        exact hucl_eq_fb q₀ w ⟨hw_cl, hw_U⟩
      exact ((hfb_cd q₀).continuousOn.continuousAt ((hUb_open q₀).mem_nhds (hUb_mem
        q₀))).continuousWithinAt.congr_of_eventuallyEq hev (hucl_eq_fb q₀ x ⟨hx_cl, hUb_mem q₀⟩)
  have hucl_bd : ∀ x ∈ closure Ω, |u_cl x| ≤ Mg / lam := fun x hx_cl ↦ by
    have hx_split := hx_cl; rw [closure_eq_interior_union_frontier, hopen.interior_eq] at hx_split
    rcases hx_split with hxΩ | hxf
    · rw [hucl_eq_int x hxΩ]; exact huint_bd x hxΩ
    · rw [hucl_eq_fb ⟨x, hxf⟩ x ⟨hx_cl, hUb_mem ⟨x, hxf⟩⟩]
      exact hfb_bd ⟨x, hxf⟩ x ⟨hx_cl, hUb_mem ⟨x, hxf⟩⟩
  refine ⟨u_cl, hucl_cont, hucl_bd, fun R hR ↦ ?_⟩
  let K_R : Set (Euc (m + 1)) := closure Ω ∩ closedBall 0 (R + 2)
  have hKR_comp : IsCompact K_R := (isCompact_closedBall (0 : Euc (m + 1)) (R + 2)).inter_left
    isClosed_closure
  have hloc_ball : ∀ z : K_R, ∃ (r_z : ℝ) (f_z : Euc (m + 1) → ℝ), 0 < r_z ∧ ContDiffOn ℝ 2 f_z
    (ball (z : Euc (m + 1)) (3 * r_z)) ∧ (∀ x ∈ closure Ω ∩ ball (z : Euc (m + 1)) (3 * r_z), f_z x
    = u_cl x) ∧ (∀ p ∈ frontier Ω ∩ ball (z : Euc (m + 1)) (3 * r_z), ⟪gradient f_z p,
    inwardUnitNormal Ω p⟫_ℝ = 0) := by
    rintro ⟨z, hz_cl, _⟩; have hz_split := hz_cl
    rw [closure_eq_interior_union_frontier, hopen.interior_eq] at hz_split
    rcases hz_split with hzΩ | hzf
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen z hzΩ
      refine ⟨δ / 3, u_int, by positivity, ?_, fun x ⟨_, hxB⟩ ↦ ?_, fun p ⟨hp_fr, hpB⟩ ↦ ?_⟩
      · rw [show 3 * (δ / 3) = δ by ring]; exact (huint_cd.of_le (by simp)).mono hδ_sub
      · rw [show 3 * (δ / 3) = δ by ring] at hxB; exact (hucl_eq_int x (hδ_sub hxB)).symm
      · rw [show 3 * (δ / 3) = δ by ring] at hpB
        rw [frontier, hopen.interior_eq] at hp_fr; exact absurd (hδ_sub hpB) hp_fr.2
    · let qz : frontier Ω := ⟨z, hzf⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hUb_open qz) z (hUb_mem qz)
      refine ⟨δ / 3, f_b qz, by positivity, ?_, fun x ⟨hx_cl, hxB⟩ ↦ ?_,
        fun p ⟨hp_fr, hpB⟩ ↦ ?_⟩
      · rw [show 3 * (δ / 3) = δ by ring]; exact (hfb_cd qz).mono hδ_sub
      · rw [show 3 * (δ / 3) = δ by ring] at hxB
        exact (hucl_eq_fb qz x ⟨hx_cl, hδ_sub hxB⟩).symm
      · rw [show 3 * (δ / 3) = δ by ring] at hpB; exact hfb_norm qz p ⟨hp_fr, hδ_sub hpB⟩
  choose r_z f_z hr_z hfz_cd hfz_eq hfz_bc using hloc_ball
  obtain ⟨s, hs_cov⟩ := hKR_comp.elim_finite_subcover (fun z : K_R ↦ ball (z : Euc (m + 1)) (r_z
    z)) (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_z ⟨x, hx⟩)⟩
  let bump : ∀ k : s, ContDiffBump (k.1 : Euc (m + 1)) := fun k ↦
    { rIn := r_z k.1, rOut := 2 * r_z k.1,
      rIn_pos := hr_z k.1, rIn_lt_rOut := by linarith [hr_z k.1] }
  let ρ_cut : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let σ : Euc (m + 1) → ℝ := fun y ↦ ∑ k : s, bump k y
  let denom : Euc (m + 1) → ℝ := fun y ↦ σ y + ρ_cut (σ y)
  have hσ_nn : ∀ y, 0 ≤ σ y := fun y ↦ Finset.sum_nonneg fun k _ ↦ (bump k).nonneg
  have hσ_cd : ContDiff ℝ ∞ σ := ContDiff.sum fun k _ ↦ (bump k).contDiff
  have hdenom_cd : ContDiff ℝ ∞ denom := hσ_cd.add (ρ_cut.contDiff.comp hσ_cd)
  have hdenom_pos : ∀ y, 0 < denom y := fun y ↦ by
    dsimp only [denom]
    rcases le_or_gt (σ y) (1 / 4) with hle | hgt
    · have hmem : σ y ∈ closedBall (0 : ℝ) ρ_cut.rIn := by
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hσ_nn y)]; exact hle
      rw [ρ_cut.one_of_mem_closedBall hmem]; linarith [hσ_nn y]
    · linarith [ρ_cut.nonneg (x := σ y)]
  let ψ_k : s → Euc (m + 1) → ℝ := fun k y ↦ bump k y / denom y
  have hψ_cd : ∀ k : s, ContDiff ℝ ∞ (ψ_k k) := fun k ↦ (bump k).contDiff.div hdenom_cd fun y ↦
    (hdenom_pos y).ne'
  have hψ_tsupp : ∀ k : s, tsupport (ψ_k k) ⊆ closedBall (k.1 : Euc (m + 1)) (2 * r_z k.1) := fun k
    ↦ by
      have hsub : Function.support (ψ_k k) ⊆ Function.support (bump k) := fun y hy h0 ↦ hy
        (by simp only [ψ_k, h0, zero_div])
      exact (closure_mono hsub).trans (by rw [← tsupport, (bump k).tsupport_eq])
  let U_cov : Set (Euc (m + 1)) := ⋃ z ∈ s, ball (z : Euc (m + 1)) (r_z z)
  have hUcov_open : IsOpen U_cov := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hsum_ψ_one : ∀ x ∈ U_cov, ∑ k : s, ψ_k k x = 1 := fun x hx ↦ by
    rw [mem_iUnion₂] at hx; obtain ⟨z₀, hz₀_s, hx_ball⟩ := hx; let k₀ : s := ⟨z₀, hz₀_s⟩
    have hσ_ge : 1 ≤ σ x := by
      calc (1 : ℝ) = bump k₀ x := ((bump k₀).one_of_mem_closedBall (ball_subset_closedBall
          hx_ball)).symm
        _ ≤ ∑ k : s, bump k x := Finset.single_le_sum (fun k _ ↦ (bump k).nonneg) (Finset.mem_univ
          k₀)
    have hρ_zero : ρ_cut (σ x) = 0 := by
      apply ρ_cut.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; change (1 / 2 : ℝ) ≤ σ x; linarith
    simp only [ψ_k, denom, hρ_zero, add_zero, ← Finset.sum_div]; exact div_self (by linarith)
  let piece : s → Euc (m + 1) → ℝ := fun k x ↦ ψ_k k x * f_z k.1 x
  have hpiece_zero : ∀ (k : s) (x : Euc (m + 1)), x ∉ closedBall (k.1 : Euc (m + 1)) (2 * r_z k.1)
    → piece k x = 0 := fun k x hx ↦ by
    simp [piece, image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψ_tsupp k hm))]
  have hpiece_cd : ∀ k : s, ContDiff ℝ 2 (piece k) := fun k ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ ball (k.1 : Euc (m + 1)) (3 * r_z k.1)
    · exact ((hψ_cd k).of_le (by simp)).contDiffAt.mul
        ((hfz_cd k.1).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hnot : x ∉ closedBall (k.1 : Euc (m + 1)) (2 * r_z k.1) := fun hm ↦
        hx (closedBall_subset_ball (by linarith [hr_z k.1]) hm)
      have hev : piece k =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hnot) fun w hw ↦ hpiece_zero k w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hpiece_cpt : ∀ k : s, HasCompactSupport (piece k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (k.1 : Euc (m + 1)) (2 *
    r_z k.1))
      fun x hx ↦ by by_contra hnot; exact hx (hpiece_zero k x hnot)
  let V_R : Euc (m + 1) → ℝ := fun x ↦ ∑ k : s, piece k x
  have hVR_cd : ContDiff ℝ 2 V_R := ContDiff.sum fun k _ ↦ hpiece_cd k
  have hVR_cpt : HasCompactSupport V_R := hasCompactSupport_sum_univ hpiece_cpt
  have hVR_eq_KR : ∀ x ∈ K_R, V_R x = u_cl x := fun x hx ↦ by
    have hterm : ∀ k : s, piece k x = ψ_k k x * u_cl x := fun k ↦ by
      by_cases hxk : x ∈ closedBall (k.1 : Euc (m + 1)) (2 * r_z k.1)
      · dsimp only [piece]
        rw [hfz_eq k.1 x ⟨hx.1, closedBall_subset_ball (by linarith [hr_z k.1]) hxk⟩]
      · rw [hpiece_zero k x hxk,
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hxk (hψ_tsupp k hm)), zero_mul]
    calc V_R x = ∑ k : s, ψ_k k x * u_cl x := Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (∑ k : s, ψ_k k x) * u_cl x := (Finset.sum_mul _ _ _).symm
      _ = u_cl x := by rw [hsum_ψ_one x (hs_cov hx), one_mul]
  have hVR_eq_ball : ∀ x ∈ closure Ω ∩ ball 0 (R + 3 / 2), V_R x = u_cl x := fun x ⟨hx_cl, hx_b⟩ ↦
    hVR_eq_KR x ⟨hx_cl, ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith) )
    hx_b⟩
  let W_R : Set (Euc (m + 1)) := Ω ∩ ball 0 (R + 3 / 2)
  have hWR_open : IsOpen W_R := hopen.inter isOpen_ball
  have hVu_WR : W1p.value u =ᵐ[volume.restrict W_R] V_R := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left : W_R ⊆ Ω) huint_ae,
      ae_restrict_mem hWR_open.measurableSet] with x hx1 ⟨hxΩ, hxB⟩
    rw [hx1, hVR_eq_ball x ⟨subset_closure hxΩ, hxB⟩, hucl_eq_int x hxΩ]
  have hpde_WR := interior_pde_on_open_subset hopen hWR_open inter_subset_left hg_cd.continuous
    hu_sol hVR_cd hVu_WR
  have hpde_cl : ∀ x ∈ closure Ω ∩ closedBall 0 (R + 1), (1 / 2 : ℝ) * Δ V_R x - lam * V_R x = -g x
    := by
    intro x ⟨hx_cl, hx_cb⟩
    have hres_cont : Continuous (fun w ↦ |(1 / 2 : ℝ) * Δ V_R w - lam * V_R w + g w|) :=
      continuous_abs.comp (((continuous_const.mul hVR_cd.continuous_laplacian).sub
      (continuous_const.mul hVR_cd.continuous)).add hg_cd.continuous)
    have hle : |(1 / 2 : ℝ) * Δ V_R x - lam * V_R x + g x| ≤ 0 := le_zero_on_closure_inter_open
      isOpen_ball hres_cont.continuousOn (fun w hw ↦ by
          have hp := hpde_WR w hw
          rw [show (1 / 2 : ℝ) * Δ V_R w - lam * V_R w + g w = 0 by linarith, abs_zero])
        x ⟨hx_cl, closedBall_subset_ball (by linarith) hx_cb⟩
    linarith [abs_nonpos_iff.mp hle]
  have hbc_cl : ∀ q ∈ frontier Ω ∩ closedBall 0 (R + 1), ⟪gradient V_R q, inwardUnitNormal Ω q⟫_ℝ =
    0 := by
    rintro q ⟨hq_fr, hq_cb⟩; let ν_q : Euc (m + 1) := inwardUnitNormal Ω q
    have hq_KR : q ∈ K_R := ⟨frontier_subset_closure hq_fr, closedBall_subset_closedBall
      (by linarith) hq_cb⟩
    have hev_one : (fun x ↦ ∑ k : s, ψ_k k x) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (hUcov_open.mem_nhds (hs_cov hq_KR)) fun x hx ↦ hsum_ψ_one x hx
    have hd_sum_ψ : HasFDerivAt (fun x ↦ ∑ k : s, ψ_k k x) (∑ k : s, fderiv ℝ (ψ_k k) q) q :=
      (HasFDerivAt.sum fun k _ ↦ ((hψ_cd k).differentiable (by simp) q).hasFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp only [Finset.sum_apply])
    have hsum_grad_ψ : ∑ k : s, ⟪gradient (ψ_k k) q, ν_q⟫_ℝ = 0 := by
      have hfd0 : ∑ k : s, fderiv ℝ (ψ_k k) q = 0 := by
        rw [← hd_sum_ψ.fderiv, hev_one.fderiv_eq]; simp
      have happ := congrArg (fun L : Euc (m + 1) →L[ℝ] ℝ ↦ L ν_q) hfd0
      simpa only [FunLike.coe_sum, Finset.sum_apply, zero_apply, gradient,
        InnerProductSpace.toDual_symm_apply] using happ
    have hd_VR : HasFDerivAt V_R (∑ k : s, fderiv ℝ (piece k) q) q := (HasFDerivAt.sum fun k _ ↦
      ((hpiece_cd k).differentiable (by norm_num) q).hasFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [V_R])
    have hpiece_term : ∀ k : s, ⟪gradient (piece k) q, ν_q⟫_ℝ = u_cl q * ⟪gradient (ψ_k k) q,
      ν_q⟫_ℝ := fun k ↦ by
      by_cases hqk : q ∈ ball (k.1 : Euc (m + 1)) (3 * r_z k.1)
      · have hd_prod : HasFDerivAt (piece k)
            (ψ_k k q • fderiv ℝ (f_z k.1) q + f_z k.1 q • fderiv ℝ (ψ_k k) q) q :=
          ((hψ_cd k).differentiable (by simp) q).hasFDerivAt.mul (((hfz_cd k.1).differentiableOn
            (by norm_num) q hqk).differentiableAt (isOpen_ball.mem_nhds hqk)).hasFDerivAt
        have hlin : ⟪gradient (piece k) q, ν_q⟫_ℝ = ψ_k k q * ⟪gradient (f_z k.1) q, ν_q⟫_ℝ + f_z
          k.1 q * ⟪gradient (ψ_k k) q, ν_q⟫_ℝ := by
          simp only [gradient, InnerProductSpace.toDual_symm_apply, hd_prod.fderiv, add_apply,
            smul_apply, smul_eq_mul]
        rw [hlin, hfz_bc k.1 q ⟨hq_fr, hqk⟩, mul_zero, zero_add, hfz_eq k.1 q
          ⟨frontier_subset_closure hq_fr, hqk⟩]
      · have hnot : q ∉ closedBall (k.1 : Euc (m + 1)) (2 * r_z k.1) := fun hm ↦
          hqk (closedBall_subset_ball (by linarith [hr_z k.1]) hm)
        have hev_p : piece k =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem
          (isClosed_closedBall.isOpen_compl.mem_nhds hnot) fun w hw ↦ hpiece_zero k w hw
        have hev_ψ : ψ_k k =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem
          (isClosed_closedBall.isOpen_compl.mem_nhds hnot) fun w hw ↦
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hw (hψ_tsupp k hm))
        simp [gradient, hev_p.fderiv_eq, hev_ψ.fderiv_eq]
    have hVR_sum : ⟪gradient V_R q, ν_q⟫_ℝ = ∑ k : s, ⟪gradient (piece k) q, ν_q⟫_ℝ := by
      simp only [gradient, InnerProductSpace.toDual_symm_apply, hd_VR.fderiv, FunLike.coe_sum,
        Finset.sum_apply]
    rw [hVR_sum, Finset.sum_congr rfl fun k _ ↦ hpiece_term k, ← Finset.mul_sum, hsum_grad_ψ,
      mul_zero]
  exact ⟨V_R, hVR_cd, hVR_cpt, hVR_eq_ball, hpde_cl, hbc_cl⟩

end CompactBallLift

/-! ### 5. Outer-Annulus Defining-Function Barrier and Global Test-Function Pairs -/

section ScreenedNeumannTestPair

private lemma inter_subset_defining_local {E : Type*} {T S S' : Set E} {P : E → Prop} (hsub : S' ⊆
  S) (hTS : T ∩ S = {x ∈ S | P x}) : T ∩ S' = {x ∈ S' | P x} := by
  ext w; constructor
  · rintro ⟨hwT, hwS'⟩; have hm : w ∈ T ∩ S := ⟨hwT, hsub hwS'⟩
    rw [hTS, mem_ofPred_eq] at hm; exact ⟨hwS', hm.2⟩
  · rintro ⟨hwS', hwP⟩; have hm : w ∈ {x ∈ S | P x} := ⟨hsub hwS', hwP⟩
    rw [← hTS] at hm; exact ⟨hm.1, hwS'⟩

/-- For any open domain $\Omega \subseteq \mathbb{R}^d$ satisfying `HasCkHolderDefiningBoundary 2 α
r₀ M Ω` ($\alpha \in (0, 1)$), $\lambda > 0$, and $g \in C^\infty_c(\mathbb{R}^d)$ bounded by
$M_g \ge 0$, there exists a continuous closure representative $u_{\mathrm{cl}}$ on
$\overline{\Omega}$ bounded by $M_g / \lambda$ such that for every $R > 0$, there exist
$\psi^+, \psi^- \in C^2_c(\mathbb{R}^d)$ with nonnegative inward normal derivative across all of
$\partial\Omega$ that agree with $\pm u_{\mathrm{cl}}$ and solve the classical screened Poisson
equations $\frac{1}{2}\Delta \psi^\pm - \lambda \psi^\pm = \mp g$ on
$\overline{\Omega} \cap \overline{B(0, R)}$. -/
theorem exists_screenedNeumann_testPair {d : ℕ} {α r₀ M lam Mg : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin
  d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) (hlam : 0 < lam) {g :
  EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g) (hMg : 0 ≤
  Mg) (hg_bd : ∀ x, |g x| ≤ Mg) : ∃ u_cl : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn u_cl (closure
  Ω) ∧ (∀ x ∈ closure Ω, |u_cl x| ≤ Mg / lam) ∧ ∀ R : ℝ, 0 < R → ∃ ψ_pos ψ_neg : EuclideanSpace ℝ
  (Fin d) → ℝ, ContDiff ℝ 2 ψ_pos ∧ HasCompactSupport ψ_pos ∧ ContDiff ℝ 2 ψ_neg ∧
  HasCompactSupport ψ_neg ∧ (∀ q ∈ frontier Ω, 0 ≤ ⟪gradient ψ_pos q, inwardUnitNormal Ω q⟫_ℝ) ∧ (∀
  q ∈ frontier Ω, 0 ≤ ⟪gradient ψ_neg q, inwardUnitNormal Ω q⟫_ℝ) ∧ ∀ x ∈ closure Ω ∩
  Metric.closedBall 0 R, ψ_pos x = u_cl x ∧ ψ_neg x = -u_cl x ∧ (1 / 2 : ℝ) * Δ ψ_pos x - lam *
  ψ_pos x = -g x ∧ (1 / 2 : ℝ) * Δ ψ_neg x - lam * ψ_neg x = g x := by
  obtain ⟨u_cl, hucl_cont, hucl_bd, hlift⟩ := exists_compactBall_neumann_lift hΩ hα hlam hg_cd
    hg_cpt hMg hg_bd
  rcases hasCkHolderDefiningBoundary_iff.mp hΩ with ⟨_, _, _, hr₀, _, _, hdef⟩
  refine ⟨u_cl, hucl_cont, hucl_bd, fun R hR ↦ ?_⟩
  obtain ⟨V_R, hVR_cd, hVR_cpt, hVR_eq, hVR_pde, hVR_bc⟩ := hlift R hR
  let S_R : Set (Euc d) := tsupport V_R ∩ (frontier Ω ∩ (ball (0 : Euc d) (R + 1))ᶜ)
  have hSR_comp : IsCompact S_R := hVR_cpt.isCompact.inter_right (isClosed_frontier.inter
    isOpen_ball.isClosed_compl)
  have hloc_def : ∀ q : S_R, ∃ (ρ_q : ℝ) (φ_q : Euc d → ℝ), 0 < ρ_q ∧ ρ_q ≤ 1 / 4 ∧ ContDiff ℝ 2
    φ_q ∧ (∀ p ∈ frontier Ω ∩ ball (q : Euc d) (2 * ρ_q), φ_q p = 0 ∧ 1 / 2 ≤ ⟪gradient φ_q p,
    inwardUnitNormal Ω p⟫_ℝ) := by
    rintro ⟨q, _, hq_fr, _⟩; obtain ⟨φ_q, hφ_cd, hφq, hgrad1, _, _, hΩ_eq, hfr_eq⟩ := hdef q hq_fr
    have hgrad_cont : Continuous (gradient φ_q) := (InnerProductSpace.toDual ℝ (Euc
      d)).symm.continuous.comp ((hφ_cd.of_le one_le_two).continuous_fderiv one_ne_zero)
    have hopen_half : IsOpen {x : Euc d | 1 / 2 < ‖gradient φ_q x‖} := isOpen_lt continuous_const
      (continuous_norm.comp hgrad_cont)
    obtain ⟨δ_q, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_half q (lt_of_lt_of_le (by norm_num)
      hgrad1)
    let ρ_q : ℝ := min (min (r₀ / 2) (δ_q / 2)) (1 / 4)
    have hρ_pos : 0 < ρ_q := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    have h2ρ_le_r₀ : 2 * ρ_q ≤ r₀ := by
      linarith [(min_le_left (min (r₀ / 2) (δ_q / 2)) (1 / 4)).trans (min_le_left (r₀ / 2) (δ_q /
        2))]
    have h2ρ_le_δ : 2 * ρ_q ≤ δ_q := by
      linarith [(min_le_left (min (r₀ / 2) (δ_q / 2)) (1 / 4)).trans (min_le_right (r₀ / 2) (δ_q /
        2))]
    refine ⟨ρ_q, φ_q, hρ_pos, min_le_right _ _, hφ_cd, fun p ⟨hp_fr, hp_b⟩ ↦ ?_⟩
    have hp_r₀ : p ∈ ball q r₀ := ball_subset_ball h2ρ_le_r₀ hp_b
    have hgrad_ge : 1 / 2 ≤ ‖gradient φ_q p‖ := (hδ_sub (ball_subset_ball h2ρ_le_δ hp_b)).le
    have hgrad_p_pos : 0 < ‖gradient φ_q p‖ := lt_of_lt_of_le (by norm_num) hgrad_ge
    have hφp : φ_q p = 0 := by
      have hm : p ∈ frontier Ω ∩ ball q r₀ := ⟨hp_fr, hp_r₀⟩
      rw [hfr_eq, mem_ofPred_eq] at hm; exact hm.2
    have hrad_p : 0 < r₀ - dist p q := sub_pos.mpr (mem_ball.mp hp_r₀)
    have hsub_p : ball p (r₀ - dist p q) ⊆ ball q r₀ := ball_subset_ball' (by linarith)
    have hν_p := inwardUnitNormal_eq_of_localDefining hrad_p (hφ_cd.of_le one_le_two).contDiffOn
      hφp (norm_pos_iff.mp hgrad_p_pos) (inter_subset_defining_local hsub_p hΩ_eq)
      (inter_subset_defining_local hsub_p hfr_eq)
    refine ⟨hφp, ?_⟩
    rw [hν_p, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖gradient φ_q p‖⁻¹ * ‖gradient φ_q p‖ ^ 2 = ‖gradient φ_q p‖ by
        field_simp [hgrad_p_pos.ne']]
    exact hgrad_ge
  choose ρ_q φ_q hρ_pos hρ_quarter hφ_cd hφ_fr using hloc_def
  obtain ⟨t, ht_cov⟩ := hSR_comp.elim_finite_subcover (fun q : S_R ↦ ball (q : Euc d) (ρ_q q)) (fun
    _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
  let β_j : ∀ j : t, ContDiffBump (j.1 : Euc d) := fun j ↦
    { rIn := ρ_q j.1, rOut := 3 / 2 * ρ_q j.1,
      rIn_pos := hρ_pos j.1, rIn_lt_rOut := by linarith [hρ_pos j.1] }
  let term_j : t → Euc d → ℝ := fun j x ↦ β_j j x * φ_q j.1 x
  let Φ_R : Euc d → ℝ := fun x ↦ ∑ j : t, term_j j x
  have hΦ_cd : ContDiff ℝ 2 Φ_R := ContDiff.sum fun j _ ↦ ((β_j j).contDiff (n := 2)).mul (hφ_cd
    j.1)
  have hΦ_cpt : HasCompactSupport Φ_R := hasCompactSupport_sum_univ fun j ↦ (β_j
    j).hasCompactSupport.mul_right
  have hΦ_zero_inner : ∀ x ∈ ball (0 : Euc d) (R + 1 / 2), Φ_R x = 0 := fun x hx ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_not_ball : (j.1 : Euc d) ∉ ball 0 (R + 1) := j.1.2.2.2
    rw [mem_ball_zero_iff, not_lt] at hj_not_ball; rw [mem_ball_zero_iff] at hx
    have htri : ‖(j.1 : Euc d)‖ ≤ ‖x‖ + dist x (j.1 : Euc d) := by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖(j.1 : Euc d)‖ = ‖x + ((j.1 : Euc d) - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖(j.1 : Euc d) - x‖ := norm_add_le _ _
    have hdist_gt : 3 / 2 * ρ_q j.1 < dist x (j.1 : Euc d) := by linarith [hρ_quarter j.1]
    simp [term_j, (β_j j).zero_of_le_dist hdist_gt.le]
  have hterm_fr : ∀ (j : t), ∀ p ∈ frontier Ω, (1 / 2 : ℝ) * β_j j p ≤ ⟪gradient (term_j j) p,
    inwardUnitNormal Ω p⟫_ℝ := by
    intro j p hp_fr
    by_cases hp_b : p ∈ ball (j.1 : Euc d) (2 * ρ_q j.1)
    · obtain ⟨hφ0, hinner_ge⟩ := hφ_fr j.1 p ⟨hp_fr, hp_b⟩
      have hd_prod : HasFDerivAt (term_j j) (β_j j p • fderiv ℝ (φ_q j.1) p + φ_q j.1 p • fderiv ℝ
        (β_j j) p) p := (((β_j j).contDiff (n := 2)).differentiable (by norm_num)
        p).hasFDerivAt.mul ((hφ_cd j.1).differentiable (by norm_num) p).hasFDerivAt
      rw [hφ0, zero_smul, add_zero] at hd_prod
      have hgrad_eq : ⟪gradient (term_j j) p, inwardUnitNormal Ω p⟫_ℝ = β_j j p * ⟪gradient (φ_q
        j.1) p, inwardUnitNormal Ω p⟫_ℝ := by
        simp only [gradient, InnerProductSpace.toDual_symm_apply, hd_prod.fderiv, smul_apply,
          smul_eq_mul]
      rw [hgrad_eq]; nlinarith [(β_j j).nonneg (x := p)]
    · have hp_not_cb : p ∉ closedBall (j.1 : Euc d) (3 / 2 * ρ_q j.1) := fun hm ↦
        hp_b (closedBall_subset_ball (by linarith [hρ_pos j.1]) hm)
      have hβ0 : β_j j p = 0 := image_eq_zero_of_notMem_tsupport (by
        rw [(β_j j).tsupport_eq]; exact hp_not_cb)
      have hev : term_j j =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp_not_cb] with w hw
        have hw0 : β_j j w = 0 := image_eq_zero_of_notMem_tsupport (by
          rw [(β_j j).tsupport_eq]; exact hw)
        simp [term_j, hw0]
      rw [hβ0, mul_zero, gradient, hev.fderiv_eq]; simp
  have hΦ_fr_sum : ∀ p ∈ frontier Ω, (1 / 2 : ℝ) * (∑ j : t, β_j j p) ≤ ⟪gradient Φ_R p,
    inwardUnitNormal Ω p⟫_ℝ := by
    intro p hp_fr
    have hd_sum : HasFDerivAt Φ_R (∑ j : t, fderiv ℝ (term_j j) p) p := (HasFDerivAt.sum fun j _ ↦
      ((((β_j j).contDiff (n := 2)).mul (hφ_cd j.1)).differentiable (by norm_num)
      p).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp only [Φ_R, term_j, Finset.sum_apply])
    have hinner_sum : ⟪gradient Φ_R p, inwardUnitNormal Ω p⟫_ℝ = ∑ j : t, ⟪gradient (term_j j) p,
      inwardUnitNormal Ω p⟫_ℝ := by
      simp only [gradient, InnerProductSpace.toDual_symm_apply, hd_sum.fderiv, FunLike.coe_sum,
        Finset.sum_apply]
    rw [hinner_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm_fr j p hp_fr
  have hΦ_fr_nn : ∀ p ∈ frontier Ω, 0 ≤ ⟪gradient Φ_R p, inwardUnitNormal Ω p⟫_ℝ := fun p hp_fr ↦
    le_trans (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ (β_j j).nonneg)) (hΦ_fr_sum p
    hp_fr)
  have hΦ_SR_half : ∀ p ∈ S_R, 1 / 2 ≤ ⟪gradient Φ_R p, inwardUnitNormal Ω p⟫_ℝ := by
    intro p hp_SR; have hp_cov := ht_cov hp_SR; rw [mem_iUnion₂] at hp_cov
    obtain ⟨q₀, hq₀_t, hp_ball⟩ := hp_cov; let j₀ : t := ⟨q₀, hq₀_t⟩
    have hβ1 : β_j j₀ p = 1 := (β_j j₀).one_of_mem_closedBall (ball_subset_closedBall hp_ball)
    have hsum_ge1 : (1 : ℝ) ≤ ∑ j : t, β_j j p := by
      calc (1 : ℝ) = β_j j₀ p := hβ1.symm
        _ ≤ ∑ j : t, β_j j p := Finset.single_le_sum (fun j _ ↦ (β_j j).nonneg) (Finset.mem_univ
          j₀)
    exact le_trans (by linarith) (hΦ_fr_sum p hp_SR.2.1)
  obtain ⟨M_fd, hM_fd⟩ := (hVR_cpt.fderiv ℝ).exists_bound_of_continuous ((hVR_cd.of_le
    one_le_two).continuous_fderiv one_ne_zero)
  let M_grad : ℝ := max 0 M_fd
  have hM_grad_nn : 0 ≤ M_grad := le_max_left 0 M_fd
  have hVR_fd_le : ∀ x, ‖fderiv ℝ V_R x‖ ≤ M_grad := fun x ↦ (hM_fd x).trans (le_max_right 0 M_fd)
  let C_R : ℝ := 2 * M_grad
  have hCR_nn : 0 ≤ C_R := by positivity
  let ψ_sgn : ℝ → Euc d → ℝ := fun s_gn x ↦ s_gn * V_R x + C_R * Φ_R x
  have hψ_cd : ∀ s_gn : ℝ, ContDiff ℝ 2 (ψ_sgn s_gn) := fun s_gn ↦ (contDiff_const.mul hVR_cd).add
    (contDiff_const.mul hΦ_cd)
  have hψ_cpt : ∀ s_gn : ℝ, HasCompactSupport (ψ_sgn s_gn) := fun s_gn ↦ (hVR_cpt.comp_left
    (mul_zero s_gn)).add (hΦ_cpt.comp_left (mul_zero C_R))
  have hbc_sign : ∀ (s_gn : ℝ), |s_gn| ≤ 1 → ∀ q ∈ frontier Ω, 0 ≤ ⟪gradient (ψ_sgn s_gn) q,
    inwardUnitNormal Ω q⟫_ℝ := fun s_gn hs_gn q hq_fr ↦ by
    have hd : HasFDerivAt (ψ_sgn s_gn) (s_gn • fderiv ℝ V_R q + C_R • fderiv ℝ Φ_R q) q :=
      (((hVR_cd.differentiable (by norm_num) q).hasFDerivAt).const_mul s_gn).add
      (((hΦ_cd.differentiable (by norm_num) q).hasFDerivAt).const_mul C_R)
    have hlin : ⟪gradient (ψ_sgn s_gn) q, inwardUnitNormal Ω q⟫_ℝ = s_gn * ⟪gradient V_R q,
      inwardUnitNormal Ω q⟫_ℝ + C_R * ⟪gradient Φ_R q, inwardUnitNormal Ω q⟫_ℝ := by
      simp only [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv, add_apply, smul_apply,
        smul_eq_mul]
    rw [hlin]
    by_cases hp_cb : q ∈ closedBall (0 : Euc d) (R + 1)
    · rw [hVR_bc q ⟨hq_fr, hp_cb⟩, mul_zero, zero_add]; exact mul_nonneg hCR_nn (hΦ_fr_nn q hq_fr)
    · by_cases hp_ts : q ∈ tsupport V_R
      · have hp_SR : q ∈ S_R := ⟨hp_ts, hq_fr, fun hm ↦ hp_cb (ball_subset_closedBall hm)⟩
        have h1 : |⟪gradient V_R q, inwardUnitNormal Ω q⟫_ℝ| ≤ M_grad := by
          calc |⟪gradient V_R q, inwardUnitNormal Ω q⟫_ℝ|
              ≤ ‖gradient V_R q‖ * ‖inwardUnitNormal Ω q‖ := abs_real_inner_le_norm _ _
            _ = ‖fderiv ℝ V_R q‖ * 1 := by
                rw [hΩ.norm_inwardUnitNormal hq_fr, gradient, LinearIsometryEquiv.norm_map]
            _ ≤ M_grad := by linarith [hVR_fd_le q]
        have habs_V : |s_gn * ⟪gradient V_R q, inwardUnitNormal Ω q⟫_ℝ| ≤ M_grad := by
          rw [abs_mul]; exact (mul_le_mul hs_gn h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hbar_ge : M_grad ≤ C_R * ⟪gradient Φ_R q, inwardUnitNormal Ω q⟫_ℝ := by
          dsimp only [C_R]; nlinarith [hΦ_SR_half q hp_SR, hM_grad_nn]
        linarith [(abs_le.mp habs_V).1, hbar_ge]
      · have hev0 : V_R =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem
          ((isClosed_tsupport V_R).isOpen_compl.mem_nhds hp_ts) fun w hw ↦
            image_eq_zero_of_notMem_tsupport hw
        have hgV0 : ∇ V_R q = 0 := by simp [gradient, hev0.fderiv_eq]
        rw [hgV0, inner_zero_left, mul_zero, zero_add]
        exact mul_nonneg hCR_nn (hΦ_fr_nn q hq_fr)
  have hψ_in : ∀ (s_gn : ℝ) {x : Euc d}, x ∈ closure Ω ∩ closedBall 0 R → ψ_sgn s_gn x = s_gn *
    u_cl x ∧ (1 / 2 : ℝ) * Δ (ψ_sgn s_gn) x - lam * ψ_sgn s_gn x = -s_gn * g x := fun s_gn {x}
    ⟨hx_cl, hx_cb⟩ ↦ by
      have hx_b12 : x ∈ ball (0 : Euc d) (R + 1 / 2) := closedBall_subset_ball (by linarith) hx_cb
      have hVx : V_R x = u_cl x := hVR_eq x ⟨hx_cl, closedBall_subset_ball (by linarith) hx_cb⟩
      have hval : ψ_sgn s_gn x = s_gn * u_cl x := by
        dsimp only [ψ_sgn]; rw [hΦ_zero_inner x hx_b12, mul_zero, add_zero, hVx]
      have hev_fd : fderiv ℝ (ψ_sgn s_gn) =ᶠ[𝓝 x] s_gn • fderiv ℝ V_R := by
        filter_upwards [isOpen_ball.mem_nhds hx_b12] with w hw
        have hev_w : ψ_sgn s_gn =ᶠ[𝓝 w] fun z ↦ s_gn * V_R z := Filter.eventually_of_mem
          (isOpen_ball.mem_nhds hw) fun z hz ↦ by
            dsimp only [ψ_sgn]; rw [hΦ_zero_inner z hz, mul_zero, add_zero]
        change fderiv ℝ (ψ_sgn s_gn) w = s_gn • fderiv ℝ V_R w
        rw [hev_w.fderiv_eq]
        exact (((hVR_cd.differentiable (by norm_num) w).hasFDerivAt).const_mul s_gn).fderiv
      have hlap : Δ (ψ_sgn s_gn) x = s_gn * Δ V_R x := by
        rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hev_fd.fderiv_eq,
          fderiv_const_smul ((hVR_cd.fderiv_right (m := 1) (by norm_num) ).differentiable
          one_ne_zero x), map_smul, smul_eq_mul]
      have hpde := hVR_pde x ⟨hx_cl, closedBall_subset_closedBall (by linarith) hx_cb⟩
      exact ⟨hval, by rw [hlap, hval, ← hVx]; linear_combination s_gn * hpde⟩
  refine ⟨ψ_sgn 1, ψ_sgn (-1), hψ_cd 1, hψ_cpt 1, hψ_cd (-1), hψ_cpt (-1), hbc_sign 1 (by norm_num)
    , hbc_sign (-1) (by norm_num) , fun x hx ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := hψ_in 1 hx; obtain ⟨hn1, hn2⟩ := hψ_in (-1) hx
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end ScreenedNeumannTestPair

end PaperLib.ProbabilityTheory
