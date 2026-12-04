/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Viscosity

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Comparison Principles, Perron's Method, and Mañé's Critical Value

Crandall–Ishii–Lions comparison principle and uniqueness for discounted Hamilton–Jacobi
equations, Perron's construction of viscosity solutions between barriers for general coercive
equations, existence and uniqueness of discounted solutions, existence, uniqueness, and dual
variational characterizations of Mañé's critical value `criticalValue I H`, and small-discount
asymptotics on compact Riemannian manifolds without boundary.

## Main declarations

- `Dynamics.discounted_comparison`, `Dynamics.eq_of_isManifoldHJViscositySolution_discounted`:
  Crandall–Ishii–Lions comparison principle and uniqueness for
  `δ * u + H (x, d_x u) - f x = 0` (`δ > 0`).
- `Dynamics.perronEnvelope`, `Dynamics.isManifoldHJViscositySolution_perronEnvelope`:
  Perron envelope and construction of continuous viscosity solutions between sub- and
  supersolution barriers.
- `Dynamics.existsUnique_isManifoldHJViscositySolution_discounted`: existence and uniqueness of
  discounted viscosity solutions `u_δ` for `δ > 0`.
- `Dynamics.criticalValue`, `Dynamics.exists_subseq_tendstoUniformly_discounted_sub_sInf`,
  `Dynamics.exists_isStationaryHJSolution_criticalValue`,
  `Dynamics.criticalValue_eq_of_isStationaryHJSolution`,
  `Dynamics.criticalValue_le_of_isStationaryHJSubsolution`,
  `Dynamics.le_criticalValue_of_isStationaryHJSupersolution`,
  `Dynamics.criticalValue_eq_sInf_subsolution`, `Dynamics.criticalValue_eq_sSup_supersolution`,
  `Dynamics.criticalValue_le_sSup_contMDiff`, `Dynamics.criticalValue_mono`,
  `Dynamics.criticalValue_add_const`, `Dynamics.tendsto_mul_discounted_eq_neg_criticalValue`:
  Mañé's critical value, its dual characterizations, monotonicity/shift properties, subsequence
  convergence of minimum-normalized discounted solutions, and uniform convergence
  `δ • u_δ → -c(H)` as `δ → 0+`.
- `Dynamics.witness_circle_criticalValue`: concrete non-vacuity witness on the unit circle.
-/

@[expose] public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter Metric Set TauCeti TauCeti.Manifold
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

/-! ### Coordinate quadratic and chart helpers -/

section Helpers

private lemma coordNormSq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : coordNormSq (-v) = coordNormSq v := by
  simp only [coordNormSq_apply, map_neg, neg_sq]

private lemma tendsto_zero_of_tendsto_coordNormSq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} {v : ι → E}
    (hv : Tendsto (fun i ↦ coordNormSq (v i)) l (𝓝 0)) : Tendsto v l (𝓝 0) := by
  have hcoord : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun i ↦ (Module.finBasis ℝ E).coord j (v i)) l (𝓝 0) := fun j ↦ by
    have hsq : Tendsto (fun i ↦ ((Module.finBasis ℝ E).coord j (v i)) ^ 2) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
        (fun _ ↦ sq_nonneg _) (fun i ↦ by
          simpa only [coordNormSq_apply] using Finset.single_le_sum
            (f := fun k : Fin (Module.finrank ℝ E) ↦
              ((Module.finBasis ℝ E).coord k (v i)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [Metric.tendsto_nhds] at hsq ⊢; intro ε hε
    refine (hsq (ε ^ 2) (sq_pos_of_pos hε)).mono fun i hi ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_sq] at hi; rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hi hε.le)
  have hsum : Tendsto (fun i ↦ ∑ j : Fin (Module.finrank ℝ E),
      (Module.finBasis ℝ E).coord j (v i) • Module.finBasis ℝ E j) l (𝓝 0) := by
    have hfin : ∀ s : Finset (Fin (Module.finrank ℝ E)), Tendsto
        (fun i ↦ ∑ j ∈ s, (Module.finBasis ℝ E).coord j (v i) • Module.finBasis ℝ E j)
        l (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa only [zero_smul, add_zero] using
          ((hcoord a).smul_const (Module.finBasis ℝ E a)).add ih
    exact hfin Finset.univ
  exact hsum.congr fun i ↦ (Module.finBasis ℝ E).sum_repr (v i)

private lemma hasFDerivAt_coordNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    HasFDerivAt (coordNormSq (E := E))
      (∑ i : Fin (Module.finrank ℝ E), (2 * (Module.finBasis ℝ E).coord i v) •
        ((Module.finBasis ℝ E).coord i).toContinuousLinearMap) v := by
  have hsum : HasFDerivAt (fun w : E ↦ ∑ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).coord i w) ^ 2)
      (∑ i : Fin (Module.finrank ℝ E), (2 * (Module.finBasis ℝ E).coord i v) •
        ((Module.finBasis ℝ E).coord i).toContinuousLinearMap) v :=
    HasFDerivAt.fun_sum fun i _ ↦
      (((Module.finBasis ℝ E).coord i).toContinuousLinearMap.hasFDerivAt (x := v)
        |>.pow 2).congr_fderiv (by
          ext w; simp only [smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap']; ring)
  simpa only [← coordNormSq_apply] using hsum

private lemma continuous_fderiv_coordNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (fderiv ℝ (coordNormSq (E := E))) :=
  (coordNormSq_contDiff (E := E)).continuous_fderiv (by simp)

private lemma fderiv_coordNormSq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    fderiv ℝ (coordNormSq (E := E)) (-v) = -fderiv ℝ (coordNormSq (E := E)) v := by
  rw [(hasFDerivAt_coordNormSq (-v)).fderiv, (hasFDerivAt_coordNormSq v).fderiv,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_neg, mul_neg, neg_smul]

private lemma ec_symm_eq_mk_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {x₀ x : M} (hx : x ∈ (chartAt H_mod x₀).source) (q : E →L[ℝ] ℝ) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x
      ((trivializationAt (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symm x q) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (q ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x) := by
  set T := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  have hxb_T : x ∈ T.baseSet := by simpa [T] using hx
  have hxb_ec : x ∈ ec.baseSet := by simpa [ec, T] using hxb_T
  set p : TangentSpace I x →L[ℝ] ℝ := q ∘L T.continuousLinearMapAt ℝ x
  have hclm : ec.continuousLinearMapAt ℝ x p = q := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) ec hxb_ec]
    ext u
    simp [ec, T, p, hom_trivializationAt, Trivialization.continuousLinearMap_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      T.continuousLinearMapAt_symmL hxb_T u]
  have hsymm : ec.symmL ℝ x q = p := by rw [← hclm, ec.symmL_continuousLinearMapAt hxb_ec p]
  refine CotangentBundle.ext rfl fun v ↦ ?_
  rw [← hsymm, ec.symmL_apply hxb_ec q]

private lemma mfderiv_eq_zero_of_isLocalMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {f : M → ℝ} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀) (hmax : IsLocalMax f x₀) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x₀
      (mfderiv I 𝓘(ℝ) f x₀) : CotangentBundle I M).2 = 0 := by
  have ht : Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x₀)) (𝓝 x₀) := by
    simpa only [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using
      (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  have hcomp : IsLocalMax (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
    (ht.eventually hmax).mono fun y hy ↦ by
      dsimp only [Function.comp_apply]
      rwa [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
    (mem_extChartAt_source x₀) (hf.contDiffAt_comp_extChartAt_symm.differentiableAt one_ne_zero)
  ext v; change (mfderiv I 𝓘(ℝ) f x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v = 0
  rw [hmf, hcomp.fderiv_eq_zero]; rfl

private lemma mk_mfderiv_comp_extChartAt_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {x₀ x : M} {g : E → ℝ} {q : E →L[ℝ] ℝ} (hx_src : x ∈ (chartAt H_mod x₀).source)
    (hg : HasFDerivAt g q (extChartAt I x₀ x)) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) (g ∘ extChartAt I x₀) x) :
        CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (q ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x) := by
  have hev : (g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 (extChartAt I x₀ x)]
      g := by
    have hx_tgt : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
      (extChartAt I x₀).map_source (by simpa [extChartAt_source] using hx_src)
    filter_upwards [(isOpen_extChartAt_target (I := I) x₀).mem_nhds hx_tgt] with e he
    dsimp only [Function.comp_apply]; rw [(extChartAt I x₀).right_inv he]
  have hdiff : DifferentiableAt ℝ ((g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x) := hg.differentiableAt.congr_of_eventuallyEq hev
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
    (by simpa [extChartAt_source] using hx_src) hdiff
  have hfd : fderiv ℝ ((g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x) = q := (hg.congr_of_eventuallyEq hev).fderiv
  refine CotangentBundle.ext rfl fun v ↦ ?_
  change (mfderiv I 𝓘(ℝ) (g ∘ extChartAt I x₀) x : TangentSpace I x →L[ℝ] ℝ) v = _
  rw [hmf, hfd, ← TangentBundle.continuousLinearMapAt_trivializationAt hx_src]; rfl

private lemma continuous_zeroCotangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] :
    Continuous (fun x : M ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x 0 : CotangentBundle I M)) :=
  Bundle.Trivialization.continuous_zeroSection ℝ
    (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)

private lemma mk_mfderiv_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    {f : M → ℝ} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀) (c : ℝ) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x₀
      (mfderiv I 𝓘(ℝ) (fun x ↦ f x + c) x₀) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) f x₀) :=
  mk_mfderiv_eq_of_sub_eq_const (hf.add contMDiffAt_const) hf <| by
    rw [show (fun x ↦ (f x + c) - f x) = fun _ ↦ c from
      funext fun _ ↦ add_sub_cancel_left _ _]
    ext v
    change (mfderiv I 𝓘(ℝ) (fun _ : M ↦ c) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v = 0
    rw [(hasMFDerivAt_const c x₀).mfderiv]; rfl

end Helpers

/-! ### Discounted comparison principle and uniqueness -/

section DiscountedComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Discounted comparison principle** on a compact manifold without boundary: if `u₁` is a
viscosity subsolution and `u₂` is a viscosity supersolution of `δ * u + H (x, d_x u) - f x = 0`
with `δ > 0`, `f` continuous, and `H` continuous and fiberwise superlinear, then
`u₁ ≤ u₂`. -/
theorem discounted_comparison
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {δ : ℝ} (hδ : 0 < δ)
    {f : M → ℝ} (hf_cont : Continuous f) {u₁ u₂ : M → ℝ}
    (hu₁ : IsManifoldHJViscositySubsolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) u₁)
    (hu₂ : IsManifoldHJViscositySupersolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) u₂) :
    ∀ x : M, u₁ x ≤ u₂ x := by
  by_contra hnot; push Not at hnot
  obtain ⟨x_bad, hx_bad⟩ := hnot
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn ⟨x_bad, mem_univ x_bad⟩
    (hu₁.continuous.sub hu₂.continuous).continuousOn
  set m₀ : ℝ := u₁ x₀ - u₂ x₀
  have hm₀ : 0 < m₀ := by
    have h1 : u₁ x_bad - u₂ x_bad ≤ u₁ x₀ - u₂ x₀ := hx₀_max (mem_univ x_bad)
    dsimp only [m₀]; linarith
  have hm₀_max : ∀ x : M, u₁ x - u₂ x ≤ m₀ := fun x ↦ hx₀_max (mem_univ x)
  obtain ⟨B_u, hB_u⟩ := isCompact_univ.bddAbove_image
    ((hu₁.continuous.norm.add hu₂.continuous.norm).continuousOn)
  obtain ⟨B_f, hB_f⟩ := isCompact_univ.bddAbove_image hf_cont.norm.continuousOn
  set T := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  obtain ⟨C₁, _, hC₁⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  obtain ⟨r, hr, hcb_target, hcb_sub⟩ := exists_compact_chart_ball (I := I) x₀
    (inter_mem (chart_source_mem_nhds H_mod x₀) hC₁)
  set φ := extChartAt I x₀
  set c₀ : E := φ x₀
  have hc₀_cb : c₀ ∈ closedBall c₀ r := mem_closedBall_self hr.le
  have hc₀_symm : φ.symm c₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  let Φ : ℕ → E × E → ℝ := fun n p ↦
    u₁ (φ.symm p.1) - u₂ (φ.symm p.2) - ((n + 1 : ℝ) / 2) * coordNormSq (p.1 - p.2) -
      coordNormSq (p.1 - c₀)
  have hsymm_cont : ContinuousOn φ.symm (closedBall c₀ r) :=
    (continuousOn_extChartAt_symm x₀).mono hcb_target
  have hΦ_cont :
      ∀ n : ℕ, ContinuousOn (Φ n) (closedBall c₀ r ×ˢ closedBall c₀ r) := fun n ↦
    (((hu₁.continuous.comp_continuousOn (hsymm_cont.comp continuousOn_fst
        (fun _ (hp : _ ∈ closedBall c₀ r ×ˢ closedBall c₀ r) ↦ hp.1))).sub
      (hu₂.continuous.comp_continuousOn (hsymm_cont.comp continuousOn_snd
        (fun _ (hp : _ ∈ closedBall c₀ r ×ˢ closedBall c₀ r) ↦ hp.2)))).sub
      (continuous_const.mul (coordNormSq_contDiff.continuous.comp
        (continuous_fst.sub continuous_snd))).continuousOn).sub
      (coordNormSq_contDiff.continuous.comp (continuous_fst.sub continuous_const)).continuousOn
  have hcomp_prod : IsCompact (closedBall c₀ r ×ˢ closedBall c₀ r) :=
    (isCompact_closedBall c₀ r).prod (isCompact_closedBall c₀ r)
  have hpair : ∀ n : ℕ, ∃ p ∈ closedBall c₀ r ×ˢ closedBall c₀ r,
      IsMaxOn (Φ n) (closedBall c₀ r ×ˢ closedBall c₀ r) p := fun n ↦
    hcomp_prod.exists_isMaxOn ⟨(c₀, c₀), Set.mk_mem_prod hc₀_cb hc₀_cb⟩ (hΦ_cont n)
  choose p_seq hp_mem hp_max using hpair
  let z_seq : ℕ → E := fun n ↦ (p_seq n).1
  let w_seq : ℕ → E := fun n ↦ (p_seq n).2
  have hΦ_c₀ : ∀ n : ℕ, m₀ ≤ Φ n (z_seq n, w_seq n) := fun n ↦ by
    have h0 : Φ n (c₀, c₀) ≤ Φ n (p_seq n) := hp_max n (Set.mk_mem_prod hc₀_cb hc₀_cb)
    rwa [show Φ n (c₀, c₀) = m₀ by simp [Φ, hc₀_symm, m₀]] at h0
  have hdiff_coord : Tendsto (fun n ↦ coordNormSq (z_seq n - w_seq n)) atTop (𝓝 0) := by
    have hbdd : ∀ n : ℕ, 0 ≤ coordNormSq (z_seq n - w_seq n) ∧
        coordNormSq (z_seq n - w_seq n) ≤
          2 * (2 * max B_u 0 - m₀) / (n + 1 : ℝ) := fun n ↦ by
      refine ⟨coordNormSq_nonneg _, ?_⟩
      have h1 := hΦ_c₀ n
      have hxz : u₁ (φ.symm (z_seq n)) - u₂ (φ.symm (w_seq n)) ≤ 2 * max B_u 0 := by
        have h1' : |u₁ (φ.symm (z_seq n))| ≤ B_u :=
          (le_add_of_nonneg_right (norm_nonneg _)).trans (hB_u ⟨_, mem_univ _, rfl⟩)
        have h2' : |u₂ (φ.symm (w_seq n))| ≤ B_u :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans (hB_u ⟨_, mem_univ _, rfl⟩)
        rw [abs_le] at h1' h2'; linarith [le_max_left B_u 0]
      have hq := coordNormSq_nonneg (z_seq n - c₀)
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul : ((n + 1 : ℝ) / 2) * coordNormSq (z_seq n - w_seq n) ≤
          2 * max B_u 0 - m₀ := by dsimp only [Φ, z_seq, w_seq] at h1; linarith
      rw [le_div_iff₀ hn]; linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ 2 * (2 * max B_u 0 - m₀) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (fun n ↦ (hbdd n).1) (fun n ↦ (hbdd n).2)
  have hdiff_zero : Tendsto (fun n ↦ z_seq n - w_seq n) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_coordNormSq hdiff_coord
  obtain ⟨⟨z_bar, w_bar⟩, hz_bar_mem, σ, hσ_mono, hσ_lim⟩ :=
    hcomp_prod.isSeqCompact fun n ↦ hp_mem n
  have hzw_eq : z_bar = w_bar := sub_eq_zero.mp <| tendsto_nhds_unique
    ((continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hσ_lim)
    (hdiff_zero.comp hσ_mono.tendsto_atTop)
  have hz_bar_eq : z_bar = c₀ := by
    have hz_sub_lim := continuous_fst.continuousAt.tendsto.comp hσ_lim
    have hw_sub_lim := continuous_snd.continuousAt.tendsto.comp hσ_lim
    have hx_sub_lim : Tendsto (fun k ↦ φ.symm (z_seq (σ k))) atTop (𝓝 (φ.symm z_bar)) :=
      (hsymm_cont.continuousWithinAt hz_bar_mem.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz_sub_lim, Eventually.of_forall fun k ↦ (hp_mem (σ k)).1⟩)
    have hy_sub_lim : Tendsto (fun k ↦ φ.symm (w_seq (σ k))) atTop (𝓝 (φ.symm w_bar)) :=
      (hsymm_cont.continuousWithinAt hz_bar_mem.2).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hw_sub_lim, Eventually.of_forall fun k ↦ (hp_mem (σ k)).2⟩)
    have hlim_val := ((hu₁.continuous.continuousAt.tendsto.comp hx_sub_lim).sub
      (hu₂.continuous.continuousAt.tendsto.comp hy_sub_lim)).sub
      ((coordNormSq_contDiff.continuous.comp
        (continuous_id.sub (continuous_const (y := c₀)))).continuousAt.tendsto.comp hz_sub_lim)
    have hm_le : ∀ k : ℕ, m₀ ≤ u₁ (φ.symm (z_seq (σ k))) -
        u₂ (φ.symm (w_seq (σ k))) - coordNormSq (z_seq (σ k) - c₀) := fun k ↦ by
      have h1 := hΦ_c₀ (σ k)
      have hnn : 0 ≤ (((σ k : ℝ) + 1) / 2) * coordNormSq (z_seq (σ k) - w_seq (σ k)) :=
        mul_nonneg (by positivity) (coordNormSq_nonneg _)
      dsimp only [Φ, z_seq, w_seq] at h1 ⊢; linarith
    have hge :
        m₀ ≤ u₁ (φ.symm z_bar) - u₂ (φ.symm z_bar) - coordNormSq (z_bar - c₀) := by
      simpa only [hzw_eq, Function.comp_apply, Pi.sub_apply, id_eq] using
        ge_of_tendsto hlim_val (Eventually.of_forall hm_le)
    have hle := hm₀_max (φ.symm z_bar)
    by_contra hne; linarith [coordNormSq_pos (sub_ne_zero.mpr hne)]
  have hw_bar_eq : w_bar = c₀ := hzw_eq.symm.trans hz_bar_eq
  have hz_lim : Tendsto (fun k ↦ z_seq (σ k)) atTop (𝓝 c₀) :=
    hz_bar_eq ▸ (continuous_fst.continuousAt.tendsto.comp hσ_lim)
  have hw_lim : Tendsto (fun k ↦ w_seq (σ k)) atTop (𝓝 c₀) :=
    hw_bar_eq ▸ (continuous_snd.continuousAt.tendsto.comp hσ_lim)
  have hev_ball :
      ∀ᶠ k in atTop, z_seq (σ k) ∈ ball c₀ r ∧ w_seq (σ k) ∈ ball c₀ r :=
    (hz_lim.eventually (ball_mem_nhds c₀ hr)).and (hw_lim.eventually (ball_mem_nhds c₀ hr))
  let p_cov : ℕ → E →L[ℝ] ℝ := fun k ↦
    (((σ k : ℝ) + 1) / 2) • fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - w_seq (σ k))
  let q_cov : ℕ → E →L[ℝ] ℝ := fun k ↦
    fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - c₀)
  let x_seq : ℕ → M := fun k ↦ φ.symm (z_seq (σ k))
  let y_seq : ℕ → M := fun k ↦ φ.symm (w_seq (σ k))
  have hcomp_c1 : ∀ {x : M} {g : E → ℝ}, x ∈ (chartAt H_mod x₀).source →
      ContDiff ℝ 1 g → ContMDiffAt I 𝓘(ℝ) 1 (g ∘ φ) x := fun {x} {g} hx hg ↦
    hg.contDiffAt.contMDiffAt.comp x
      ((contMDiffOn_extChartAt (I := I) (n := (1 : ℕ∞ω)) (x := x₀) x hx).contMDiffAt
        ((chartAt H_mod x₀).open_source.mem_nhds hx))
  have hsub_ineq : ∀ᶠ k in atTop,
      δ * u₁ (x_seq k) + H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        ((p_cov k + q_cov k) ∘L T.continuousLinearMapAt ℝ (x_seq k))) - f (x_seq k) ≤ 0 := by
    filter_upwards [hev_ball] with k ⟨hz_ball, _⟩
    have hz_cb : z_seq (σ k) ∈ closedBall c₀ r := (hp_mem (σ k)).1
    have hx_src : x_seq k ∈ (chartAt H_mod x₀).source :=
      (hcb_sub ⟨z_seq (σ k), hz_cb, rfl⟩).1
    let g₁ : E → ℝ := fun e ↦ u₂ (y_seq k) +
      (((σ k : ℝ) + 1) / 2) * coordNormSq (e - w_seq (σ k)) + coordNormSq (e - c₀)
    have hψ₁_c1 : ContMDiffAt I 𝓘(ℝ) 1 (g₁ ∘ φ) (x_seq k) := hcomp_c1 hx_src <|
      (contDiff_const.add (contDiff_const.mul ((coordNormSq_contDiff (E := E)).of_le (by simp)
        |>.comp (contDiff_id.sub contDiff_const)))).add
        ((coordNormSq_contDiff (E := E)).of_le (by simp) |>.comp (contDiff_id.sub contDiff_const))
    have hψ₁_max : IsLocalMax (fun x ↦ u₁ x - (g₁ ∘ φ) x) (x_seq k) := by
      filter_upwards [image_ball_mem_nhds x₀ hcb_target hz_cb hz_ball hx_src] with x hx
      rcases hx with ⟨v, hv, rfl⟩
      have hle : Φ (σ k) (v, w_seq (σ k)) ≤ Φ (σ k) (p_seq (σ k)) :=
        hp_max (σ k) (⟨ball_subset_closedBall hv, (hp_mem (σ k)).2⟩ :
          (v, w_seq (σ k)) ∈ closedBall c₀ r ×ˢ closedBall c₀ r)
      have hrv : φ (φ.symm v) = v := φ.right_inv (hcb_target (ball_subset_closedBall hv))
      have hrz : φ (x_seq k) = z_seq (σ k) := φ.right_inv (hcb_target hz_cb)
      change u₁ (φ.symm v) - (g₁ ∘ φ) (φ.symm v) ≤
        u₁ (x_seq k) - (g₁ ∘ φ) (x_seq k)
      dsimp only [Φ, g₁, Function.comp_apply, x_seq, y_seq, z_seq, w_seq] at hle hrz ⊢
      rw [hrv, hrz]; linarith
    have hψ₁_mf : (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        (mfderiv I 𝓘(ℝ) (g₁ ∘ φ) (x_seq k)) : CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
          ((p_cov k + q_cov k) ∘L T.continuousLinearMapAt ℝ (x_seq k)) := by
      have hrz : φ (x_seq k) = z_seq (σ k) := φ.right_inv (hcb_target hz_cb)
      have ha : HasFDerivAt (fun e : E ↦
          (((σ k : ℝ) + 1) / 2) * coordNormSq (e - w_seq (σ k))) (p_cov k) (φ (x_seq k)) := by
        have h0 := ((hasFDerivAt_coordNormSq (φ (x_seq k) - w_seq (σ k))).comp (φ (x_seq k))
          ((hasFDerivAt_id (φ (x_seq k))).sub_const (w_seq (σ k)))).const_mul
          (((σ k : ℝ) + 1) / 2)
        refine h0.congr_fderiv ?_
        rw [ContinuousLinearMap.comp_id,
          ← (hasFDerivAt_coordNormSq (φ (x_seq k) - w_seq (σ k))).fderiv, hrz]
      have hb : HasFDerivAt (fun e : E ↦ coordNormSq (e - c₀)) (q_cov k) (φ (x_seq k)) := by
        have h0 := (hasFDerivAt_coordNormSq (φ (x_seq k) - c₀)).comp (φ (x_seq k))
          ((hasFDerivAt_id (φ (x_seq k))).sub_const c₀)
        refine h0.congr_fderiv ?_
        rw [ContinuousLinearMap.comp_id,
          ← (hasFDerivAt_coordNormSq (φ (x_seq k) - c₀)).fderiv, hrz]
      exact mk_mfderiv_comp_extChartAt_eq hx_src <| by
        simpa only [zero_add] using
          ((hasFDerivAt_const (u₂ (y_seq k)) (φ (x_seq k))).fun_add ha).fun_add hb
    have hsub := hu₁.le_zero hψ₁_c1 hψ₁_max
    rwa [hψ₁_mf] at hsub
  have hsup_ineq : ∀ᶠ k in atTop,
      0 ≤ δ * u₂ (y_seq k) + H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
        (p_cov k ∘L T.continuousLinearMapAt ℝ (y_seq k))) - f (y_seq k) := by
    filter_upwards [hev_ball] with k ⟨_, hw_ball⟩
    have hw_cb : w_seq (σ k) ∈ closedBall c₀ r := (hp_mem (σ k)).2
    have hy_src : y_seq k ∈ (chartAt H_mod x₀).source :=
      (hcb_sub ⟨w_seq (σ k), hw_cb, rfl⟩).1
    let g₂ : E → ℝ := fun e ↦ u₁ (x_seq k) -
      (((σ k : ℝ) + 1) / 2) * coordNormSq (z_seq (σ k) - e) - coordNormSq (z_seq (σ k) - c₀)
    have hψ₂_c1 : ContMDiffAt I 𝓘(ℝ) 1 (g₂ ∘ φ) (y_seq k) := hcomp_c1 hy_src <|
      (contDiff_const.sub (contDiff_const.mul ((coordNormSq_contDiff (E := E)).of_le (by simp)
        |>.comp (contDiff_const.sub contDiff_id)))).sub contDiff_const
    have hψ₂_min : IsLocalMin (fun y ↦ u₂ y - (g₂ ∘ φ) y) (y_seq k) := by
      filter_upwards [image_ball_mem_nhds x₀ hcb_target hw_cb hw_ball hy_src] with y hy
      rcases hy with ⟨v, hv, rfl⟩
      have hle : Φ (σ k) (z_seq (σ k), v) ≤ Φ (σ k) (p_seq (σ k)) :=
        hp_max (σ k) (⟨(hp_mem (σ k)).1, ball_subset_closedBall hv⟩ :
          (z_seq (σ k), v) ∈ closedBall c₀ r ×ˢ closedBall c₀ r)
      have hrv : φ (φ.symm v) = v := φ.right_inv (hcb_target (ball_subset_closedBall hv))
      have hrw : φ (y_seq k) = w_seq (σ k) := φ.right_inv (hcb_target hw_cb)
      change u₂ (y_seq k) - (g₂ ∘ φ) (y_seq k) ≤
        u₂ (φ.symm v) - (g₂ ∘ φ) (φ.symm v)
      dsimp only [Φ, g₂, Function.comp_apply, x_seq, y_seq, z_seq, w_seq] at hle hrw ⊢
      rw [hrv, hrw]; linarith
    have hψ₂_mf : (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
        (mfderiv I 𝓘(ℝ) (g₂ ∘ φ) (y_seq k)) : CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
          (p_cov k ∘L T.continuousLinearMapAt ℝ (y_seq k)) := by
      have hrw : φ (y_seq k) = w_seq (σ k) := φ.right_inv (hcb_target hw_cb)
      have hfn : g₂ = fun e : E ↦ u₁ (x_seq k) -
          (((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k)) -
          coordNormSq (z_seq (σ k) - c₀) := by
        ext e; dsimp only [g₂]
        rw [show z_seq (σ k) - e = -(e - z_seq (σ k)) by abel, coordNormSq_neg]
      have h1 : HasFDerivAt g₂ (p_cov k) (φ (y_seq k)) := by
        rw [hfn]
        have ha : HasFDerivAt (fun e : E ↦
            (((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k)))
            (-p_cov k) (φ (y_seq k)) := by
          have hneg : fderiv ℝ (coordNormSq (E := E)) (w_seq (σ k) - z_seq (σ k)) =
              -fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - w_seq (σ k)) := by
            rw [show w_seq (σ k) - z_seq (σ k) = -(z_seq (σ k) - w_seq (σ k)) by abel,
              fderiv_coordNormSq_neg]
          have hcomp := ((hasFDerivAt_coordNormSq (φ (y_seq k) - z_seq (σ k))).comp (φ (y_seq k))
            ((hasFDerivAt_id (φ (y_seq k))).sub_const (z_seq (σ k)))).const_mul
            (((σ k : ℝ) + 1) / 2)
          refine hcomp.congr_fderiv ?_
          rw [ContinuousLinearMap.comp_id,
            ← (hasFDerivAt_coordNormSq (φ (y_seq k) - z_seq (σ k))).fderiv, hrw, hneg, smul_neg]
        simpa only [sub_neg_eq_add, zero_add, sub_zero] using
          ((hasFDerivAt_const (u₁ (x_seq k)) (φ (y_seq k))).fun_sub ha).fun_sub
            (hasFDerivAt_const (coordNormSq (z_seq (σ k) - c₀)) (φ (y_seq k)))
      exact mk_mfderiv_comp_extChartAt_eq hy_src h1
    have hsup := hu₂.zero_le hψ₂_c1 hψ₂_min
    rwa [hψ₂_mf] at hsup
  have hp_bdd : ∃ K_p : ℝ, ∀ᶠ k in atTop, ‖p_cov k‖ ≤ K_p := by
    set C_sub : ℝ := δ * max B_u 0 + max B_f 0
    have hH_bdd : ∀ᶠ k in atTop, H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        ((p_cov k + q_cov k) ∘L T.continuousLinearMapAt ℝ (x_seq k))) ≤ C_sub := by
      filter_upwards [hsub_ineq] with k hk
      have hu1_norm : |u₁ (x_seq k)| ≤ B_u :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hB_u ⟨x_seq k, mem_univ _, rfl⟩)
      have hf_norm : |f (x_seq k)| ≤ B_f := hB_f ⟨x_seq k, mem_univ _, rfl⟩
      have h1 : -u₁ (x_seq k) ≤ max B_u 0 :=
        (neg_le_abs _).trans (hu1_norm.trans (le_max_left _ _))
      have h2 : f (x_seq k) ≤ max B_f 0 :=
        (le_abs_self _).trans (hf_norm.trans (le_max_left _ _))
      nlinarith [hδ]
    have hq_lim : Tendsto q_cov atTop (𝓝 0) := by
      have h0 : fderiv ℝ (coordNormSq (E := E)) (0 : E) = 0 := fderiv_coordNormSq_zero
      have hzc : Tendsto (fun k ↦ z_seq (σ k) - c₀) atTop (𝓝 0) := by
        simpa only [sub_self] using hz_lim.sub (tendsto_const_nhds (x := c₀))
      have hc := continuous_fderiv_coordNormSq (E := E) |>.continuousAt.tendsto.comp hzc
      rwa [h0] at hc
    have hq_bdd : ∀ᶠ k in atTop, ‖q_cov k‖ ≤ 1 :=
      hq_lim.eventually (Metric.ball_mem_nhds 0 one_pos) |>.mono fun k hk ↦ by
        simpa [mem_ball, dist_zero_right] using hk.le
    refine ⟨max 0 (coercivityBound I H C_sub) * C₁ + 1, ?_⟩
    filter_upwards [hH_bdd, hq_bdd] with k hk_H hk_q
    have hx_mem := hcb_sub ⟨z_seq (σ k), (hp_mem (σ k)).1, rfl⟩
    have hx_T : x_seq k ∈ T.baseSet := by simpa [T] using hx_mem.1
    have hnorm_cov : ‖((p_cov k + q_cov k) ∘L T.continuousLinearMapAt ℝ (x_seq k) :
        TangentSpace I (x_seq k) →L[ℝ] ℝ)‖ ≤ max 0 (coercivityBound I H C_sub) :=
      (norm_le_coercivityBound hH_sup hk_H).trans (le_max_right _ _)
    have hcomp_id : p_cov k + q_cov k =
        ((p_cov k + q_cov k) ∘L T.continuousLinearMapAt ℝ (x_seq k)) ∘L
          T.symmL ℝ (x_seq k) := by
      ext v; simp [T.continuousLinearMapAt_symmL hx_T v]
    have hpq_norm : ‖p_cov k + q_cov k‖ ≤ max 0 (coercivityBound I H C_sub) * C₁ := by
      rw [hcomp_id]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hnorm_cov hx_mem.2.le (norm_nonneg _) (le_max_left _ _))
    have htri : ‖p_cov k‖ ≤ ‖p_cov k + q_cov k‖ + ‖q_cov k‖ := by
      simpa using norm_sub_le (p_cov k + q_cov k) (q_cov k)
    linarith
  obtain ⟨K_p, hp_ev⟩ := hp_bdd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hp_ev
  let p_shift : ℕ → (E →L[ℝ] ℝ) := fun k ↦ p_cov (k + N₀)
  have hp_ball : ∀ k : ℕ, p_shift k ∈ closedBall (0 : E →L[ℝ] ℝ) K_p := fun k ↦ by
    simpa [mem_closedBall, dist_zero_right] using hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  have hcomp_dual : IsCompact (closedBall (0 : E →L[ℝ] ℝ) K_p) := isCompact_closedBall _ _
  obtain ⟨p_bar, _, τ, hτ_mono, hτ_lim⟩ := hcomp_dual.isSeqCompact hp_ball
  let idx : ℕ → ℕ := fun m ↦ τ m + N₀
  have hidx_top : Tendsto idx atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hτ_mono.tendsto_atTop b)
    exact eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm).trans (Nat.le_add_right _ _)⟩
  have hx_lim : Tendsto (fun m ↦ x_seq (idx m)) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun m ↦ φ.symm (z_seq (σ (idx m)))) atTop (𝓝 (φ.symm c₀)) :=
      (hsymm_cont.continuousWithinAt hc₀_cb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz_lim.comp hidx_top, Eventually.of_forall fun m ↦ (hp_mem (σ (idx m))).1⟩)
    rwa [hc₀_symm] at h0
  have hy_lim : Tendsto (fun m ↦ y_seq (idx m)) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun m ↦ φ.symm (w_seq (σ (idx m)))) atTop (𝓝 (φ.symm c₀)) :=
      (hsymm_cont.continuousWithinAt hc₀_cb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hw_lim.comp hidx_top, Eventually.of_forall fun m ↦ (hp_mem (σ (idx m))).2⟩)
    rwa [hc₀_symm] at h0
  have hq_lim : Tendsto (fun m ↦ q_cov (idx m)) atTop (𝓝 0) := by
    have hzc : Tendsto (fun m ↦ z_seq (σ (idx m)) - c₀) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply] using
        (hz_lim.comp hidx_top).sub (tendsto_const_nhds (x := c₀))
    have hc := (continuous_fderiv_coordNormSq (E := E)).continuousAt.tendsto.comp hzc
    rwa [fderiv_coordNormSq_zero] at hc
  have hp_sub_lim : Tendsto (fun m ↦ p_cov (idx m)) atTop (𝓝 p_bar) := hτ_lim
  have hpq_lim : Tendsto (fun m ↦ p_cov (idx m) + q_cov (idx m)) atTop (𝓝 p_bar) := by
    simpa only [add_zero] using hp_sub_lim.add hq_lim
  have hec_cont : ContinuousWithinAt (fun z : M × (E →L[ℝ] ℝ) ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (ec.symm z.1 z.2) : CotangentBundle I M))
      (ec.baseSet ×ˢ univ) (x₀, p_bar) :=
    ec.continuousOn_symm.continuousWithinAt
      ⟨FiberBundle.mem_baseSet_trivializationAt' x₀, mem_univ _⟩
  let z_lim : CotangentBundle I M := TotalSpace.mk x₀ (ec.symm x₀ p_bar)
  have hcov_lim : ∀ {a_seq : ℕ → M} {r_seq : ℕ → E →L[ℝ] ℝ},
      (∀ m, a_seq m ∈ (chartAt H_mod x₀).source) →
      Tendsto a_seq atTop (𝓝 x₀) → Tendsto r_seq atTop (𝓝 p_bar) →
      Tendsto (fun m ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (a_seq m)
        (r_seq m ∘L T.continuousLinearMapAt ℝ (a_seq m))) atTop (𝓝 z_lim) :=
    fun ha_src ha_lim hr_lim ↦ (hec_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha_lim.prodMk_nhds hr_lim, Eventually.of_forall fun m ↦
        ⟨by simpa [ec] using ha_src m, mem_univ _⟩⟩)).congr fun m ↦
      ec_symm_eq_mk_comp (ha_src m) _
  have hcov_x_lim := hcov_lim
    (fun m ↦ (hcb_sub ⟨z_seq (σ (idx m)), (hp_mem (σ (idx m))).1, rfl⟩).1) hx_lim hpq_lim
  have hcov_y_lim := hcov_lim
    (fun m ↦ (hcb_sub ⟨w_seq (σ (idx m)), (hp_mem (σ (idx m))).2, rfl⟩).1) hy_lim hp_sub_lim
  have hdiff_ineq : ∀ᶠ m in atTop,
      δ * (u₁ (x_seq (idx m)) - u₂ (y_seq (idx m))) ≤
        f (x_seq (idx m)) - f (y_seq (idx m)) +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq (idx m))
            (p_cov (idx m) ∘L T.continuousLinearMapAt ℝ (y_seq (idx m)))) -
          H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq (idx m))
            ((p_cov (idx m) + q_cov (idx m)) ∘L
              T.continuousLinearMapAt ℝ (x_seq (idx m)))) := by
    filter_upwards [hidx_top.eventually hsub_ineq, hidx_top.eventually hsup_ineq] with m h1 h2
    linarith
  have hlhs_lim : Tendsto (fun m ↦ δ * (u₁ (x_seq (idx m)) - u₂ (y_seq (idx m))))
      atTop (𝓝 (δ * m₀)) :=
    tendsto_const_nhds.mul ((hu₁.continuous.continuousAt.tendsto.comp hx_lim).sub
      (hu₂.continuous.continuousAt.tendsto.comp hy_lim))
  have hrhs_lim : Tendsto (fun m ↦ f (x_seq (idx m)) - f (y_seq (idx m)) +
      H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq (idx m))
        (p_cov (idx m) ∘L T.continuousLinearMapAt ℝ (y_seq (idx m)))) -
      H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq (idx m))
        ((p_cov (idx m) + q_cov (idx m)) ∘L T.continuousLinearMapAt ℝ (x_seq (idx m)))))
      atTop (𝓝 0) := by
    simpa only [sub_self, zero_add, Function.comp_apply] using
      (((hf_cont.continuousAt.tendsto.comp hx_lim).sub
        (hf_cont.continuousAt.tendsto.comp hy_lim)).add
        (hH_cont.continuousAt.tendsto.comp hcov_y_lim)).sub
        (hH_cont.continuousAt.tendsto.comp hcov_x_lim)
  have hle0 : δ * m₀ ≤ 0 := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hdiff_ineq
  linarith [mul_pos hδ hm₀]

/-- **Uniqueness for the discounted Hamilton–Jacobi equation** `δ * u + H (x, d_x u) - f x = 0`
with `δ > 0`, `f` continuous, and `H` continuous and fiberwise superlinear on a compact manifold
without boundary. -/
theorem eq_of_isManifoldHJViscositySolution_discounted
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {δ : ℝ} (hδ : 0 < δ)
    {f : M → ℝ} (hf_cont : Continuous f) {u₁ u₂ : M → ℝ}
    (hu₁ : IsManifoldHJViscositySolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) u₁)
    (hu₂ : IsManifoldHJViscositySolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) u₂) :
    u₁ = u₂ :=
  funext fun x ↦ le_antisymm
    (discounted_comparison hH_cont hH_sup hδ hf_cont hu₁.1 hu₂.2 x)
    (discounted_comparison hH_cont hH_sup hδ hf_cont hu₂.1 hu₁.2 x)

end DiscountedComparison

/-! ### Perron's method -/

section Perron

/-- **Perron envelope** between a subsolution `w_lo` and supersolution `w_hi` of `G = 0`: the
pointwise supremum of all viscosity subsolutions of `G = 0` sandwiched between `w_lo` and `w_hi`. -/
noncomputable def perronEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    (G : CotangentBundle I M × ℝ → ℝ) (w_lo w_hi : M → ℝ) (x : M) : ℝ :=
  sSup ((fun v : M → ℝ ↦ v x) ''
    {w : M → ℝ | IsManifoldHJViscositySubsolution I G w ∧ w_lo ≤ w ∧ w ≤ w_hi})

/-- Definitional unfolding of `Dynamics.perronEnvelope`. -/
lemma perronEnvelope_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    (G : CotangentBundle I M × ℝ → ℝ) (w_lo w_hi : M → ℝ) :
    perronEnvelope I G w_lo w_hi = fun x ↦ sSup ((fun v : M → ℝ ↦ v x) ''
      {w : M → ℝ | IsManifoldHJViscositySubsolution I G w ∧ w_lo ≤ w ∧ w ≤ w_hi}) := rfl

/-- Pointwise evaluation formula for `Dynamics.perronEnvelope`. -/
lemma perronEnvelope_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    (G : CotangentBundle I M × ℝ → ℝ) (w_lo w_hi : M → ℝ) (x : M) :
    perronEnvelope I G w_lo w_hi x = sSup ((fun v : M → ℝ ↦ v x) ''
      {w : M → ℝ | IsManifoldHJViscositySubsolution I G w ∧ w_lo ≤ w ∧ w ≤ w_hi}) := rfl

section PerronEnv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- Any admissible subsolution `w` with `w_lo ≤ w ≤ w_hi` lies pointwise below the Perron
envelope. -/
lemma le_perronEnvelope {G : CotangentBundle I M × ℝ → ℝ} {w_lo w_hi w : M → ℝ}
    (hw_sub : IsManifoldHJViscositySubsolution I G w) (hw_ge : w_lo ≤ w) (hw_le : w ≤ w_hi) :
    w ≤ perronEnvelope I G w_lo w_hi := fun x ↦
  le_csSup ⟨w_hi x, by rintro _ ⟨v, ⟨_, _, hv_le⟩, rfl⟩; exact hv_le x⟩
    ⟨w, ⟨hw_sub, hw_ge, hw_le⟩, rfl⟩

/-- When `w_lo` is a viscosity subsolution with `w_lo ≤ w_hi`, `w_lo` lies below the Perron
envelope. -/
lemma left_le_perronEnvelope {G : CotangentBundle I M × ℝ → ℝ} {w_lo w_hi : M → ℝ}
    (hw_lo : IsManifoldHJViscositySubsolution I G w_lo) (hle : w_lo ≤ w_hi) :
    w_lo ≤ perronEnvelope I G w_lo w_hi :=
  le_perronEnvelope hw_lo le_rfl hle

/-- When `w_lo` is a viscosity subsolution with `w_lo ≤ w_hi`, the Perron envelope lies below
`w_hi`. -/
lemma perronEnvelope_le {G : CotangentBundle I M × ℝ → ℝ} {w_lo w_hi : M → ℝ}
    (hw_lo : IsManifoldHJViscositySubsolution I G w_lo) (hle : w_lo ≤ w_hi) :
    perronEnvelope I G w_lo w_hi ≤ w_hi := fun x ↦
  csSup_le ⟨w_lo x, w_lo, ⟨hw_lo, le_rfl, hle⟩, rfl⟩
    (by rintro _ ⟨v, ⟨_, _, hv_le⟩, rfl⟩; exact hv_le x)

end PerronEnv

/-- **Perron's method** on a compact smooth Riemannian manifold without boundary: if
`G : CotangentBundle I M × ℝ → ℝ` is continuous and uniformly coercive on bounded
`u`-intervals, `w_lo` is a viscosity subsolution of `G = 0`, `w_hi` is a viscosity supersolution
of `G = 0`, and `w_lo ≤ w_hi`, then `perronEnvelope I G w_lo w_hi` is a continuous viscosity
solution of `G = 0`. -/
theorem isManifoldHJViscositySolution_perronEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {G : CotangentBundle I M × ℝ → ℝ} (hG_cont : Continuous G)
    (hcoerc : ∀ B ≥ 0, ∃ K ≥ 0,
      ∀ (z : CotangentBundle I M) (r : ℝ), |r| ≤ B → G (z, r) ≤ 0 → ‖z.2‖ ≤ K)
    {w_lo w_hi : M → ℝ} (hw_lo : IsManifoldHJViscositySubsolution I G w_lo)
    (hw_hi : IsManifoldHJViscositySupersolution I G w_hi) (hle : w_lo ≤ w_hi) :
    IsManifoldHJViscositySolution I G (perronEnvelope I G w_lo w_hi) := by
  rcases isEmpty_or_nonempty M with hM | ⟨x_init⟩
  · exact ⟨⟨continuous_of_discreteTopology, fun x ↦ (hM.false x).elim⟩,
      ⟨continuous_of_discreteTopology, fun x ↦ (hM.false x).elim⟩⟩
  set ℱ : Set (M → ℝ) :=
    {w : M → ℝ | IsManifoldHJViscositySubsolution I G w ∧ w_lo ≤ w ∧ w ≤ w_hi}
  set u : M → ℝ := perronEnvelope I G w_lo w_hi
  have hℱ_ne : ℱ.Nonempty := ⟨w_lo, hw_lo, le_rfl, hle⟩
  have hbdd : ∀ x : M, BddAbove ((fun v : M → ℝ ↦ v x) '' ℱ) := fun x ↦
    ⟨w_hi x, by rintro _ ⟨v, ⟨_, _, hv_le⟩, rfl⟩; exact hv_le x⟩
  have hu_ge : w_lo ≤ u := left_le_perronEnvelope hw_lo hle
  have hu_le : u ≤ w_hi := perronEnvelope_le hw_lo hle
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.bddAbove_image
    ((hw_lo.continuous.norm.add hw_hi.continuous.norm).continuousOn)
  set B : ℝ := max B₀ 0
  have hB : 0 ≤ B := le_max_right B₀ 0
  obtain ⟨K, hK, hK_bound⟩ := hcoerc B hB
  have hw_lip : ∀ w ∈ ℱ, LipschitzWith K.toNNReal w := fun w ⟨hw_sub, hw_ge, hw_le⟩ ↦ by
    have hw_bd : ∀ x : M, |w x| ≤ B := fun x ↦ by
      have hsum := hB₀ ⟨x, mem_univ _, rfl⟩
      have h1 : |w_lo x| ≤ B := ((le_add_of_nonneg_right (norm_nonneg _)).trans hsum).trans
        (le_max_left _ _)
      have h2 : |w_hi x| ≤ B := ((le_add_of_nonneg_left (norm_nonneg _)).trans hsum).trans
        (le_max_left _ _)
      rw [abs_le] at h1 h2 ⊢
      exact ⟨h1.1.trans (hw_ge x), (hw_le x).trans h2.2⟩
    exact lipschitzWith_of_isStationaryHJSubsolution hK
      (fun z hz ↦ hK_bound z (w z.proj) (hw_bd z.proj) hz)
      (isManifoldHJViscositySubsolution_frozen_iff.mp hw_sub)
  have hu_lip : LipschitzWith K.toNNReal u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal K hK, Real.dist_eq, abs_le]
    have hside : ∀ a b : M, u a - u b ≤ K * dist a b := fun a b ↦ by
      have h0 : u a ≤ u b + K * dist a b := csSup_le (hℱ_ne.image _) <| by
        rintro _ ⟨w, hw, rfl⟩
        have hwl := (hw_lip w hw).dist_le_mul a b
        rw [Real.coe_toNNReal K hK, Real.dist_eq] at hwl
        have hw_u : w b ≤ u b := le_csSup (hbdd b) ⟨w, hw, rfl⟩
        change w a ≤ u b + K * dist a b
        linarith [(abs_le.mp hwl).2]
      linarith
    have hyx := hside y x; rw [dist_comm] at hyx
    exact ⟨by linarith, hside x y⟩
  have hu_cont : Continuous u := hu_lip.continuous
  have hu_sub : IsManifoldHJViscositySubsolution I G u :=
    isManifoldHJViscositySubsolution_sSup hG_cont hℱ_ne hbdd (fun _ hw ↦ hw.1) hu_cont
  refine ⟨hu_sub, ⟨hu_cont, fun x₀ ψ hψ_c1 hmin ↦ ?_⟩⟩
  by_contra hG_lt; push Not at hG_lt
  let ψ₀ : M → ℝ := fun x ↦ ψ x + (u x₀ - ψ x₀)
  have hψ₀_c1 : ContMDiffAt I 𝓘(ℝ) 1 ψ₀ x₀ := hψ_c1.add contMDiffAt_const
  have hψ₀_x₀ : ψ₀ x₀ = u x₀ := by simp [ψ₀]
  have hψ₀_le : ∀ᶠ x in 𝓝 x₀, ψ₀ x ≤ u x := hmin.mono fun x hx ↦ by
    change u x₀ - ψ x₀ ≤ u x - ψ x at hx; dsimp only [ψ₀]; linarith
  have hψ₀_mf := mk_mfderiv_add_const hψ_c1 (u x₀ - ψ x₀)
  have hu_lt_wp : u x₀ < w_hi x₀ := by
    refine lt_of_le_of_ne (hu_le x₀) fun heq ↦ ?_
    have hmin_wp : IsLocalMin (fun x ↦ w_hi x - ψ₀ x) x₀ := hψ₀_le.mono fun x hx ↦ by
      have hwx := hu_le x
      change w_hi x₀ - ψ₀ x₀ ≤ w_hi x - ψ₀ x
      linarith [hψ₀_x₀, heq]
    have hsup := hw_hi.zero_le hψ₀_c1 hmin_wp
    rw [hψ₀_mf, ← heq] at hsup; linarith
  set gap : ℝ := w_hi x₀ - u x₀
  have hgap : 0 < gap := sub_pos.mpr hu_lt_wp
  let q : M → E := fun x ↦ extChartAt I x₀ x - extChartAt I x₀ x₀
  let φ : M → ℝ := fun x ↦ ψ₀ x - coordNormSq (q x)
  have hφ_c1 : ContMDiffAt I 𝓘(ℝ) 1 φ x₀ :=
    hψ₀_c1.sub (chartQuad_contMDiffAt_and_mfderiv_zero (I := I) x₀).1
  have hφ_x₀ : φ x₀ = u x₀ := by simp [φ, q, hψ₀_x₀]
  have hφ_mf : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀
      (mfderiv I 𝓘(ℝ) φ x₀) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀) := by
    rw [← hψ₀_mf]
    refine (mk_mfderiv_eq_of_sub_eq_const hψ₀_c1 hφ_c1 ?_).symm
    rw [show (fun x ↦ ψ₀ x - φ x) = fun x ↦ coordNormSq (q x) from
      funext fun _ ↦ sub_sub_cancel _ _]
    exact (chartQuad_contMDiffAt_and_mfderiv_zero (I := I) x₀).2
  set ε_G : ℝ := -G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀), u x₀)
  have hε_G : 0 < ε_G := by dsimp only [ε_G]; rw [hφ_mf]; linarith
  obtain ⟨U₁, hU₁_mem, V₁, hV₁_mem, hUV⟩ := mem_nhds_prod_iff.mp
    ((continuousAt_comp_mk_mfderiv hG_cont (r₀ := u x₀) hφ_c1).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hε_G)))
  obtain ⟨ρ, hρ, hV₁_ball⟩ := Metric.mem_nhds_iff.mp hV₁_mem
  have hs_nhds : (chartAt H_mod x₀).source ∩ {y | ψ₀ y ≤ u y} ∩
      {y | ContMDiffAt I 𝓘(ℝ) 1 φ y} ∩ U₁ ∩
      {y | φ y ∈ ball (u x₀) (ρ / 2)} ∩ {y | gap / 2 < w_hi y - φ y} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (inter_mem (inter_mem (inter_mem
      (chart_source_mem_nhds H_mod x₀) hψ₀_le)
      ((TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hφ_c1)) hU₁_mem)
      (hφ_c1.continuousAt.eventually (by
        rw [hφ_x₀]; exact ball_mem_nhds (u x₀) (half_pos hρ))))
      ((hw_hi.continuous.continuousAt.sub hφ_c1.continuousAt).eventually
        (Ioi_mem_nhds (by rw [Pi.sub_apply, hφ_x₀]; exact half_lt_self hgap)))
  obtain ⟨δ, hδ, hcb_target, hcb_sub⟩ := exists_compact_chart_ball (I := I) x₀ hs_nhds
  obtain ⟨m, hm, hm_sphere⟩ := exists_pos_forall_sphere_le_coordNormSq (E := E) hδ
  set c₀ : E := extChartAt I x₀ x₀
  set K_M : Set M := (extChartAt I x₀).symm '' closedBall c₀ δ
  set η : ℝ := min (m / 2) (min (gap / 2) (ρ / 2))
  have hη : 0 < η := lt_min (half_pos hm) (lt_min (half_pos hgap) (half_pos hρ))
  let ψ_η : M → ℝ := fun x ↦ φ x + η
  have hψ_η_wp : ∀ y ∈ K_M, ψ_η y ≤ w_hi y := fun y hy ↦ by
    have h1 : gap / 2 < w_hi y - φ y := (hcb_sub hy).2
    have h2 : η ≤ gap / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ψ_η]; linarith
  have hψ_η_sphere : ∀ v : E, ‖v - c₀‖ = δ →
      ψ_η ((extChartAt I x₀).symm v) < u ((extChartAt I x₀).symm v) := fun v hv ↦ by
    have hv_cb : v ∈ closedBall c₀ δ := by rw [mem_closedBall, dist_eq_norm, hv]
    have hqv : q ((extChartAt I x₀).symm v) = v - c₀ := by
      dsimp only [q, c₀]; rw [(extChartAt I x₀).right_inv (hcb_target hv_cb)]
    have hcoord : m ≤ coordNormSq (q ((extChartAt I x₀).symm v)) := hqv ▸ hm_sphere _ hv
    have hψ_le : ψ₀ ((extChartAt I x₀).symm v) ≤ u ((extChartAt I x₀).symm v) :=
      (hcb_sub ⟨v, hv_cb, rfl⟩).1.1.1.1.2
    have hη_m : η ≤ m / 2 := min_le_left _ _
    dsimp only [ψ_η, φ]; linarith
  have hψ_η_G : ∀ y ∈ K_M, ContMDiffAt I 𝓘(ℝ) 1 ψ_η y ∧
      G (TotalSpace.mk' (E →L[ℝ] ℝ) y
        (mfderiv I 𝓘(ℝ) ψ_η y), ψ_η y) < 0 := fun y hy ↦ by
    have hy_φ : ContMDiffAt I 𝓘(ℝ) 1 φ y := (hcb_sub hy).1.1.1.2
    have hy_ψ : ContMDiffAt I 𝓘(ℝ) 1 ψ_η y := hy_φ.add contMDiffAt_const
    have hy_U₁ : y ∈ U₁ := (hcb_sub hy).1.1.2
    have hy_dist : φ y ∈ ball (u x₀) (ρ / 2) := (hcb_sub hy).1.2
    have hη_ρ : η ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hy_V₁ : ψ_η y ∈ V₁ := hV₁_ball <| by
      rw [mem_ball, Real.dist_eq, abs_lt] at hy_dist ⊢
      dsimp only [ψ_η]; exact ⟨by linarith, by linarith⟩
    have hG_ball := hUV (⟨hy_U₁, hy_V₁⟩ : (y, ψ_η y) ∈ U₁ ×ˢ V₁)
    rw [mem_preimage, mem_ball, Real.dist_eq] at hG_ball
    rw [mk_mfderiv_add_const hy_φ η]
    exact ⟨hy_ψ, by linarith [(abs_lt.mp hG_ball).2]⟩
  set B_open : Set M := (extChartAt I x₀).symm '' ball c₀ δ
  have hB_isOpen : IsOpen B_open := isOpen_iff_mem_nhds.mpr fun _ ⟨v, hv_ball, hv_eq⟩ ↦
    hv_eq ▸ image_ball_mem_nhds x₀ hcb_target (ball_subset_closedBall hv_ball) hv_ball
      (hcb_sub ⟨v, ball_subset_closedBall hv_ball, rfl⟩).1.1.1.1.1
  have hB_sub_K : B_open ⊆ K_M := Set.image_mono ball_subset_closedBall
  set S_sub : Set (closedBall c₀ δ) :=
    {v | u ((extChartAt I x₀).symm v.1) ≤ ψ_η ((extChartAt I x₀).symm v.1)}
  set C : Set M := (extChartAt I x₀).symm '' (Subtype.val '' S_sub)
  have hC_compact : IsCompact C := by
    have _ : CompactSpace (closedBall c₀ δ) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall c₀ δ)
    have hψ_cb :
        ContinuousOn (fun v ↦ ψ_η ((extChartAt I x₀).symm v)) (closedBall c₀ δ) :=
      fun v hv ↦ (hψ_η_G _ ⟨v, hv, rfl⟩).1.continuousAt.comp_continuousWithinAt
        ((continuousOn_extChartAt_symm x₀).mono hcb_target v hv)
    have hu_cb : ContinuousOn (fun v ↦ u ((extChartAt I x₀).symm v)) (closedBall c₀ δ) :=
      hu_cont.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hcb_target)
    have hS_closed : IsClosed S_sub := isClosed_le
      (continuousOn_iff_continuous_domRestrict.mp hu_cb)
      (continuousOn_iff_continuous_domRestrict.mp hψ_cb)
    exact (hS_closed.isCompact.image continuous_subtype_val).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono
        ((Subtype.coe_image_subset (closedBall c₀ δ) S_sub).trans hcb_target))
  have hC_sub_B : C ⊆ B_open := by
    rintro _ ⟨_, ⟨⟨v, hv_cb⟩, hv_le, rfl⟩, rfl⟩
    change u ((extChartAt I x₀).symm v) ≤ ψ_η ((extChartAt I x₀).symm v) at hv_le
    refine ⟨v, lt_of_le_of_ne (mem_closedBall.mp hv_cb) fun heq ↦ ?_, rfl⟩
    rw [dist_eq_norm] at heq; linarith [hψ_η_sphere v heq]
  set U_out : Set M := Cᶜ
  have hU_out_isOpen : IsOpen U_out := hC_compact.isClosed.isOpen_compl
  let u_tilde : M → ℝ := fun x ↦
    @ite ℝ (x ∈ B_open) (Classical.propDecidable _) (max (u x) (ψ_η x)) (u x)
  have hu_tilde_on_B : ∀ x ∈ B_open, u_tilde x = max (u x) (ψ_η x) := fun x hx ↦ by
    dsimp only [u_tilde]; split_ifs; rfl
  have hu_tilde_on_U : ∀ x ∈ U_out, u_tilde x = u x := fun x hx ↦ by
    dsimp only [u_tilde]; split_ifs with hxB
    · rcases hxB with ⟨v, hv_ball, rfl⟩
      have hlt : ψ_η ((extChartAt I x₀).symm v) < u ((extChartAt I x₀).symm v) := by
        by_contra hnot; push Not at hnot
        exact hx ⟨v, ⟨⟨⟨v, ball_subset_closedBall hv_ball⟩, hnot, rfl⟩, rfl⟩⟩
      exact max_eq_left hlt.le
    · rfl
  have hu_tilde_cont : Continuous u_tilde := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hyC : y ∈ C
    · have hyB : y ∈ B_open := hC_sub_B hyC
      have hev : u_tilde =ᶠ[𝓝 y] fun x ↦ max (u x) (ψ_η x) :=
        Filter.mem_of_superset (hB_isOpen.mem_nhds hyB) fun x hx ↦ hu_tilde_on_B x hx
      exact ContinuousAt.congr
        (hu_cont.continuousAt.max (hψ_η_G y (hB_sub_K hyB)).1.continuousAt) hev.symm
    · have hev : u_tilde =ᶠ[𝓝 y] u :=
        Filter.mem_of_superset (hU_out_isOpen.mem_nhds hyC) fun x hx ↦ hu_tilde_on_U x hx
      exact ContinuousAt.congr hu_cont.continuousAt hev.symm
  have hu_tilde_sub : IsManifoldHJViscositySubsolution I G u_tilde := by
    refine ⟨hu_tilde_cont, fun y₀ χ hχ hmax_χ ↦ ?_⟩
    by_cases hy₀C : y₀ ∈ C
    · have hy₀B : y₀ ∈ B_open := hC_sub_B hy₀C
      by_cases hcmp : ψ_η y₀ ≤ u y₀
      · have heq0 : u_tilde y₀ = u y₀ := by rw [hu_tilde_on_B y₀ hy₀B, max_eq_left hcmp]
        have hmax_u : IsLocalMax (fun x ↦ u x - χ x) y₀ := by
          filter_upwards [hmax_χ, hB_isOpen.mem_nhds hy₀B] with x hx hxB
          have hle : u x ≤ u_tilde x := by rw [hu_tilde_on_B x hxB]; exact le_max_left _ _
          change u_tilde x - χ x ≤ u_tilde y₀ - χ y₀ at hx
          change u x - χ x ≤ u y₀ - χ y₀; linarith
        rw [heq0]; exact hu_sub.le_zero hχ hmax_u
      · push Not at hcmp
        have heq0 : u_tilde y₀ = ψ_η y₀ := by
          rw [hu_tilde_on_B y₀ hy₀B, max_eq_right hcmp.le]
        have hmax_ψ : IsLocalMax (fun x ↦ ψ_η x - χ x) y₀ := by
          filter_upwards [hmax_χ, hB_isOpen.mem_nhds hy₀B] with x hx hxB
          have hle : ψ_η x ≤ u_tilde x := by rw [hu_tilde_on_B x hxB]; exact le_max_right _ _
          change u_tilde x - χ x ≤ u_tilde y₀ - χ y₀ at hx
          change ψ_η x - χ x ≤ ψ_η y₀ - χ y₀; linarith
        obtain ⟨hy₀_c1, hy₀_G⟩ := hψ_η_G y₀ (hB_sub_K hy₀B)
        have hmf_eq := (mk_mfderiv_eq_of_sub_eq_const hy₀_c1 hχ
          (mfderiv_eq_zero_of_isLocalMax (hy₀_c1.sub hχ) hmax_ψ)).symm
        rw [heq0, hmf_eq]; exact hy₀_G.le
    · have heq0 : u_tilde y₀ = u y₀ := hu_tilde_on_U y₀ hy₀C
      have hmax_u : IsLocalMax (fun x ↦ u x - χ x) y₀ := by
        filter_upwards [hmax_χ, hU_out_isOpen.mem_nhds hy₀C] with x hx hxU
        have h1 : u_tilde x = u x := hu_tilde_on_U x hxU
        change u_tilde x - χ x ≤ u_tilde y₀ - χ y₀ at hx
        change u x - χ x ≤ u y₀ - χ y₀; linarith
      rw [heq0]; exact hu_sub.le_zero hχ hmax_u
  have hu_tilde_ge : w_lo ≤ u_tilde := fun x ↦ by
    dsimp only [u_tilde]; split_ifs; exacts [(hu_ge x).trans (le_max_left _ _), hu_ge x]
  have hu_tilde_le : u_tilde ≤ w_hi := fun x ↦ by
    dsimp only [u_tilde]; split_ifs with hxB
    exacts [max_le (hu_le x) (hψ_η_wp x (hB_sub_K hxB)), hu_le x]
  have hle_u := le_perronEnvelope hu_tilde_sub hu_tilde_ge hu_tilde_le x₀
  have hx₀_B : x₀ ∈ B_open := ⟨c₀, mem_ball_self hδ, (extChartAt I x₀).left_inv
    (mem_extChartAt_source x₀)⟩
  have hgt_u : u x₀ < u_tilde x₀ := by
    rw [hu_tilde_on_B x₀ hx₀_B]
    exact lt_of_lt_of_le (by dsimp only [ψ_η]; linarith [hφ_x₀]) (le_max_right _ _)
  linarith

end Perron

/-! ### Mañé's critical value and discounted asymptotics -/

section ManeCriticalValue

private lemma mk_mfderiv_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] (x : M) (c : ℝ) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x
      (mfderiv I 𝓘(ℝ) (fun _ : M ↦ c) x) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x 0 := by
  refine CotangentBundle.ext rfl fun v ↦ ?_
  change (mfderiv I 𝓘(ℝ) (fun _ : M ↦ c) x : TangentSpace I x →L[ℝ] ℝ) v = 0
  rw [(hasMFDerivAt_const c x).mfderiv]; rfl

/-- **Existence and uniqueness for the discounted Hamilton–Jacobi equation**
`δ * u + H (x, d_x u) - f x = 0` with `δ > 0`, `f` continuous, and `H` continuous and fiberwise
superlinear on a compact smooth Riemannian manifold without boundary. -/
theorem existsUnique_isManifoldHJViscositySolution_discounted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {δ : ℝ} (hδ : 0 < δ)
    {f : M → ℝ} (hf_cont : Continuous f) :
    ∃! u : M → ℝ,
      IsManifoldHJViscositySolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun x ↦ (hM.false x).elim,
      ⟨⟨continuous_of_discreteTopology, fun x ↦ (hM.false x).elim⟩,
       ⟨continuous_of_discreteTopology, fun x ↦ (hM.false x).elim⟩⟩,
      fun _ _ ↦ funext fun x ↦ (hM.false x).elim⟩
  have h0_cont := continuous_zeroCotangent (I := I) (M := M)
  obtain ⟨B_H, hB_H⟩ := isCompact_univ.bddAbove_image (hH_cont.comp h0_cont).norm.continuousOn
  obtain ⟨B_f, hB_f⟩ := isCompact_univ.bddAbove_image hf_cont.norm.continuousOn
  set M₀ : ℝ := max B_H 0 + max B_f 0
  have hM₀_bd : ∀ x : M, |H (TotalSpace.mk' (E →L[ℝ] ℝ) x 0) - f x| ≤ M₀ := fun x ↦
    (abs_sub _ _).trans (add_le_add
      ((hB_H ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _))
      ((hB_f ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)))
  let G : CotangentBundle I M × ℝ → ℝ := fun p ↦ δ * p.2 + H p.1 - f p.1.proj
  have hG_cont : Continuous G :=
    ((continuous_const.mul continuous_snd).add (hH_cont.comp continuous_fst)).sub
      (hf_cont.comp ((FiberBundle.continuous_proj (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).comp continuous_fst))
  have hcoerc : ∀ B ≥ 0, ∃ K ≥ 0, ∀ (z : CotangentBundle I M) (r : ℝ),
      |r| ≤ B → G (z, r) ≤ 0 → ‖z.2‖ ≤ K := fun B _ ↦ by
    refine ⟨max 0 (coercivityBound I H (δ * B + max B_f 0)), le_max_left _ _, ?_⟩
    intro z r hr hG
    have hf_le : f z.proj ≤ max B_f 0 :=
      (le_abs_self _).trans ((hB_f ⟨z.proj, mem_univ _, rfl⟩).trans (le_max_left _ _))
    have hH_le : H z ≤ δ * B + max B_f 0 := by
      have hr1 : -B ≤ r := (abs_le.mp hr).1
      dsimp only [G] at hG; nlinarith
    exact (norm_le_coercivityBound hH_sup hH_le).trans (le_max_right _ _)
  let w_lo : M → ℝ := fun _ ↦ -M₀ / δ
  let w_hi : M → ℝ := fun _ ↦ M₀ / δ
  have hw_lo : IsManifoldHJViscositySubsolution I G w_lo :=
    (isManifoldHJViscositySubsolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
      dsimp only [G, w_lo]; rw [mk_mfderiv_const, mul_div_cancel₀ _ hδ.ne']
      linarith [(abs_le.mp (hM₀_bd x)).2]
  have hw_hi : IsManifoldHJViscositySupersolution I G w_hi :=
    (isManifoldHJViscositySupersolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
      dsimp only [G, w_hi]; rw [mk_mfderiv_const, mul_div_cancel₀ _ hδ.ne']
      linarith [(abs_le.mp (hM₀_bd x)).1]
  have hle : w_lo ≤ w_hi := fun _ ↦
    div_le_div_of_nonneg_right (neg_le_self (add_nonneg (le_max_right _ _) (le_max_right _ _)))
      hδ.le
  refine ⟨perronEnvelope I G w_lo w_hi,
    isManifoldHJViscositySolution_perronEnvelope hG_cont hcoerc hw_lo hw_hi hle,
    fun v hv ↦ eq_of_isManifoldHJViscositySolution_discounted hH_cont hH_sup hδ hf_cont hv
      (isManifoldHJViscositySolution_perronEnvelope hG_cont hcoerc hw_lo hw_hi hle)⟩

/-- **Mañé's critical value** `c(H)` of a Hamiltonian `H : CotangentBundle I M → ℝ`, defined
as the infimum of all levels `c : ℝ` admitting a global stationary viscosity subsolution of
`H (x, d_x u) = c`. -/
noncomputable def criticalValue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    (H : CotangentBundle I M → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ u : M → ℝ, IsStationaryHJSubsolution I H c u}

/-- Definitional unfolding of `Dynamics.criticalValue`. -/
lemma criticalValue_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    (H : CotangentBundle I M → ℝ) :
    criticalValue I H = sInf {c : ℝ | ∃ u : M → ℝ, IsStationaryHJSubsolution I H c u} := rfl

section ManeTop

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M]
  [Nonempty M]

private lemma bddBelow_and_nonempty_subsolution_set
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H) :
    BddBelow {c : ℝ | ∃ u : M → ℝ, IsStationaryHJSubsolution I H c u} ∧
      {c : ℝ | ∃ u : M → ℝ, IsStationaryHJSubsolution I H c u}.Nonempty := by
  have h0_cont := continuous_zeroCotangent (I := I) (M := M)
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hH_cont.comp h0_cont).continuousOn
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (hH_cont.comp h0_cont).continuousOn
  refine ⟨⟨H (TotalSpace.mk' (E →L[ℝ] ℝ) x_min 0), ?_⟩,
    ⟨H (TotalSpace.mk' (E →L[ℝ] ℝ) x_max 0), fun _ ↦ 0,
      (isStationaryHJSubsolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
        rw [mk_mfderiv_const]; exact hx_max (mem_univ x)⟩⟩
  rintro c ⟨u, hu⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn
  have hmax : IsLocalMax (fun x ↦ u x - (0 : ℝ)) x₀ :=
    Eventually.of_forall fun x ↦ by have hle : u x ≤ u x₀ := hx₀ (mem_univ x); linarith
  have hsub := hu.le_zero (φ := fun _ ↦ 0) contMDiffAt_const hmax
  rw [mk_mfderiv_const] at hsub
  have hmin_le : H (TotalSpace.mk' (E →L[ℝ] ℝ) x_min 0) ≤
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ 0) := hx_min (mem_univ x₀)
  linarith

/-- Every level `c` admitting a stationary viscosity subsolution satisfies
`criticalValue I H ≤ c`. -/
theorem criticalValue_le_of_isStationaryHJSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H) {c : ℝ}
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u) :
    criticalValue I H ≤ c :=
  csInf_le (bddBelow_and_nonempty_subsolution_set hH_cont).1 ⟨u, hu⟩

private theorem level_le_of_isStationaryHJSubsolution_of_isStationaryHJSupersolution
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {c₁ c₂ : ℝ} {u₁ u₂ : M → ℝ}
    (hu₁ : IsStationaryHJSubsolution I H c₁ u₁)
    (hu₂ : IsStationaryHJSupersolution I H c₂ u₂) :
    c₂ ≤ c₁ := by
  by_contra hlt; push Not at hlt
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.bddAbove_image hu₁.continuous.norm.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.bddAbove_image hu₂.continuous.norm.continuousOn
  set b₁ : ℝ := max B₁ 0; set b₂ : ℝ := max B₂ 0
  set v₂ : M → ℝ := fun x ↦ u₂ x - (b₁ + b₂ + 1)
  have hv₂_sup : IsStationaryHJSupersolution I H c₂ v₂ := hu₂.add_const (-(b₁ + b₂ + 1))
  have hv₂_lt_u₁ : ∀ x : M, v₂ x < u₁ x := fun x ↦ by
    have h1 := (abs_le.mp ((hB₁ ⟨x, mem_univ _, rfl⟩).trans (le_max_left B₁ 0))).1
    have h2 := (abs_le.mp ((hB₂ ⟨x, mem_univ _, rfl⟩).trans (le_max_left B₂ 0))).2
    dsimp only [v₂]; linarith
  set M₀ : ℝ := max (b₁ + 2 * b₂ + 1) 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu₁_bd : ∀ x : M, |u₁ x| ≤ M₀ := fun x ↦
    ((hB₁ ⟨x, mem_univ _, rfl⟩).trans (le_max_left B₁ 0)).trans
      ((by linarith [show 0 ≤ b₂ from le_max_right B₂ 0] : b₁ ≤ b₁ + 2 * b₂ + 1).trans
        (le_max_left _ _))
  have hv₂_bd : ∀ x : M, |v₂ x| ≤ M₀ := fun x ↦ by
    have h2 := abs_le.mp ((hB₂ ⟨x, mem_univ _, rfl⟩).trans (le_max_left B₂ 0))
    have h1 : 0 ≤ b₁ := le_max_right B₁ 0
    rw [abs_le]; dsimp only [v₂]
    exact ⟨by linarith [le_max_left (b₁ + 2 * b₂ + 1) 1],
      by linarith [le_max_left (b₁ + 2 * b₂ + 1) 1]⟩
  set δ : ℝ := (c₂ - c₁) / (4 * M₀)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  have hδM₀ : δ * M₀ < (c₂ - c₁) / 2 := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [sub_pos.mpr hlt]
  set f : M → ℝ := fun _ ↦ (c₁ + c₂) / 2
  have hu₁_disc :
      IsManifoldHJViscositySubsolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) u₁ := by
    refine ⟨hu₁.continuous, fun x ψ hψ hmax ↦ ?_⟩
    have h0 := hu₁.le_zero hψ hmax
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hu₁_bd x)).2 hδ.le
    dsimp only [f] at h0 ⊢; linarith
  have hv₂_disc :
      IsManifoldHJViscositySupersolution I (fun p ↦ δ * p.2 + H p.1 - f p.1.proj) v₂ := by
    refine ⟨hv₂_sup.continuous, fun x ψ hψ hmin ↦ ?_⟩
    have h0 := hv₂_sup.zero_le hψ hmin
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hv₂_bd x)).1 hδ.le
    dsimp only [f] at h0 ⊢; linarith
  have hle := discounted_comparison hH_cont hH_sup hδ continuous_const hu₁_disc hv₂_disc
  obtain ⟨x₀⟩ := ‹Nonempty M›
  linarith [hle x₀, hv₂_lt_u₁ x₀]

/-- Every level `c` admitting a stationary viscosity supersolution satisfies
`c ≤ criticalValue I H`. -/
theorem le_criticalValue_of_isStationaryHJSupersolution
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {c : ℝ} {u : M → ℝ}
    (hu : IsStationaryHJSupersolution I H c u) :
    c ≤ criticalValue I H :=
  le_csInf (bddBelow_and_nonempty_subsolution_set hH_cont).2 fun _ ⟨_, hv⟩ ↦
    level_le_of_isStationaryHJSubsolution_of_isStationaryHJSupersolution hH_cont hH_sup hv hu

/-- Uniqueness of the ergodic constant: any level `c` admitting a stationary viscosity solution of
`H (x, d_x u) = c` equals `criticalValue I H`. -/
theorem criticalValue_eq_of_isStationaryHJSolution
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {c : ℝ} {u : M → ℝ}
    (hu : IsStationaryHJSolution I H c u) :
    criticalValue I H = c :=
  le_antisymm (criticalValue_le_of_isStationaryHJSubsolution hH_cont hu.1)
    (le_criticalValue_of_isStationaryHJSupersolution hH_cont hH_sup hu.2)

/-- Upper bound on Mañé's critical value from any global `C¹` test function `φ`. -/
theorem criticalValue_le_sSup_contMDiff
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    criticalValue I H ≤ sSup (Set.range fun x : M ↦
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x))) := by
  have hcont_lift : Continuous (fun x : M ↦
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x))) := by
    rw [continuous_iff_continuousAt]; intro x
    exact (continuousAt_comp_mk_mfderiv (G := fun p : CotangentBundle I M × ℝ ↦ H p.1)
      (hH_cont.comp continuous_fst) (r₀ := 0) hφ.contMDiffAt).comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl
  have hbdd : BddAbove (Set.range fun x : M ↦
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x))) := by
    rw [← Set.image_univ]; exact isCompact_univ.bddAbove_image hcont_lift.continuousOn
  exact criticalValue_le_of_isStationaryHJSubsolution hH_cont
    ((isStationaryHJSubsolution_iff_of_contMDiff hφ).mpr fun x ↦ le_csSup hbdd ⟨x, rfl⟩)

/-- Monotonicity of Mañé's critical value with respect to pointwise ordering of Hamiltonians. -/
theorem criticalValue_mono
    {H₁ H₂ : CotangentBundle I M → ℝ} (hH₁ : Continuous H₁)
    (hH₂ : Continuous H₂) (hle : ∀ z : CotangentBundle I M, H₁ z ≤ H₂ z) :
    criticalValue I H₁ ≤ criticalValue I H₂ :=
  csInf_le_csInf (bddBelow_and_nonempty_subsolution_set hH₁).1
    (bddBelow_and_nonempty_subsolution_set hH₂).2
    fun _ ⟨u, hu⟩ ↦ ⟨u, hu.mono_hamiltonian hle⟩

/-- Adding a constant `a` to a Hamiltonian shifts Mañé's critical value by `a`. -/
theorem criticalValue_add_const
    (H : CotangentBundle I M → ℝ) (hH_cont : Continuous H) (a : ℝ) :
    criticalValue I (fun z ↦ H z + a) = criticalValue I H + a := by
  have h1 := bddBelow_and_nonempty_subsolution_set hH_cont
  have h2 := bddBelow_and_nonempty_subsolution_set (H := fun z ↦ H z + a)
    (hH_cont.add continuous_const)
  have hiff : ∀ c u, IsStationaryHJSubsolution I (fun z ↦ H z + a) c u ↔
      IsStationaryHJSubsolution I H (c - a) u := fun c u ↦
    ⟨fun h ↦ ⟨h.continuous, fun x ψ hψ hmax ↦ by
        have h0 := h.le_zero hψ hmax; dsimp only at h0 ⊢; linarith⟩,
      fun h ↦ ⟨h.continuous, fun x ψ hψ hmax ↦ by
        have h0 := h.le_zero hψ hmax; dsimp only at h0 ⊢; linarith⟩⟩
  refine le_antisymm (sub_le_iff_le_add.mp <| le_csInf h1.2 fun c ⟨u, hu⟩ ↦ ?_)
    (le_csInf h2.2 fun c ⟨u, hu⟩ ↦ ?_)
  · have hle : criticalValue I (fun z ↦ H z + a) ≤ c + a :=
      csInf_le h2.1 ⟨u, (hiff (c + a) u).mpr (by simpa only [add_sub_cancel_right] using hu)⟩
    linarith
  · have hle : criticalValue I H ≤ c - a := csInf_le h1.1 ⟨u, (hiff c u).mp hu⟩
    linarith

end ManeTop

/-- **Subsequence convergence of normalized discounted solutions**: on a compact nonempty smooth
Riemannian manifold without boundary, for any sequence `δ n > 0` tending to `0` and discounted
viscosity solutions `u n` of `δ n * u n + H (x, d_x (u n)) = 0` with `H` continuous and fiberwise
superlinear, the minimum-normalized sequence `x ↦ u n x - sInf (Set.range (u n))` admits a
uniformly convergent subsequence whose limit is a stationary viscosity solution of
`H (x, d_x u₀) = criticalValue I H`. -/
theorem exists_subseq_tendstoUniformly_discounted_sub_sInf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    {u : ℕ → M → ℝ}
    (hu : ∀ n, IsManifoldHJViscositySolution I (fun p ↦ δ n * p.2 + H p.1) (u n)) :
    ∃ (σ : ℕ → ℕ) (u₀ : M → ℝ),
      StrictMono σ ∧
      TendstoUniformly (fun k x ↦ u (σ k) x - sInf (Set.range (u (σ k)))) u₀ atTop ∧
      IsStationaryHJSolution I H (criticalValue I H) u₀ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hu_disc : ∀ n, IsManifoldHJViscositySolution I
      (fun p ↦ δ n * p.2 + H p.1 - (0 : M → ℝ) p.1.proj) (u n) := fun n ↦
    (IsManifoldHJViscositySolution.congr fun _ ↦ by simp only [Pi.zero_apply, sub_zero]).mp (hu n)
  have hmin : ∀ n, ∃ x : M, sInf (Set.range (u n)) = u n x := fun n ↦ by
    obtain ⟨x_min, _, hxm⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty (hu n).continuous.continuousOn
    exact ⟨x_min, le_antisymm
      (csInf_le ⟨u n x_min, by rintro _ ⟨y, rfl⟩; exact hxm (mem_univ y)⟩ ⟨x_min, rfl⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hxm (mem_univ y)))⟩
  choose x_min hx_min using hmin
  obtain ⟨B_H, hB_H⟩ := isCompact_univ.bddAbove_image
    (hH_cont.comp (continuous_zeroCotangent (I := I) (M := M))).norm.continuousOn
  set M₀ : ℝ := max B_H 0
  have hM₀_bd : ∀ x : M, |H (TotalSpace.mk' (E →L[ℝ] ℝ) x 0)| ≤ M₀ := fun x ↦
    (hB_H ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)
  have hδu_bd : ∀ n x, |δ n * u n x| ≤ M₀ := fun n x ↦ by
    have hw_lo : IsManifoldHJViscositySubsolution I
        (fun p ↦ δ n * p.2 + H p.1 - (0 : M → ℝ) p.1.proj) (fun _ ↦ -M₀ / δ n) :=
      (isManifoldHJViscositySubsolution_iff_of_contMDiff contMDiff_const).mpr fun y ↦ by
        simp only [Pi.zero_apply, sub_zero]; rw [mk_mfderiv_const, mul_div_cancel₀ _ (hδ_pos n).ne']
        linarith [(abs_le.mp (hM₀_bd y)).2]
    have hw_hi : IsManifoldHJViscositySupersolution I
        (fun p ↦ δ n * p.2 + H p.1 - (0 : M → ℝ) p.1.proj) (fun _ ↦ M₀ / δ n) :=
      (isManifoldHJViscositySupersolution_iff_of_contMDiff contMDiff_const).mpr fun y ↦ by
        simp only [Pi.zero_apply, sub_zero]; rw [mk_mfderiv_const, mul_div_cancel₀ _ (hδ_pos n).ne']
        linarith [(abs_le.mp (hM₀_bd y)).1]
    have h1 := discounted_comparison hH_cont hH_sup (hδ_pos n) continuous_const hw_lo
      (hu_disc n).2 x
    have h2 := discounted_comparison hH_cont hH_sup (hδ_pos n) continuous_const (hu_disc n).1
      hw_hi x
    have hδp := (hδ_pos n).le
    exact abs_le.mpr ⟨by nlinarith [div_mul_cancel₀ (-M₀) (hδ_pos n).ne'],
      by nlinarith [div_mul_cancel₀ M₀ (hδ_pos n).ne']⟩
  set K₀ : ℝ≥0 := (coercivityBound I H M₀).toNNReal
  have hu_lip : ∀ n, LipschitzWith K₀ (u n) := fun n ↦
    lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup
      ⟨(hu n).continuous, fun x ψ hψ hmax ↦ by
        have h0 := (hu n).1.le_zero hψ hmax; dsimp only at h0 ⊢
        linarith [(abs_le.mp (hδu_bd n x)).1]⟩
  let v_n : ℕ → M →ᵇ ℝ := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ u n x - sInf (Set.range (u n)), (hu n).continuous.sub continuous_const⟩
  obtain ⟨D, hD⟩ := isCompact_univ.bddAbove_image
    (continuous_dist.continuousOn : ContinuousOn (fun p : M × M ↦ dist p.1 p.2) univ)
  set D₀ : ℝ := max D 0
  have hv_bd : ∀ n x, v_n n x ∈ closedBall (0 : ℝ) ((K₀ : ℝ) * D₀) := fun n x ↦ by
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    change |u n x - sInf (Set.range (u n))| ≤ (K₀ : ℝ) * D₀; rw [hx_min n, ← Real.dist_eq]
    exact ((hu_lip n).dist_le_mul x (x_min n)).trans (mul_le_mul_of_nonneg_left
      ((hD ⟨(x, x_min n), mem_univ _, rfl⟩).trans (le_max_left _ _)) K₀.coe_nonneg)
  have hA_comp : IsCompact (closure (Set.range v_n)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) ((K₀ : ℝ) * D₀))
      (isCompact_closedBall _ _) (Set.range v_n) (by rintro _ x ⟨n, rfl⟩; exact hv_bd n x) ?_
    rw [Equicontinuous]; intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((K₀ : ℝ) + 1), by positivity, fun y hy ⟨_, n, rfl⟩ ↦ ?_⟩
    change dist (u n x - sInf (Set.range (u n))) (u n y - sInf (Set.range (u n))) < ε
    rw [dist_sub_right]
    calc dist (u n x) (u n y) ≤ (K₀ : ℝ) * dist x y := (hu_lip n).dist_le_mul x y
      _ = (K₀ : ℝ) * dist y x := by rw [dist_comm]
      _ ≤ (K₀ : ℝ) * (ε / ((K₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hy.le K₀.coe_nonneg
      _ < ((K₀ : ℝ) + 1) * (ε / ((K₀ : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hmem_prod : ∀ n, (v_n n, δ n * sInf (Set.range (u n))) ∈
      closure (Set.range v_n) ×ˢ closedBall (0 : ℝ) M₀ := fun n ↦
    ⟨subset_closure ⟨n, rfl⟩, by
      rw [mem_closedBall, Real.dist_eq, sub_zero, hx_min n]; exact hδu_bd n (x_min n)⟩
  obtain ⟨⟨u_bcf, s_lim⟩, _, σ, hσ_mono, hσ_lim⟩ :=
    (hA_comp.prod (isCompact_closedBall 0 M₀)).isSeqCompact hmem_prod
  have hv_unif :
      TendstoUniformly (fun k x ↦ u (σ k) x - sInf (Set.range (u (σ k)))) u_bcf atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp
      (continuous_fst.continuousAt.tendsto.comp hσ_lim) ε hε] with k hk x
    rw [dist_comm]; change dist (v_n (σ k) x) (u_bcf x) < ε
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk
  have hδu_unif :
      TendstoUniformly (fun k x ↦ δ (σ k) * u (σ k) x) (fun _ ↦ s_lim) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp
        (continuous_snd.continuousAt.tendsto.comp hσ_lim) (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp (hδ_lim.comp hσ_mono.tendsto_atTop)
        (ε / (2 * ((K₀ : ℝ) * D₀ + 1))) (by positivity)] with k hk_s hk_δ x
    have hdiff_eq : δ (σ k) * u (σ k) x - s_lim =
        (δ (σ k) * sInf (Set.range (u (σ k))) - s_lim) + δ (σ k) * v_n (σ k) x := by
      change _ = _ + δ (σ k) * (u (σ k) x - sInf (Set.range (u (σ k)))); ring
    have hv_norm : |v_n (σ k) x| ≤ (K₀ : ℝ) * D₀ := by
      simpa [mem_closedBall, dist_zero_right] using hv_bd (σ k) x
    have hδ_norm : δ (σ k) < ε / (2 * ((K₀ : ℝ) * D₀ + 1)) := by
      dsimp only [Function.comp_apply] at hk_δ
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (σ k))] at hk_δ
    have hterm2 : |δ (σ k) * v_n (σ k) x| < ε / 2 := by
      rw [abs_mul, abs_of_pos (hδ_pos (σ k))]
      calc δ (σ k) * |v_n (σ k) x| ≤ δ (σ k) * ((K₀ : ℝ) * D₀ + 1) :=
            mul_le_mul_of_nonneg_left (hv_norm.trans (le_add_of_nonneg_right zero_le_one))
              (hδ_pos (σ k)).le
        _ < (ε / (2 * ((K₀ : ℝ) * D₀ + 1))) * ((K₀ : ℝ) * D₀ + 1) :=
            mul_lt_mul_of_pos_right hδ_norm (by positivity)
        _ = ε / 2 := by rw [div_mul_eq_mul_div]; exact mul_div_mul_right ε 2 (by positivity)
    dsimp only [Function.comp_apply] at hk_s
    rw [Real.dist_eq, abs_sub_comm, hdiff_eq]; rw [Real.dist_eq] at hk_s
    exact (abs_add_le _ _).trans_lt (by linarith [add_lt_add hk_s hterm2])
  let G_k : ℕ → CotangentBundle I M × ℝ → ℝ := fun k p ↦ H p.1 + δ (σ k) * u (σ k) p.1.proj
  have hG_unif : ∀ K : Set (CotangentBundle I M × ℝ), IsCompact K →
      TendstoUniformlyOn G_k (fun p ↦ H p.1 - (-s_lim)) atTop K := fun K _ ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hδu_unif ε hε] with k hk p _
    have hk' := hk p.1.proj; dsimp only [G_k]; rw [Real.dist_eq] at hk' ⊢
    rwa [show H p.1 - -s_lim - (H p.1 + δ (σ k) * u (σ k) p.1.proj) =
      s_lim - δ (σ k) * u (σ k) p.1.proj by ring]
  have hv_sol : ∀ k, IsManifoldHJViscositySolution I (G_k k)
      (fun x ↦ u (σ k) x - sInf (Set.range (u (σ k)))) := fun k ↦ by
    have h0 := (isManifoldHJViscositySolution_frozen_iff.mp (hu (σ k))).add_const
      (-sInf (Set.range (u (σ k))))
    simp only [← sub_eq_add_neg] at h0
    exact (IsManifoldHJViscositySolution.congr fun p ↦ by dsimp only [G_k]; ring).mp
      (isStationaryHJSolution_iff_isManifoldHJViscositySolution.mp h0)
  have hsol_c : IsStationaryHJSolution I H (-s_lim) u_bcf :=
    isStationaryHJSolution_iff_isManifoldHJViscositySolution.mpr
      (isManifoldHJViscositySolution_of_tendstoUniformly_on_compacts
        ((hH_cont.comp continuous_fst).sub continuous_const) hG_unif hv_unif
        (Eventually.of_forall hv_sol))
  exact ⟨σ, u_bcf, hσ_mono, hv_unif,
    criticalValue_eq_of_isStationaryHJSolution hH_cont hH_sup hsol_c ▸ hsol_c⟩

/-- **Existence of a stationary viscosity solution at Mañé's critical value** on a compact
nonempty smooth Riemannian manifold without boundary. -/
theorem exists_isStationaryHJSolution_criticalValue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ u : M → ℝ, IsStationaryHJSolution I H (criticalValue I H) u := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose u hu using fun n ↦ (existsUnique_isManifoldHJViscositySolution_discounted hH_cont hH_sup
    (hδ_pos n) (f := 0) continuous_const).exists
  have hu' : ∀ n, IsManifoldHJViscositySolution I (fun p ↦ δ n * p.2 + H p.1) (u n) := fun n ↦
    (IsManifoldHJViscositySolution.congr fun _ ↦ by simp only [Pi.zero_apply, sub_zero]).mp (hu n)
  obtain ⟨_, u₀, _, _, hu₀⟩ :=
    exists_subseq_tendstoUniformly_discounted_sub_sInf hH_cont hH_sup hδ_pos hδ_lim hu'
  exact ⟨u₀, hu₀⟩

/-- Subsolution infimum characterization of Mañé's critical value. -/
theorem criticalValue_eq_sInf_subsolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    (H : CotangentBundle I M → ℝ) :
    criticalValue I H = sInf {c : ℝ | ∃ u : M → ℝ, IsStationaryHJSubsolution I H c u} := rfl

/-- Supersolution supremum characterization of Mañé's critical value. -/
theorem criticalValue_eq_sSup_supersolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    criticalValue I H = sSup {c : ℝ | ∃ u : M → ℝ, IsStationaryHJSupersolution I H c u} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  exact le_antisymm
    (le_csSup ⟨criticalValue I H, fun _ ⟨_, hv⟩ ↦
      le_criticalValue_of_isStationaryHJSupersolution hH_cont hH_sup hv⟩ ⟨u, hu.2⟩)
    (csSup_le ⟨criticalValue I H, u, hu.2⟩ fun _ ⟨_, hv⟩ ↦
      le_criticalValue_of_isStationaryHJSupersolution hH_cont hH_sup hv)

/-- **Uniform convergence of discounted solutions**: as `δ → 0+`, `δ * u_δ` converges uniformly
on `M` to the constant `-criticalValue I H`. -/
theorem tendsto_mul_discounted_eq_neg_criticalValue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {u : ℝ → M → ℝ}
    (hu : ∀ δ > 0, IsManifoldHJViscositySolution I (fun p ↦ δ * p.2 + H p.1) (u δ)) :
    TendstoUniformly (fun δ x ↦ δ * u δ x) (fun _ ↦ -criticalValue I H) (𝓝[>] 0) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨u₀, hu₀⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  set c : ℝ := criticalValue I H
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hu₀.1.continuous.norm.continuousOn
  set B₀ : ℝ := max B 0; have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hu₀_bd : ∀ x : M, |u₀ x| ≤ B₀ := fun x ↦
    (hB ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)
  have hbound : ∀ δ > 0, ∀ x : M, |δ * u δ x - (-c)| ≤ 2 * δ * B₀ := fun δ hδ x ↦ by
    let w_lo : M → ℝ := fun y ↦ u₀ y + (-c / δ - B₀)
    let w_hi : M → ℝ := fun y ↦ u₀ y + (-c / δ + B₀)
    have hw_lo_st := (hu₀.add_const (-c / δ - B₀)).1
    have hw_hi_st := (hu₀.add_const (-c / δ + B₀)).2
    have hw_lo_disc : IsManifoldHJViscositySubsolution I
        (fun p ↦ δ * p.2 + H p.1 - (0 : M → ℝ) p.1.proj) w_lo :=
      ⟨hw_lo_st.continuous, fun y ψ hψ hmax ↦ by
        have h0 := hw_lo_st.le_zero hψ hmax; have hy := (abs_le.mp (hu₀_bd y)).2
        have hδw : δ * w_lo y ≤ -c := by dsimp only [w_lo]; nlinarith [div_mul_cancel₀ (-c) hδ.ne']
        dsimp only; simp only [Pi.zero_apply, sub_zero]; linarith⟩
    have hw_hi_disc : IsManifoldHJViscositySupersolution I
        (fun p ↦ δ * p.2 + H p.1 - (0 : M → ℝ) p.1.proj) w_hi :=
      ⟨hw_hi_st.continuous, fun y ψ hψ hmin ↦ by
        have h0 := hw_hi_st.zero_le hψ hmin; have hy := (abs_le.mp (hu₀_bd y)).1
        have hδw : -c ≤ δ * w_hi y := by dsimp only [w_hi]; nlinarith [div_mul_cancel₀ (-c) hδ.ne']
        dsimp only; simp only [Pi.zero_apply, sub_zero]; linarith⟩
    have hu_disc : IsManifoldHJViscositySolution I
        (fun p ↦ δ * p.2 + H p.1 - (0 : M → ℝ) p.1.proj) (u δ) :=
      (IsManifoldHJViscositySolution.congr fun _ ↦ by simp only [Pi.zero_apply, sub_zero]).mp
        (hu δ hδ)
    have h1 := mul_le_mul_of_nonneg_left
      (discounted_comparison hH_cont hH_sup hδ continuous_const hw_lo_disc hu_disc.2 x) hδ.le
    have h2 := mul_le_mul_of_nonneg_left
      (discounted_comparison hH_cont hH_sup hδ continuous_const hu_disc.1 hw_hi_disc x) hδ.le
    have hy := abs_le.mp (hu₀_bd x)
    exact abs_le.mpr ⟨by dsimp only [w_lo] at h1; nlinarith [div_mul_cancel₀ (-c) hδ.ne'],
      by dsimp only [w_hi] at h2; nlinarith [div_mul_cancel₀ (-c) hδ.ne']⟩
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
    (Iio_mem_nhds (by positivity : 0 < ε / (2 * (B₀ + 1)))))] with δ ⟨hδ_pos, hδ_lt⟩ x
  have hδ_pos' : 0 < δ := hδ_pos; have hδ_lt' : δ < ε / (2 * (B₀ + 1)) := hδ_lt
  rw [dist_comm, Real.dist_eq]
  calc |δ * u δ x - (-c)| ≤ 2 * δ * B₀ := hbound δ hδ_pos' x
    _ ≤ 2 * δ * (B₀ + 1) := by gcongr; linarith
    _ < 2 * (ε / (2 * (B₀ + 1))) * (B₀ + 1) := by gcongr
    _ = ε := by field_simp

end ManeCriticalValue

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness on the unit circle `S¹ ⊆ ℂ`: Mañé's critical value of the
kinetic Hamiltonian `(1 / 2) * ‖p‖²` is `0`, witnessed by the constant solution `u = 0`. -/
theorem witness_circle_criticalValue :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M) (_ : IsManifold (𝓡 1) ∞ M)
      (_ : CompactSpace M) (_ : Nonempty M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x)),
      let H : CotangentBundle (𝓡 1) M → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      Continuous H ∧ IsFiberSuperlinearHamiltonian (𝓡 1) H ∧
        criticalValue (𝓡 1) H = 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let x₀ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  have hne : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨x₀⟩
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have instCtsRiem : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    instContRiem.toIsContinuousRiemannianBundle
  let H : CotangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hH_cont : Continuous H :=
    continuous_const.mul ((TauCeti.CotangentBundle.continuous_norm_snd
      (I := 𝓡 1) (M := Metric.sphere (0 : ℂ) 1)).pow 2)
  have hH_sup : IsFiberSuperlinearHamiltonian (𝓡 1) H :=
    isFiberSuperlinearHamiltonian_half_norm_sq (I := 𝓡 1)
  have hsol : IsStationaryHJSolution (𝓡 1) H 0 (fun _ ↦ 0) :=
    (isStationaryHJSolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
      rw [mk_mfderiv_const]; simp [H, norm_zero]
  have hcrit : criticalValue (𝓡 1) H = 0 :=
    criticalValue_eq_of_isStationaryHJSolution (I := 𝓡 1) hH_cont hH_sup hsol
  exact ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    hne, inferInstance, instCtsRiem, hH_cont, hH_sup, hcrit⟩

end Witnesses

end Dynamics
