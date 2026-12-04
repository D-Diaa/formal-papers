/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.LagrangianHamiltonian
public import PaperLib.Dynamics.WeakKAM.Peierls
public import PaperLib.Dynamics.WeakKAM.Viscosity
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Dynamics.WeakKAM.CurveVelocity
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Clarke Generalized Directional Derivatives on Riemannian Manifolds

Develops Clarke's generalized directional derivative `Dynamics.clarkeDirectionalDeriv` on
smooth finite-dimensional Riemannian manifolds without boundary, establishing vanishing at zero
tangent velocities, global Lipschitz norm bounds, domination of classical manifold differentials at
points of differentiability, upper bounds by `fenchelLagrangianBundle I H + criticalValue I H` for
critical stationary viscosity subsolutions, local slope-bound extraction, and joint upper
semicontinuity on `TangentBundle I M`.

## Main declarations

- `Dynamics.clarkeDirectionalDeriv`, `Dynamics.clarkeDirectionalDeriv_def`,
  `Dynamics.clarkeDirectionalDeriv_apply`, `Dynamics.clarkeDirectionalDeriv_zero_vel`: Clarke's
  generalized directional derivative on `TangentBundle I M` and vanishing on the zero section.
- `Dynamics.exists_clarkeDirectionalDeriv_slope_bound_lt`: local chart difference-quotient bound
  from a strict upper bound on `clarkeDirectionalDeriv I u z`.
- `Dynamics.clarkeDirectionalDeriv_le_mul_norm`: Lipschitz norm bound
  `|clarkeDirectionalDeriv I u z| ≤ K * ‖z.2‖`.
- `Dynamics.le_clarkeDirectionalDeriv_of_hasMFDerivAt`: classical directional derivative bound
  `p z.2 ≤ clarkeDirectionalDeriv I u z` at differentiability points.
- `Dynamics.clarkeDirectionalDeriv_le_fenchelLagrangian_add`: subsolution calibration inequality
  `clarkeDirectionalDeriv I u z ≤ fenchelLagrangianBundle I H z + criticalValue I H`.
- `Dynamics.upperSemicontinuous_clarkeDirectionalDeriv`: joint upper semicontinuity of
  `clarkeDirectionalDeriv I u` on `TangentBundle I M`.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold NNReal

noncomputable section

namespace Dynamics

section Helpers

private lemma fenchelLagrangianBundle_props
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (fenchelLagrangianBundle I H) ∧
      IsFiberConvexLagrangian I (fenchelLagrangianBundle I H) ∧
      IsFiberSuperlinearLagrangian I (fenchelLagrangianBundle I H) :=
  ⟨continuous_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup⟩

private lemma mem_ball_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c w v : E} {r t s : ℝ} (hw : w ∈ ball c (r / 2)) (ht : t < (r / 2) / (‖v‖ + 1))
    (hs0 : 0 ≤ s) (hst : s ≤ t) : w + s • v ∈ ball c r := by
  rw [mem_ball_iff_norm, add_sub_right_comm]
  have h1 : s * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul hst (by linarith) (norm_nonneg _) (hs0.trans hst)
  have h2 : t * (‖v‖ + 1) < r / 2 := (lt_div_iff₀ (by positivity)).1 ht
  calc ‖(w - c) + s • v‖ ≤ ‖w - c‖ + ‖s • v‖ := norm_add_le _ _
    _ = ‖w - c‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
    _ < r / 2 + r / 2 := add_lt_add (mem_ball_iff_norm.1 hw) (h1.trans_lt h2)
    _ = r := add_halves r

end Helpers

/-! ### Clarke generalized directional derivative -/

section ClarkeDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]

/-- **Clarke's generalized directional derivative** of `u : M → ℝ` at `z = (x, v) ∈ TM`,
computed in the extended chart centered at `x = z.1`:
$$D^\circ u(x; v) = \inf \bigl\{ B \in \mathbb{R} \;\big|\; \exists r, t_0 > 0,\,
\forall w \in B(\varphi(x), r),\, \forall t \in (0, t_0),\,
\tfrac{u(\varphi^{-1}(w + t v_E)) - u(\varphi^{-1}(w))}{t} \le B \bigr\}.$$ -/
def clarkeDirectionalDeriv (u : M → ℝ) (z : TangentBundle I M) : ℝ :=
  let φ := extChartAt I z.1
  let vE : E := (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt ℝ z.1 z.2
  sInf {M_bd : ℝ | ∃ r > (0 : ℝ), ∃ t₀ > (0 : ℝ),
    ∀ w ∈ ball (φ z.1) r, ∀ t ∈ Ioo (0 : ℝ) t₀, (u (φ.symm (w + t • vE)) - u (φ.symm w)) / t ≤ M_bd}

lemma clarkeDirectionalDeriv_def (u : M → ℝ) :
    clarkeDirectionalDeriv I u = fun z : TangentBundle I M ↦
      let φ := extChartAt I z.1
      let vE : E := (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt ℝ z.1 z.2
      sInf {M_bd : ℝ | ∃ r > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ w ∈ ball (φ z.1) r, ∀ t ∈ Ioo (0 : ℝ) t₀,
        (u (φ.symm (w + t • vE)) - u (φ.symm w)) / t ≤ M_bd} := by rfl

@[simp, grind =]
lemma clarkeDirectionalDeriv_apply (u : M → ℝ) (z : TangentBundle I M) :
    clarkeDirectionalDeriv I u z =
      let φ := extChartAt I z.1
      let vE : E := (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt ℝ z.1 z.2
      sInf {M_bd : ℝ | ∃ r > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ w ∈ ball (φ z.1) r, ∀ t ∈ Ioo (0 : ℝ) t₀,
        (u (φ.symm (w + t • vE)) - u (φ.symm w)) / t ≤ M_bd} := by rfl

/-- Clarke's generalized directional derivative vanishes at every zero tangent vector. -/
theorem clarkeDirectionalDeriv_zero_vel (u : M → ℝ) (x : M) :
    clarkeDirectionalDeriv I u (TotalSpace.mk' E x (0 : TangentSpace I x)) = 0 := by
  rw [clarkeDirectionalDeriv_apply]
  let S : Set ℝ := {M_bd : ℝ | ∃ r > (0 : ℝ), ∃ t₀ > (0 : ℝ),
    ∀ w ∈ ball (extChartAt I x x) r, ∀ t ∈ Ioo (0 : ℝ) t₀,
      (u ((extChartAt I x).symm (w + t •
          (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
            (0 : TangentSpace I x))) - u ((extChartAt I x).symm w)) / t ≤ M_bd}
  have hset : S = Ici 0 := by
    ext M_bd
    simp only [S, map_zero, smul_zero, add_zero, sub_self, zero_div, mem_ofPred_eq, mem_Ici]
    exact ⟨fun ⟨_, hr, t₀, ht₀, h⟩ ↦
        h _ (mem_ball_self hr) (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩,
      fun h ↦ ⟨1, one_pos, 1, one_pos, fun _ _ _ _ ↦ h⟩⟩
  change sInf S = 0; rw [hset]; exact csInf_Ici

end ClarkeDefs

section ClarkeHelpers

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

private lemma tendsto_extChartAt_symm_self (I : ModelWithCorners ℝ E H_mod) (x₀ : M) :
    Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x₀)) (𝓝 x₀) := by
  simpa [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using
    (continuousAt_extChartAt_symm (I := I) x₀).tendsto

private lemma tendsto_mk_symmL_extChartAt_symm [IsManifold I ∞ M] (z : TangentBundle I M) :
    let φ := extChartAt I z.1
    let vE := (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt ℝ z.1 z.2
    Tendsto (fun y ↦ (TotalSpace.mk' E (φ.symm y)
      ((trivializationAt E (TangentSpace I) z.1).symmL ℝ (φ.symm y) vE) : TangentBundle I M))
      (𝓝 (φ z.1)) (𝓝 z) := by
  let φ := extChartAt I z.1; let T := trivializationAt E (TangentSpace I) z.1
  let vE := T.continuousLinearMapAt ℝ z.1 z.2
  have hz_base : z.1 ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  have hT_lim := (T.continuousOn_symm.continuousAt (x := (z.1, vE))
    ((T.open_baseSet.prod isOpen_univ).mem_nhds ⟨hz_base, mem_univ vE⟩)).tendsto.comp
      ((tendsto_extChartAt_symm_self I z.1).prodMk_nhds (tendsto_const_nhds (x := vE)))
  have hT_z : (TotalSpace.mk' E z.1 (T.symm z.1 vE) : TangentBundle I M) = z := by
    rw [← T.symmL_apply (R := ℝ) hz_base vE]
    exact TotalSpace.ext rfl (heq_of_eq (T.symmL_continuousLinearMapAt (R := ℝ) hz_base z.2))
  rw [hT_z] at hT_lim
  exact hT_lim.congr' <| (tendsto_extChartAt_symm_self I z.1).eventually
    (T.open_baseSet.mem_nhds hz_base) |>.mono fun y hy ↦
    congrArg (TotalSpace.mk' E (φ.symm y)) (T.symmL_apply (R := ℝ) hy vE).symm

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]

private lemma mfderiv_extChartAt_symm_eq_symmL {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (hx : (extChartAt I x₀).symm y ∈ (chartAt H_mod x₀).source)
    (vE : E) : mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (vE : TangentSpace 𝓘(ℝ, E) y) =
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm y) vE := by
  let φ := extChartAt I x₀; let T := trivializationAt E (TangentSpace I) x₀; let x := φ.symm y
  have hinv : φ ∘ φ.symm =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hy) fun w hw ↦ φ.right_inv hw
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm y :=
    ((contMDiffWithinAt_extChartAt_symm_target x₀ hy).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv I 𝓘(ℝ, E) φ x ∘L mfderiv 𝓘(ℝ, E) I φ.symm y = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp y (mdifferentiableAt_extChartAt (I := I) hx) hsymm_md,
      hinv.mfderiv_eq, (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (x := y)).mfderiv]; rfl
  let vTy : TangentSpace 𝓘(ℝ, E) y := vE; have happ := congrArg (fun L ↦ L vTy) h1
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
  rw [show φ = extChartAt I x₀ from rfl, ← TangentBundle.continuousLinearMapAt_trivializationAt hx]
    at happ
  calc mfderiv 𝓘(ℝ, E) I φ.symm y vTy
      = T.symmL ℝ x (T.continuousLinearMapAt ℝ x (mfderiv 𝓘(ℝ, E) I φ.symm y vTy)) :=
        (T.symmL_continuousLinearMapAt (show x ∈ T.baseSet from hx) _).symm
    _ = T.symmL ℝ x vE := congrArg (T.symmL ℝ x) happ

private lemma curveVelocityLift_extChartAt_symm_line {x₀ : M} {w vE : E} {δ s : ℝ}
    (htgt : ball (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target)
    (hsrc : (extChartAt I x₀).symm '' ball (extChartAt I x₀ x₀) δ ⊆ (chartAt H_mod x₀).source)
    (hy : w + s • vE ∈ ball (extChartAt I x₀ x₀) δ) :
    curveVelocityLift I (fun r ↦ (extChartAt I x₀).symm (w + r • vE)) s =
      TotalSpace.mk' E ((extChartAt I x₀).symm (w + s • vE))
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ
          ((extChartAt I x₀).symm (w + s • vE)) vE) := by
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (w + s • vE) :=
    ((contMDiffWithinAt_extChartAt_symm_target x₀ (htgt hy)).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (htgt hy))).mdifferentiableAt one_ne_zero
  have hline : HasDerivAt (fun r : ℝ ↦ w + r • vE) vE s :=
    (((hasDerivAt_id' s).smul_const vE).const_add w).congr_deriv (one_smul ℝ _)
  have hvel := (hsymm_md.curveVelocity_comp_mfderiv hline).trans
    (mfderiv_extChartAt_symm_eq_symmL (htgt hy) (hsrc ⟨w + s • vE, hy, rfl⟩) vE)
  rw [curveVelocityLift_apply]; exact TotalSpace.ext rfl (heq_of_eq hvel)

end ClarkeHelpers

section ClarkeProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma clarkeDirectionalDeriv_props_of_lipschitz
    {u : M → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (z : TangentBundle I M) :
    let φ := extChartAt I z.1
    let vE := (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt ℝ z.1 z.2
    let S : Set ℝ := {M_bd : ℝ | ∃ r > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ w ∈ ball (φ z.1) r,
      ∀ t ∈ Ioo (0 : ℝ) t₀, (u (φ.symm (w + t • vE)) - u (φ.symm w)) / t ≤ M_bd}
    S.Nonempty ∧ BddBelow S ∧ |clarkeDirectionalDeriv I u z| ≤ (K : ℝ) * ‖z.2‖ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  intro φ vE S
  have hε_bound : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ w ∈ ball (φ z.1) r,
      ∀ t ∈ Ioo (0 : ℝ) t₀,
        |(u (φ.symm (w + t • vE)) - u (φ.symm w)) / t| ≤ (K : ℝ) * (‖z.2‖ + ε) :=
    fun ε hε ↦ by
      have hnorm := (TauCeti.continuous_norm_bundle E
        (fun x : M ↦ TangentSpace I x)).continuousAt.tendsto.comp
          (tendsto_mk_symmL_extChartAt_symm z)
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.1 <|
        inter_mem (extChartAt_target_mem_nhds (I := I) z.1)
          (inter_mem ((tendsto_extChartAt_symm_self I z.1).eventually
              (chart_source_mem_nhds H_mod z.1))
            (hnorm.eventually (gt_mem_nhds (show ‖z.2‖ < ‖z.2‖ + ε by linarith))))
      refine ⟨δ / 2, half_pos hδ, (δ / 2) / (‖vE‖ + 1), by positivity, fun w hw t ht ↦ ?_⟩
      have hseg : ∀ y ∈ segment ℝ w (w + t • vE), y ∈ ball (φ z.1) δ := fun y hy ↦ by
        rw [segment_eq_image'] at hy; obtain ⟨s, hs, rfl⟩ := hy
        dsimp only; rw [add_sub_cancel_left, ← mul_smul]
        exact mem_ball_add_smul hw ht.2 (mul_nonneg hs.1 ht.1.le)
          (mul_le_of_le_one_left ht.1.le hs.2)
      have hedist := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
        (I := I) (f := φ.symm) (a := w) (b := w + t • vE) (C := (‖z.2‖ + ε) * t)
        (fun y hy ↦ (contMDiffWithinAt_extChartAt_symm_target z.1
          (hδ_ball y (hseg y hy)).1).contMDiffAt
          ((isOpen_extChartAt_target z.1).mem_nhds (hδ_ball y (hseg y hy)).1))
        fun y hy ↦ by
          have hhy := hδ_ball y (hseg y hy); let vTy : TangentSpace 𝓘(ℝ, E) y := vE
          rw [show (w + t • vE) - w = t • vTy from add_sub_cancel_left w (t • vE), map_smul,
            mfderiv_extChartAt_symm_eq_symmL hhy.1 hhy.2.1 vE, norm_smul,
            Real.norm_of_nonneg ht.1.le, mul_comm]
          exact mul_le_mul_of_nonneg_right hhy.2.2.le ht.1.le
      have hdist : dist (φ.symm (w + t • vE)) (φ.symm w) ≤ (‖z.2‖ + ε) * t := by
        rw [dist_comm, dist_edist]
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) ht.1.le) hedist
      have hu_diff : |u (φ.symm (w + t • vE)) - u (φ.symm w)| ≤ (K : ℝ) * (‖z.2‖ + ε) * t := by
        rw [← Real.dist_eq, mul_assoc]
        exact (hu.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
      rw [abs_div, abs_of_pos ht.1]
      exact (div_le_div_of_nonneg_right hu_diff ht.1.le).trans_eq (mul_div_cancel_right₀ _ ht.1.ne')
  have hS_low : ∀ ε > (0 : ℝ), ∀ M_bd ∈ S, -((K : ℝ) * (‖z.2‖ + ε)) ≤ M_bd :=
    fun ε hε M_bd ⟨r', hr', t₀', ht₀', hM⟩ ↦ by
      obtain ⟨r₁, hr₁, t₁, ht₁, hbd⟩ := hε_bound ε hε; let t := min (t₁ / 2) (t₀' / 2)
      have ht_pos : 0 < t := lt_min (half_pos ht₁) (half_pos ht₀')
      have h1 := hbd (φ z.1) (mem_ball_self hr₁) t
        ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self ht₁)⟩
      have h2 := hM (φ z.1) (mem_ball_self hr') t
        ⟨ht_pos, (min_le_right _ _).trans_lt (half_lt_self ht₀')⟩
      linarith [(abs_le.mp h1).1]
  obtain ⟨r₁, hr₁, t₁, ht₁, hbd₁⟩ := hε_bound 1 one_pos
  have hne : S.Nonempty :=
    ⟨_, r₁, hr₁, t₁, ht₁, fun w hw t ht ↦ (le_abs_self _).trans (hbd₁ w hw t ht)⟩
  have hK_eps : ∀ ε > (0 : ℝ), (K : ℝ) * (ε / ((K : ℝ) + 1)) ≤ ε := fun ε _ ↦
    (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ (K : ℝ) + 1) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨hne, ⟨-((K : ℝ) * (‖z.2‖ + 1)), hS_low 1 one_pos⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · refine le_csInf hne fun M_bd hM ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [hS_low (ε / (K + 1)) (by positivity) M_bd hM, hK_eps ε hε]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r', hr', t', ht', hbd'⟩ := hε_bound (ε / (K + 1)) (by positivity)
    have hcs : clarkeDirectionalDeriv I u z ≤ (K : ℝ) * (‖z.2‖ + ε / ((K : ℝ) + 1)) := by
      rw [clarkeDirectionalDeriv_apply]
      exact csInf_le ⟨-((K : ℝ) * (‖z.2‖ + 1)), hS_low 1 one_pos⟩
        ⟨r', hr', t', ht', fun w hw t ht ↦ (le_abs_self _).trans (hbd' w hw t ht)⟩
    linarith [hK_eps ε hε]

/-- If `clarkeDirectionalDeriv I u z < α` for a globally `K`-Lipschitz function `u : M → ℝ`, then
locally in the chart at `z.1` the forward difference quotients along `z.2` are uniformly bounded
above by some `M_bd < α`. -/
theorem exists_clarkeDirectionalDeriv_slope_bound_lt
    {u : M → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) {z : TangentBundle I M} {α : ℝ}
    (hα : clarkeDirectionalDeriv I u z < α) :
    ∃ (M_bd r t₀ : ℝ), 0 < r ∧ 0 < t₀ ∧ M_bd < α ∧
      ∀ w ∈ ball (extChartAt I z.1 z.1) r, ∀ t ∈ Ioo (0 : ℝ) t₀,
        (u ((extChartAt I z.1).symm (w + t •
            (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt ℝ z.1 z.2)) -
          u ((extChartAt I z.1).symm w)) / t ≤ M_bd := by
  obtain ⟨M_bd, ⟨r, hr, t₀, ht₀, hM⟩, hlt⟩ := exists_lt_of_csInf_lt
    (clarkeDirectionalDeriv_props_of_lipschitz hu z).1
    (show sInf _ < α by rw [← clarkeDirectionalDeriv_apply]; exact hα)
  exact ⟨M_bd, r, t₀, hr, ht₀, hlt, hM⟩

/-- For any globally `K`-Lipschitz function `u : M → ℝ`,
`clarkeDirectionalDeriv I u z` satisfies `|clarkeDirectionalDeriv I u z| ≤ K * ‖z.2‖`. -/
theorem clarkeDirectionalDeriv_le_mul_norm
    {u : M → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (z : TangentBundle I M) :
    |clarkeDirectionalDeriv I u z| ≤ (K : ℝ) * ‖z.2‖ :=
  (clarkeDirectionalDeriv_props_of_lipschitz hu z).2.2

/-- At any differentiability point `z.1` of a globally Lipschitz function `u`, the ordinary
directional derivative `p z.2` is bounded above by `clarkeDirectionalDeriv I u z`. -/
theorem le_clarkeDirectionalDeriv_of_hasMFDerivAt
    {u : M → ℝ} {K : ℝ≥0} (hu_lip : LipschitzWith K u)
    {z : TangentBundle I M} {p : TangentSpace I z.1 →L[ℝ] ℝ} (hp : HasMFDerivAt I 𝓘(ℝ) u z.1 p) :
    p z.2 ≤ clarkeDirectionalDeriv I u z := by
  rw [clarkeDirectionalDeriv_apply]
  refine le_csInf (clarkeDirectionalDeriv_props_of_lipschitz hu_lip z).1 ?_
  rintro M_bd ⟨r, hr, t₀, ht₀, hM⟩
  let φ := extChartAt I z.1; let T := trivializationAt E (TangentSpace I) z.1
  let vE := T.continuousLinearMapAt ℝ z.1 z.2; let γ : ℝ → M := fun t ↦ φ.symm (φ z.1 + t • vE)
  have hγ0 : γ 0 = z.1 := by simp [γ, φ.left_inv (mem_extChartAt_source z.1)]
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ z.1 + (0 : ℝ) • vE) := by
    rw [zero_smul, add_zero]
    exact ((contMDiffWithinAt_extChartAt_symm_target z.1 (mem_extChartAt_target z.1)).contMDiffAt
      (extChartAt_target_mem_nhds z.1)).mdifferentiableAt one_ne_zero
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ φ z.1 + t • vE) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight vE) :=
    ((((hasDerivAt_id' (0 : ℝ)).smul_const vE).const_add (φ z.1)).congr_deriv
      (one_smul ℝ _)).hasFDerivAt.hasMFDerivAt
  let w : TangentSpace I (γ 0) := mfderiv 𝓘(ℝ, E) I φ.symm (φ z.1 + (0 : ℝ) • vE) vE
  have hγ_md : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
    refine (hsymm_md.hasMFDerivAt.comp (0 : ℝ) hline).congr_mfderiv ?_
    ext; change mfderiv 𝓘(ℝ, E) I φ.symm (φ z.1 + (0 : ℝ) • vE) ((1 : ℝ →L[ℝ] ℝ) 1 • vE) =
      (1 : ℝ →L[ℝ] ℝ) 1 • w; simp [w]
  have hw_heq : HEq w z.2 := by
    have hsub : φ.symm (φ z.1) ∈ (chartAt H_mod z.1).source := by
      rw [φ.left_inv (mem_extChartAt_source z.1)]; exact mem_chart_source H_mod z.1
    dsimp only [w]; rw [zero_smul, add_zero, mfderiv_extChartAt_symm_eq_symmL
      (mem_extChartAt_target z.1) hsub vE, φ.left_inv (mem_extChartAt_source z.1),
      T.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' z.1) z.2]
    exact HEq.rfl
  have hmv_eq : mvfderiv I u (γ 0) w = p z.2 := by
    have h_aux : ∀ (x : M) (hx : x = z.1) (w' : TangentSpace I x),
        HEq w' z.2 → MDifferentiableAt I 𝓘(ℝ) u x → mvfderiv I u x w' = p z.2 := by
      rintro x rfl w' hw' _; cases eq_of_heq hw'
      rw [mvfderiv_apply_eq_mfderiv_apply, hp.mfderiv]; rfl
    exact h_aux (γ 0) hγ0 w hw_heq (hγ0 ▸ hp.mdifferentiableAt)
  have hslope : HasDerivAt (u ∘ γ) (p z.2) 0 :=
    (TauCeti.Manifold.hasDerivAt_comp_curve (hγ0 ▸ hp.mdifferentiableAt) hγ_md).congr_deriv hmv_eq
  exact le_of_tendsto hslope.tendsto_slope_zero_right <|
    Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀) fun t ht ↦ by
      simp only [Function.comp_apply, zero_add, smul_eq_mul, inv_mul_eq_div, hγ0]
      have h_eq : (u (γ t) - u z.1) / t =
          (u (φ.symm (φ z.1 + t • vE)) - u (φ.symm (φ z.1))) / t := by
        dsimp only [γ]; rw [φ.left_inv (mem_extChartAt_source z.1)]
      exact h_eq ▸ hM (φ z.1) (mem_ball_self hr) t ht

/-- Every critical stationary viscosity subsolution `u` satisfies
`clarkeDirectionalDeriv I u z ≤ fenchelLagrangianBundle I H z + criticalValue I H`. -/
theorem clarkeDirectionalDeriv_le_fenchelLagrangian_add [FiniteDimensional ℝ E] [CompactSpace M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u)
    (z : TangentBundle I M) :
    clarkeDirectionalDeriv I u z ≤ fenchelLagrangianBundle I H z + criticalValue I H := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨hL_cont, -, -⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  have hbdd := (clarkeDirectionalDeriv_props_of_lipschitz
    (lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup hu) z).2.1
  let φ := extChartAt I z.1; let T := trivializationAt E (TangentSpace I) z.1
  let vE := T.continuousLinearMapAt ℝ z.1 z.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, hr₁, C₁, htgt₁, hLip_symm⟩ := exists_lipschitzOnWith_extChartAt_symm (I := I) z.1
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    inter_mem (Metric.ball_mem_nhds (φ z.1) hr₁)
      (inter_mem ((tendsto_extChartAt_symm_self I z.1).eventually (chart_source_mem_nhds H_mod z.1))
        ((hL_cont.continuousAt.tendsto.comp (tendsto_mk_symmL_extChartAt_symm z)).eventually
          (gt_mem_nhds (show fenchelLagrangianBundle I H z < fenchelLagrangianBundle I H z + ε by
            linarith))))
  have htgt_δ : ball (φ z.1) δ ⊆ φ.target :=
    fun y hy ↦ htgt₁ (ball_subset_closedBall (hδ_ball y hy).1)
  have hsrc_δ : φ.symm '' ball (φ z.1) δ ⊆ (chartAt H_mod z.1).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (hδ_ball y hy).2.1
  have hLip_δ : LipschitzOnWith C₁ φ.symm (ball (φ z.1) δ) :=
    hLip_symm.mono fun y hy ↦ ball_subset_closedBall (hδ_ball y hy).1
  have hcs :
      clarkeDirectionalDeriv I u z ≤ fenchelLagrangianBundle I H z + ε + criticalValue I H := by
    rw [clarkeDirectionalDeriv_apply]
    refine csInf_le hbdd
      ⟨δ / 2, half_pos hδ, (δ / 2) / (‖vE‖ + 1), by positivity, fun w hw t ht ↦ ?_⟩
    let γ : ℝ → M := fun s ↦ φ.symm (w + s • vE)
    have hsub : ∀ s ∈ Icc (0 : ℝ) t, w + s • vE ∈ ball (φ z.1) δ :=
      fun s hs ↦ mem_ball_add_smul hw ht.2 hs.1 hs.2
    have hLip_γ : LipschitzOnWith (C₁ * ‖vE‖₊) γ (Icc 0 t) :=
      hLip_δ.comp (LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          ← Real.dist_eq, coe_nnNorm, mul_comm]).lipschitzOnWith fun s hs ↦ hsub s hs
    have hdom :=
      (hu.isDominationSubsolution hH_cont hH_conv hH_sup).sub_le_curveAction_add_of_lipschitzOnWith
        hL_cont ht.1.le hLip_γ
    have hact_le : curveAction I (fenchelLagrangianBundle I H) γ 0 t ≤
        (fenchelLagrangianBundle I H z + ε) * t := by
      rw [curveAction_apply]
      have hm := intervalIntegral.integral_mono_on ht.1.le
        (isActionAdmissibleOn_of_lipschitzOnWith hL_cont ht.1.le hLip_γ).2
        intervalIntegrable_const fun s hs ↦ by
          rw [curveVelocityLift_extChartAt_symm_line htgt_δ hsrc_δ (hsub s hs)]
          exact (hδ_ball _ (hsub s hs)).2.2.le
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      exact hm.trans_eq (mul_comm _ _)
    have hdiff :
        u (γ t) - u (γ 0) ≤ (fenchelLagrangianBundle I H z + ε + criticalValue I H) * t := by
      linarith
    dsimp only [γ] at hdiff; simp only [zero_smul, add_zero] at hdiff
    exact (div_le_iff₀ ht.1).2 hdiff
  linarith

/-- For any globally Lipschitz function `u : M → ℝ`, `clarkeDirectionalDeriv I u` is upper
semicontinuous on `TangentBundle I M`. -/
theorem upperSemicontinuous_clarkeDirectionalDeriv
    {u : M → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    UpperSemicontinuous (clarkeDirectionalDeriv I u) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]; intro α; rw [isOpen_iff_mem_nhds]
  rintro z₀ (hz₀_lt : clarkeDirectionalDeriv I u z₀ < α)
  let x₀ := z₀.1; let φ₀ := extChartAt I x₀; let T₀ := trivializationAt E (TangentSpace I) x₀
  let v₀E : E := T₀.continuousLinearMapAt ℝ x₀ z₀.2
  let δ₁ : ℝ := (α - clarkeDirectionalDeriv I u z₀) / 3
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
  obtain ⟨M_bd, r₀, t₀, hr₀, ht₀, hM_lt, hM_bd⟩ :=
    exists_clarkeDirectionalDeriv_slope_bound_lt hu
      (by linarith : clarkeDirectionalDeriv I u z₀ < clarkeDirectionalDeriv I u z₀ + δ₁)
  obtain ⟨r_symm, hr_symm, C_symm, -, hLip₀⟩ := exists_lipschitzOnWith_extChartAt_symm (I := I) x₀
  let r_use : ℝ := min r₀ (r_symm / 2); have hr_use : 0 < r_use := lt_min hr₀ (half_pos hr_symm)
  have hT₀_cont : ContinuousAt (fun z : TangentBundle I M ↦ (T₀ z).2) z₀ :=
    continuousAt_snd.comp (T₀.continuousOn.continuousAt (T₀.open_source.mem_nhds (by
      rw [T₀.source_eq]; exact FiberBundle.mem_baseSet_trivializationAt' x₀)))
  have h_vel_close :
      {z : TangentBundle I M | (K : ℝ) * C_symm * ‖(T₀ z).2 - v₀E‖ < δ₁ / 2} ∈ 𝓝 z₀ := by
    have hv₀_eq : (T₀ z₀).2 = v₀E := (T₀.continuousLinearMapAt_apply_of_mem ℝ
      (FiberBundle.mem_baseSet_trivializationAt' x₀) z₀.2).symm
    refine (continuousAt_const.mul (hT₀_cont.sub continuousAt_const).norm).eventually
      (gt_mem_nhds ?_)
    change (K : ℝ) * C_symm * ‖(T₀ z₀).2 - v₀E‖ < δ₁ / 2
    rw [hv₀_eq, sub_self, norm_zero, mul_zero]; exact half_pos hδ₁
  filter_upwards
    [(FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) x₀),
     ((continuousAt_extChartAt (I := I) x₀).comp
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hr_use)), h_vel_close] with z hz_src hz_ball hz_vel
  let x := z.1; let φ₁ := extChartAt I x; let T₁ := trivializationAt E (TangentSpace I) x
  let v₁E : E := T₁.continuousLinearMapAt ℝ x z.2
  have hx_ch₀ : x ∈ (chartAt H_mod x₀).source := by simpa [φ₀, extChartAt_source] using hz_src
  rw [(T₀.continuousLinearMapAt_apply_of_mem ℝ (show x ∈ T₀.baseSet from hx_ch₀) z.2).symm]
    at hz_vel
  let ψ : E → E := φ₀ ∘ φ₁.symm
  have hsymm_c1 : ContMDiffAt 𝓘(ℝ, E) I 1 φ₁.symm (φ₁ x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (n := 1) x).contMDiffAt
      (extChartAt_target_mem_nhds (I := I) x)
  have hφ₀_c1 : ContMDiffAt I 𝓘(ℝ, E) 1 φ₀ (φ₁.symm (φ₁ x)) := by
    rw [φ₁.left_inv (mem_extChartAt_source x)]
    exact (contMDiffOn_extChartAt (I := I) (x := x₀) (n := 1)).contMDiffAt
      ((chartAt H_mod x₀).open_source.mem_nhds hx_ch₀)
  have hψ_c1 : ContDiffAt ℝ 1 ψ (φ₁ x) := (hφ₀_c1.comp (φ₁ x) hsymm_c1).contDiffAt
  have hψ_deriv : fderiv ℝ ψ (φ₁ x) v₁E = T₀.continuousLinearMapAt ℝ x z.2 := by
    let v₁T : TangentSpace 𝓘(ℝ, E) (φ₁ x) := v₁E
    have h1 : mfderiv 𝓘(ℝ, E) I φ₁.symm (φ₁ x) v₁T = z.2 := by
      have hx_ch : φ₁.symm (φ₁ x) ∈ (chartAt H_mod x).source := by
        rw [φ₁.left_inv (mem_extChartAt_source x)]; exact mem_chart_source H_mod x
      rw [mfderiv_extChartAt_symm_eq_symmL (mem_extChartAt_target x) hx_ch v₁E,
        φ₁.left_inv (mem_extChartAt_source x)]
      exact T₁.symmL_continuousLinearMapAt (R := ℝ)
        (FiberBundle.mem_baseSet_trivializationAt' x) z.2
    have hmf := mfderiv_comp (φ₁ x) (mdifferentiableAt_extChartAt (I := I) (x := x₀)
      (by rwa [φ₁.left_inv (mem_extChartAt_source x)])) (hsymm_c1.mdifferentiableAt one_ne_zero)
    change fderiv ℝ ψ (φ₁ x) v₁E = _
    rw [← show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ₁ x) v₁T = fderiv ℝ ψ (φ₁ x) v₁E from by
        rw [mfderiv_eq_fderiv]; rfl,
      show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ₁ x) =
        mfderiv I 𝓘(ℝ, E) φ₀ (φ₁.symm (φ₁ x)) ∘L mfderiv 𝓘(ℝ, E) I φ₁.symm (φ₁ x) from hmf,
      ContinuousLinearMap.comp_apply, h1, φ₁.left_inv (mem_extChartAt_source x),
      ← TangentBundle.continuousLinearMapAt_trivializationAt hx_ch₀]; rfl
  let η : ℝ := (δ₁ / 2) / ((K : ℝ) * C_symm * (‖v₁E‖ + 1) + 1); have hη : 0 < η := by positivity
  have hψ_at : ψ (φ₁ x) ∈ ball (φ₀ x₀) r_use := by
    change φ₀ (φ₁.symm (φ₁ x)) ∈ ball (φ₀ x₀) r_use
    rw [φ₁.left_inv (mem_extChartAt_source x)]
    exact ball_subset_ball (half_le_self hr_use.le) hz_ball
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    inter_mem (extChartAt_target_mem_nhds (I := I) x)
      (inter_mem ((tendsto_extChartAt_symm_self I x).eventually
          ((isOpen_extChartAt_source x₀).mem_nhds hz_src))
        (inter_mem (hψ_c1.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hψ_at))
          (inter_mem ((hψ_c1.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero)
            (((hψ_c1.continuousAt_fderiv one_ne_zero).tendsto.eventually
              (Metric.closedBall_mem_nhds _ hη)).mono fun y hy ↦ by
                simpa [dist_eq_norm] using hy))))
  let r₁ : ℝ := r₂ / 2
  let t₁ : ℝ := min t₀ (min (r₁ / (‖v₁E‖ + 1)) ((r_symm / 2) / (‖v₀E‖ + 1)))
  have hcs : clarkeDirectionalDeriv I u z ≤ M_bd + δ₁ := by
    rw [clarkeDirectionalDeriv_apply]
    refine csInf_le (clarkeDirectionalDeriv_props_of_lipschitz hu z).2.1
      ⟨r₁, half_pos hr₂, t₁, by positivity, fun y hy t ht ↦ ?_⟩
    let w := ψ y; let w' := ψ (y + t • v₁E)
    have hseg : ∀ s ∈ segment ℝ y (y + t • v₁E), s ∈ ball (φ₁ x) r₂ := fun s hs ↦ by
      rw [segment_eq_image'] at hs; obtain ⟨τ, hτ, rfl⟩ := hs
      dsimp only; rw [add_sub_cancel_left, ← mul_smul]
      exact mem_ball_add_smul hy (ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (mul_nonneg hτ.1 ht.1.le) (mul_le_of_le_one_left ht.1.le hτ.2)
    have hy2 := hr₂_ball y (ball_subset_ball (half_le_self hr₂.le) hy)
    have hyt2 := hr₂_ball (y + t • v₁E) (hseg _ (right_mem_segment _ _ _))
    have hmvt : ‖(w' - w) - t • fderiv ℝ ψ (φ₁ x) v₁E‖ ≤ η * ‖v₁E‖ * t := by
      have hm := (convex_ball (φ₁ x) r₂).norm_image_sub_le_of_norm_fderiv_le
        (fun s hs ↦ (hr₂_ball s hs).2.2.2.1.sub (fderiv ℝ ψ (φ₁ x)).differentiableAt)
        (fun s hs ↦ by
          rw [fderiv_sub (hr₂_ball s hs).2.2.2.1 (fderiv ℝ ψ (φ₁ x)).differentiableAt,
            ContinuousLinearMap.fderiv]; exact (hr₂_ball s hs).2.2.2.2)
        (ball_subset_ball (half_le_self hr₂.le) hy) (hseg _ (right_mem_segment _ _ _))
      have hgeq : (ψ - ⇑(fderiv ℝ ψ (φ₁ x))) (y + t • v₁E) - (ψ - ⇑(fderiv ℝ ψ (φ₁ x))) y =
          (w' - w) - t • fderiv ℝ ψ (φ₁ x) v₁E := by
        dsimp only [Pi.sub_apply, w, w']; simp [map_add, map_smul]; abel
      rw [hgeq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hm; linarith
    have hdist_w : dist w' (w + t • v₀E) ≤
        (η * ‖v₁E‖ + ‖T₀.continuousLinearMapAt ℝ x z.2 - v₀E‖) * t := by
      rw [dist_eq_norm, show w' - (w + t • v₀E) =
        ((w' - w) - t • fderiv ℝ ψ (φ₁ x) v₁E) + t • (fderiv ℝ ψ (φ₁ x) v₁E - v₀E) by
          rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      have h2 :
          ‖t • (fderiv ℝ ψ (φ₁ x) v₁E - v₀E)‖ = t * ‖T₀.continuousLinearMapAt ℝ x z.2 - v₀E‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, hψ_deriv]
      linarith
    have hu_err : u (φ₁.symm (y + t • v₁E)) - u (φ₀.symm (w + t • v₀E)) ≤ δ₁ * t := by
      have hw'_cb : w' ∈ closedBall (φ₀ x₀) r_symm := ball_subset_closedBall
        (ball_subset_ball ((min_le_right _ _).trans (half_le_self hr_symm.le)) hyt2.2.2.1)
      have hwt_cb : w + t • v₀E ∈ closedBall (φ₀ x₀) r_symm := ball_subset_closedBall <|
        mem_ball_add_smul (ball_subset_ball (min_le_right _ _) hy2.2.2.1)
          (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ht.1.le le_rfl
      have hlip_d := (hu.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((hLip₀.dist_le_mul w' hw'_cb (w + t • v₀E) hwt_cb).trans
          (mul_le_mul_of_nonneg_left hdist_w C_symm.coe_nonneg)) K.coe_nonneg)
      rw [show φ₁.symm (y + t • v₁E) = φ₀.symm w' from (φ₀.left_inv hyt2.2.1).symm]
      have hden : (K : ℝ) * C_symm * ‖v₁E‖ ≤ (K : ℝ) * C_symm * (‖v₁E‖ + 1) + 1 := by
        nlinarith [mul_nonneg K.coe_nonneg C_symm.coe_nonneg]
      have hKη : (K : ℝ) * C_symm * η * ‖v₁E‖ ≤ δ₁ / 2 := by
        rw [show (K : ℝ) * C_symm * η * ‖v₁E‖ = (δ₁ / 2) * (((K : ℝ) * C_symm * ‖v₁E‖) /
            ((K : ℝ) * C_symm * (‖v₁E‖ + 1) + 1)) by dsimp only [η]; ring]
        exact (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hden (by positivity))
          (by positivity)).trans_eq (mul_one _)
      have h_eq :
          (K : ℝ) * (C_symm * ((η * ‖v₁E‖ + ‖T₀.continuousLinearMapAt ℝ x z.2 - v₀E‖) * t)) =
          ((K : ℝ) * C_symm * η * ‖v₁E‖ + (K : ℝ) * C_symm *
            ‖T₀.continuousLinearMapAt ℝ x z.2 - v₀E‖) * t := by ring
      have h_sub := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le hlip_d)
      rw [h_eq] at h_sub; exact h_sub.trans (mul_le_mul_of_nonneg_right (by linarith) ht.1.le)
    have hdiv_w : u (φ₀.symm (w + t • v₀E)) - u (φ₀.symm w) ≤ M_bd * t :=
      (div_le_iff₀ ht.1).1 (hM_bd w (ball_subset_ball (min_le_left _ _) hy2.2.2.1) t
        ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    rw [show φ₁.symm y = φ₀.symm w from (φ₀.left_inv hy2.2.1).symm]
    exact (div_le_iff₀ ht.1).2 (by linarith)
  change clarkeDirectionalDeriv I u z < α; dsimp only [δ₁] at hcs hM_lt; linarith

end ClarkeProperties

end Dynamics

end
