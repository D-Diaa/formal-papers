module

public import PaperLib.Analysis.EllipticPDE.DirichletHaar
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# `C^{1,1}` Boundary Flattening and Change of Variables for `W^{2,p}`

This module provides nonlinear `C^{1,1}` boundary-flattening charts, the `W^{2,p}` nonlinear change
of variables theorem, and the transformation of non-divergence elliptic operators under a chart:

* `TauCeti.PDE.DirichletW2p.C11Chart` and `TauCeti.PDE.DirichletW2p.exists_c11Chart`: shrunk
  precompact `C^{1,1}` boundary-flattening charts with explicit derivative, Jacobian, and
  Lipschitz-derivative bounds.
* `TauCeti.PDE.DirichletW2p.exists_wkp2_comp_c11`: `C^{1,1}` nonlinear change of variables in
  `W^{2,p}` (`1 < p < ∞`), including the weak Hessian chain rule and `W^{2,p}` norm control.
* `TauCeti.PDE.DirichletW2p.pushedMatrix`, `TauCeti.PDE.DirichletW2p.pushedDrift`, and
  `TauCeti.PDE.DirichletW2p.strongNonDivergenceOp_c11_comp_ae`: transformation of non-divergence
  elliptic operators under a `C^{1,1}` boundary-flattening chart, preserving continuity, uniform
  ellipticity, and bounded measurable lower-order coefficients.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE.DirichletW2p

/-! ### Shrunk precompact `C^{1,1}` boundary charts -/

section C11Charts

/-- A precompact `C^{1,1}` boundary-flattening chart around `x₀ ∈ frontier Ω` with explicit
uniform bounds on derivatives, Jacobian determinants, and Lipschitz constants of `fderiv`. -/
structure C11Chart {n : ℕ} (hn : 0 < n) (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) where
  /-- Open neighborhood of `x₀` in domain coordinates. -/
  U : Opens (EuclideanSpace ℝ (Fin n))
  /-- Flattened open neighborhood of `Φ x₀` in half-space coordinates. -/
  V : Opens (EuclideanSpace ℝ (Fin n))
  /-- Boundary-flattening `C^{1,1}` diffeomorphism `U → V`. -/
  Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Inverse `C^{1,1}` diffeomorphism `V → U`. -/
  Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Uniform upper bound on `‖DΦ‖` and `‖DΨ‖`. -/
  L : ℝ
  /-- Uniform positive lower bound on `|det DΦ|` and `|det DΨ|`. -/
  c : ℝ
  /-- Uniform Lipschitz constant for `fderiv Φ` on `U` and `fderiv Ψ` on `V`. -/
  K : ℝ≥0
  /-- `x₀` lies in the chart domain `U`. -/
  mem_U : x₀ ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
  /-- `U` is bounded (precompact). -/
  isBounded_U : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))
  /-- `V` is bounded (precompact). -/
  isBounded_V : Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin n)))
  /-- `Φ` maps `U` into `V`. -/
  mapsTo_Φ : MapsTo Φ U V
  /-- `Ψ` maps `V` into `U`. -/
  mapsTo_Ψ : MapsTo Ψ V U
  /-- `Ψ ∘ Φ = id` on `U`. -/
  leftInvOn : LeftInvOn Ψ Φ U
  /-- `Φ ∘ Ψ = id` on `V`. -/
  rightInvOn : RightInvOn Ψ Φ V
  /-- `Φ` is `C¹` on `U`. -/
  contDiffOn_Φ : ContDiffOn ℝ 1 Φ U
  /-- `Ψ` is `C¹` on `V`. -/
  contDiffOn_Ψ : ContDiffOn ℝ 1 Ψ V
  /-- `fderiv Φ` is `K`-Lipschitz on `U`. -/
  lipschitz_fderiv_Φ : LipschitzOnWith K (fderiv ℝ Φ) U
  /-- `fderiv Ψ` is `K`-Lipschitz on `V`. -/
  lipschitz_fderiv_Ψ : LipschitzOnWith K (fderiv ℝ Ψ) V
  /-- `L > 0`. -/
  L_pos : 0 < L
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- `‖DΦ‖ ≤ L` on `U`. -/
  norm_fderiv_Φ_le : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L
  /-- `‖DΨ‖ ≤ L` on `V`. -/
  norm_fderiv_Ψ_le : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L
  /-- `c ≤ |det DΦ|` on `U`. -/
  le_abs_det_Φ : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Φ x).det|
  /-- `c ≤ |det DΨ|` on `V`. -/
  le_abs_det_Ψ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det|
  /-- Flattening property: inside `U`, `x ∈ Ω ↔ 0 < (Φ x)₀`. -/
  mem_iff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
    x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) ↔ 0 < Φ x ⟨0, hn⟩

namespace C11Chart

variable {n : ℕ} {hn : 0 < n} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
  {x₀ : EuclideanSpace ℝ (Fin n)} (ch : C11Chart hn Omega x₀)

@[simp]
theorem psi_phi {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (ch.U : Set _)) :
    ch.Ψ (ch.Φ x) = x :=
  ch.leftInvOn hx

@[simp]
theorem phi_psi {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (ch.V : Set _)) :
    ch.Φ (ch.Ψ y) = y :=
  ch.rightInvOn hy

theorem injOn_Φ : InjOn ch.Φ ch.U := ch.leftInvOn.injOn

theorem injOn_Ψ : InjOn ch.Ψ ch.V := ch.rightInvOn.injOn

theorem fderiv_Φ_comp_fderiv_Ψ {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (ch.V : Set _)) :
    (fderiv ℝ ch.Φ (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y) = ContinuousLinearMap.id ℝ _ := by
  have hΦ : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ y)) (ch.Ψ y) :=
    ((ch.contDiffOn_Φ.differentiableOn one_ne_zero _ (ch.mapsTo_Ψ hy)).differentiableAt
      (ch.U.isOpen.mem_nhds (ch.mapsTo_Ψ hy))).hasFDerivAt
  have hΨ : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) y :=
    ((ch.contDiffOn_Ψ.differentiableOn one_ne_zero _ hy).differentiableAt
      (ch.V.isOpen.mem_nhds hy)).hasFDerivAt
  have hcomp : HasFDerivAt (ch.Φ ∘ ch.Ψ) ((fderiv ℝ ch.Φ (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y)) y :=
    hΦ.comp y hΨ
  have hev : id =ᶠ[nhds y] (ch.Φ ∘ ch.Ψ) :=
    Filter.eventually_of_mem (ch.V.isOpen.mem_nhds hy) fun z hz ↦ (ch.rightInvOn hz).symm
  exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id y)

theorem norm_adjoint_fderiv_Φ_ge {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (ch.V : Set _))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ≤ ch.L * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ := by
  have hid := congrArg ContinuousLinearMap.adjoint (ch.fderiv_Φ_comp_fderiv_Ψ hy)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hid
  have hξ : (fderiv ℝ ch.Ψ y).adjoint ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ) = ξ := by
    have := congrArg (fun T ↦ T ξ) hid
    simpa [ContinuousLinearMap.comp_apply] using this
  calc ‖ξ‖ = ‖(fderiv ℝ ch.Ψ y).adjoint ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ)‖ := by rw [hξ]
    _ ≤ ‖(fderiv ℝ ch.Ψ y).adjoint‖ * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ ch.Ψ y‖ * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ ch.L * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ :=
        mul_le_mul_of_nonneg_right (ch.norm_fderiv_Ψ_le y hy) (norm_nonneg _)

/-- Domain slice `Ω ∩ U` in original coordinates. -/
@[expose] def domainSlice : Opens (EuclideanSpace ℝ (Fin n)) := Omega ⊓ ch.U

/-- Half-space slice `H⁺ ∩ V` in flattened coordinates. -/
@[expose] def flatSlice : Opens (EuclideanSpace ℝ (Fin n)) := upperHalfSpace hn ⊓ ch.V

theorem mapsTo_Φ_slice : MapsTo ch.Φ ch.domainSlice ch.flatSlice := fun x hx ↦
  ⟨(mem_upperHalfSpace hn _).2 ((ch.mem_iff x hx.2).1 hx.1), ch.mapsTo_Φ hx.2⟩

theorem mapsTo_Ψ_slice : MapsTo ch.Ψ ch.flatSlice ch.domainSlice := fun y hy ↦
  ⟨(ch.mem_iff (ch.Ψ y) (ch.mapsTo_Ψ hy.2)).2
      (by rw [ch.rightInvOn hy.2]; exact (mem_upperHalfSpace hn y).1 hy.1),
    ch.mapsTo_Ψ hy.2⟩

end C11Chart

private lemma abs_det_fderiv_pos_of_leftInvOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U₀ V₀ : Set E} {Φ Ψ : E → E}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hmaps : MapsTo Φ U₀ V₀) (hL : LeftInvOn Ψ Φ U₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀) {x : E} (hx : x ∈ U₀) :
    0 < |(fderiv ℝ Φ x).det| := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    ((hΦcd.differentiableOn one_ne_zero x hx).differentiableAt (hU₀.mem_nhds hx)).hasFDerivAt
  have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ x)) (Φ x) :=
    ((hΨcd.differentiableOn one_ne_zero _ (hmaps hx)).differentiableAt
      (hV₀.mem_nhds (hmaps hx))).hasFDerivAt
  have hcomp : (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E :=
    ((h2.comp x h1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU₀.mem_nhds hx) fun z hz ↦ (hL hz).symm)).unique
      (hasFDerivAt_id x)
  have hdetmul : (fderiv ℝ Ψ (Φ x)).det * (fderiv ℝ Φ x).det = 1 := by
    have h := congrArg ContinuousLinearMap.det hcomp
    have hid : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [hid] at h
    simpa only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] using h
  exact abs_pos.2 (right_ne_zero_of_mul_eq_one hdetmul)

private lemma exists_fderiv_bounds_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U₀ V₀ : Set E} {Φ Ψ : E → E}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hmaps : MapsTo Φ U₀ V₀) (hL : LeftInvOn Ψ Φ U₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hrU : closedBall x₀ r ⊆ U₀) :
    ∃ M c : ℝ, 0 < c ∧
      (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ Φ x‖ ≤ M) ∧
      (∀ x ∈ closedBall x₀ r, c ≤ |(fderiv ℝ Φ x).det|) := by
  have hDΦ_cont : ContinuousOn (fderiv ℝ Φ) (closedBall x₀ r) :=
    (hΦcd.continuousOn_fderiv_of_isOpen hU₀ le_rfl).mono hrU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hDΦ_cont
  have hdet_cont : Continuous (fun T : E →L[ℝ] E ↦ |T.det|) :=
    continuous_abs.comp ContinuousLinearMap.continuous_det
  obtain ⟨x_m, hx_m, hx_min⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, mem_closedBall_self hr.le⟩ (hdet_cont.comp_continuousOn hDΦ_cont)
  exact ⟨M, |(fderiv ℝ Φ x_m).det|,
    abs_det_fderiv_pos_of_leftInvOn hU₀ hV₀ hmaps hL hΦcd hΨcd (hrU hx_m),
    hM, fun x hx ↦ isMinOn_iff.1 hx_min x hx⟩

private lemma shrink_c11_diffeo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U₀ V₀ : Set E} {Φ Ψ : E → E} {K : ℝ≥0}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) {x₀ : E} (hx₀U : x₀ ∈ U₀)
    (hmapsΦ : MapsTo Φ U₀ V₀) (hmapsΨ : MapsTo Ψ V₀ U₀)
    (hL : LeftInvOn Ψ Φ U₀) (hR : RightInvOn Ψ Φ V₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΦlip : LipschitzOnWith K (fderiv ℝ Φ) U₀) (hΨlip : LipschitzOnWith K (fderiv ℝ Ψ) V₀) :
    ∃ (U V : Opens E) (L c : ℝ),
      (U : Set E) ⊆ U₀ ∧ (V : Set E) ⊆ V₀ ∧
      x₀ ∈ (U : Set E) ∧ Bornology.IsBounded (U : Set E) ∧ Bornology.IsBounded (V : Set E) ∧
      MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
      ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
      LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
      0 < L ∧ 0 < c ∧
      (∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L) ∧ (∀ y ∈ (V : Set E), ‖fderiv ℝ Ψ y‖ ≤ L) ∧
      (∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) ∧
      (∀ y ∈ (V : Set E), c ≤ |(fderiv ℝ Ψ y).det|) := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU₀.mem_nhds hx₀U)
  obtain ⟨ρ, hρ, hρV⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hV₀.mem_nhds (hmapsΦ hx₀U))
  have hUset_open : IsOpen (ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ) := by
    have heq : ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ =
        ball x₀ r ∩ (U₀ ∩ Φ ⁻¹' ball (Φ x₀) ρ) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hrU (ball_subset_closedBall hx.1), hx.2⟩)
        (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦcd.continuousOn.isOpen_inter_preimage hU₀ isOpen_ball)
  have hVset_open :
      IsOpen (ball (Φ x₀) ρ ∩ Ψ ⁻¹' (ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ)) := by
    have heq : ball (Φ x₀) ρ ∩ Ψ ⁻¹' (ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ) =
        ball (Φ x₀) ρ ∩ (V₀ ∩ Ψ ⁻¹' (ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ)) :=
      Subset.antisymm (fun _ hy ↦ ⟨hy.1, hρV (ball_subset_closedBall hy.1), hy.2⟩)
        (fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΨcd.continuousOn.isOpen_inter_preimage hV₀ hUset_open)
  have hU_sub : ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ ⊆ closedBall x₀ r :=
    inter_subset_left.trans ball_subset_closedBall
  have hV_sub :
      ball (Φ x₀) ρ ∩ Ψ ⁻¹' (ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ) ⊆ closedBall (Φ x₀) ρ :=
    inter_subset_left.trans ball_subset_closedBall
  have hU_sub0 := hU_sub.trans hrU
  have hV_sub0 := hV_sub.trans hρV
  obtain ⟨M₁, c₁, hc₁, hM₁, hdet₁⟩ :=
    exists_fderiv_bounds_on_closedBall hU₀ hV₀ hmapsΦ hL hΦcd hΨcd hr hrU
  obtain ⟨M₂, c₂, hc₂, hM₂, hdet₂⟩ :=
    exists_fderiv_bounds_on_closedBall hV₀ hU₀ hmapsΨ hR hΨcd hΦcd hρ hρV
  refine ⟨⟨_, hUset_open⟩, ⟨_, hVset_open⟩, max 1 (max M₁ M₂), min c₁ c₂,
    hU_sub0, hV_sub0, ⟨mem_ball_self hr, mem_ball_self hρ⟩,
    isBounded_closedBall.subset hU_sub, isBounded_closedBall.subset hV_sub,
    fun x hx ↦ ⟨hx.2, by rw [mem_preimage, hL (hU_sub0 hx)]; exact hx⟩,
    fun _ hy ↦ hy.2, hL.mono hU_sub0, hR.mono hV_sub0, hΦcd.mono hU_sub0, hΨcd.mono hV_sub0,
    hΦlip.mono hU_sub0, hΨlip.mono hV_sub0,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), lt_min hc₁ hc₂,
    fun x hx ↦ (hM₁ x (hU_sub hx)).trans ((le_max_left M₁ M₂).trans (le_max_right 1 _)),
    fun y hy ↦ (hM₂ y (hV_sub hy)).trans ((le_max_right M₁ M₂).trans (le_max_right 1 _)),
    fun x hx ↦ (min_le_left _ _).trans (hdet₁ x (hU_sub hx)),
    fun y hy ↦ (min_le_right _ _).trans (hdet₂ y (hV_sub hy))⟩

/-- Every boundary point of a `C^{1,1}` domain admits a shrunk precompact `C11Chart` with
explicit derivative, Jacobian, and Lipschitz-derivative bounds. -/
theorem exists_c11Chart {n : ℕ} (hn : 0 < n) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    Nonempty (C11Chart hn Omega x₀) := by
  obtain ⟨_, _, _, hcharts⟩ := (isC11Domain_iff hn _).1 hΩ
  obtain ⟨U₀, V₀, Φ, Ψ, K, hU₀, hV₀, hx₀U, hmapsΦ, hmapsΨ, hL, hR, hΦcd, hΨcd,
    hΦlip, hΨlip, hmem⟩ := hcharts x₀ hx₀
  obtain ⟨U, V, L, c, hU_sub0, _, hx₀U', hbU, hbV, hmΦ, hmΨ, hL', hR', hΦ', hΨ', hΦl', hΨl',
    hLpos, hcpos, hMΦ, hMΨ, hdΦ, hdΨ⟩ :=
    shrink_c11_diffeo hU₀ hV₀ hx₀U hmapsΦ hmapsΨ hL hR hΦcd hΨcd hΦlip hΨlip
  exact ⟨⟨U, V, Φ, Ψ, L, c, K, hx₀U', hbU, hbV, hmΦ, hmΨ, hL', hR', hΦ', hΨ', hΦl', hΨl',
    hLpos, hcpos, hMΦ, hMΨ, hdΦ, hdΨ, fun x hx ↦ hmem x (hU_sub0 hx)⟩⟩

end C11Charts

/-! ### `C^{1,1}` nonlinear change of variables in `W^{2,p}` (`1 < p < ∞`) -/

section C11ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Each component `⟪∇u, w⟫` of the weak gradient of `u ∈ W^{2,p}(V)` is represented by an element
of `W^{1,p}(V)` whose weak gradient has components `⟪D²u v, w⟫`. -/
private lemma exists_w1p_inner_gradient (u : Wkp mu V p 2) (w : E) :
    ∃ d : W1p mu V p,
      W1p.value d =ᵐ[mu.restrict V]
        (fun y ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y, w⟫_ℝ) ∧
      ∀ v : E, (fun y ↦ ⟪W1p.gradient d y, v⟫_ℝ) =ᵐ[mu.restrict V]
        fun y ↦ ⟪Wkp.iteratedGradient 1 u y v, w⟫_ℝ := by
  set g := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 u w
  have h1 : HasWeakLineDerivOn mu V (Wkp.value 2 u) (fun y ↦ ⟪g y, w⟫_ℝ) w := by
    have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 u)).hasWeakLineDerivOn w
    rw [Wkp.value_firstOrder, Wkp.gradient_firstOrder_one] at h
    simpa only [innerSL_apply_apply] using h
  have hvd : W1p.value d =ᵐ[mu.restrict V] (fun y ↦ ⟪g y, w⟫_ℝ) := by
    rw [← Wkp.value_one]
    exact hd.ae_eq h1
  refine ⟨d, hvd, fun v ↦ ?_⟩
  have h2 : HasWeakLineDerivOn mu V (fun y ↦ ⟪g y, w⟫_ℝ)
      (fun y ↦ ⟪Wkp.iteratedGradient 1 u y v, w⟫_ℝ) v := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w] using
      ((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ w)).hasWeakLineDerivOn v
  have h3 : HasWeakLineDerivOn mu V (fun y ↦ ⟪g y, w⟫_ℝ)
      (fun y ↦ ⟪W1p.gradient d y, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using
      ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn v).congr_ae hvd
  exact h3.ae_eq h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `g : E → F` is `K`-Lipschitz on an open set `U`, then `‖fderiv ℝ g x‖ ≤ K` for all
`x ∈ U`. -/
private lemma norm_fderiv_le_of_lipschitzOnWith {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {K : ℝ≥0} (hg : LipschitzOnWith K g U)
    {x : E} (hx : x ∈ (U : Set E)) : ‖fderiv ℝ g x‖ ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
    have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x))
        (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ g x v)) := by
      have h1 := hd.hasFDerivAt.hasLineDerivAt v
      have h2 := h1.tendsto_slope_zero_right
      simpa [slope_def_field] using h2
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (g (x + t • v) - g x)‖)
        (nhdsWithin 0 (Ioi 0)) (nhds ‖fderiv ℝ g x v‖) := hlim.norm
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        ‖t⁻¹ • (g (x + t • v) - g x)‖ ≤ (K : ℝ) * ‖v‖ := by
      have hopen : ∀ᶠ t : ℝ in nhds (0 : ℝ), x + t • v ∈ (U : Set E) := by
        have hcont : Continuous fun t : ℝ ↦ x + t • v :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using U.isOpen.mem_nhds hx)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with t htU htpos
      rw [mem_Ioi] at htpos
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos)]
      have hlip := hg.norm_sub_le htU hx
      have hsub : x + t • v - x = t • v := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hlip
      calc t⁻¹ * ‖g (x + t • v) - g x‖ ≤ t⁻¹ * ((K : ℝ) * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_pos.2 htpos).le
        _ = (K : ℝ) * ‖v‖ := by field_simp [htpos.ne']
    exact le_of_tendsto hnorm hev
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg

omit [Fact (1 ≤ p)] in
/-- For `1 < p < ∞`, the Hölder conjugate `q` satisfies `1 ≤ q`, `q ≠ ⊤`, and `q⁻¹ + p⁻¹ ≤ 1`. -/
private lemma exists_finite_holder_conj (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ⊤ ∧ q⁻¹ + p⁻¹ ≤ 1 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp).ne' hp_top
  have hp_gt1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  let q_r : ℝ := p.toReal / (p.toReal - 1)
  have hq_gt1 : 1 < q_r := (one_lt_div (sub_pos.2 hp_gt1)).2 (by linarith)
  refine ⟨ENNReal.ofReal q_r, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq_gt1.le
  · have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_top).symm
    rw [hp_eq, ← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one hq_gt1),
      ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 (lt_trans zero_lt_one hq_gt1).le) (inv_nonneg.2 hp_pos.le),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp only [q_r]
    have hne1 : p.toReal - 1 ≠ 0 := (sub_pos.2 hp_gt1).ne'
    field_simp [hp_pos.ne', hne1]
    ring

private lemma memLp_comp_of_map_le_smul {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → F}
    {C : ℝ≥0∞} {r : ℝ≥0∞} (hg : MemLp g r ν) (hf : AEMeasurable f μ)
    (hmap : μ.map f ≤ C • ν) (hC : C ≠ ⊤) :
    MemLp (g ∘ f) r μ :=
  lt_of_le_of_lt (eLpNorm_comp_le_of_map_le_smul (g := g) hf hmap r)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC) hg.eLpNorm_lt_top)

/-- **`C^{1,1}` change of variables in `W^{2,p}` (`1 < p < ∞`).**
If `Φ : E → E` is `C¹` and injective on `U`, maps `U` into `V`, has `‖DΦ‖ ≤ L` and
`c ≤ |det DΦ|` (`c > 0`), and has `K`-Lipschitz Fréchet derivative `fderiv ℝ Φ` on `U`, then
precomposition with `Φ` maps `W^{2,p}(V)` to `W^{2,p}(U)` with the weak Hessian chain rule
`⟪D²(u ∘ Φ)(x) v₁, v₂⟫ = ⟪D²u(Φ x) (DΦ(x) v₁), DΦ(x) v₂⟫ + ⟪∇u(Φ x), D²Φ(x) v₁ v₂⟫`
almost everywhere on `U`, and obeys an explicit `W^{2,p}` norm bound independent of `u`. -/
theorem exists_wkp2_comp_c11 (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Φ : E → E} {L c : ℝ} {K : ℝ≥0}
    (hΦ : ContDiffOn ℝ 1 Φ U) (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hK : LipschitzOnWith K (fderiv ℝ Φ) U) (u : Wkp mu V p 2) :
    ∃ w : Wkp mu U p 2,
      Wkp.firstOrder 1 w =
        W1p.compL Φ hp_top (hΦ.differentiableOn one_ne_zero) hinj hmaps hL hc hdet
          (Wkp.firstOrder 1 u) ∧
      (Wkp.value 2 w : E → ℝ) =ᵐ[mu.restrict U] (fun x ↦ Wkp.value 2 u (Φ x)) ∧
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : E → E) =ᵐ[mu.restrict U]
        (fun x ↦ (fderiv ℝ Φ x).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x))) ∧
      (∀ v₁ v₂ : E,
        (fun x ↦ ⟪Wkp.iteratedGradient 1 w x v₁, v₂⟫_ℝ) =ᵐ[mu.restrict U]
          fun x ↦ ⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), fderiv ℝ Φ x v₂⟫_ℝ +
            ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
              fderiv ℝ (fderiv ℝ Φ) x v₁ v₂⟫_ℝ) ∧
      ‖w‖ ≤ (max 1 L + (Module.finrank ℝ E : ℝ) ^ 2 * (L ^ 2 + K)) *
        c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
  have hΦdiff : DifferentiableOn ℝ Φ U := hΦ.differentiableOn one_ne_zero
  have hΦ_aem : AEMeasurable Φ (mu.restrict U) :=
    hΦdiff.continuousOn.aemeasurable U.isOpen.measurableSet
  set T : W1p mu V p →L[ℝ] W1p mu U p := W1p.compL Φ hp_top hΦdiff hinj hmaps hL hc hdet
  have hmap : (mu.restrict (U : Set E)).map Φ ≤ (ENNReal.ofReal c)⁻¹ • mu.restrict (V : Set E) :=
    map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦdiff hinj hmaps hc hdet
  have hac : (mu.restrict (U : Set E)).map Φ ≪ mu.restrict (V : Set E) :=
    Measure.absolutelyContinuous_of_le_smul hmap
  have haeΦ : ∀ {P : E → Prop}, (∀ᵐ y ∂mu.restrict V, P y) → ∀ᵐ x ∂mu.restrict U, P (Φ x) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous hΦ_aem hac hP
  -- First-order pullback `w₁ = u₁ ∘ Φ ∈ W^{1,p}(U)`.
  set u₁ := Wkp.firstOrder 1 u
  set w₁ := T u₁
  have hgrad_u₁ : W1p.gradient u₁ = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) :=
    Wkp.gradient_firstOrder_one u
  -- Components `⟪∇u, b k⟫` in `W^{1,p}(V)`.
  set b := stdOrthonormalBasis ℝ E
  choose d hdv hdg using exists_w1p_inner_gradient u
  -- Weak derivative of `fderiv ℝ Φ` on `U` via Rademacher's theorem.
  have hlocΦ : LocallyLipschitzOn U (fderiv ℝ Φ) := fun _ _ ↦
    ⟨K, U, self_mem_nhdsWithin, hK⟩
  have hweakDΦ : HasWeakFDerivOn mu U (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ)) :=
    hlocΦ.hasWeakFDerivOn_fderiv
  have hD2Φ_bound : ∀ x ∈ (U : Set E), ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ (K : ℝ) :=
    fun x hx ↦ norm_fderiv_le_of_lipschitzOnWith hK hx
  -- Choose finite Hölder conjugate `q` for `p` so `HasWeakLineDerivOn.bilin_of_memLp` applies.
  obtain ⟨q, hq1, hq_top, hqp⟩ := exists_finite_holder_conj hp hp_top
  have : Fact (1 ≤ q) := ⟨hq1⟩
  -- For any fixed `v₁ v₂ : E`, establish the directional weak derivative of `⟪∇w₁, v₂⟫` along `v₁`.
  have hline_entry : ∀ v₁ v₂ : E,
      HasWeakLineDerivOn mu U (fun x ↦ ⟪W1p.gradient w₁ x, v₂⟫_ℝ)
        (fun x ↦ ⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), fderiv ℝ Φ x v₂⟫_ℝ +
          ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
            fderiv ℝ (fderiv ℝ Φ) x v₁ v₂⟫_ℝ) v₁ := by
    intro v₁ v₂
    -- Decompose `⟪∇w₁ x, v₂⟫ = ∑ k, ⟪DΦ x v₂, b k⟫ * ⟪∇u (Φ x), b k⟫`.
    have hsplit : (fun x ↦ ⟪W1p.gradient w₁ x, v₂⟫_ℝ) =ᵐ[mu.restrict U]
        fun x ↦ ∑ k, ⟪fderiv ℝ Φ x v₂, b k⟫_ℝ * W1p.value (T (d (b k))) x := by
      filter_upwards [W1p.gradient_compL_ae Φ hp_top hΦdiff hinj hmaps hL hc hdet u₁,
        ae_all_iff.2 fun k ↦ W1p.value_compL_ae Φ hp_top hΦdiff hinj hmaps hL hc hdet (d (b k)),
        ae_all_iff.2 fun k ↦ haeΦ (hdv (b k))] with x hgw hval hdvk
      rw [hgw, ContinuousLinearMap.adjoint_inner_left, hgrad_u₁]
      conv_lhs => rw [← b.sum_repr' (fderiv ℝ Φ x v₂)]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, hval k, hdvk k, real_inner_comm (b k) (fderiv ℝ Φ x v₂)]
    -- Each summand `k` obeys the weak product rule via `HasWeakLineDerivOn.bilin_of_memLp`.
    have hterm : ∀ k, HasWeakLineDerivOn mu U
        (fun x ↦ ⟪fderiv ℝ Φ x v₂, b k⟫_ℝ * W1p.value (T (d (b k))) x)
        (fun x ↦ ⟪fderiv ℝ (fderiv ℝ Φ) x v₁ v₂, b k⟫_ℝ * W1p.value (T (d (b k))) x +
          ⟪fderiv ℝ Φ x v₂, b k⟫_ℝ * ⟪W1p.gradient (T (d (b k))) x, v₁⟫_ℝ) v₁ := fun k ↦ by
      -- Linear functional `M ↦ ⟪M v₂, b k⟫` applied to `fderiv ℝ Φ`.
      let ℓ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ (b k)).comp (ContinuousLinearMap.apply ℝ E v₂)
      have hℓ_weak : HasWeakLineDerivOn mu U (fun x ↦ ⟪fderiv ℝ Φ x v₂, b k⟫_ℝ)
          (fun x ↦ ⟪fderiv ℝ (fderiv ℝ Φ) x v₁ v₂, b k⟫_ℝ) v₁ := by
        have h := (hweakDΦ.clm_comp ℓ).hasWeakLineDerivOn v₁
        simpa [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (b k)]
          using h
      have hd_weak : HasWeakLineDerivOn mu U (W1p.value (T (d (b k))))
          (fun x ↦ ⟪W1p.gradient (T (d (b k))) x, v₁⟫_ℝ) v₁ := by
        simpa [innerSL_apply_apply] using (W1p.hasWeakFDerivOn (T (d (b k)))).hasWeakLineDerivOn v₁
      have hprod := hℓ_weak.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) hq_top hq_top hp_top hp_top
        hqp hqp hqp hd_weak
        (fun K_c hKc hKcU ↦ by
          have : IsFiniteMeasure (mu.restrict K_c) := ⟨by simpa using hKc.measure_lt_top⟩
          refine MemLp.of_bound ?_ (L * ‖v₂‖) ?_
          · exact (((hΦ.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).mono hKcU).clm_apply
              continuousOn_const |>.inner continuousOn_const).aestronglyMeasurable
                hKc.isClosed.measurableSet
          · filter_upwards [ae_restrict_mem hKc.isClosed.measurableSet] with x hx
            rw [Real.norm_eq_abs]
            calc |⟪fderiv ℝ Φ x v₂, b k⟫_ℝ|
                ≤ ‖fderiv ℝ Φ x v₂‖ * ‖b k‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖fderiv ℝ Φ x‖ * ‖v₂‖) * 1 := by
                  rw [b.orthonormal.1 k]
                  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
              _ ≤ L * ‖v₂‖ := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right (hL x (hKcU hx)) (norm_nonneg _))
        (fun K_c hKc hKcU ↦ by
          have : IsFiniteMeasure (mu.restrict K_c) := ⟨by simpa using hKc.measure_lt_top⟩
          refine MemLp.of_bound ?_ ((K : ℝ) * ‖v₁‖ * ‖v₂‖) ?_
          · have h_ev : Continuous fun A : E →L[ℝ] E →L[ℝ] E ↦ A v₁ v₂ :=
              ((ContinuousLinearMap.apply ℝ E v₂).comp
                (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v₁)).continuous
            exact ((h_ev.measurable.comp
              (measurable_fderiv ℝ (fderiv ℝ Φ))).aestronglyMeasurable.inner
                aestronglyMeasurable_const)
          · filter_upwards [ae_restrict_mem hKc.isClosed.measurableSet] with x hx
            rw [Real.norm_eq_abs]
            calc |⟪fderiv ℝ (fderiv ℝ Φ) x v₁ v₂, b k⟫_ℝ|
                ≤ ‖fderiv ℝ (fderiv ℝ Φ) x v₁ v₂‖ * ‖b k‖ := abs_real_inner_le_norm _ _
              _ = ‖fderiv ℝ (fderiv ℝ Φ) x v₁ v₂‖ := by rw [b.orthonormal.1 k, mul_one]
              _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) x v₁‖ * ‖v₂‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) x‖ * ‖v₁‖) * ‖v₂‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (K : ℝ) * ‖v₁‖ * ‖v₂‖ := by
                  gcongr
                  exact hD2Φ_bound x (hKcU hx))
        (fun K_c _ hKcU ↦ (Lp.memLp (W1p.value (T (d (b k))))).mono_measure
          (Measure.restrict_mono hKcU le_rfl))
        (fun K_c _ hKcU ↦ by
          have hmem := (Lp.memLp (W1p.gradient (T (d (b k))))).mono_measure
            (Measure.restrict_mono hKcU le_rfl)
          have hclm := hmem.continuousLinearMap_comp (innerSL ℝ v₁)
          refine hclm.ae_eq (.of_forall fun x ↦ ?_)
          simp [innerSL_apply_apply, real_inner_comm])
      simpa [ContinuousLinearMap.mul_apply'] using hprod
    -- Sum over `k` and identify with the chain-rule RHS.
    have hsum : HasWeakLineDerivOn mu U
        (fun x ↦ ∑ k, ⟪fderiv ℝ Φ x v₂, b k⟫_ℝ * W1p.value (T (d (b k))) x)
        (fun x ↦ ∑ k, (⟪fderiv ℝ (fderiv ℝ Φ) x v₁ v₂, b k⟫_ℝ * W1p.value (T (d (b k))) x +
          ⟪fderiv ℝ Φ x v₂, b k⟫_ℝ * ⟪W1p.gradient (T (d (b k))) x, v₁⟫_ℝ)) v₁ := by
      have h := HasWeakLineDerivOn.sum (s := Finset.univ) (fun k _ ↦ hterm k)
      simpa only [Finset.sum_apply] using h
    refine (hsum.congr_ae hsplit.symm).congr_ae_deriv ?_
    filter_upwards [ae_all_iff.2 fun k ↦
        W1p.value_compL_ae Φ hp_top hΦdiff hinj hmaps hL hc hdet (d (b k)),
      ae_all_iff.2 fun k ↦
        W1p.gradient_compL_ae Φ hp_top hΦdiff hinj hmaps hL hc hdet (d (b k)),
      ae_all_iff.2 fun k ↦ haeΦ (hdv (b k)),
      ae_all_iff.2 fun k ↦ ae_all_iff.2 fun m ↦ haeΦ (hdg (b k) (b m))] with x hval hgrad hdvk hdgkm
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · -- First term: `∑ k, ⟪DΦ x v₂, b k⟫ * ⟪∇(T(d(b k))) x, v₁⟫ = ⟪D²u(Φ x) (DΦ x v₁), DΦ x v₂⟫`.
      have hsub : ∀ k, ⟪W1p.gradient (T (d (b k))) x, v₁⟫_ℝ =
          ⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), b k⟫_ℝ := fun k ↦ by
        rw [hgrad k, ContinuousLinearMap.adjoint_inner_left]
        conv_lhs => rw [← b.sum_repr' (fderiv ℝ Φ x v₁)]
        conv_rhs => rw [← b.sum_repr' (fderiv ℝ Φ x v₁)]
        rw [inner_sum, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_smul_right, map_smul, inner_smul_left, hdgkm k m]
        simp
      conv_rhs => rw [← b.sum_repr' (fderiv ℝ Φ x v₂)]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsub k, inner_smul_right, real_inner_comm (b k)]
    · -- Second term: `∑ k, ⟪D²Φ x v₁ v₂, b k⟫ * ⟪∇u(Φ x), b k⟫ = ⟪∇u(Φ x), D²Φ x v₁ v₂⟫`.
      conv_rhs => rw [← b.sum_repr' (fderiv ℝ (fderiv ℝ Φ) x v₁ v₂)]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hval k, hdvk k, inner_smul_right, real_inner_comm (b k)]
  -- Show each entry `g_{i,j}` lies in `Lᵖ(U)` with explicit norm bound.
  have hH_m : MemLp (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U) :=
    memLp_comp_of_map_le_smul (g := fun y ↦ ‖Wkp.iteratedGradient 1 u y‖)
      (Lp.memLp (Wkp.iteratedGradient 1 u)).norm hΦ_aem hmap
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  have hG_m : MemLp (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
      (mu.restrict U) :=
    memLp_comp_of_map_le_smul (g := fun y ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖)
      (Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).norm
      hΦ_aem hmap (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  have hentry_memLp : ∀ v₁ v₂ : E,
      MemLp (fun x ↦ ⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), fderiv ℝ Φ x v₂⟫_ℝ +
          ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
            fderiv ℝ (fderiv ℝ Φ) x v₁ v₂⟫_ℝ) p (mu.restrict U) := fun v₁ v₂ ↦ by
    have hmeas1 : AEStronglyMeasurable
        (fun x ↦ ⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), fderiv ℝ Φ x v₂⟫_ℝ)
        (mu.restrict U) := by
      have hDΦm : AEStronglyMeasurable (fderiv ℝ Φ) (mu.restrict U) :=
        (hΦ.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).aestronglyMeasurable
          U.isOpen.measurableSet
      have hHm : AEStronglyMeasurable (fun x ↦ Wkp.iteratedGradient 1 u (Φ x)) (mu.restrict U) :=
        ((Lp.aestronglyMeasurable _).mono_ac hac).comp_aemeasurable hΦ_aem
      have h1 : AEStronglyMeasurable (fun x ↦ fderiv ℝ Φ x v₁) (mu.restrict U) :=
        (ContinuousLinearMap.apply ℝ E v₁).continuous.comp_aestronglyMeasurable hDΦm
      have h2 : AEStronglyMeasurable (fun x ↦ fderiv ℝ Φ x v₂) (mu.restrict U) :=
        (ContinuousLinearMap.apply ℝ E v₂).continuous.comp_aestronglyMeasurable hDΦm
      exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hHm.prodMk h1)).inner
        h2
    have hmeas2 : AEStronglyMeasurable
        (fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
          fderiv ℝ (fderiv ℝ Φ) x v₁ v₂⟫_ℝ) (mu.restrict U) := by
      have hGm : AEStronglyMeasurable
          (fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)) (mu.restrict U) :=
        ((Lp.aestronglyMeasurable _).mono_ac hac).comp_aemeasurable hΦ_aem
      have h_ev : Continuous fun A : E →L[ℝ] E →L[ℝ] E ↦ A v₁ v₂ :=
        ((ContinuousLinearMap.apply ℝ E v₂).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v₁)).continuous
      have hD2m : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fderiv ℝ Φ) x v₁ v₂) (mu.restrict U) :=
        (h_ev.measurable.comp (measurable_fderiv ℝ (fderiv ℝ Φ))).aestronglyMeasurable
      exact hGm.inner hD2m
    refine (hH_m.const_mul (L ^ 2 * ‖v₁‖ * ‖v₂‖) |>.of_le hmeas1 ?_).add
      (hG_m.const_mul ((K : ℝ) * ‖v₁‖ * ‖v₂‖) |>.of_le hmeas2 ?_)
    · filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      calc |⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), fderiv ℝ Φ x v₂⟫_ℝ|
          ≤ ‖Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁)‖ * ‖fderiv ℝ Φ x v₂‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖Wkp.iteratedGradient 1 u (Φ x)‖ * ‖fderiv ℝ Φ x v₁‖) * ‖fderiv ℝ Φ x v₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (‖Wkp.iteratedGradient 1 u (Φ x)‖ * (L * ‖v₁‖)) * (L * ‖v₂‖) := by
            have h1 : ‖fderiv ℝ Φ x v₁‖ ≤ L * ‖v₁‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hL x hx) (norm_nonneg _))
            have h2 : ‖fderiv ℝ Φ x v₂‖ ≤ L * ‖v₂‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hL x hx) (norm_nonneg _))
            gcongr
        _ = L ^ 2 * ‖v₁‖ * ‖v₂‖ * ‖Wkp.iteratedGradient 1 u (Φ x)‖ := by ring
    · filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      calc |⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
              fderiv ℝ (fderiv ℝ Φ) x v₁ v₂⟫_ℝ|
          ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ *
              ‖fderiv ℝ (fderiv ℝ Φ) x v₁ v₂‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ *
              ((K : ℝ) * ‖v₁‖ * ‖v₂‖) := by
            gcongr
            calc ‖fderiv ℝ (fderiv ℝ Φ) x v₁ v₂‖
                ≤ ‖fderiv ℝ (fderiv ℝ Φ) x v₁‖ * ‖v₂‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) x‖ * ‖v₁‖) * ‖v₂‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (K : ℝ) * ‖v₁‖ * ‖v₂‖ := by gcongr; exact hD2Φ_bound x hx
        _ = (K : ℝ) * ‖v₁‖ * ‖v₂‖ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ := by ring
  -- Assemble `w ∈ W^{2,p}(U)` via `W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn`.
  obtain ⟨w, hw⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w₁ b fun i j ↦
    ⟨(hentry_memLp (b i) (b j)).toLp _,
      (hline_entry (b i) (b j)).congr_ae_deriv (hentry_memLp (b i) (b j)).coeFn_toLp.symm⟩
  have hfo : Wkp.firstOrder 1 w = w₁ := by
    rw [Wkp.firstOrder_one, hw]
  have hval_ae : (Wkp.value 2 w : E → ℝ) =ᵐ[mu.restrict U] fun x ↦ Wkp.value 2 u (Φ x) := by
    rw [← Wkp.value_firstOrder 1 w, hfo]
    filter_upwards [W1p.value_compL_ae Φ hp_top hΦdiff hinj hmaps hL hc hdet u₁] with x hx
    rw [hx, Wkp.value_firstOrder]
  have hgrad_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : E → E) =ᵐ[mu.restrict U]
      fun x ↦ (fderiv ℝ Φ x).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)) := by
    rw [← Wkp.gradient_firstOrder_one w, hfo]
    filter_upwards [W1p.gradient_compL_ae Φ hp_top hΦdiff hinj hmaps hL hc hdet u₁] with x hx
    rw [hx, hgrad_u₁]
  have hhess_ae : ∀ v₁ v₂ : E,
      (fun x ↦ ⟪Wkp.iteratedGradient 1 w x v₁, v₂⟫_ℝ) =ᵐ[mu.restrict U]
        fun x ↦ ⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x v₁), fderiv ℝ Φ x v₂⟫_ℝ +
          ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
            fderiv ℝ (fderiv ℝ Φ) x v₁ v₂⟫_ℝ := fun v₁ v₂ ↦ by
    have h := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp
      (innerSL ℝ v₂)).hasWeakLineDerivOn v₁
    rw [← Wkp.gradient_firstOrder_one w, hfo] at h
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm _ v₂] at h
    exact h.ae_eq (hline_entry v₁ v₂)
  -- Norm bound on `w`: bound `‖lowerOrder 1 w‖` via `W1p.norm_compL_le`, and `‖D²w‖` pointwise.
  have hnorm_lo : ‖Wkp.lowerOrder 1 w‖ ≤ max 1 L * c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
    rw [hw]
    calc ‖w₁‖ ≤ max 1 L * c⁻¹ ^ (1 / p).toReal * ‖u₁‖ :=
          W1p.norm_compL_le Φ hp_top hΦdiff hinj hmaps hL hc hdet u₁
      _ ≤ max 1 L * c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
          have : 0 ≤ max 1 L * c⁻¹ ^ (1 / p).toReal := by
            have : 0 ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
            positivity
          gcongr
          change ‖Wkp.firstOrder 1 u‖ ≤ ‖u‖
          rw [Wkp.firstOrder_one]
          exact Wkp.norm_lowerOrder_le 1 u
  have hnorm_he : ‖Wkp.iteratedGradient 1 w‖ ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (L ^ 2 + K) * c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
    have hpt : ∀ᵐ x ∂mu.restrict U,
        ‖Wkp.iteratedGradient 1 w x‖ ≤
          (Module.finrank ℝ E : ℝ) ^ 2 *
            (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
              (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) := by
      filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hhess_ae (b i) (b j),
        ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      -- Expand `v` and `D²w x v` in the orthonormal basis `b`.
      have hcoord : ∀ j, |⟪Wkp.iteratedGradient 1 w x v, b j⟫_ℝ| ≤
          (Module.finrank ℝ E : ℝ) *
            (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
              (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) * ‖v‖ := fun j ↦ by
        conv_lhs => rw [← b.sum_repr' v]
        rw [map_sum, sum_inner]
        calc |∑ i, ⟪Wkp.iteratedGradient 1 w x (⟪b i, v⟫_ℝ • b i), b j⟫_ℝ|
            ≤ ∑ i, |⟪Wkp.iteratedGradient 1 w x (⟪b i, v⟫_ℝ • b i), b j⟫_ℝ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
                (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                  (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) * ‖v‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [map_smul, inner_smul_left, RCLike.conj_to_real, abs_mul, hx i j]
              have hrepr : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by
                calc |⟪b i, v⟫_ℝ| ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm _ _
                  _ = ‖v‖ := by rw [b.orthonormal.1 i, one_mul]
              have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
              have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
              have hent : |⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x (b i)),
                    fderiv ℝ Φ x (b j)⟫_ℝ +
                  ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
                    fderiv ℝ (fderiv ℝ Φ) x (b i) (b j)⟫_ℝ| ≤
                  L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                    (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ := by
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · calc |⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x (b i)),
                          fderiv ℝ Φ x (b j)⟫_ℝ|
                      ≤ ‖Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x (b i))‖ *
                          ‖fderiv ℝ Φ x (b j)‖ := abs_real_inner_le_norm _ _
                    _ ≤ (‖Wkp.iteratedGradient 1 u (Φ x)‖ * ‖fderiv ℝ Φ x (b i)‖) *
                          ‖fderiv ℝ Φ x (b j)‖ :=
                        mul_le_mul_of_nonneg_right
                          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                    _ ≤ (‖Wkp.iteratedGradient 1 u (Φ x)‖ * L) * L := by
                        have h1 : ‖fderiv ℝ Φ x (b i)‖ ≤ L := by
                          simpa [hbi] using (ContinuousLinearMap.le_opNorm _ (b i)).trans
                            (mul_le_mul_of_nonneg_right (hL x hxU) (norm_nonneg _))
                        have h2 : ‖fderiv ℝ Φ x (b j)‖ ≤ L := by
                          simpa [hbj] using (ContinuousLinearMap.le_opNorm _ (b j)).trans
                            (mul_le_mul_of_nonneg_right (hL x hxU) (norm_nonneg _))
                        gcongr
                    _ = L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ := by ring
                · calc |⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
                          fderiv ℝ (fderiv ℝ Φ) x (b i) (b j)⟫_ℝ|
                      ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ *
                          ‖fderiv ℝ (fderiv ℝ Φ) x (b i) (b j)‖ := abs_real_inner_le_norm _ _
                    _ ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ * (K : ℝ) := by
                        gcongr
                        calc ‖fderiv ℝ (fderiv ℝ Φ) x (b i) (b j)‖
                            ≤ ‖fderiv ℝ (fderiv ℝ Φ) x (b i)‖ * ‖b j‖ :=
                              ContinuousLinearMap.le_opNorm _ _
                          _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) x‖ * ‖b i‖) * ‖b j‖ :=
                              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                                (norm_nonneg _)
                          _ ≤ (K : ℝ) := by
                              rw [hbi, hbj, mul_one, mul_one]; exact hD2Φ_bound x hxU
                    _ = (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖ :=
                        mul_comm _ _
              calc |⟪b i, v⟫_ℝ| * |⟪Wkp.iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x (b i)),
                      fderiv ℝ Φ x (b j)⟫_ℝ +
                    ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x),
                      fderiv ℝ (fderiv ℝ Φ) x (b i) (b j)⟫_ℝ|
                  ≤ ‖v‖ * (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                      (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) :=
                    mul_le_mul hrepr hent (abs_nonneg _) (norm_nonneg _)
                _ = (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                      (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) * ‖v‖ :=
                    mul_comm _ _
          _ = (Module.finrank ℝ E : ℝ) *
                (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                  (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) * ‖v‖ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      -- Bound `‖Wkp.iteratedGradient 1 w x v‖` by sum of absolute coordinates in basis `b`.
      conv_lhs => rw [← b.sum_repr' (Wkp.iteratedGradient 1 w x v)]
      calc ‖∑ j, ⟪b j, Wkp.iteratedGradient 1 w x v⟫_ℝ • b j‖
          ≤ ∑ j, ‖⟪b j, Wkp.iteratedGradient 1 w x v⟫_ℝ • b j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (Module.finrank ℝ E),
              (Module.finrank ℝ E : ℝ) *
                (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                  (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, b.orthonormal.1 j, mul_one, Real.norm_eq_abs, real_inner_comm]
            exact hcoord j
        _ = (Module.finrank ℝ E : ℝ) ^ 2 *
              (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- Integrate the pointwise bound using `eLpNorm_comp_le_of_map_le_smul`.
    have hH_lp : eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U) ≤
        (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm (Wkp.iteratedGradient 1 u) p
          (mu.restrict V) := by
      have h1 := eLpNorm_comp_le_of_map_le_smul (g := fun y ↦ ‖Wkp.iteratedGradient 1 u y‖)
        hΦ_aem hmap p
      rwa [eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at h1
    have hG_lp : eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
        (mu.restrict U) ≤
        (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal *
          eLpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict V) := by
      have h1 := eLpNorm_comp_le_of_map_le_smul
        (g := fun y ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖) hΦ_aem hmap p
      rwa [eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at h1
    have hfac_eq : ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal = c⁻¹ ^ (1 / p).toReal := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le]
    have hH_tr : (eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U)).toReal ≤
        c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
      have hne : (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal *
          eLpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict V) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')) (Lp.eLpNorm_ne_top _)
      calc (eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U)).toReal
          ≤ ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal *
              eLpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict V)).toReal :=
            ENNReal.toReal_mono hne hH_lp
        _ = c⁻¹ ^ (1 / p).toReal * ‖Wkp.iteratedGradient 1 u‖ := by
            rw [ENNReal.toReal_mul, hfac_eq, ← Lp.norm_def]
        _ ≤ c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
            gcongr; exact Wkp.norm_iteratedGradient_le 1 u
    have hG_tr : (eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
        (mu.restrict U)).toReal ≤ c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
      have hne : (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal *
          eLpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict V) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')) (Lp.eLpNorm_ne_top _)
      calc (eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
              (mu.restrict U)).toReal
          ≤ ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal *
              eLpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict V)).toReal :=
            ENNReal.toReal_mono hne hG_lp
        _ = c⁻¹ ^ (1 / p).toReal * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
            rw [ENNReal.toReal_mul, hfac_eq, ← Lp.norm_def]
        _ ≤ c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
            gcongr
            exact (Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 u)).trans
              (Wkp.norm_lowerOrder_le 1 u)
    have hbound_eLp : eLpNorm (Wkp.iteratedGradient 1 w) p (mu.restrict U) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2) *
          (ENNReal.ofReal (L ^ 2) *
              eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U) +
            ENNReal.ofReal (K : ℝ) *
              eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
                (mu.restrict U)) := by
      calc eLpNorm (Wkp.iteratedGradient 1 w) p (mu.restrict U)
          ≤ eLpNorm (fun x ↦ (Module.finrank ℝ E : ℝ) ^ 2 *
              (L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖)) p
              (mu.restrict U) :=
            eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hpt
        _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2) *
              eLpNorm (fun x ↦ L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖ +
                (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
                (mu.restrict U) := by
            rw [← Real.eNorm_of_nonneg (sq_nonneg _), ← eLpNorm_const_smul]
            rfl
        _ ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2) *
              (eLpNorm (fun x ↦ L ^ 2 * ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U) +
                eLpNorm (fun x ↦ (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
                  (mu.restrict U)) := by
            gcongr
            exact eLpNorm_add_le (Fact.out : 1 ≤ p)
        _ = _ := by
            congr 1
            rw [← Real.eNorm_of_nonneg (sq_nonneg L), ← Real.eNorm_of_nonneg K.coe_nonneg]
            rw [← eLpNorm_const_smul, ← eLpNorm_const_smul]
            rfl
    have hrhs_ne : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2) *
        (ENNReal.ofReal (L ^ 2) *
            eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U) +
          ENNReal.ofReal (K : ℝ) *
            eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
              (mu.restrict U)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH_m.eLpNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_m.eLpNorm_ne_top⟩)
    rw [Lp.norm_def]
    calc (eLpNorm (Wkp.iteratedGradient 1 w) p (mu.restrict U)).toReal
        ≤ (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2) *
            (ENNReal.ofReal (L ^ 2) *
                eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U) +
              ENNReal.ofReal (K : ℝ) *
                eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
                  (mu.restrict U))).toReal := ENNReal.toReal_mono hrhs_ne hbound_eLp
      _ = (Module.finrank ℝ E : ℝ) ^ 2 *
            (L ^ 2 * (eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 u (Φ x)‖) p (mu.restrict U)).toReal +
              (K : ℝ) * (eLpNorm (fun x ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Φ x)‖) p
                (mu.restrict U)).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH_m.eLpNorm_ne_top)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_m.eLpNorm_ne_top),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg L),
            ENNReal.toReal_ofReal K.coe_nonneg]
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
            (L ^ 2 * (c⁻¹ ^ (1 / p).toReal * ‖u‖) + (K : ℝ) * (c⁻¹ ^ (1 / p).toReal * ‖u‖)) := by
          gcongr
      _ = (Module.finrank ℝ E : ℝ) ^ 2 * (L ^ 2 + K) * c⁻¹ ^ (1 / p).toReal * ‖u‖ := by ring
  refine ⟨w, hfo, hval_ae, hgrad_ae, hhess_ae, ?_⟩
  have htri := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w
  linarith

end C11ChangeOfVariables

/-! ### Non-divergence PDE transformation under a `C^{1,1}` chart -/

section ChartPDETransform

variable {n : ℕ} {hn : 0 < n} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
  {x₀ : EuclideanSpace ℝ (Fin n)}

/-- Pushed-forward principal matrix `ã(y) = DΦ(Ψ y) a(Ψ y) DΦ(Ψ y)ᵀ` in flattened chart
coordinates `y ∈ V`. -/
def pushedMatrix (ch : C11Chart hn Omega x₀)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦
    ∑ i : Fin n, ∑ j : Fin n,
      a (ch.Ψ y) i j *
        ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1), EuclideanSpace.single k 1⟫_ℝ *
        ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single j 1), EuclideanSpace.single l 1⟫_ℝ

@[simp]
theorem pushedMatrix_apply (ch : C11Chart hn Omega x₀)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    pushedMatrix ch a y k l =
      ∑ i : Fin n, ∑ j : Fin n,
        a (ch.Ψ y) i j *
          ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1), EuclideanSpace.single k 1⟫_ℝ *
          ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single j 1), EuclideanSpace.single l 1⟫_ℝ := by
  rfl

/-- Pushed-forward first-order drift combining `DΦ(Ψ y) (b(Ψ y))` and the `D²Φ` curvature term. -/
def pushedDrift (ch : C11Chart hn Omega x₀)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y)) +
    ∑ i : Fin n, ∑ j : Fin n,
      a (ch.Ψ y) i j •
        fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

@[simp]
theorem pushedDrift_apply (ch : C11Chart hn Omega x₀)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pushedDrift ch a b y =
      fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y)) +
        ∑ i : Fin n, ∑ j : Fin n,
          a (ch.Ψ y) i j •
            fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rfl

theorem pushedMatrix_continuousOn (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
    ContinuousOn (pushedMatrix ch a) (closure (ch.flatSlice : Set _) ∩ ch.V) := by
  have hmaps_cl : MapsTo ch.Ψ (closure (ch.flatSlice : Set _) ∩ ch.V)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro y hy
    have hΨ_cont : ContinuousAt ch.Ψ y :=
      ch.contDiffOn_Ψ.continuousOn.continuousAt (ch.V.isOpen.mem_nhds hy.2)
    have hmem_img : ch.Ψ y ∈ closure (ch.Ψ '' (ch.flatSlice : Set _)) :=
      mem_closure_image hΨ_cont hy.1
    refine closure_mono ?_ hmem_img
    rintro _ ⟨z, hz, rfl⟩
    exact (ch.mapsTo_Ψ_slice hz).1
  have hΨ_sub : ContinuousOn ch.Ψ (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    ch.contDiffOn_Ψ.continuousOn.mono inter_subset_right
  have haΨ : ContinuousOn (fun y ↦ a (ch.Ψ y)) (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    ha.comp hΨ_sub hmaps_cl
  have hDΦΨ : ContinuousOn (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y))
      (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    (ch.contDiffOn_Φ.continuousOn_fderiv_of_isOpen ch.U.isOpen le_rfl).comp hΨ_sub
      (ch.mapsTo_Ψ.mono_left inter_subset_right)
  refine continuousOn_pi.2 fun k ↦ continuousOn_pi.2 fun l ↦ ?_
  simp_rw [pushedMatrix_apply]
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i ∈ s, ContinuousOn (g i) (closure (ch.flatSlice : Set _) ∩ ch.V)) →
      ContinuousOn (fun y ↦ ∑ i ∈ s, g i y) (closure (ch.flatSlice : Set _) ∩ ch.V) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  refine hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦ ?_
  have haij : ContinuousOn (fun y ↦ a (ch.Ψ y) i j) (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    ((continuous_apply_apply i j).comp_continuousOn haΨ)
  have hi : ContinuousOn
      (fun y ↦ ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1),
        EuclideanSpace.single k 1⟫_ℝ) (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    (hDΦΨ.clm_apply continuousOn_const).inner continuousOn_const
  have hj : ContinuousOn
      (fun y ↦ ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single j 1),
        EuclideanSpace.single l 1⟫_ℝ) (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    (hDΦΨ.clm_apply continuousOn_const).inner continuousOn_const
  exact (haij.mul hi).mul hj

theorem pushedMatrix_bilinear (ch : C11Chart hn Omega x₀)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y η ξ : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm (pushedMatrix ch a y) η ξ =
      matrixBilinearForm (a (ch.Ψ y))
        ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint η) ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ) := by
  have hcoord : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint v i =
        ∑ k : Fin n, ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1),
          EuclideanSpace.single k 1⟫_ℝ * v k := fun v i ↦ by
    have h1 : (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint v i =
        ⟪(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint v, EuclideanSpace.single i 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [h1, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, pushedMatrix_apply, hcoord,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem pushedMatrix_uniformlyEllipticOn (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam) :
    UniformlyEllipticOn (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) (pushedMatrix ch a)
      (lam / ch.L ^ 2) (Lam * ch.L ^ 2) := by
  have hLpos := ch.L_pos
  have hLsq : 0 < ch.L ^ 2 := sq_pos_of_pos hLpos
  have hL1 : 1 ≤ ch.L := by
    have hx₀ := ch.mem_U
    have hy₀ := ch.mapsTo_Φ hx₀
    have hcomp := ch.fderiv_Φ_comp_fderiv_Ψ hy₀
    have hid : (1 : ℝ) ≤ ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      simp
    have hmul : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ch.L * ch.L := by
      rw [← hcomp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ hy₀)) (ch.norm_fderiv_Ψ_le _ hy₀)
          (norm_nonneg _) hLpos.le)
    nlinarith
  rw [uniformlyEllipticOn_iff]
  refine ⟨div_pos ha_ell.pos hLsq, ?_, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [div_le_iff₀ hLsq]
    have h1 : 1 ≤ ch.L ^ 2 := by nlinarith
    have hLam0 : 0 ≤ Lam := ha_ell.upper_nonneg
    calc lam ≤ Lam := ha_ell.le
      _ = Lam * 1 * 1 := by ring
      _ ≤ Lam * ch.L ^ 2 * ch.L ^ 2 := by gcongr
  · have hΨy : ch.Ψ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := (ch.mapsTo_Ψ_slice hy).1
    have hq : (pushedMatrix ch a y).toQuadraticForm' ξ =
        (a (ch.Ψ y)).toQuadraticForm' ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ) := by
      rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply,
        ← matrixBilinearForm_apply, ← matrixBilinearForm_apply]
      exact pushedMatrix_bilinear ch a y ξ ξ
    rw [hq]
    have hge := ch.norm_adjoint_fderiv_Φ_ge hy.2 ξ
    have hnorm_sq : ‖ξ‖ ^ 2 / ch.L ^ 2 ≤ ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ ^ 2 := by
      rw [div_le_iff₀ hLsq]
      nlinarith [norm_nonneg ξ, norm_nonneg ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ)]
    calc lam / ch.L ^ 2 * ‖ξ‖ ^ 2 = lam * (‖ξ‖ ^ 2 / ch.L ^ 2) := by ring
      _ ≤ lam * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq ha_ell.pos.le
      _ ≤ (a (ch.Ψ y)).toQuadraticForm' ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ) :=
          ha_ell.lower_bound hΨy _
  · have hΨy : ch.Ψ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := (ch.mapsTo_Ψ_slice hy).1
    have hb := pushedMatrix_bilinear ch a y η ξ
    simp only [matrixBilinearForm_apply] at hb
    rw [hb]
    have h1 : ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint η‖ ≤ ch.L * ‖η‖ := by
      calc ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint η‖
          ≤ ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ * ‖η‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ch.L * ‖η‖ := mul_le_mul_of_nonneg_right
            (ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ hy.2)) (norm_nonneg _)
    have h2 : ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ ≤ ch.L * ‖ξ‖ := by
      calc ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖
          ≤ ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ * ‖ξ‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ch.L * ‖ξ‖ := mul_le_mul_of_nonneg_right
            (ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ hy.2)) (norm_nonneg _)
    have hLam0 : 0 ≤ Lam := ha_ell.upper_nonneg
    calc _ ≤ Lam * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint η‖ *
            ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ := ha_ell.upper_bound hΨy _ _
      _ ≤ Lam * (ch.L * ‖η‖) * (ch.L * ‖ξ‖) := by gcongr
      _ = Lam * ch.L ^ 2 * ‖η‖ * ‖ξ‖ := by ring

/-- Transformation of `strongNonDivergenceOp` under flattening along a `C11Chart`:
if `u ∈ W^{2,p}(Ω ∩ U)` and `v ∈ W^{2,p}(H⁺ ∩ V)` satisfy `v = u ∘ Ψ` a.e. (equivalently
`u = v ∘ Φ` a.e.), then almost everywhere on `H⁺ ∩ V`,
`strongNonDivergenceOp (pushedMatrix ch a) (pushedDrift ch a b) (c ∘ ch.Ψ) v y =
strongNonDivergenceOp a b c u (ch.Ψ y)`. -/
theorem strongNonDivergenceOp_c11_comp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (ch : C11Chart hn Omega x₀)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.domainSlice p 2)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2)
    (huv : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y)) :
    strongNonDivergenceOp (pushedMatrix ch a) (pushedDrift ch a b) (c ∘ ch.Ψ) v
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ strongNonDivergenceOp a b c u (ch.Ψ y) := by
  -- Pull `v` back along `Φ` to `ch.domainSlice`; its value agrees a.e. with `u`, so it equals `u`!
  have hΦ_cd : ContDiffOn ℝ 1 ch.Φ ch.domainSlice := ch.contDiffOn_Φ.mono inf_le_right
  have hΦ_inj : InjOn ch.Φ ch.domainSlice := ch.injOn_Φ.mono inf_le_right
  have hΦ_L : ∀ x ∈ (ch.domainSlice : Set _), ‖fderiv ℝ ch.Φ x‖ ≤ ch.L :=
    fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2
  have hΦ_det : ∀ x ∈ (ch.domainSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Φ x).det| :=
    fun x hx ↦ ch.le_abs_det_Φ x hx.2
  have hΦ_K : LipschitzOnWith ch.K (fderiv ℝ ch.Φ) ch.domainSlice :=
    ch.lipschitz_fderiv_Φ.mono inf_le_right
  obtain ⟨u', -, hu'_val, hu'_grad, hu'_hess, -⟩ :=
    exists_wkp2_comp_c11 hp hp_top hΦ_cd hΦ_inj ch.mapsTo_Φ_slice ch.L_pos.le hΦ_L
      ch.c_pos hΦ_det hΦ_K v
  have hmapΦ : (volume.restrict (ch.domainSlice : Set _)).map ch.Φ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.flatSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.domainSlice.isOpen
      (hΦ_cd.differentiableOn one_ne_zero) hΦ_inj ch.mapsTo_Φ_slice ch.c_pos hΦ_det
  have haeΦ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ y ∂volume.restrict ch.flatSlice, P y) →
        ∀ᵐ x ∂volume.restrict ch.domainSlice, P (ch.Φ x) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      ((hΦ_cd.differentiableOn one_ne_zero).continuousOn.aemeasurable
        ch.domainSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΦ) hP
  have hu'_eq : u' = u := by
    refine Wkp.ext 2 (Lp.ext ?_)
    filter_upwards [hu'_val, haeΦ huv, ae_restrict_mem ch.domainSlice.isOpen.measurableSet]
      with x h1 h2 hx
    rw [h1, h2, ch.psi_phi hx.2]
  subst hu'_eq
  have hΨ_cd : ContDiffOn ℝ 1 ch.Ψ ch.flatSlice := ch.contDiffOn_Ψ.mono inf_le_right
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      (hΨ_cd.differentiableOn one_ne_zero) (ch.injOn_Ψ.mono inf_le_right) ch.mapsTo_Ψ_slice
      ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      ((hΨ_cd.differentiableOn one_ne_zero).continuousOn.aemeasurable
        ch.flatSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  filter_upwards [huv, haeΨ hu'_grad,
    ae_all_iff.2 fun i : Fin n ↦ ae_all_iff.2 fun j : Fin n ↦
      haeΨ (hu'_hess (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)),
    ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hvy hgy hhy hy
  have hΦΨ : ch.Φ (ch.Ψ y) = y := ch.phi_psi hy.2
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hvy, Function.comp_apply,
    hgy, hΦΨ, ContinuousLinearMap.adjoint_inner_right]
  -- Expand each `⟪D²u'(Ψ y) eᵢ, eⱼ⟫` using `hhy i j` and basis expansion of `DΦ(Ψ y) eᵢ`.
  have hhess_sum :
      ∑ i : Fin n, ∑ j : Fin n, a (ch.Ψ y) i j *
        ⟪Wkp.iteratedGradient 1 u' (ch.Ψ y) (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ =
      ∑ k : Fin n, ∑ l : Fin n, pushedMatrix ch a y k l *
        ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single k 1),
          EuclideanSpace.single l 1⟫_ℝ +
      ⟪∑ i : Fin n, ∑ j : Fin n, a (ch.Ψ y) i j •
          fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1),
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ := by
    have hterm : ∀ i j : Fin n,
        a (ch.Ψ y) i j *
          ⟪Wkp.iteratedGradient 1 u' (ch.Ψ y) (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ =
        ∑ k : Fin n, ∑ l : Fin n,
          a (ch.Ψ y) i j *
            ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1), EuclideanSpace.single k 1⟫_ℝ *
            ⟪fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single j 1), EuclideanSpace.single l 1⟫_ℝ *
            ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single k 1),
              EuclideanSpace.single l 1⟫_ℝ +
        ⟪a (ch.Ψ y) i j •
            fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1),
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ := fun i j ↦ by
      rw [hhy i j, hΦΨ, mul_add]
      congr 1
      · have hexp : ∀ w : EuclideanSpace ℝ (Fin n),
            w = ∑ k : Fin n, ⟪w, EuclideanSpace.single k 1⟫_ℝ • EuclideanSpace.single k 1 := by
          intro w
          conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' w]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [EuclideanSpace.basisFun_apply, real_inner_comm]
        conv_lhs =>
          rw [hexp (fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1)),
            hexp (fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single j 1))]
        simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    simp_rw [hterm, Finset.sum_add_distrib, sum_inner]
    congr 1
    simp_rw [pushedMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hhess_sum, pushedDrift_apply, inner_add_left]
  ring

end ChartPDETransform

end TauCeti.PDE.DirichletW2p
