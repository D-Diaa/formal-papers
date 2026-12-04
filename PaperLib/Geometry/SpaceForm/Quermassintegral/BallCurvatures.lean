module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Space-Form Quermassintegrals: Smoothness and Curvatures of Euclidean and Spherical Balls

Proofs under standard Lean axioms of shared differential-geometric chart helpers and that geodesic
balls in $\mathbb{R}^{n+1}$ and $\mathbb{S}^{n+1}$ are smooth bounded domains with constant
principal curvatures equal to $r^{-1}$ and $\cot r$, respectively.

## Main declarations

* `SpaceForm.isSmoothEuclideanDomain_geodesicBall`,
  `SpaceForm.euclideanPrincipalCurvatures_geodesicBall`.
* `SpaceForm.isSmoothSphereDomain_geodesicBall`,
  `SpaceForm.spherePrincipalCurvatures_geodesicBall`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Linear-Algebraic & Calculus Chart Helpers -/

lemma eigenvalues_smul_id {n : ℕ} (c : ℝ)
    (hSymm : (c • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin n)))).IsSymmetric)
    (i : Fin n) :
    hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i = c := by
  have h := hSymm.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
  have hne : (hSymm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i :
      EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (hSymm.eigenvectorBasis _).orthonormal.ne_zero i
  exact smul_left_injective ℝ hne h.symm

lemma inj_of_isometry_fderiv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] E} (hIso : ∀ v w, ⟪f v, f w⟫ = ⟪v, w⟫) :
    Injective f := fun v w hvw ↦ by
  have h0 : ‖f (v - w)‖ = 0 := by rw [map_sub, hvw, sub_self, norm_zero]
  have h1 : ‖v - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← hIso, real_inner_self_eq_norm_sq, h0, zero_pow two_ne_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

lemma exists_orth_frame {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (hdim : Module.finrank ℝ W = n) :
    ∃ (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (P : E →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ v, L v ∈ W) ∧ (∀ v, P (L v) = v) ∧ (∀ x ∈ W, L (P x) = x) ∧
      (∀ x v, ⟪L v, x⟫ = ⟪v, P x⟫) := by
  let b := stdOrthonormalBasis ℝ W
  let e : Fin n ≃ Fin (Module.finrank ℝ W) := finCongr hdim.symm
  let g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] W :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).trans b.repr.symm
  let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp g.toLinearIsometry
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin n) := L.toContinuousLinearMap.adjoint
  have hAdj : ∀ v x, ⟪L v, x⟫ = ⟪v, P x⟫ := fun v x ↦
    (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap v x).symm
  have hPL : ∀ v, P (L v) = v := fun v ↦ ext_inner_left ℝ fun w ↦ by
    rw [← hAdj, L.inner_map_map]
  have hLP : ∀ x ∈ W, L (P x) = x := fun x hx ↦ by
    obtain ⟨v, hv⟩ : ∃ v, L v = x := ⟨g.symm ⟨x, hx⟩, by
      change ((g (g.symm ⟨x, hx⟩) : W) : E) = x; simp⟩
    rw [← hv, hPL]
  exact ⟨L, P, fun v ↦ (g v).2, hPL, hLP, fun x v ↦ hAdj v x⟩

/-- Spherical/Euclidean hemisphere graph over an isometric `EuclideanSpace ℝ (Fin n)` subspace
`L` in orthogonal unit direction `u` of radius `R`. -/
@[expose] def hemiGraph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (u : E) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : E :=
  L y + Real.sqrt (R ^ 2 - ‖y‖ ^ 2) • u

theorem hemiGraph_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (u : E) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    hemiGraph L u R y = L y + Real.sqrt (R ^ 2 - ‖y‖ ^ 2) • u := rfl

lemma hemiGraph_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (u : E) {R : ℝ} (hR : 0 ≤ R) :
    hemiGraph L u R 0 = R • u := by
  simp [hemiGraph, Real.sqrt_sq hR]

lemma norm_hemiGraph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E} {u : E} (hu : ‖u‖ = 1) (hLu : ∀ v, ⟪L v, u⟫ = 0)
    {R : ℝ} (hR : 0 ≤ R) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ R) :
    ‖hemiGraph L u R y‖ = R := by
  have hsub : 0 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  refine (sq_eq_sq₀ (norm_nonneg _) hR).mp ?_
  rw [hemiGraph, @norm_add_sq_real, inner_smul_right, hLu y, mul_zero, mul_zero, add_zero,
    L.norm_map, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, mul_one,
    Real.sq_sqrt hsub]; ring

lemma contDiffOn_hemiGraph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (u : E) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ⊤ (hemiGraph L u R) (Metric.ball 0 (R / 2)) := by
  have hsq : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖y‖ ^ 2)
      (Metric.ball 0 (R / 2)) :=
    contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn
  have hne : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2),
      R ^ 2 - ‖y‖ ^ 2 ≠ 0 := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy; nlinarith [norm_nonneg y]
  exact L.toContinuousLinearMap.contDiff.contDiffOn.add
    ((hsq.sqrt hne).smul contDiffOn_const)

lemma hasFDerivAt_hemiGraph_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (u : E) {R : ℝ} (hR : 0 < R) :
    HasFDerivAt (hemiGraph L u R) L.toContinuousLinearMap 0 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖y‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have hns := (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).norm_sq
    have hs := (hasFDerivAt_const (R ^ 2) (0 : EuclideanSpace ℝ (Fin n))).sub hns
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (R ^ 2 - ‖y‖ ^ 2))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have hs := (Real.hasDerivAt_sqrt
      (show R ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≠ 0 by simp [hR.ne'])).hasFDerivAt.comp
      0 h1
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have h3 := L.toContinuousLinearMap.hasFDerivAt.add (h2.smul_const u)
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

private lemma fderiv_const_eventually {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} {y : V} {c : F}
    (hg : g =ᶠ[𝓝 y] fun _ ↦ c) : fderiv ℝ g y = 0 := by
  rw [hg.fderiv_eq]; simp

lemma inner_fderiv_hemiGraph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E} {u : E} (hu : ‖u‖ = 1) (hLu : ∀ v, ⟪L v, u⟫ = 0)
    {R : ℝ} (hR : 0 < R) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 (R / 2))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (hemiGraph L u R) y v, hemiGraph L u R y⟫ = 0 := by
  have hd : DifferentiableAt ℝ (hemiGraph L u R) y :=
    ((contDiffOn_hemiGraph L u hR).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have h0 : fderiv ℝ (fun z ↦ ‖hemiGraph L u R z‖ ^ 2) y = 0 :=
    fderiv_const_eventually (c := R ^ 2)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        dsimp only
        rw [norm_hemiGraph hu hLu hR.le (by rw [mem_ball_zero_iff] at hz; linarith)])
  have hns := hd.hasFDerivAt.norm_sq.fderiv
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) (hns.symm.trans h0)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
  rw [real_inner_comm]; linarith

lemma fderiv_linear_comp_const_zero {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : V → E} {r c : ℝ}
    (hr : 0 < r) (hφ : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r)) (ℓ : E →L[ℝ] ℝ)
    (hconst : ∀ y ∈ Metric.ball 0 r, ℓ (φ y) = c) (v w : V) :
    ℓ (fderiv ℝ φ 0 v) = 0 ∧ ℓ (fderiv ℝ (fderiv ℝ φ) 0 v w) = 0 := by
  have heq : (fun y ↦ ℓ (φ y)) =ᶠ[𝓝 (0 : V)] fun _ ↦ c :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) hconst
  have hd : ∀ᶠ y in 𝓝 (0 : V), fderiv ℝ (fun z ↦ ℓ (φ z)) y = ℓ.comp (fderiv ℝ φ y) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with y hy
    exact (ℓ.hasFDerivAt.comp y
      ((hφ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have h1 : ℓ.comp (fderiv ℝ φ 0) = 0 := by
    rw [← hd.self_of_nhds, fderiv_const_eventually heq]
  have hcomp_eq : (fun y ↦ ℓ.comp (fderiv ℝ φ y)) =ᶠ[𝓝 (0 : V)] fun _ ↦ 0 := by
    filter_upwards [hd, heq.eventuallyEq_nhds] with y hyd hyc
    rw [← hyd, fderiv_const_eventually hyc]
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    ((hφ.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp)
  have hcompCLM : HasFDerivAt (fun y ↦ ℓ.comp (fderiv ℝ φ y))
      ((ContinuousLinearMap.compL ℝ V E ℝ ℓ).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 :=
    (ContinuousLinearMap.compL ℝ V E ℝ ℓ).hasFDerivAt.comp 0 hφ'.hasFDerivAt
  have h2 : (ContinuousLinearMap.compL ℝ V E ℝ ℓ).comp (fderiv ℝ (fderiv ℝ φ) 0) = 0 := by
    rw [← hcompCLM.fderiv, fderiv_const_eventually hcomp_eq]
  exact ⟨congrArg (fun F : V →L[ℝ] ℝ ↦ F v) h1,
    congrArg (fun F : V →L[ℝ] V →L[ℝ] ℝ ↦ F v w) h2⟩

lemma snd_fderiv_lorentzForm_self {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanAmbient n} {r c : ℝ} (hr : 0 < r)
    (hφ : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r))
    (hconst : ∀ y ∈ Metric.ball 0 r, TauCeti.lorentzForm (φ y) (φ y) = c)
    (v w : EuclideanSpace ℝ (Fin n)) :
    TauCeti.lorentzForm (φ 0) (fderiv ℝ φ 0 v) = 0 ∧
      TauCeti.lorentzForm (φ 0) (fderiv ℝ (fderiv ℝ φ) 0 v w) =
        -TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by
  let V := EuclideanSpace ℝ (Fin n)
  let M := ℝ × EuclideanAmbient n
  let B : M →L[ℝ] M →L[ℝ] ℝ := TauCeti.lorentzForm
  have hBsymm : ∀ x y, B x y = B y x := fun x y ↦ TauCeti.lorentzForm_comm x y
  have hquad : ∀ᶠ y in 𝓝 (0 : V),
      fderiv ℝ (fun z ↦ B (φ z) (φ z)) y = (2 : ℝ) • (B (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with y hy
    have hdφ :=
      ((hφ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hprod := B.hasFDerivAt_of_bilinear hdφ hdφ
    refine hprod.fderiv.trans (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [hBsymm (φ y), two_mul]
  have heq : (fun z ↦ B (φ z) (φ z)) =ᶠ[𝓝 (0 : V)] fun _ ↦ c :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) hconst
  have h1 : (B (φ 0)).comp (fderiv ℝ φ 0) = 0 := by
    have h0 : (2 : ℝ) • (B (φ 0)).comp (fderiv ℝ φ 0) = 0 := by
      rw [← hquad.self_of_nhds, fderiv_const_eventually heq]
    exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
  have h0ev : (fun y ↦ (B (φ y)).comp (fderiv ℝ φ y)) =ᶠ[𝓝 (0 : V)] fun _ ↦ 0 := by
    filter_upwards [hquad, heq.eventuallyEq_nhds] with y hqy hyc
    have h0 : (2 : ℝ) • (B (φ y)).comp (fderiv ℝ φ y) = 0 := by
      rw [← hqy, fderiv_const_eventually hyc]
    exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
  have hdφ0 :=
    ((hφ.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
  have hdφ'0 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) 0 :=
    (((hφ.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp)).hasFDerivAt
  have hBφ : HasFDerivAt (fun y ↦ B (φ y)) (B.comp (fderiv ℝ φ 0)) 0 :=
    B.hasFDerivAt.comp 0 hdφ0
  have hcomp2 := hBφ.clm_comp hdφ'0
  have h2zero : fderiv ℝ (fun y ↦ (B (φ y)).comp (fderiv ℝ φ y)) 0 = 0 :=
    fderiv_const_eventually h0ev
  have h2eq := congrArg (fun F : V →L[ℝ] V →L[ℝ] ℝ ↦ F v w) (hcomp2.fderiv.symm.trans h2zero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, zero_apply] at h2eq
  refine ⟨congrArg (fun F : V →L[ℝ] ℝ ↦ F v) h1, ?_⟩
  linarith [hBsymm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w)]

lemma eq_zero_of_lorentzForm_orth_frame {n : ℕ} {a b d : ℝ × EuclideanAmbient n}
    {F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanAmbient n}
    (haa : TauCeti.lorentzForm a a = -1) (hbb : TauCeti.lorentzForm b b = 1)
    (hab : TauCeti.lorentzForm a b = 0)
    (haF : ∀ v, TauCeti.lorentzForm a (F v) = 0)
    (hbF : ∀ v, TauCeti.lorentzForm b (F v) = 0)
    (hFF : ∀ v w, TauCeti.lorentzForm (F v) (F w) = ⟪v, w⟫)
    (hda : TauCeti.lorentzForm d a = 0) (hdb : TauCeti.lorentzForm d b = 0)
    (hdF : ∀ v, TauCeti.lorentzForm d (F v) = 0) : d = 0 := by
  let Dom := ℝ × ℝ × EuclideanSpace ℝ (Fin n)
  let M := ℝ × EuclideanAmbient n
  let T : Dom →ₗ[ℝ] M :=
    { toFun := fun q ↦ q.1 • a + q.2.1 • b + F q.2.2
      map_add' := fun p q ↦ by
        change (p.1 + q.1) • a + (p.2.1 + q.2.1) • b + F (p.2.2 + q.2.2) =
          (p.1 • a + p.2.1 • b + F p.2.2) + (q.1 • a + q.2.1 • b + F q.2.2)
        rw [add_smul, add_smul, map_add]; abel
      map_smul' := fun c p ↦ by
        change (c * p.1) • a + (c * p.2.1) • b + F (c • p.2.2) =
          c • (p.1 • a + p.2.1 • b + F p.2.2)
        rw [map_smul, smul_add, smul_add, smul_smul, smul_smul] }
  have hTinj : Injective T := (LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq ↦ by
    have hq0 : q.1 • a + q.2.1 • b + F q.2.2 = 0 := hq
    have h1 : q.1 = 0 := by
      have := congrArg (TauCeti.lorentzForm a) hq0
      simp only [map_add, map_smul, map_zero, haa, hab, haF, smul_eq_mul, mul_zero,
        add_zero] at this
      linarith
    have h2 : q.2.1 = 0 := by
      have := congrArg (TauCeti.lorentzForm b) hq0
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm b a, hab, hbb, hbF,
        smul_eq_mul, mul_zero, zero_add, add_zero, mul_one] at this
      exact this
    have h3 : q.2.2 = 0 := by
      have := congrArg (TauCeti.lorentzForm (F q.2.2)) hq0
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm (F q.2.2) a,
        TauCeti.lorentzForm_comm (F q.2.2) b, haF, hbF, hFF, smul_eq_mul, mul_zero,
        zero_add] at this
      exact inner_self_eq_zero.mp this
    exact Prod.ext h1 (Prod.ext h2 h3))
  have hdim : Module.finrank ℝ Dom = Module.finrank ℝ M := by
    simp only [Dom, M, finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
  have hTsurj : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj
  have hd_all : ∀ x : M, TauCeti.lorentzForm d x = 0 := fun x ↦ by
    obtain ⟨q, rfl⟩ := hTsurj x
    change TauCeti.lorentzForm d (q.1 • a + q.2.1 • b + F q.2.2) = 0
    simp only [map_add, map_smul, smul_eq_mul, hda, hdb, hdF, mul_zero, add_zero]
  have hd1 : d.1 = 0 := by
    have h := hd_all (1, 0)
    rw [TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_eq_zero] at h
    exact h
  have hd2 : d.2 = 0 := by
    have h := hd_all (0, d.2)
    rw [TauCeti.lorentzForm_apply, mul_zero, sub_zero, inner_self_eq_zero] at h
    exact h
  exact Prod.ext hd1 hd2

/-! ### 2. Euclidean Balls: Smoothness and Principal Curvatures -/

/-- Every Euclidean geodesic ball `euclideanGeodesicBall z r` (`r > 0`) is a smooth bounded
domain. -/
theorem isSmoothEuclideanDomain_geodesicBall {n : ℕ} (z : EuclideanAmbient n) {r : ℝ}
    (hr : 0 < r) : IsSmoothEuclideanDomain (euclideanGeodesicBall z r) := by
  rw [isSmoothEuclideanDomain_iff, euclideanGeodesicBall_def]
  refine ⟨isCompact_closedBall z r,
    ⟨z, Metric.ball_subset_interior_closedBall (mem_ball_self hr)⟩, fun p hp ↦ ?_⟩
  rw [frontier_closedBall z hr.ne', mem_sphere_iff_norm] at hp
  set u : EuclideanAmbient n := r⁻¹ • (p - z)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hp, inv_mul_cancel₀ hr.ne']
  have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hu), finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨L, P, hLW, hPL, hLP, hAdj⟩ := exists_orth_frame (ℝ ∙ u)ᗮ hdim
  have hLu : ∀ v, ⟪L v, u⟫ = 0 := fun v ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hLW v)
  have hPu : P u = 0 := ext_inner_left ℝ fun v ↦ by rw [← hAdj, hLu v, inner_zero_right]
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun y ↦ z + hemiGraph L u r y
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun y ↦ r⁻¹ • hemiGraph L u r y
  let U : Set (EuclideanAmbient n) :=
    {x | r / 2 < ‖x - z‖ ∧ ‖x - z‖ < 3 * r / 2 ∧ 0 < ⟪x - z, u⟫ ∧ 2 * ‖P (x - z)‖ < ‖x - z‖}
  have hsc : ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      hemiGraph L u r y + s • (r⁻¹ • hemiGraph L u r y) =
        ((r + s) / r) • hemiGraph L u r y := fun y s ↦ by
    rw [smul_smul]; nth_rw 1 [← one_smul ℝ (hemiGraph L u r y)]; rw [← add_smul]
    congr 1; field_simp [hr.ne']
  refine ⟨φ, ν, r / 2, half_pos hr, r / 2, half_pos hr, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · have hcSub : Continuous (fun x : EuclideanAmbient n ↦ x - z) :=
      continuous_id.sub continuous_const
    have ho1 : IsOpen {x : EuclideanAmbient n | r / 2 < ‖x - z‖} :=
      isOpen_lt continuous_const hcSub.norm
    have ho2 : IsOpen {x : EuclideanAmbient n | ‖x - z‖ < 3 * r / 2} :=
      isOpen_lt hcSub.norm continuous_const
    have ho3 : IsOpen {x : EuclideanAmbient n | 0 < ⟪x - z, u⟫} :=
      isOpen_lt continuous_const (hcSub.inner continuous_const)
    have ho4 : IsOpen {x : EuclideanAmbient n | 2 * ‖P (x - z)‖ < ‖x - z‖} :=
      isOpen_lt (continuous_const.mul (P.continuous.comp hcSub).norm) hcSub.norm
    exact ho1.inter (ho2.inter (ho3.inter ho4))
  · have hpeq : p - z = r • u := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [hpeq, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; exact hr
    · rw [hpeq, map_smul, hPu, smul_zero, norm_zero, mul_zero, norm_smul,
        Real.norm_of_nonneg hr.le, hu, mul_one]; exact hr
  · simp [φ, hemiGraph_zero L u hr.le, u, smul_smul, mul_inv_cancel₀ hr.ne']
  · exact contDiffOn_const.add (contDiffOn_hemiGraph L u hr)
  · exact (contDiffOn_const (c := r⁻¹)).smul (contDiffOn_hemiGraph L u hr)
  · intro y hy
    have hyn : ‖y‖ < r / 2 := mem_ball_zero_iff.mp hy
    have hnh := norm_hemiGraph hu hLu hr.le (by linarith)
    refine ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnh,
        inv_mul_cancel₀ hr.ne'], fun v ↦ ?_⟩
    have hf : fderiv ℝ φ y = fderiv ℝ (hemiGraph L u r) y := by
      have hd := (hasFDerivAt_const z y).add (((contDiffOn_hemiGraph L u hr).contDiffAt
        (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      refine hd.fderiv.trans (ContinuousLinearMap.ext fun w ↦ ?_); simp
    rw [hf, inner_smul_right, inner_fderiv_hemiGraph hu hLu hr hy v, mul_zero]
  · intro v w
    have hf : fderiv ℝ φ 0 = L.toContinuousLinearMap := by
      have hd := (hasFDerivAt_const z (0 : EuclideanSpace ℝ (Fin n))).add
        (hasFDerivAt_hemiGraph_zero L u hr)
      refine hd.fderiv.trans (ContinuousLinearMap.ext fun x ↦ ?_); simp
    rw [hf]; exact L.inner_map_map v w
  · intro q₁ hq₁ q₂ hq₂ heq
    have hr1 : 0 < r + q₁.2 := by linarith [hq₁.2.1]
    have hr2 : 0 < r + q₂.2 := by linarith [hq₂.2.1]
    have hnh1 := norm_hemiGraph hu hLu hr.le (by have := mem_ball_zero_iff.mp hq₁.1; linarith)
    have hnh2 := norm_hemiGraph hu hLu hr.le (by have := mem_ball_zero_iff.mp hq₂.1; linarith)
    have hsub : ((r + q₁.2) / r) • hemiGraph L u r q₁.1 =
        ((r + q₂.2) / r) • hemiGraph L u r q₂.1 := by
      have h1 := congrArg (· - z) heq
      simp only [φ, ν, add_assoc, add_sub_cancel_left] at h1
      simpa only [hsc] using h1
    have hs_eq : q₁.2 = q₂.2 := by
      have hn := congrArg norm hsub
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hr1.le hr.le),
        Real.norm_of_nonneg (div_nonneg hr2.le hr.le), hnh1, hnh2,
        div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne'] at hn
      linarith
    have hh_eq : hemiGraph L u r q₁.1 = hemiGraph L u r q₂.1 :=
      smul_right_injective _ (div_pos hr1 hr).ne' (hs_eq ▸ hsub)
    have hy_eq : q₁.1 = q₂.1 := by
      have := congrArg P hh_eq
      simp only [hemiGraph, map_add, map_smul, hPL, hPu, smul_zero, add_zero] at this
      exact this
    exact Prod.ext hy_eq hs_eq
  · ext x; constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs1, hs2⟩, rfl⟩
      have hyn : ‖y‖ < r / 2 := mem_ball_zero_iff.mp hy
      have hnh := norm_hemiGraph hu hLu hr.le (by linarith)
      have hscx : φ y + s • ν y - z = ((r + s) / r) • hemiGraph L u r y := by
        simp only [φ, ν, add_assoc, add_sub_cancel_left]; exact hsc y s
      have hrs : 0 < r + s := by linarith
      have hnx : ‖φ y + s • ν y - z‖ = r + s := by
        rw [hscx, norm_smul, Real.norm_of_nonneg (div_nonneg hrs.le hr.le), hnh,
          div_mul_cancel₀ _ hr.ne']
      have hPx : P (φ y + s • ν y - z) = ((r + s) / r) • y := by
        rw [hscx, map_smul, hemiGraph, map_add, map_smul, hPL, hPu, smul_zero, add_zero]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · rw [hscx, real_inner_smul_left, hemiGraph, inner_add_left, hLu y, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        exact mul_pos (div_pos hrs hr) (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y]))
      · rw [hPx, norm_smul, Real.norm_of_nonneg (div_nonneg hrs.le hr.le), hnx]
        have : 2 * ((r + s) / r * ‖y‖) < (r + s) / r * r := by
          have := mul_lt_mul_of_pos_left hyn (div_pos hrs hr); linarith
        rwa [div_mul_cancel₀ _ hr.ne'] at this
    · rintro ⟨h1, h2, h3, h4⟩
      set R := ‖x - z‖
      have hR : 0 < R := by linarith
      set y : EuclideanSpace ℝ (Fin n) := (r / R) • P (x - z)
      set s : ℝ := R - r
      have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hR.le)]
        have : r / R * ‖P (x - z)‖ < r / R * (R / 2) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hr hR)
        rwa [show r / R * (R / 2) = r / 2 by field_simp [hR.ne']] at this
      have hdec : x - z = L (P (x - z)) + ⟪x - z, u⟫ • u := by
        have hmem : (x - z) - ⟪x - z, u⟫ • u ∈ (ℝ ∙ u)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
        have h1' := hLP _ hmem
        rw [map_sub, map_smul, hPu, smul_zero, sub_zero] at h1'
        exact eq_add_of_sub_eq h1'.symm
      have hsq_in : ⟪x - z, u⟫ ^ 2 = R ^ 2 - ‖P (x - z)‖ ^ 2 := by
        have h := congrArg (fun v ↦ ‖v‖ ^ 2) hdec
        rw [@norm_add_sq_real, inner_smul_right, hLu _, mul_zero, mul_zero, add_zero, L.norm_map,
          norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs] at h
        linarith
      have hsqrt : Real.sqrt (r ^ 2 - ‖y‖ ^ 2) = (r / R) * ⟪x - z, u⟫ := by
        refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg hr.le hR.le) h3.le)).mp ?_
        rw [Real.sq_sqrt (by have := mem_ball_zero_iff.mp hy; nlinarith [norm_nonneg y]),
          norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hR.le), mul_pow, mul_pow, hsq_in]
        field_simp [hR.ne']
      refine ⟨(y, s), ⟨hy, by linarith, by linarith⟩, ?_⟩
      change z + hemiGraph L u r y + s • (r⁻¹ • hemiGraph L u r y) = x
      have hsc' : hemiGraph L u r y + s • (r⁻¹ • hemiGraph L u r y) =
          (R / r) • hemiGraph L u r y := by
        rw [hsc y s]; congr 1; dsimp only [s]; ring
      rw [add_assoc, hsc', hemiGraph, map_smul, hsqrt, smul_add, smul_smul, smul_smul,
        show R / r * (r / R) = 1 by field_simp [hr.ne', hR.ne'], one_smul,
        show R / r * (r / R * ⟪x - z, u⟫) = ⟪x - z, u⟫ by field_simp [hr.ne', hR.ne'], ← hdec,
        add_sub_cancel]
  · intro y hy s hs
    have hnh := norm_hemiGraph hu hLu hr.le (by have := mem_ball_zero_iff.mp hy; linarith)
    have hscx : φ y + s • ν y - z = ((r + s) / r) • hemiGraph L u r y := by
      simp only [φ, ν, add_assoc, add_sub_cancel_left]; exact hsc y s
    have hrs : 0 < r + s := by linarith [hs.1]
    rw [mem_closedBall, dist_eq_norm, hscx, norm_smul,
      Real.norm_of_nonneg (div_nonneg hrs.le hr.le), hnh, div_mul_cancel₀ _ hr.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every principal curvature of a Euclidean geodesic sphere of radius `r > 0` equals `r⁻¹`. -/
theorem euclideanPrincipalCurvatures_geodesicBall {n : ℕ} (z : EuclideanAmbient n) {r : ℝ}
    (hr : 0 < r) {p : EuclideanAmbient n} (hp : p ∈ frontier (euclideanGeodesicBall z r))
    (i : Fin n) : euclideanPrincipalCurvatures (euclideanGeodesicBall z r) p i = r⁻¹ := by
  have hEx : ∃ φ ν, IsEuclideanBoundaryChart (euclideanGeodesicBall z r) p φ ν :=
    (isSmoothEuclideanDomain_geodesicBall z hr).2.2 p hp
  obtain ⟨φ, ν, hc, hSymm, heq_eig⟩ := euclideanPrincipalCurvatures_spec _ p hEx
  rw [heq_eig]
  set rc := hc.choose
  have hrc : 0 < rc := hc.choose_spec.1
  set δ := hc.choose_spec.2.choose
  have hδ : 0 < δ := hc.choose_spec.2.choose_spec.1
  have htup := hc.choose_spec.2.choose_spec.2.choose_spec
  have hφdiff : ContDiffOn ℝ ⊤ φ (Metric.ball 0 rc) := htup.2.2.2.1
  have hν_orth := htup.2.2.2.2.2.1
  have hIso := htup.2.2.2.2.2.2.1
  have hmem := htup.2.2.2.2.2.2.2.2.2
  have hbd_norm : ∀ y ∈ Metric.ball 0 rc, ‖φ y - z‖ = r := fun y hy ↦ by
    have hle : ‖φ y - z‖ ≤ r := by
      have := (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl
      simpa [euclideanGeodesicBall_def, mem_closedBall, dist_eq_norm] using this
    refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    set s := min (δ / 2) ε
    have hs_pos : 0 < s := lt_min (half_pos hδ) hε
    have hout : ¬ (φ y + s • ν y ∈ euclideanGeodesicBall z r) := by
      rw [hmem y hy s ⟨by linarith [min_le_left (δ / 2) ε],
        (min_le_left (δ / 2) ε).trans_lt (by linarith)⟩]; linarith
    rw [euclideanGeodesicBall_def, mem_closedBall, dist_eq_norm, not_le] at hout
    have htri : ‖φ y + s • ν y - z‖ ≤ ‖φ y - z‖ + s := by
      rw [show φ y + s • ν y - z = (φ y - z) + s • ν y by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, (hν_orth y hy).1, mul_one]
    linarith [min_le_right (δ / 2) ε]
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφdiff.contDiffAt (Metric.ball_mem_nhds 0 hrc)).of_le (by simp)
  have hInj : Injective (fderiv ℝ φ 0) := inj_of_isometry_fderiv hIso
  have hconst_sq :
      (fun y ↦ ‖φ y - z‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ r ^ 2 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrc) fun y hy ↦ by
      dsimp only; rw [hbd_norm y hy]
  have h1st : ∀ v, ⟪φ 0 - z, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    have h0 := fderiv_const_eventually hconst_sq
    have hd := ((hφ2.differentiableAt (by simp)).hasFDerivAt.sub_const z).norm_sq
    have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) (hd.fderiv.symm.trans h0)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    linarith
  have hrange : φ 0 - z ∈ (fderiv ℝ φ 0).rangeᗮ := fun w hw ↦ by
    rcases hw with ⟨v, rfl⟩; rw [real_inner_comm]; exact h1st v
  have hν0_mem : ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := fun w hw ↦ by
    rcases hw with ⟨v, rfl⟩; exact (hν_orth 0 (mem_ball_self hrc)).2 v
  have hν0_norm : ‖ν 0‖ = 1 := (hν_orth 0 (mem_ball_self hrc)).1
  have hdim_orth : Module.finrank ℝ (fderiv ℝ φ 0).rangeᗮ = 1 := by
    have h1 := (fderiv ℝ φ 0).range.finrank_add_finrank_orthogonal
    have h2 : Module.finrank ℝ (fderiv ℝ φ 0).range = n := by
      rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace_fin]
    rw [h2, finrank_euclideanSpace_fin] at h1; omega
  have hprop : φ 0 - z = ⟪φ 0 - z, ν 0⟫ • ν 0 := by
    have hspan : Submodule.span ℝ {ν 0} = (fderiv ℝ φ 0).rangeᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hν0_mem))
        (by rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν0_norm), hdim_orth])
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hrange) with ⟨c, hc⟩
    have hc_eq : c = ⟪φ 0 - z, ν 0⟫ := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hν0_norm, one_pow, mul_one]
    rw [← hc_eq, hc]
  have hsign : ⟪φ 0 - z, ν 0⟫ = r := by
    have hsq : ⟪φ 0 - z, ν 0⟫ ^ 2 = r ^ 2 := by
      have h := congrArg (fun v ↦ ‖v‖ ^ 2) hprop
      rw [hbd_norm 0 (mem_ball_self hrc), norm_smul, hν0_norm, mul_one, Real.norm_eq_abs,
        sq_abs] at h
      exact h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      set s := min (δ / 2) (r / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hr)
      have hin : φ 0 + s • ν 0 ∈ euclideanGeodesicBall z r := by
        rw [euclideanGeodesicBall_def, mem_closedBall, dist_eq_norm,
          show φ 0 + s • ν 0 - z = (s - r) • ν 0 by
            rw [show φ 0 + s • ν 0 - z = (φ 0 - z) + s • ν 0 by abel, hprop, h, ← add_smul]
            congr 1; ring,
          norm_smul, hν0_norm, mul_one, Real.norm_eq_abs,
          abs_of_neg (by linarith [min_le_right (δ / 2) (r / 2)])]
        linarith
      linarith [(hmem 0 (mem_ball_self hrc) s ⟨by linarith [min_le_left (δ / 2) (r / 2)],
        (min_le_left (δ / 2) (r / 2)).trans_lt (by linarith)⟩).mp hin]
  have hS : TauCeti.shapeOperator φ 0 (-ν 0) = r⁻¹ • LinearMap.id := by
    have h2nd : ∀ v w, fderiv ℝ (fderiv ℝ fun y ↦ ‖φ y - z‖ ^ 2) 0 v w = 0 := fun v w ↦ by
      have h1 : fderiv ℝ (fun y ↦ ‖φ y - z‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
          fun _ ↦ 0 := by
        filter_upwards [hconst_sq.eventuallyEq_nhds] with y hy; exact fderiv_const_eventually hy
      rw [fderiv_const_eventually h1]; rfl
    have hzφ : z - φ 0 = r • (-ν 0) := by
      rw [show z - φ 0 = -(φ 0 - z) by abel, hprop, hsign, smul_neg]
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    have hh :=
      TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply_eq_inner_shapeOperator hφ2 hInj hrange v w
    rw [h2nd v w, hzφ, TauCeti.shapeOperator_smul, hIso, inner_sub_left,
      LinearMap.smul_apply, real_inner_smul_left] at hh
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
    field_simp [hr.ne']; linarith
  have hSymm' : (r⁻¹ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin n)))).IsSymmetric := by
    rw [← hS]; exact hSymm
  have heig := eigenvalues_smul_id r⁻¹ hSymm' i
  have hcongr : hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i =
      hSymm'.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
    congr 1
  exact hcongr.trans heig

/-! ### 3. Spherical Balls: Smoothness and Principal Curvatures -/

/-- Every spherical geodesic ball `sphereGeodesicBall z r` (`0 < r < π`) is a smooth bounded
domain in `𝕊^{n+1}`. -/
theorem isSmoothSphereDomain_geodesicBall {n : ℕ} (z : SphereAmbient n) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) : IsSmoothSphereDomain (sphereGeodesicBall z r) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hfr_dist : ∀ p ∈ frontier (Metric.closedBall z r), dist p z = r := fun p hp ↦ by
    have hle : dist p z ≤ r := mem_closedBall.mp (isClosed_closedBall.frontier_subset hp)
    exact le_antisymm hle (not_lt.mp fun hlt ↦ hp.2 (Metric.ball_subset_interior_closedBall hlt))
  rw [isSmoothSphereDomain_iff, sphereGeodesicBall_def]
  refine ⟨isClosed_closedBall.isCompact,
    ⟨z, Metric.ball_subset_interior_closedBall (mem_ball_self hr0)⟩, fun p hp ↦ ?_⟩
  have hdpz : dist p z = r := hfr_dist p hp
  have hpz : ⟪(p.val : E), (z.val : E)⟫ = Real.cos r := by
    have := SphereSpace.cos_sqrt_mul_dist zero_lt_one p z; simpa [hdpz] using this.symm
  set u : E := (Real.sin r)⁻¹ • ((p.val : E) - Real.cos r • (z.val : E))
  have huz : ⟪u, (z.val : E)⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_left, hpz, real_inner_smul_left,
      real_inner_self_eq_norm_sq, z.norm_val, one_pow, mul_one, sub_self, mul_zero]
  have huz' : ⟪(z.val : E), u⟫ = 0 := by rw [real_inner_comm]; exact huz
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_
    rw [one_pow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), mul_pow,
      @norm_sub_sq_real, p.norm_val, norm_smul, z.norm_val, Real.norm_eq_abs, mul_one,
      inner_smul_right, hpz, sq_abs, inv_pow]
    field_simp [hsin.ne']; linarith [Real.sin_sq_add_cos_sq r]
  let S : Submodule ℝ E := Submodule.span ℝ {(z.val : E), u}
  have hdimS : Module.finrank ℝ S = 2 := by
    have hli : LinearIndependent ℝ ![(z.val : E), u] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      have hsum : g 0 • (z.val : E) + g 1 • u = 0 := by simpa [Fin.sum_univ_two] using hg
      fin_cases i
      · have := congrArg (fun v ↦ ⟪v, (z.val : E)⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, z.norm_val,
          one_pow, mul_one, huz, mul_zero, add_zero, inner_zero_left] at this
        exact this
      · have := congrArg (fun v ↦ ⟪v, u⟫) hsum
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, huz', mul_zero, zero_add,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one, inner_zero_left] at this
        exact this
    have hrange : ({(z.val : E), u} : Set E) = Set.range ![(z.val : E), u] := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
    have hdim_range : Module.finrank ℝ (Submodule.span ℝ (Set.range ![(z.val : E), u])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hspan_eq : S = Submodule.span ℝ (Set.range ![(z.val : E), u]) := by
      dsimp only [S]; rw [hrange]
    exact (LinearEquiv.ofEq S _ hspan_eq).finrank_eq.trans hdim_range
  have hdimW : Module.finrank ℝ Sᗮ = n := by
    have h := S.finrank_add_finrank_orthogonal
    rw [hdimS, finrank_euclideanSpace_fin] at h; omega
  obtain ⟨L, P, hLW, hPL, hLP, hAdj⟩ := exists_orth_frame Sᗮ hdimW
  have hLz : ∀ v, ⟪L v, (z.val : E)⟫ = 0 := fun v ↦
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) (hLW v)
  have hLu : ∀ v, ⟪L v, u⟫ = 0 := fun v ↦
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) (hLW v)
  have hPz : P (z.val : E) = 0 := ext_inner_left ℝ fun v ↦ by rw [← hAdj, hLz v, inner_zero_right]
  have hPu : P u = 0 := ext_inner_left ℝ fun v ↦ by rw [← hAdj, hLu v, inner_zero_right]
  set δ := min r (Real.pi - r) / 2
  have hδ : 0 < δ := half_pos (lt_min hr0 (sub_pos.mpr hrpi))
  have hmin1 : 0 < r - δ := by have := min_le_left r (Real.pi - r); dsimp only [δ]; linarith
  have hmin2 : r + δ < Real.pi := by
    have := min_le_right r (Real.pi - r); dsimp only [δ]; linarith
  let φ : EuclideanSpace ℝ (Fin n) → E :=
    fun y ↦ Real.cos r • (z.val : E) + hemiGraph L u (Real.sin r) y
  let ν : EuclideanSpace ℝ (Fin n) → E :=
    fun y ↦ -Real.sin r • (z.val : E) + (Real.cos r / Real.sin r) • hemiGraph L u (Real.sin r) y
  let U : Set (SphereAmbient n) :=
    {x | r - δ < dist x z ∧ dist x z < r + δ ∧ 0 < ⟪(x.val : E), u⟫ ∧
      2 * ‖P (x.val : E)‖ < Real.sin (dist x z)}
  have hcont_val : Continuous (fun x : SphereAmbient n ↦ (x.val : E)) := by
    simpa only [comp_def, SphereSpace.toSphereHomeomorph_apply] using
      continuous_subtype_val.comp (SphereSpace.toSphereHomeomorph (n + 1) 1).continuous
  have hcomb : ∀ y s, Real.cos s • φ y + Real.sin s • ν y =
      Real.cos (r + s) • (z.val : E) +
        (Real.sin (r + s) / Real.sin r) • hemiGraph L u (Real.sin r) y := fun y s ↦ by
    dsimp only [φ, ν]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      ← add_smul]
    congr 1
    · congr 1; rw [Real.cos_add]; ring
    · congr 1; rw [Real.sin_add]; field_simp [hsin.ne']
  have hhz : ∀ y, ⟪hemiGraph L u (Real.sin r) y, (z.val : E)⟫ = 0 := fun y ↦ by
    rw [hemiGraph, inner_add_left, hLz y, zero_add, real_inner_smul_left, huz, mul_zero]
  refine ⟨φ, ν, Real.sin r / 2, half_pos hsin, δ, hδ, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ho1 : IsOpen {x : SphereAmbient n | r - δ < dist x z} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have ho2 : IsOpen {x : SphereAmbient n | dist x z < r + δ} :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    have ho3 : IsOpen {x : SphereAmbient n | 0 < ⟪(x.val : E), u⟫} :=
      isOpen_lt continuous_const (hcont_val.inner continuous_const)
    have ho4 : IsOpen {x : SphereAmbient n | 2 * ‖P (x.val : E)‖ < Real.sin (dist x z)} :=
      isOpen_lt (continuous_const.mul (P.continuous.comp hcont_val).norm)
        (Real.continuous_sin.comp (continuous_id.dist continuous_const))
    exact ho1.inter (ho2.inter (ho3.inter ho4))
  · have hp_eq : (p.val : E) = Real.cos r • (z.val : E) + Real.sin r • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel
    have hPp : P (p.val : E) = 0 := by
      rw [hp_eq, map_add, map_smul, map_smul, hPz, hPu, smul_zero, smul_zero, add_zero]
    have hpu : ⟪(p.val : E), u⟫ = Real.sin r := by
      rw [hp_eq, inner_add_left, real_inner_smul_left, huz', mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    exact ⟨by linarith, by linarith, by rw [hpu]; exact hsin,
      by rw [hPp, norm_zero, mul_zero, hdpz]; exact hsin⟩
  · rw [show φ 0 = Real.cos r • (z.val : E) + hemiGraph L u (Real.sin r) 0 from rfl,
      hemiGraph_zero L u hsin.le]
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel
  · exact contDiffOn_const.add (contDiffOn_hemiGraph L u hsin)
  · exact contDiffOn_const.add
      ((contDiffOn_const (c := Real.cos r / Real.sin r)).smul (contDiffOn_hemiGraph L u hsin))
  · intro y hy
    have hyn : ‖y‖ < Real.sin r / 2 := mem_ball_zero_iff.mp hy
    have hnh := norm_hemiGraph hu hLu hsin.le (by linarith)
    have hhz' : ⟪(z.val : E), hemiGraph L u (Real.sin r) y⟫ = 0 := by
      rw [real_inner_comm]; exact hhz y
    have hφ1 : ‖φ y‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow]; change ‖Real.cos r • (z.val : E) + hemiGraph L u (Real.sin r) y‖ ^ 2 = 1
      rw [@norm_add_sq_real, real_inner_smul_left, hhz', mul_zero, mul_zero, add_zero,
        norm_smul, z.norm_val, mul_one, Real.norm_eq_abs, sq_abs, hnh]
      exact Real.cos_sq_add_sin_sq r)
    have hν1 : ‖ν y‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow]; change ‖-Real.sin r • (z.val : E) +
        (Real.cos r / Real.sin r) • hemiGraph L u (Real.sin r) y‖ ^ 2 = 1
      rw [@norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hhz', mul_zero, mul_zero,
        mul_zero, add_zero, norm_smul, norm_smul, z.norm_val, mul_one, hnh, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, div_pow]
      field_simp [hsin.ne']; linarith [Real.sin_sq_add_cos_sq r])
    have hφν : ⟪φ y, ν y⟫ = 0 := by
      change ⟪Real.cos r • (z.val : E) + hemiGraph L u (Real.sin r) y,
        -Real.sin r • (z.val : E) + (Real.cos r / Real.sin r) • hemiGraph L u (Real.sin r) y⟫ = 0
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, z.norm_val, hnh, hhz y, hhz']
      field_simp [hsin.ne']; ring
    refine ⟨hφ1, hν1, hφν, fun v ↦ ?_⟩
    have hf : fderiv ℝ φ y = fderiv ℝ (hemiGraph L u (Real.sin r)) y := by
      have hd := (hasFDerivAt_const (Real.cos r • (z.val : E)) y).add
        (((contDiffOn_hemiGraph L u hsin).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt
      refine hd.fderiv.trans (ContinuousLinearMap.ext fun w ↦ ?_); simp
    have hfz : ⟪fderiv ℝ (hemiGraph L u (Real.sin r)) y v, (z.val : E)⟫ = 0 := by
      have hconst : (fun w ↦ ⟪(z.val : E), hemiGraph L u (Real.sin r) w⟫) =ᶠ[𝓝 y] fun _ ↦ 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w _ ↦ by
          dsimp only; rw [real_inner_comm]; exact hhz w
      have hd := ((innerSL ℝ (z.val : E)).hasFDerivAt.comp y
        (((contDiffOn_hemiGraph L u hsin).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
      have hval := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
        (hd.symm.trans (fderiv_const_eventually hconst))
      simpa [real_inner_comm (z.val : E)] using hval
    rw [hf]; change ⟪fderiv ℝ (hemiGraph L u (Real.sin r)) y v,
      -Real.sin r • (z.val : E) + (Real.cos r / Real.sin r) • hemiGraph L u (Real.sin r) y⟫ = 0
    rw [inner_add_right, inner_smul_right, inner_smul_right, hfz,
      inner_fderiv_hemiGraph hu hLu hsin hy v, mul_zero, mul_zero, add_zero]
  · intro v w
    have hf : fderiv ℝ φ 0 = L.toContinuousLinearMap := by
      have hd := (hasFDerivAt_const (Real.cos r • (z.val : E))
        (0 : EuclideanSpace ℝ (Fin n))).add (hasFDerivAt_hemiGraph_zero L u hsin)
      refine hd.fderiv.trans (ContinuousLinearMap.ext fun x ↦ ?_); simp
    rw [hf]; exact L.inner_map_map v w
  · intro x hx
    rcases hx with ⟨h1, h2, h3, h4⟩
    set t := dist x z
    have ht0 : 0 < t := hmin1.trans h1
    have htpi : t < Real.pi := h2.trans hmin2
    have hsint : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
    set y : EuclideanSpace ℝ (Fin n) := (Real.sin r / Real.sin t) • P (x.val : E)
    set s : ℝ := t - r
    have hxz : ⟪(x.val : E), (z.val : E)⟫ = Real.cos t := by
      have := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z; simpa using this.symm
    have hzx : ⟪(z.val : E), (x.val : E)⟫ = Real.cos t := by rw [real_inner_comm]; exact hxz
    have hux : ⟪u, (x.val : E)⟫ = ⟪(x.val : E), u⟫ := real_inner_comm (x.val : E) u
    have hdec :
        (x.val : E) = L (P (x.val : E)) + Real.cos t • (z.val : E) + ⟪(x.val : E), u⟫ • u := by
      have hmem : (x.val : E) - Real.cos t • (z.val : E) - ⟪(x.val : E), u⟫ • u ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw; rcases Submodule.mem_span_pair.mp hw with ⟨a, b, rfl⟩
        have hz_orth : ⟪(x.val : E) - Real.cos t • (z.val : E) - ⟪(x.val : E), u⟫ • u,
            (z.val : E)⟫ = 0 := by
          simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, z.norm_val,
            hxz, huz, one_pow, mul_one, mul_zero, sub_self]
        have hu_orth : ⟪(x.val : E) - Real.cos t • (z.val : E) - ⟪(x.val : E), u⟫ • u, u⟫ =
            0 := by
          simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, huz',
            one_pow, mul_one, mul_zero, sub_zero, sub_self]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm _ (z.val : E), hz_orth, real_inner_comm _ u, hu_orth,
          mul_zero, mul_zero, add_zero]
      have hLP' := hLP _ hmem
      simp only [map_sub, map_smul, hPz, hPu, smul_zero, sub_zero] at hLP'
      have h2' : (x.val : E) - (Real.cos t • (z.val : E) + ⟪(x.val : E), u⟫ • u) =
          L (P (x.val : E)) := by rw [sub_sub] at hLP'; exact hLP'.symm
      calc
        (x.val : E) = L (P (x.val : E)) + (Real.cos t • (z.val : E) + ⟪(x.val : E), u⟫ • u) :=
          eq_add_of_sub_eq h2'
        _ = L (P (x.val : E)) + Real.cos t • (z.val : E) + ⟪(x.val : E), u⟫ • u := by abel
    have hxu_sq : ⟪(x.val : E), u⟫ ^ 2 = Real.sin t ^ 2 - ‖P (x.val : E)‖ ^ 2 := by
      have h := congrArg (fun v ↦ ‖v‖ ^ 2) hdec
      have ho1 : ⟪L (P (x.val : E)) + Real.cos t • (z.val : E), ⟪(x.val : E), u⟫ • u⟫ = 0 := by
        simp only [inner_add_left, inner_smul_right, real_inner_smul_left, hLu _, huz',
          mul_zero, add_zero]
      have ho2 : ⟪L (P (x.val : E)), Real.cos t • (z.val : E)⟫ = 0 := by
        rw [inner_smul_right, hLz _, mul_zero]
      rw [x.norm_val, one_pow, @norm_add_sq_real, ho1, @norm_add_sq_real, ho2, L.norm_map,
        norm_smul, norm_smul, z.norm_val, hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at h
      linarith [Real.sin_sq_add_cos_sq t]
    have hy_ball : y ∈ Metric.ball 0 (Real.sin r / 2) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hsin.le hsint.le)]
      have := mul_lt_mul_of_pos_left (show ‖P (x.val : E)‖ < Real.sin t / 2 by linarith)
        (div_pos hsin hsint)
      rwa [show Real.sin r / Real.sin t * (Real.sin t / 2) = Real.sin r / 2 by
        field_simp [hsint.ne']] at this
    have hsqrt : Real.sqrt (Real.sin r ^ 2 - ‖y‖ ^ 2) =
        (Real.sin r / Real.sin t) * ⟪(x.val : E), u⟫ := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg hsin.le hsint.le) h3.le)).mp ?_
      rw [Real.sq_sqrt (by have := mem_ball_zero_iff.mp hy_ball; nlinarith [norm_nonneg y]),
        norm_smul, Real.norm_of_nonneg (div_nonneg hsin.le hsint.le), mul_pow, mul_pow, hxu_sq]
      field_simp [hsint.ne']
    refine ⟨(y, s), ⟨⟨hy_ball, by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [hcomb y s, show r + s = t by dsimp only [s]; ring, hemiGraph, map_smul, hsqrt,
        smul_add, smul_smul, smul_smul,
        show Real.sin t / Real.sin r * (Real.sin r / Real.sin t) = 1 by
          field_simp [hsin.ne', hsint.ne'], one_smul,
        show Real.sin t / Real.sin r * (Real.sin r / Real.sin t * ⟪(x.val : E), u⟫) =
          ⟪(x.val : E), u⟫ by field_simp [hsin.ne', hsint.ne']]
      exact hdec.trans (by abel)
    · rintro ⟨y', s'⟩ ⟨⟨hy', hs'1, hs'2⟩, hxeq⟩
      rw [hcomb y' s'] at hxeq
      have hts' : r + s' = t := by
        have hin := congrArg (fun v ↦ ⟪v, (z.val : E)⟫) hxeq
        rw [hxz, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, z.norm_val,
          one_pow, mul_one, real_inner_smul_left, hhz y', mul_zero, add_zero] at hin
        have h1' : 0 ≤ r + s' := by linarith
        have h2' : r + s' ≤ Real.pi := by linarith
        exact Real.injOn_cos ⟨h1', h2'⟩ ⟨ht0.le, htpi.le⟩ hin.symm
      have hy'eq : y' = y := by
        have hP := congrArg P hxeq
        rw [map_add, map_smul, map_smul, hPz, smul_zero, zero_add, hemiGraph, map_add, map_smul,
          hPL, hPu, smul_zero, add_zero, hts'] at hP
        have := congrArg ((Real.sin r / Real.sin t) • ·) hP
        simp only [smul_smul, show Real.sin r / Real.sin t * (Real.sin t / Real.sin r) = 1 by
          field_simp [hsin.ne', hsint.ne'], one_smul] at this
        exact this.symm
      exact Prod.ext hy'eq (by linarith)
  · intro y hy s hs x hxeq
    rw [hcomb y s] at hxeq
    have hrs0 : 0 < r + s := by linarith [hs.1, hmin1]
    have hrspi : r + s < Real.pi := by linarith [hs.2, hmin2]
    have hsinrs : 0 < Real.sin (r + s) := Real.sin_pos_of_pos_of_lt_pi hrs0 hrspi
    have hdist : dist x z = r + s := by
      have hcos := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z
      rw [Real.sqrt_one, one_mul, hxeq, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, z.norm_val, one_pow, mul_one, real_inner_smul_left, hhz y,
        mul_zero, add_zero] at hcos
      have hx_le : dist x z ≤ Real.pi := by
        simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one x z
      exact Real.injOn_cos ⟨dist_nonneg, hx_le⟩ ⟨hrs0.le, hrspi.le⟩ hcos
    have hyn : ‖y‖ < Real.sin r / 2 := mem_ball_zero_iff.mp hy
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2], ?_, ?_⟩, ?_⟩
    · rw [hxeq, inner_add_left, real_inner_smul_left, huz', mul_zero, zero_add,
        real_inner_smul_left, hemiGraph, inner_add_left, hLu y, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      exact mul_pos (div_pos hsinrs hsin) (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y]))
    · rw [hxeq, map_add, map_smul, map_smul, hPz, smul_zero, zero_add, hemiGraph, map_add,
        map_smul, hPL, hPu, smul_zero, add_zero, norm_smul,
        Real.norm_of_nonneg (div_nonneg hsinrs.le hsin.le), hdist]
      have := mul_lt_mul_of_pos_left hyn (div_pos hsinrs hsin)
      rw [show Real.sin (r + s) / Real.sin r * (Real.sin r / 2) = Real.sin (r + s) / 2 by
        field_simp [hsin.ne']] at this
      linarith
    · rw [mem_closedBall, hdist]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every principal curvature of a spherical geodesic sphere of radius `0 < r < π` equals
`cos r / sin r` (`cot r`). -/
theorem spherePrincipalCurvatures_geodesicBall {n : ℕ} (z : SphereAmbient n) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) {p : SphereAmbient n}
    (hp : p ∈ frontier (sphereGeodesicBall z r)) (i : Fin n) :
    spherePrincipalCurvatures (sphereGeodesicBall z r) p i = Real.cos r / Real.sin r := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hEx : ∃ φ ν, IsSphereBoundaryChart (sphereGeodesicBall z r) p φ ν :=
    (isSmoothSphereDomain_geodesicBall z hr0 hrpi).2.2 p hp
  obtain ⟨φ, ν, hc, hSymm, heq_eig⟩ := spherePrincipalCurvatures_spec _ p hEx
  rw [heq_eig]
  set rc := hc.choose
  have hrc : 0 < rc := hc.choose_spec.1
  set δ := hc.choose_spec.2.choose
  have hδ : 0 < δ := hc.choose_spec.2.choose_spec.1
  have htup := hc.choose_spec.2.choose_spec.2.choose_spec
  have hφdiff : ContDiffOn ℝ ⊤ φ (Metric.ball 0 rc) := htup.2.2.2.1
  have hφν_prop := htup.2.2.2.2.2.1
  have hIso := htup.2.2.2.2.2.2.1
  have hmem := htup.2.2.2.2.2.2.2.2
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφdiff.contDiffAt (Metric.ball_mem_nhds 0 hrc)).of_le (by simp)
  have hInj : Injective (fderiv ℝ φ 0) := inj_of_isometry_fderiv hIso
  have hmk : ∀ y ∈ Metric.ball 0 rc, ∀ s : ℝ,
      ∃ x : SphereAmbient n, (x.val : E) = Real.cos s • φ y + Real.sin s • ν y := fun y hy s ↦ by
    have hpr := hφν_prop y hy
    refine ⟨⟨⟨Real.cos s • φ y + Real.sin s • ν y, ?_⟩⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hpr.2.2.1,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hpr.1, hpr.2.1, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq s
  have hcos_iff : ∀ x : SphereAmbient n,
      x ∈ sphereGeodesicBall z r ↔ Real.cos r ≤ ⟪(x.val : E), (z.val : E)⟫ := fun x ↦ by
    rw [sphereGeodesicBall_def, mem_closedBall,
      ← show Real.cos (dist x z) = ⟪(x.val : E), (z.val : E)⟫ by
        simpa using SphereSpace.cos_sqrt_mul_dist zero_lt_one x z]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hr0.le, hrpi.le⟩
      ⟨dist_nonneg, by simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one x z⟩).symm
  have hbd_cos : ∀ y ∈ Metric.ball 0 rc, ⟪φ y, (z.val : E)⟫ = Real.cos r := fun y hy ↦ by
    obtain ⟨x0, hx0⟩ := hmk y hy 0
    have h0in : x0 ∈ sphereGeodesicBall z r :=
      ((hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ x0 hx0).2).mpr le_rfl
    have hge : Real.cos r ≤ ⟪φ y, (z.val : E)⟫ := by
      have := (hcos_iff x0).mp h0in; simpa [hx0] using this
    have htend : Tendsto (fun s : ℝ ↦ Real.cos s * ⟪φ y, (z.val : E)⟫ +
        Real.sin s * ⟪ν y, (z.val : E)⟫) (𝓝[>] 0) (𝓝 ⟪φ y, (z.val : E)⟫) := by
      have hc0 : ContinuousAt (fun s : ℝ ↦ Real.cos s * ⟪φ y, (z.val : E)⟫ +
          Real.sin s * ⟪ν y, (z.val : E)⟫) 0 := by fun_prop
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        Real.cos s * ⟪φ y, (z.val : E)⟫ + Real.sin s * ⟪ν y, (z.val : E)⟫ ≤ Real.cos r := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      obtain ⟨xs, hxs⟩ := hmk y hy s
      have hout : ¬ (xs ∈ sphereGeodesicBall z r) := by
        rw [(hmem y hy s ⟨by linarith [hs.1], hs.2⟩ xs hxs).2]; linarith [hs.1]
      rw [hcos_iff, not_le, hxs, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hout
      exact hout.le
    exact le_antisymm (le_of_tendsto htend hev) hge
  have hz_deriv : ∀ v w, ⟪(z.val : E), fderiv ℝ φ 0 v⟫ = 0 ∧
      ⟪(z.val : E), fderiv ℝ (fderiv ℝ φ) 0 v w⟫ = 0 := fun v w ↦ by
    have h := fderiv_linear_comp_const_zero hrc hφdiff (innerSL ℝ (z.val : E))
      (fun y hy ↦ by rw [innerSL_apply_apply, real_inner_comm]; exact hbd_cos y hy) v w
    simpa only [innerSL_apply_apply] using h
  have hφ0_orth : φ 0 ∈ (fderiv ℝ φ 0).rangeᗮ := fun w hw ↦ by
    rcases hw with ⟨v, rfl⟩
    have hconst : (fun y ↦ ‖φ y‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrc) fun y hy ↦ by
        dsimp only; rw [(hφν_prop y hy).1, one_pow]
    have h0 := fderiv_const_eventually hconst
    have hd := (hφ2.differentiableAt (by simp)).hasFDerivAt.norm_sq
    have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) (hd.fderiv.symm.trans h0)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    have hzero : ⟪φ 0, fderiv ℝ φ 0 v⟫ = 0 := by linarith
    rw [real_inner_comm]; exact hzero
  have hpr0 := hφν_prop 0 (mem_ball_self hrc)
  have hφ0F : ∀ v, ⟪fderiv ℝ φ 0 v, φ 0⟫ = 0 := fun v ↦ hφ0_orth _ ⟨v, rfl⟩
  have hFφ0 : ∀ v, ⟪φ 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    rw [real_inner_comm]; exact hφ0F v
  have hν0F : ∀ v, ⟪ν 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    rw [real_inner_comm]; exact hpr0.2.2.2 v
  have hz_decomp : (z.val : E) = Real.cos r • φ 0 + ⟪(z.val : E), ν 0⟫ • ν 0 := by
    set d : E := (z.val : E) - (Real.cos r • φ 0 + ⟪(z.val : E), ν 0⟫ • ν 0)
    have hφ0ν0 : ⟪ν 0, φ 0⟫ = 0 := by rw [real_inner_comm]; exact hpr0.2.2.1
    have hφ0z : ⟪(z.val : E), φ 0⟫ = Real.cos r := by
      rw [real_inner_comm]; exact hbd_cos 0 (mem_ball_self hrc)
    have hdφ : ⟪d, φ 0⟫ = 0 := by
      dsimp only [d]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hpr0.1, one_pow, mul_one, hφ0ν0, mul_zero, add_zero, hφ0z,
        sub_self]
    have hdν : ⟪d, ν 0⟫ = 0 := by
      dsimp only [d]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hpr0.2.1, one_pow, mul_one, hpr0.2.2.1, mul_zero, zero_add,
        sub_self]
    have hdF : ∀ v, ⟪d, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
      dsimp only [d]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        (hz_deriv v v).1, hFφ0 v, hν0F v, mul_zero, mul_zero, add_zero, sub_self]
    let Dom := ℝ × ℝ × EuclideanSpace ℝ (Fin n)
    let T : Dom →ₗ[ℝ] E :=
      { toFun := fun q ↦ q.1 • φ 0 + q.2.1 • ν 0 + fderiv ℝ φ 0 q.2.2
        map_add' := fun p q ↦ by
          change (p.1 + q.1) • φ 0 + (p.2.1 + q.2.1) • ν 0 + fderiv ℝ φ 0 (p.2.2 + q.2.2) =
            (p.1 • φ 0 + p.2.1 • ν 0 + fderiv ℝ φ 0 p.2.2) +
              (q.1 • φ 0 + q.2.1 • ν 0 + fderiv ℝ φ 0 q.2.2)
          rw [add_smul, add_smul, map_add]; abel
        map_smul' := fun c p ↦ by
          change (c * p.1) • φ 0 + (c * p.2.1) • ν 0 + fderiv ℝ φ 0 (c • p.2.2) =
            c • (p.1 • φ 0 + p.2.1 • ν 0 + fderiv ℝ φ 0 p.2.2)
          rw [map_smul, smul_add, smul_add, smul_smul, smul_smul] }
    have hTinj : Injective T := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq ↦ by
      have hq0 : q.1 • φ 0 + q.2.1 • ν 0 + fderiv ℝ φ 0 q.2.2 = 0 := hq
      have h1 : q.1 = 0 := by
        have := congrArg (fun x ↦ ⟪x, φ 0⟫) hq0
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hpr0.1, one_pow, mul_one, hφ0ν0, mul_zero, add_zero,
          hφ0F q.2.2, add_zero, inner_zero_left] at this
        exact this
      have h2 : q.2.1 = 0 := by
        have := congrArg (fun x ↦ ⟪x, ν 0⟫) hq0
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hpr0.2.1, one_pow, mul_one, hpr0.2.2.1, mul_zero, zero_add,
          hpr0.2.2.2, add_zero, inner_zero_left] at this
        exact this
      have h3 : q.2.2 = 0 := by
        have := congrArg (fun x ↦ ⟪x, fderiv ℝ φ 0 q.2.2⟫) hq0
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hFφ0 q.2.2, hν0F q.2.2, mul_zero, mul_zero, add_zero, zero_add, hIso,
          inner_zero_left] at this
        exact inner_self_eq_zero.mp this
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hdim : Module.finrank ℝ Dom = Module.finrank ℝ E := by
      simp only [Dom, E, finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
    obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj d
    have hdd : ⟪d, d⟫ = 0 := by
      have hd_eq : d = q.1 • φ 0 + q.2.1 • ν 0 + fderiv ℝ φ 0 q.2.2 := hq.symm
      nth_rw 2 [hd_eq]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hdφ, hdν, hdF, mul_zero, mul_zero, add_zero, add_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hdd)
  have hzν_sign : ⟪(z.val : E), ν 0⟫ = -Real.sin r := by
    have hsq : ⟪(z.val : E), ν 0⟫ ^ 2 = Real.sin r ^ 2 := by
      have h := congrArg (fun v ↦ ‖v‖ ^ 2) hz_decomp
      rw [z.norm_val, one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        hpr0.2.2.1, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hpr0.1, hpr0.2.1,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
      linarith [Real.sin_sq_add_cos_sq r]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      set s := min (δ / 2) (r / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hr0)
      obtain ⟨xs, hxs⟩ := hmk 0 (mem_ball_self hrc) s
      have hxs_in : xs ∈ sphereGeodesicBall z r := by
        have hνz : ⟪ν 0, (z.val : E)⟫ = Real.sin r := by rw [real_inner_comm]; exact h
        rw [hcos_iff, hxs, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hbd_cos 0 (mem_ball_self hrc), hνz,
          show Real.cos s * Real.cos r + Real.sin s * Real.sin r = Real.cos (r - s) by
            rw [Real.cos_sub]; ring]
        exact (Real.strictAntiOn_cos ⟨by linarith [min_le_right (δ / 2) (r / 2)],
            by linarith [min_le_right (δ / 2) (r / 2)]⟩ ⟨hr0.le, hrpi.le⟩ (by linarith)).le
      linarith [((hmem 0 (mem_ball_self hrc) s ⟨by linarith [min_le_left (δ / 2) (r / 2)],
        (min_le_left (δ / 2) (r / 2)).trans_lt (by linarith)⟩ xs hxs).2).mp hxs_in]
    · exact h
  have hS_phi : TauCeti.shapeOperator φ 0 (-φ 0) = LinearMap.id := by
    have hconst1 :
        (fun y ↦ ‖φ y - (0 : E)‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrc) fun y hy ↦ by
        dsimp only; rw [sub_zero, (hφν_prop y hy).1, one_pow]
    have h2nd : ∀ v w, fderiv ℝ (fderiv ℝ fun y ↦ ‖φ y - (0 : E)‖ ^ 2) 0 v w = 0 := fun v w ↦ by
      have h1 : fderiv ℝ (fun y ↦ ‖φ y - (0 : E)‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
          fun _ ↦ 0 := by
        filter_upwards [hconst1.eventuallyEq_nhds] with y hy; exact fderiv_const_eventually hy
      rw [fderiv_const_eventually h1]; rfl
    have hφ0_orth' : φ 0 - (0 : E) ∈ (fderiv ℝ φ 0).rangeᗮ := by
      simpa only [sub_zero] using hφ0_orth
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    have hh := TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply_eq_inner_shapeOperator hφ2 hInj
      hφ0_orth' v w
    rw [h2nd v w, zero_sub, hIso, inner_sub_left] at hh
    simp only [LinearMap.id_apply]; linarith
  have hS_z : TauCeti.shapeOperator φ 0 (z.val : E) = 0 := by
    have hz_orth : (z.val : E) ∈ (fderiv ℝ φ 0).rangeᗮ := fun w hw ↦ by
      rcases hw with ⟨v, rfl⟩; rw [real_inner_comm]; exact (hz_deriv v v).1
    refine ((TauCeti.eq_shapeOperator_iff hInj).mpr fun v w ↦ ?_).symm
    rw [LinearMap.zero_apply, map_zero, inner_zero_left,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hz_orth, (hz_deriv v w).2]
  have hneg_ν : -ν 0 = (Real.sin r)⁻¹ • (z.val : E) + (Real.cos r / Real.sin r) • (-φ 0) := by
    rw [hz_decomp, hzν_sign, neg_smul, smul_add, smul_neg, smul_smul, smul_smul,
      inv_mul_cancel₀ hsin.ne', one_smul, smul_neg, div_eq_inv_mul, mul_comm (Real.sin r)⁻¹]
    abel
  have hS : TauCeti.shapeOperator φ 0 (-ν 0) = (Real.cos r / Real.sin r) • LinearMap.id := by
    rw [hneg_ν, TauCeti.shapeOperator_add, TauCeti.shapeOperator_smul, TauCeti.shapeOperator_smul,
      hS_z, hS_phi, smul_zero, zero_add]
  have hSymm' : ((Real.cos r / Real.sin r) •
      (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin n)))).IsSymmetric := by
    rw [← hS]; exact hSymm
  have heig := eigenvalues_smul_id (Real.cos r / Real.sin r) hSymm' i
  have hcongr : hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i =
      hSymm'.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
    congr 1
  exact hcongr.trans heig

end SpaceForm
