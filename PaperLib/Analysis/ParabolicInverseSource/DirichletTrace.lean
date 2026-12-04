module

public import PaperLib.Analysis.ParabolicInverseSource.SmoothBoundary
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import PaperLib.Analysis.ParabolicInverseSource.MorsePhase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Smooth-Domain Normal Extensions, $H^1_0$ Divergence Lifting, and Rellich Trace Bounds

This module proves three boundary-regularity and elliptic trace pillars needed to approximate
strong $H^{2,1}$ parabolic Dirichlet solutions by globally $C^2$ homogeneous Dirichlet functions:

1. **Global smooth outward-normal extension
   (`exists_smoothOutwardNormalExtension_of_smoothConnectedDomain`)**:
   for every dimension $n \ge 1$ and smooth bounded connected domain $\Omega \subset \mathbb{R}^n$
   with Gauss--Green bundle $D$, there exists $\nu_{\mathrm{ext}} \in C^\infty(\mathbb{R}^n;
   \mathbb{R}^n)$ agreeing everywhere on $\partial\Omega$ with
   `(TauCeti.PDE.smoothNormalBundle hΩ.isSmoothBoundedDomain D).outwardNormal`.
2. **$H^1_0(\Omega)$ membership from global divergence IBP (`mem_w1p0Submodule_of_div_ibp`)**:
   if $(u, g) \in L^2(\Omega) \times L^2(\Omega; \mathbb{R}^n)$ satisfies
   $\int_\Omega u\,\mathrm{div}\,W = -\int_\Omega \langle g, W \rangle$ for all globally $C^1$
   vector fields $W$, then zero extension lifts $(u, g)$ to $W^{1,2}(\mathbb{R}^n)$, and a smooth
   partition of unity with inward/outward boundary translations puts $(u, g) \in W^{1,2}_0(\Omega)$.
3. **Elliptic $H^1$ and Rellich trace bounds
   (`elliptic_h1_energy_le_of_contDiff_two_dirichlet`,
   `boundary_norm_gradient_sq_le_mul_laplacian_sq`)**: for every $v \in C^2(\mathbb{R}^n)$ vanishing
   on $\partial\Omega$, Poincaré's inequality and the Rellich vector field
   $R(v) = \|\nabla v\|^2 \nu_{\mathrm{ext}} - 2 \langle \nu_{\mathrm{ext}}, \nabla v \rangle
   \nabla v$ yield domain-only constants $C_{\mathrm{bulk}}, C_{\mathrm{tr}} > 0$ such that
   $\|v\|_{H^1(\Omega)}^2 \le C_{\mathrm{bulk}} \|\Delta v\|_{L^2(\Omega)}^2$ and
   $\|\partial_\nu v\|_{L^2(\partial\Omega)}^2 \le C_{\mathrm{tr}} \|\Delta v\|_{L^2(\Omega)}^2$.

## Main declarations

* `ParabolicInverseSource.exists_smoothOutwardNormalExtension_of_smoothConnectedDomain`
* `ParabolicInverseSource.mem_w1p0Submodule_of_div_ibp`
* `ParabolicInverseSource.elliptic_h1_energy_le_of_contDiff_two_dirichlet`
* `ParabolicInverseSource.boundary_norm_gradient_sq_le_mul_laplacian_sq`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open TopologicalSpace (Opens)
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold Topology

namespace ParabolicInverseSource

/-! ### Global Smooth Outward-Normal Extension on Smooth Connected Domains -/

section SmoothNormalExtension

/-- Every smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) with a
Gauss--Green bundle $D$ admits a globally smooth vector field $\nu_{\mathrm{ext}} \in
C^\infty(\mathbb{R}^n; \mathbb{R}^n)$ agreeing pointwise on $\partial\Omega$ with the smooth
outward unit normal `(TauCeti.PDE.smoothNormalBundle hΩ.isSmoothBoundedDomain D).outwardNormal`. -/
theorem exists_smoothOutwardNormalExtension_of_smoothConnectedDomain {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    ∃ ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ ν_ext ∧ ∀ x ∈ frontier Ω,
        ν_ext x = (TauCeti.PDE.smoothNormalBundle hΩ.isSmoothBoundedDomain D).outwardNormal x := by
  let D_s := TauCeti.PDE.smoothNormalBundle hΩ.isSmoothBoundedDomain D
  have hGG_s :=
    TauCeti.PDE.isGaussGreenBoundaryDomain_smoothNormalBundle hΩ.isSmoothBoundedDomain hGG
  have hunit_s : ∀ x ∈ frontier Ω, ‖D_s.outwardNormal x‖ = 1 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG_s).2.2.2.2.2.2.1
  rcases eq_or_lt_of_le hn with rfl | hgt
  · obtain ⟨a, b, hab, hΩ_eq⟩ := exists_Ioo_of_isSmoothConnectedDomain_oneDim hΩ
    let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
    have hΩ_pre : Ω = e ⁻¹' Set.Ioo a b := by rw [hΩ_eq]; rfl
    have hfr_eq : frontier Ω = {x : EuclideanSpace ℝ (Fin 1) | x 0 = a ∨ x 0 = b} := by
      rw [hΩ_pre, ← e.preimage_frontier, frontier_Ioo hab]; rfl
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let ν_ext : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ ((2 * x 0 - (a + b)) / (b - a)) • e₀
    have hν_cd : ContDiff ℝ ∞ ν_ext :=
      (((contDiff_const.mul p₀.contDiff).sub contDiff_const).div_const (b - a)).smul
        contDiff_const
    let d₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - a) * (b - x 0)
    have hd₁_cd : ContDiff ℝ 1 d₁ :=
      (p₀.contDiff.sub contDiff_const).mul (contDiff_const.sub p₀.contDiff)
    have hp₀_dual : p₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀ := by
      ext y; simp [p₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hd₁_grad : ∀ x, gradient d₁ x = (a + b - 2 * x 0) • e₀ := fun x ↦ by
      have hfd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - a) p₀ x :=
        p₀.hasFDerivAt.sub_const a
      have hfd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ b - y 0) (-p₀) x :=
        ((hasFDerivAt_const b x).fun_sub p₀.hasFDerivAt).congr_fderiv (zero_sub p₀)
      have hfd : HasFDerivAt d₁ ((x 0 - a) • (-p₀) + (b - x 0) • p₀) x := hfd1.mul hfd2
      have hfd' : HasFDerivAt d₁ ((a + b - 2 * x 0) • p₀) x := by
        refine hfd.congr_fderiv ?_
        ext v; simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]; ring
      rw [gradient, hfd'.fderiv, map_smul, hp₀_dual, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨ν_ext, hν_cd, fun x hx ↦ ?_⟩
    have hd₁_nn : ∀ y ∈ Ω, (0 : ℝ) ≤ d₁ y := fun y hy ↦ by
      rw [hΩ_eq] at hy
      exact mul_nonneg (sub_nonneg.mpr hy.1.le) (sub_nonneg.mpr hy.2.le)
    have hx_ab : x 0 = a ∨ x 0 = b := by simpa [hfr_eq] using hx
    have hd₁_x0 : d₁ x = 0 := by rcases hx_ab with h | h <;> simp [d₁, h]
    have hnonpos := TauCeti.PDE.inner_gradient_smoothNormalBundle_nonpos_of_eq_zero
      hΩ.isSmoothBoundedDomain D hx (hd₁_cd.differentiable one_ne_zero x) hd₁_x0 hd₁_nn
    rw [hd₁_grad, inner_smul_left] at hnonpos
    have hinner_e0 : ⟪e₀, D_s.outwardNormal x⟫_ℝ = D_s.outwardNormal x 0 := by
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [hinner_e0] at hnonpos
    have hsq1 : (D_s.outwardNormal x 0) ^ 2 = 1 := by
      have h1 : ‖D_s.outwardNormal x‖ ^ 2 = 1 := by rw [hunit_s x hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hs_eq : D_s.outwardNormal x = (D_s.outwardNormal x 0) • e₀ := by
      ext i; fin_cases i; simp [e₀]
    have hcoord_or : D_s.outwardNormal x 0 = 1 ∨ D_s.outwardNormal x 0 = -1 := sq_eq_one_iff.mp hsq1
    rcases hx_ab with hxa | hxb
    · have hle0 : (b - a) * D_s.outwardNormal x 0 ≤ 0 := by
        have : a + b - 2 * x 0 = b - a := by linarith
        simpa [this] using hnonpos
      have hc_le : D_s.outwardNormal x 0 ≤ 0 := by nlinarith [sub_pos.mpr hab]
      have hcoord : D_s.outwardNormal x 0 = -1 := by
        rcases hcoord_or with h1 | h1
        · linarith
        · exact h1
      have hfrac : (2 * x 0 - (a + b)) / (b - a) = -1 := by
        have : 2 * x 0 - (a + b) = -(b - a) := by linarith
        rw [this, neg_div, div_self (sub_ne_zero.mpr hab.ne')]
      rw [show ν_ext x = ((2 * x 0 - (a + b)) / (b - a)) • e₀ from rfl, hfrac, hs_eq, hcoord]
    · have hle0 : -(b - a) * D_s.outwardNormal x 0 ≤ 0 := by
        have : a + b - 2 * x 0 = -(b - a) := by linarith
        simpa [this] using hnonpos
      have hc_ge : 0 ≤ D_s.outwardNormal x 0 := by nlinarith [sub_pos.mpr hab]
      have hcoord : D_s.outwardNormal x 0 = 1 := by
        rcases hcoord_or with h1 | h1
        · exact h1
        · linarith
      have hfrac : (2 * x 0 - (a + b)) / (b - a) = 1 := by
        have : 2 * x 0 - (a + b) = b - a := by linarith
        rw [this, div_self (sub_ne_zero.mpr hab.ne')]
      rw [show ν_ext x = ((2 * x 0 - (a + b)) / (b - a)) • e₀ from rfl, hfrac, hs_eq, hcoord]
  · have hn2 : 2 ≤ n := hgt
    obtain ⟨ψ, ν_ext, hψ_cd, hν_cd, hψ_pos, hψ_fr, _, hν_c1, hν_grad⟩ :=
      TauCeti.PDE.exists_smoothOutwardNormalExtension hn2 hΩ.isSmoothBoundedDomain hΩ.nonempty
    have hC1 := hΩ.isC1Domain hn2
    refine ⟨ν_ext, hν_cd, fun x hx ↦ ?_⟩
    have hnorm_ext : ‖ν_ext x‖ = 1 := by
      rw [hν_c1 x hx]; exact TauCeti.PDE.norm_c1OutwardNormal hC1 hx
    have hcol : gradient ψ x = ⟪gradient ψ x, D_s.outwardNormal x⟫_ℝ • D_s.outwardNormal x :=
      TauCeti.PDE.gradient_eq_inner_smoothNormalBundle_of_eq_zero hΩ.isSmoothBoundedDomain D
        (hψ_cd.of_le (by simp)) hψ_fr hx
    have hsign : ⟪gradient ψ x, D_s.outwardNormal x⟫_ℝ ≤ 0 :=
      TauCeti.PDE.inner_gradient_smoothNormalBundle_nonpos_of_eq_zero hΩ.isSmoothBoundedDomain D
        hx (hψ_cd.differentiable (by simp) x) (hψ_fr x hx) fun y hy ↦ (hψ_pos y hy).le
    let c : ℝ := -⟪gradient ψ x, D_s.outwardNormal x⟫_ℝ
    have hc_nn : 0 ≤ c := neg_nonneg.mpr hsign
    have hν_eq : ν_ext x = c • D_s.outwardNormal x := by
      rw [hν_grad x hx, hcol, ← neg_smul]
    have hc_one : c = 1 := by
      have h1 := congrArg norm hν_eq
      rw [hnorm_ext, norm_smul, Real.norm_of_nonneg hc_nn, hunit_s x hx, mul_one] at h1
      exact h1.symm
    rw [hν_eq, hc_one, one_smul]

end SmoothNormalExtension

/-! ### Weak Gradient and $H^1_0(\Omega)$ Lifting from Global Divergence IBP -/

section WeakDivLifting

private lemma memLp_indicator_of_memLp_restrict {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin n) → F}
    {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (Ω.indicator f) p volume := by
  rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  exact hf

private lemma fderivDivergence_smul_const {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : Differentiable ℝ φ) (v x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • v) x = fderiv ℝ φ x v := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (φ y • v) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ φ x ((v j) • EuclideanSpace.single j 1) := fun j ↦ by
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ (φ y • v) j) = fun y ↦ φ y * v j := rfl
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y * v j)
        ((v j) • fderiv ℝ φ x) x :=
      (hφ x).hasFDerivAt.mul_const (v j)
    rw [hfun, hfd.fderiv, smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
  simp_rw [hterm, ← map_sum]
  congr 1
  ext k
  simp [WithLp.ofLp_sum, Pi.single_apply]

private lemma hasWeakFDerivOn_top_of_div_ibp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hibp : ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
      ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (Ω.indicator u)
      (fun x ↦ innerSL ℝ (Ω.indicator g x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀ : E → ℝ := Ω.indicator u
  let g₀ : E → E := Ω.indicator g
  let G₀ : E → E →L[ℝ] ℝ := fun x ↦ innerSL ℝ (g₀ x)
  have hu₀_lp : MemLp u₀ 2 volume := memLp_indicator_of_memLp_restrict hΩ_open.measurableSet hu
  have hg₀_lp : MemLp g₀ 2 volume := memLp_indicator_of_memLp_restrict hΩ_open.measurableSet hg
  have hG₀_lp : MemLp G₀ 2 volume :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hg₀_lp
  have hu₀_loc : LocallyIntegrable u₀ volume := hu₀_lp.locallyIntegrable one_le_two
  have hG₀_loc : LocallyIntegrable G₀ volume := hG₀_lp.locallyIntegrable one_le_two
  refine (TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul hu₀_loc hG₀_loc
    fun φ hφ _ v ↦ ?_) ⊤
  let W : E → E := fun y ↦ φ y • v
  have hW : ContDiff ℝ 1 W := hφ.smul contDiff_const
  have hL : (∫ x, fderiv ℝ φ x v • u₀ x) = ∫ x in Ω, u x * fderivDivergence W x := by
    have hind : (fun x ↦ fderiv ℝ φ x v • u₀ x) =
        Ω.indicator (fun x ↦ u x * fderivDivergence W x) := by
      ext x
      by_cases hx : x ∈ Ω
      · dsimp only [u₀, W]
        rw [indicator_of_mem hx, indicator_of_mem hx,
          fderivDivergence_smul_const φ (hφ.differentiable one_ne_zero) v x, smul_eq_mul, mul_comm]
      · simp [u₀, hx]
    rw [hind, integral_indicator hΩ_open.measurableSet]
  have hR : (∫ x, φ x • G₀ x v) = ∫ x in Ω, ⟪g x, W x⟫_ℝ := by
    have hind : (fun x ↦ φ x • G₀ x v) = Ω.indicator (fun x ↦ ⟪g x, W x⟫_ℝ) := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [G₀, g₀, W, hx, inner_smul_right]
      · simp [G₀, g₀, hx]
    rw [hind, integral_indicator hΩ_open.measurableSet]
  rw [hL, hR]
  exact hibp W hW

private lemma mem_w1p0Submodule_zeroDim {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    (hΩ_open : IsOpen Ω) (w : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2) :
    w ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ_open⟩ 2 := by
  rcases Ω.eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀⟩
  · have hw0 : w = 0 := TauCeti.W1p.ext_value <| Lp.ext <| by
      refine (ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
      simp [h_emp] at hx
    rw [hw0]
    exact (TauCeti.w1p0Submodule volume ⟨Ω, hΩ_open⟩ 2).zero_mem
  · have hΩ_univ : Ω = univ := eq_univ_iff_forall.mpr fun x ↦ by
      rwa [Subsingleton.elim x x₀]
    have hK : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
      Set.finite_univ.isCompact
    exact TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hK (hΩ_univ ▸ Subset.rfl)
      (Eventually.of_forall fun x hx ↦ (hx (mem_univ x)).elim)

private lemma exists_boundary_ball_cover {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    ∃ (m : ℕ) (x_c : Fin m → EuclideanSpace ℝ (Fin n)) (r_c : Fin m → ℝ)
      (ν_c : Fin m → EuclideanSpace ℝ (Fin n))
      (V_c : Fin m → Set (EuclideanSpace ℝ (Fin n)))
      (φ_c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j, 0 < r_c j) ∧
      (∀ j, ν_c j ≠ 0) ∧
      (∀ j, IsOpen (V_c j)) ∧
      (∀ j, ContDiff ℝ ∞ (φ_c j)) ∧
      (∀ j, Metric.ball (x_c j) (2 * r_c j) ⊆ V_c j) ∧
      (∀ j, V_c j ∩ Ω = V_c j ∩ {y | φ_c j y < 0}) ∧
      (∀ j, ∀ y ∈ Metric.ball (x_c j) (2 * r_c j), 0 < ⟪gradient (φ_c j) y, ν_c j⟫_ℝ) ∧
      frontier Ω ⊆ ⋃ j : Fin m, Metric.ball (x_c j) (r_c j) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hex : ∀ x : frontier Ω,
      ∃ (r : ℝ) (ν : E) (V : Set E) (φ : E → ℝ),
        0 < r ∧ ν ≠ 0 ∧ IsOpen V ∧ ContDiff ℝ ∞ φ ∧ Metric.ball x.1 (2 * r) ⊆ V ∧
        V ∩ Ω = V ∩ {y | φ y < 0} ∧
        ∀ y ∈ Metric.ball x.1 (2 * r), 0 < ⟪gradient φ y, ν⟫_ℝ := by
    rintro ⟨x, hx⟩
    obtain ⟨V, φ, hV, hxV, hφ, _, hgrad0, hVΩ⟩ :=
      (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 x hx
    let ν := gradient φ x
    have hgrad_cont : Continuous (gradient φ) :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv (by simp)))
    have hinner_cont : Continuous (fun y ↦ ⟪gradient φ y, ν⟫_ℝ) :=
      hgrad_cont.inner continuous_const
    have hpos0 : 0 < ⟪gradient φ x, ν⟫_ℝ := by
      dsimp only [ν]; rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad0)
    have hW_open : IsOpen (V ∩ {y | 0 < ⟪gradient φ y, ν⟫_ℝ}) :=
      hV.inter (isOpen_lt continuous_const hinner_cont)
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hW_open x ⟨hxV, hpos0⟩
    refine ⟨R / 2, ν, V, φ, half_pos hR_pos, hgrad0, hV, hφ, ?_, hVΩ, ?_⟩
    · intro y hy
      have hy' : y ∈ Metric.ball x R := by
        rw [Metric.mem_ball] at hy ⊢; linarith
      exact (hR_ball hy').1
    · intro y hy
      have hy' : y ∈ Metric.ball x R := by
        rw [Metric.mem_ball] at hy ⊢; linarith
      exact (hR_ball hy').2
  choose r_of ν_of V_of φ_of hr_of hν_of hV_of hφ_of hsub_of hVΩ_of hgrad_of using hex
  have hcov : frontier Ω ⊆ ⋃ x : frontier Ω, Metric.ball x.1 (r_of x) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_of ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hfr_comp.elim_finite_subcover
    (fun x : frontier Ω ↦ Metric.ball x.1 (r_of x)) (fun _ ↦ isOpen_ball) hcov
  let m := s.card
  let e := s.equivFin
  refine ⟨m, fun j ↦ ((e.symm j).1 : E), fun j ↦ r_of (e.symm j).1,
    fun j ↦ ν_of (e.symm j).1, fun j ↦ V_of (e.symm j).1, fun j ↦ φ_of (e.symm j).1,
    fun j ↦ hr_of _, fun j ↦ hν_of _, fun j ↦ hV_of _, fun j ↦ hφ_of _,
    fun j ↦ hsub_of _, fun j ↦ hVΩ_of _, fun j ↦ hgrad_of _, ?_⟩
  intro x hx
  obtain ⟨y, hy_mem⟩ := mem_iUnion.mp (hs_cov hx)
  obtain ⟨hy_s, hxy⟩ := mem_iUnion.mp hy_mem
  refine mem_iUnion.mpr ⟨e ⟨y, hy_s⟩, ?_⟩
  simpa using hxy

private lemma translate_compact_subset_open_of_chart {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₀ ν : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_open : IsOpen V) (hφ_cd : ContDiff ℝ ∞ φ)
    (hball_sub : Metric.ball x₀ (2 * r) ⊆ V)
    (hVΩ : V ∩ Ω = V ∩ {y | φ y < 0})
    (hgrad_pos : ∀ y ∈ Metric.ball x₀ (2 * r), 0 < ⟪gradient φ y, ν⟫_ℝ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Metric.ball x₀ r)
    {t : ℝ} (ht_pos : 0 < t) (ht_small : t * ‖ν‖ < r) :
    let K_t := (fun y ↦ y - t • ν) '' (tsupport χ ∩ closure Ω)
    IsCompact K_t ∧ K_t ⊆ Ω := by
  intro K_t
  refine ⟨(hχ_cpt.isCompact.inter_right isClosed_closure).image
    (continuous_id.sub continuous_const), fun x hx ↦ ?_⟩
  rcases hx with ⟨y, ⟨hy_supp, hy_cl⟩, rfl⟩
  have hy_ball : y ∈ Metric.ball x₀ r := hχ_supp hy_supp
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, y - s • (t • ν) ∈ Metric.ball x₀ (2 * r) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm, show y - s • (t • ν) - x₀ = (y - x₀) - (s * t) • ν by
      rw [smul_smul]; abel]
    have hnorm_s : ‖(s * t) • ν‖ = (s * t) * ‖ν‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 ht_pos.le)]
    have hst_le : s * t * ‖ν‖ < r := by
      have : s * (t * ‖ν‖) ≤ 1 * (t * ‖ν‖) :=
        mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht_pos.le (norm_nonneg _))
      linarith
    calc ‖(y - x₀) - (s * t) • ν‖
        ≤ ‖y - x₀‖ + ‖(s * t) • ν‖ := norm_sub_le _ _
      _ < r + r := add_lt_add (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball)
          (hnorm_s ▸ hst_le)
      _ = 2 * r := by ring
  have hy_V : y ∈ V := hball_sub (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩)
  have hx_V : y - t • ν ∈ V := hball_sub (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)
  have hφy_le : φ y ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hU_open : IsOpen (V ∩ {z | 0 < φ z}) :=
      hV_open.inter (isOpen_lt continuous_const hφ_cd.continuous)
    obtain ⟨z, ⟨hzV, hzpos⟩, hzΩ⟩ := mem_closure_iff.mp hy_cl _ hU_open ⟨hy_V, hgt⟩
    have hz_neg : z ∈ V ∩ {w | φ w < 0} := by rw [← hVΩ]; exact ⟨hzV, hzΩ⟩
    have h1 : 0 < φ z := hzpos
    have h2 : φ z < 0 := hz_neg.2
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y - s • (t • ν)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (-(t • ν)) s := fun s ↦ by
    simpa [γ] using (hasDerivAt_const s y).fun_sub ((hasDerivAt_id s).smul_const (t • ν))
  have hcomp_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (φ ∘ γ) (-t * ⟪gradient φ (γ s), ν⟫_ℝ) s := fun s _ ↦ by
    have hφ_at := (hφ_cd.differentiable (by simp) (γ s)).hasGradientAt.hasFDerivAt
    refine (hφ_at.comp_hasDerivAt s (hγ_deriv s)).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, inner_smul_right,
      real_inner_comm]; ring
  have hslope := exists_hasDerivAt_eq_slope (φ ∘ γ) (fun s ↦ -t * ⟪gradient φ (γ s), ν⟫_ℝ)
    zero_lt_one (fun s hs ↦ (hcomp_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hcomp_deriv s (Ioo_subset_Icc_self hs))
  obtain ⟨ξ, hξ, hξ_eq⟩ := hslope
  have hξ_pos : 0 < ⟪gradient φ (γ ξ), ν⟫_ℝ := hgrad_pos (γ ξ) (hseg ξ (Ioo_subset_Icc_self hξ))
  have hneg : (φ ∘ γ) 1 - (φ ∘ γ) 0 < 0 := by
    have h1 : -t * ⟪gradient φ (γ ξ), ν⟫_ℝ < 0 := by nlinarith
    rw [sub_zero, div_one] at hξ_eq
    linarith
  have hφx_lt : φ (y - t • ν) < 0 := by
    have h0 : (φ ∘ γ) 0 = φ y := by simp [γ]
    have h1 : (φ ∘ γ) 1 = φ (y - t • ν) := by simp [γ]
    linarith
  have hx_mem : y - t • ν ∈ V ∩ {z | φ z < 0} := ⟨hx_V, hφx_lt⟩
  rw [← hVΩ] at hx_mem
  exact hx_mem.2

private lemma restrict_top_translate_tendsto_self {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : TauCeti.W1p volume ⊤ 2)
    {h : ℕ → EuclideanSpace ℝ (Fin n)} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.translate (mapsTo_univ (· + h k) ⊤) v))
      atTop (𝓝 (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) v)) := by
  refine ((TauCeti.W1p.restrictL (mu := volume) (p := 2) (le_top : Ω ≤ ⊤)).continuous.tendsto
    _).comp ?_
  rw [TauCeti.W1p.tendsto_iff_value_gradient]
  have hval_mem : MemLp (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin n) → ℝ) 2 volume := by
    simpa [Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value v)
  have hgrad_mem : MemLp (TauCeti.W1p.gradient v :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 volume := by
    simpa [Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient v)
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hval_mem.tendsto_eLpNorm_comp_add_sub one_le_two (by norm_num))).comp hh
    rw [ENNReal.toReal_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    let vk : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
      TauCeti.W1p.translate (V := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
        (mapsTo_univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x + h k) _) v
    have hae : ⇑(TauCeti.W1p.value vk - TauCeti.W1p.value v) =ᵐ[volume.restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ TauCeti.W1p.value v (x + h k) - TauCeti.W1p.value v x := by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value vk) (TauCeti.W1p.value v),
        TauCeti.W1p.value_translate_ae (V := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
          (mapsTo_univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x + h k) _) v] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have htop : (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) :
        Measure (EuclideanSpace ℝ (Fin n))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact congrArg (fun μ ↦ (eLpNorm (fun x ↦ TauCeti.W1p.value v (x + h k) -
      TauCeti.W1p.value v x) 2 μ).toReal) htop.symm
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hgrad_mem.tendsto_eLpNorm_comp_add_sub one_le_two (by norm_num))).comp hh
    rw [ENNReal.toReal_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    let vk : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
      TauCeti.W1p.translate (V := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
        (mapsTo_univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x + h k) _) v
    have hae : ⇑(TauCeti.W1p.gradient vk - TauCeti.W1p.gradient v) =ᵐ[volume.restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ TauCeti.W1p.gradient v (x + h k) - TauCeti.W1p.gradient v x := by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient vk) (TauCeti.W1p.gradient v),
        TauCeti.W1p.gradient_translate_ae (V := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
          (mapsTo_univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x + h k) _) v] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have htop : (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) :
        Measure (EuclideanSpace ℝ (Fin n))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact congrArg (fun μ ↦ (eLpNorm (fun x ↦ TauCeti.W1p.gradient v (x + h k) -
      TauCeti.W1p.gradient v x) 2 μ).toReal) htop.symm

/-- **Global divergence-IBP lifting to $W^{1,2}_0(\Omega)$ on smooth bounded domains.**
If $(u, g) \in L^2(\Omega) \times L^2(\Omega; \mathbb{R}^n)$ satisfies $\int_\Omega u \,
\mathrm{div}\,W = -\int_\Omega \langle g, W \rangle$ for every global $C^1$ vector field $W$,
then $(u, g)$ lifts to an element of `TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ 2`. -/
theorem mem_w1p0Submodule_of_div_ibp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hibp : ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
      ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ) :
    ∃ w : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ 2,
      w ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ 2 ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict Ω] u ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict Ω] g := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩ.isOpen⟩
  have hu₀_lp : MemLp (Ω.indicator u) 2 volume :=
    memLp_indicator_of_memLp_restrict hΩ.isOpen.measurableSet hu
  have hg₀_lp : MemLp (Ω.indicator g) 2 volume :=
    memLp_indicator_of_memLp_restrict hΩ.isOpen.measurableSet hg
  have hG₀_lp : MemLp (fun x ↦ innerSL ℝ (Ω.indicator g x)) 2 volume :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hg₀_lp
  obtain ⟨w_top, hw_top_val, hw_top_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (by simpa [Measure.restrict_univ] using hu₀_lp)
      (by simpa [Measure.restrict_univ] using hG₀_lp)
      (hasWeakFDerivOn_top_of_div_ibp hΩ.isOpen hu hg hibp)
  let w : TauCeti.W1p volume Ωo 2 := TauCeti.W1p.restrictL (le_top : Ωo ≤ ⊤) w_top
  have hw_val_ae : TauCeti.W1p.value w =ᵐ[volume.restrict Ω] u := by
    have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ωo ≤ ⊤) w_top
    have hw_top_val_v : TauCeti.W1p.value w_top =ᵐ[volume] Ω.indicator u := by
      simpa [Measure.restrict_univ] using hw_top_val
    have h2 : TauCeti.W1p.value w_top =ᵐ[volume.restrict Ω] Ω.indicator u :=
      ae_restrict_of_ae hw_top_val_v
    filter_upwards [h1, h2, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx1 hx2 hxΩ
    rw [hx1, hx2, indicator_of_mem hxΩ]
  have hw_grad_ae : TauCeti.W1p.gradient w =ᵐ[volume.restrict Ω] g := by
    have h1 := TauCeti.W1p.gradient_restrictL_ae (le_top : Ωo ≤ ⊤) w_top
    have hw_top_grad_v : TauCeti.W1p.gradient w_top =ᵐ[volume] fun x ↦
        (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (Ω.indicator g x)) := by
      simpa [Measure.restrict_univ] using hw_top_grad
    have h2 : TauCeti.W1p.gradient w_top =ᵐ[volume.restrict Ω] fun x ↦
        (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (Ω.indicator g x)) :=
      ae_restrict_of_ae hw_top_grad_v
    filter_upwards [h1, h2, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx1 hx2 hxΩ
    rw [hx1, hx2]
    have hid : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (Ω.indicator g x)) =
        Ω.indicator g x := by
      apply ext_inner_right ℝ; intro v; simp
    rw [hid, indicator_of_mem hxΩ]
  refine ⟨w, ?_, hw_val_ae, hw_grad_ae⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact mem_w1p0Submodule_zeroDim hΩ.isOpen w
  obtain ⟨m, x_c, r_c, ν_c, V_c, φ_c, hr_c, hν_c, hV_c, hφ_c, hball_sub, hVΩ, hgrad_pos, hfr_cov⟩ :=
    exists_boundary_ball_cover hΩ
  let ι := Option (Option (Fin m))
  let Ucov : ι → Set E := fun
    | none => Ω
    | some none => (closure Ω)ᶜ
    | some (some j) => Metric.ball (x_c j) (r_c j)
  have hUcov_open : ∀ i : ι, IsOpen (Ucov i) := by
    rintro (_ | _ | j)
    · exact hΩ.isOpen
    · exact isClosed_closure.isOpen_compl
    · exact isOpen_ball
  have hUcov_sub : (univ : Set E) ⊆ ⋃ i : ι, Ucov i := fun x _ ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · by_cases hxcl : x ∈ closure Ω
      · have hxfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩
        obtain ⟨j, hxj⟩ := mem_iUnion.mp (hfr_cov hxfr)
        exact mem_iUnion.mpr ⟨some (some j), hxj⟩
      · exact mem_iUnion.mpr ⟨some none, hxcl⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    Ucov hUcov_open hUcov_sub
  have hχ_cd : ∀ i : ι, ContDiff ℝ ∞ (χ i) := fun i ↦ (χ i).contMDiff.contDiff
  have hχ_none_cpt : HasCompactSupport (χ none) := by
    rw [HasCompactSupport]
    exact hΩ.isBounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport (χ none))
      ((hχ none).trans subset_closure)
  obtain ⟨M_none, hM_none, hχ_none_bd, hgradχ_none_bd⟩ :=
    (hχ_cd none |>.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ_none_cpt
  let w_int : TauCeti.W1p volume Ωo 2 := TauCeti.W1p.restrictL (le_top : Ωo ≤ ⊤)
    (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none (fun x _ ↦ hχ_none_bd x)
      (fun x _ ↦ hgradχ_none_bd x) w_top)
  have hw_int_mem : w_int ∈ TauCeti.w1p0Submodule volume Ωo 2 := by
    let K_int : Set E := tsupport (χ none)
    have hK_cpt : IsCompact K_int := hχ_none_cpt.isCompact
    have hK_sub : K_int ⊆ Ω := hχ none
    have hae0 : ∀ᵐ x ∂volume.restrict Ω, x ∉ K_int → TauCeti.W1p.value w_int x = 0 := by
      have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ωo ≤ ⊤)
        (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none (fun x _ ↦ hχ_none_bd x)
          (fun x _ ↦ hgradχ_none_bd x) w_top)
      have h2_top := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens E))
        (p := 2) (hχ_cd none) hM_none (fun x _ ↦ hχ_none_bd x) (fun x _ ↦ hgradχ_none_bd x) w_top
      have h2_v : (TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none
          (fun x _ ↦ hχ_none_bd x) (fun x _ ↦ hgradχ_none_bd x) w_top) : E → ℝ) =ᵐ[volume]
          fun x ↦ χ none x * TauCeti.W1p.value w_top x :=
        ((ae_restrict_iff' MeasurableSet.univ).mp h2_top).mono fun x hx ↦ by
          rw [hx (mem_univ x), smul_eq_mul]
      have h2 : (TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none
          (fun x _ ↦ hχ_none_bd x) (fun x _ ↦ hgradχ_none_bd x) w_top) : E → ℝ)
          =ᵐ[volume.restrict Ω] fun x ↦ χ none x * TauCeti.W1p.value w_top x :=
        ae_restrict_of_ae h2_v
      filter_upwards [h1, h2] with x hx1 hx2 hx_not
      rw [hx1, hx2, image_eq_zero_of_notMem_tsupport hx_not, zero_mul]
    exact TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hK_cpt hK_sub hae0
  have hχ_bd_cpt : ∀ j : Fin m, HasCompactSupport (χ (some (some j))) := fun j ↦ by
    rw [HasCompactSupport]
    exact (isCompact_closedBall (x_c j) (r_c j)).of_isClosed_subset
      (isClosed_tsupport (χ (some (some j))))
      ((hχ (some (some j))).trans Metric.ball_subset_closedBall)
  have hχ_bd_data : ∀ j : Fin m, ∃ M_j : ℝ, 0 ≤ M_j ∧
      (∀ x, |χ (some (some j)) x| ≤ M_j) ∧ (∀ x, ‖gradient (χ (some (some j))) x‖ ≤ M_j) :=
    fun j ↦ ((hχ_cd (some (some j))).of_le (by simp)).exists_abs_le_and_norm_gradient_le
      (hχ_bd_cpt j)
  choose M_bd hM_bd hχ_bd_le hgradχ_bd_le using hχ_bd_data
  let w_bd : Fin m → TauCeti.W1p volume Ωo 2 := fun j ↦
    TauCeti.W1p.restrictL (le_top : Ωo ≤ ⊤)
      (TauCeti.W1p.contDiffSMul (χ (some (some j))) (hχ_cd (some (some j))) (hM_bd j)
        (fun x _ ↦ hχ_bd_le j x) (fun x _ ↦ hgradχ_bd_le j x) w_top)
  have hw_bd_mem : ∀ j : Fin m, w_bd j ∈ TauCeti.w1p0Submodule volume Ωo 2 := fun j ↦ by
    let v_j : TauCeti.W1p volume ⊤ 2 :=
      TauCeti.W1p.contDiffSMul (χ (some (some j))) (hχ_cd (some (some j))) (hM_bd j)
        (fun x _ ↦ hχ_bd_le j x) (fun x _ ↦ hgradχ_bd_le j x) w_top
    let t_max : ℝ := r_c j / ‖ν_c j‖
    have htmax_pos : 0 < t_max := div_pos (hr_c j) (norm_pos_iff.mpr (hν_c j))
    let t_seq : ℕ → ℝ := fun k ↦ t_max / ((k : ℝ) + 2)
    let h_seq : ℕ → E := fun k ↦ t_seq k • ν_c j
    let seq : ℕ → TauCeti.W1p volume Ωo 2 := fun k ↦
      TauCeti.W1p.restrictL (le_top : Ωo ≤ ⊤)
        (TauCeti.W1p.translate (V := (⊤ : Opens E))
          (mapsTo_univ (fun x : E ↦ x + h_seq k) _) v_j)
    have ht_pos : ∀ k : ℕ, 0 < t_seq k := fun k ↦ by dsimp only [t_seq]; positivity
    have ht_small : ∀ k : ℕ, t_seq k * ‖ν_c j‖ < r_c j := fun k ↦ by
      have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : t_seq k < t_max := div_lt_self htmax_pos hk2
      calc t_seq k * ‖ν_c j‖ < t_max * ‖ν_c j‖ :=
            mul_lt_mul_of_pos_right hdiv (norm_pos_iff.mpr (hν_c j))
        _ = r_c j := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hν_c j))
    have hseq_mem : ∀ k : ℕ, seq k ∈ TauCeti.w1p0Submodule volume Ωo 2 := fun k ↦ by
      obtain ⟨hKt_cpt, hKt_sub⟩ := translate_compact_subset_open_of_chart (hV_c j) (hφ_c j)
        (hball_sub j) (hVΩ j) (hgrad_pos j) (hχ_bd_cpt j) (hχ (some (some j)))
        (ht_pos k) (ht_small k)
      let K_t := (fun y ↦ y - t_seq k • ν_c j) '' (tsupport (χ (some (some j))) ∩ closure Ω)
      have hae0 : ∀ᵐ x ∂volume.restrict Ω, x ∉ K_t → TauCeti.W1p.value (seq k) x = 0 := by
        have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ωo ≤ ⊤)
          (TauCeti.W1p.translate (V := (⊤ : Opens E))
            (mapsTo_univ (fun x : E ↦ x + h_seq k) _) v_j)
        have h2_top :=
          TauCeti.W1p.value_translate_ae (V := (⊤ : Opens E))
            (mapsTo_univ (fun x : E ↦ x + h_seq k) _) v_j
        have h2_v : (TauCeti.W1p.value
            (TauCeti.W1p.translate (V := (⊤ : Opens E))
              (mapsTo_univ (fun x : E ↦ x + h_seq k) _) v_j) : E → ℝ)
            =ᵐ[volume] fun x ↦ TauCeti.W1p.value v_j (x + h_seq k) :=
          ((ae_restrict_iff' MeasurableSet.univ).mp h2_top).mono fun x hx ↦ hx (mem_univ x)
        have h2 : (TauCeti.W1p.value
            (TauCeti.W1p.translate (V := (⊤ : Opens E))
              (mapsTo_univ (fun x : E ↦ x + h_seq k) _) v_j) : E → ℝ)
            =ᵐ[volume.restrict Ω] fun x ↦ TauCeti.W1p.value v_j (x + h_seq k) :=
          ae_restrict_of_ae h2_v
        have hmp := (measurePreserving_add_right (volume : Measure E) (h_seq k))
          |>.quasiMeasurePreserving
        have h3 : (fun x ↦ TauCeti.W1p.value v_j (x + h_seq k)) =ᵐ[volume.restrict Ω]
            fun x ↦ χ (some (some j)) (x + h_seq k) * Ω.indicator u (x + h_seq k) := by
          have hw_top_val_v : (TauCeti.W1p.value w_top : E → ℝ) =ᵐ[volume] Ω.indicator u :=
            ((ae_restrict_iff' MeasurableSet.univ).mp hw_top_val).mono fun x hx ↦ hx (mem_univ x)
          have h3b : ∀ᵐ y ∂volume,
              TauCeti.W1p.value v_j y = χ (some (some j)) y * Ω.indicator u y := by
            have h3a_top := TauCeti.W1p.value_contDiffSMul_ae (mu := volume)
              (Omega := (⊤ : Opens E)) (p := 2) (hχ_cd (some (some j))) (hM_bd j)
              (fun x _ ↦ hχ_bd_le j x) (fun x _ ↦ hgradχ_bd_le j x) w_top
            have h3a : (TauCeti.W1p.value v_j : E → ℝ) =ᵐ[volume]
                fun x ↦ χ (some (some j)) x * TauCeti.W1p.value w_top x :=
              ((ae_restrict_iff' MeasurableSet.univ).mp h3a_top).mono fun x hx ↦ by
                rw [hx (mem_univ x), smul_eq_mul]
            filter_upwards [h3a, hw_top_val_v] with y hy1 hy2
            rw [hy1, hy2]
          exact ae_restrict_of_ae
            (hmp.ae (p := fun y ↦ TauCeti.W1p.value v_j y =
              χ (some (some j)) y * Ω.indicator u y) h3b)
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hx_not
        rw [hx1, hx2, hx3]
        have hx_add_not : x + h_seq k ∉ tsupport (χ (some (some j))) ∩ closure Ω := by
          intro hmem
          exact hx_not ⟨x + h_seq k, hmem, by dsimp only [h_seq]; abel⟩
        rw [mem_inter_iff, not_and_or] at hx_add_not
        rcases hx_add_not with h_not_supp | h_not_cl
        · rw [image_eq_zero_of_notMem_tsupport h_not_supp, zero_mul]
        · have h_not_Ω : x + h_seq k ∉ Ω := fun hΩm ↦ h_not_cl (subset_closure hΩm)
          rw [indicator_of_notMem h_not_Ω, mul_zero]
      exact TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hKt_cpt hKt_sub hae0
    have hh_lim : Tendsto h_seq atTop (𝓝 0) := by
      have ht_lim : Tendsto t_seq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [h_seq] using ht_lim.smul_const (ν_c j)
    exact (TauCeti.w1p0Submodule volume Ωo 2).isClosed.mem_of_tendsto
      (restrict_top_translate_tendsto_self v_j hh_lim) (Eventually.of_forall hseq_mem)
  let s_sum : TauCeti.W1p volume Ωo 2 := w_int + ∑ j : Fin m, w_bd j
  have hs_mem : s_sum ∈ TauCeti.w1p0Submodule volume Ωo 2 :=
    (TauCeti.w1p0Submodule volume Ωo 2).add_mem hw_int_mem
      ((TauCeti.w1p0Submodule volume Ωo 2).sum_mem fun j _ ↦ hw_bd_mem j)
  have hs_eq : s_sum = w := by
    refine TauCeti.W1p.ext_value <| Lp.ext ?_
    have hsum_ae := TauCeti.W1p.value_finsetSum_ae Finset.univ w_bd
    have hadd_ae := TauCeti.W1p.value_add_ae w_int (∑ j : Fin m, w_bd j)
    have hval_int : TauCeti.W1p.value w_int =ᵐ[volume.restrict Ω]
        fun x ↦ χ none x * TauCeti.W1p.value w_top x := by
      have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ωo ≤ ⊤)
        (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none (fun x _ ↦ hχ_none_bd x)
          (fun x _ ↦ hgradχ_none_bd x) w_top)
      have h2_top := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens E))
        (p := 2) (hχ_cd none) hM_none (fun x _ ↦ hχ_none_bd x) (fun x _ ↦ hgradχ_none_bd x) w_top
      have h2_v : (TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none
          (fun x _ ↦ hχ_none_bd x) (fun x _ ↦ hgradχ_none_bd x) w_top) : E → ℝ) =ᵐ[volume]
          fun x ↦ χ none x * TauCeti.W1p.value w_top x :=
        ((ae_restrict_iff' MeasurableSet.univ).mp h2_top).mono fun x hx ↦ by
          rw [hx (mem_univ x), smul_eq_mul]
      have h2 : (TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ none) (hχ_cd none) hM_none
          (fun x _ ↦ hχ_none_bd x) (fun x _ ↦ hgradχ_none_bd x) w_top) : E → ℝ)
          =ᵐ[volume.restrict Ω] fun x ↦ χ none x * TauCeti.W1p.value w_top x :=
        ae_restrict_of_ae h2_v
      filter_upwards [h1, h2] with x hx1 hx2; rw [hx1, hx2]
    have hval_bd : ∀ j : Fin m, TauCeti.W1p.value (w_bd j) =ᵐ[volume.restrict Ω]
        fun x ↦ χ (some (some j)) x * TauCeti.W1p.value w_top x := fun j ↦ by
      have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ωo ≤ ⊤)
        (TauCeti.W1p.contDiffSMul (χ (some (some j))) (hχ_cd (some (some j))) (hM_bd j)
          (fun x _ ↦ hχ_bd_le j x) (fun x _ ↦ hgradχ_bd_le j x) w_top)
      have h2_top := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens E))
        (p := 2) (hχ_cd (some (some j))) (hM_bd j) (fun x _ ↦ hχ_bd_le j x)
        (fun x _ ↦ hgradχ_bd_le j x) w_top
      have h2_v : (TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ (some (some j)))
          (hχ_cd (some (some j))) (hM_bd j) (fun x _ ↦ hχ_bd_le j x)
          (fun x _ ↦ hgradχ_bd_le j x) w_top) : E → ℝ) =ᵐ[volume]
          fun x ↦ χ (some (some j)) x * TauCeti.W1p.value w_top x :=
        ((ae_restrict_iff' MeasurableSet.univ).mp h2_top).mono fun x hx ↦ by
          rw [hx (mem_univ x), smul_eq_mul]
      have h2 : (TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ (some (some j)))
          (hχ_cd (some (some j))) (hM_bd j) (fun x _ ↦ hχ_bd_le j x)
          (fun x _ ↦ hgradχ_bd_le j x) w_top) : E → ℝ)
          =ᵐ[volume.restrict Ω] fun x ↦ χ (some (some j)) x * TauCeti.W1p.value w_top x :=
        ae_restrict_of_ae h2_v
      filter_upwards [h1, h2] with x hx1 hx2; rw [hx1, hx2]
    have hval_bd_all : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin m,
        TauCeti.W1p.value (w_bd j) x = χ (some (some j)) x * TauCeti.W1p.value w_top x :=
      ae_all_iff.mpr hval_bd
    have hw_res := TauCeti.W1p.value_restrictL_ae (le_top : Ωo ≤ ⊤) w_top
    filter_upwards [hadd_ae, hsum_ae, hval_int, hval_bd_all, hw_res,
      ae_restrict_mem hΩ.isOpen.measurableSet] with x hx_add hx_sum hx_int hx_bd hx_w hxΩ
    have hχ_inf0 : χ (some none) x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
      have hx_compl : x ∈ (closure Ω)ᶜ := (hχ (some none)) h
      exact hx_compl (subset_closure hxΩ)
    have hsum1 : χ none x + ∑ j : Fin m, χ (some (some j)) x = 1 := by
      have htot : ∑ i : ι, χ i x = 1 := by
        simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
      have hsplit : ∑ i : ι, χ i x =
          χ none x + (χ (some none) x + ∑ j : Fin m, χ (some (some j)) x) := by
        rw [Fintype.sum_option, Fintype.sum_option]
      linarith
    rw [hx_add, Pi.add_apply, hx_sum, hx_int, hx_w]
    calc χ none x * TauCeti.W1p.value w_top x + ∑ j : Fin m, TauCeti.W1p.value (w_bd j) x
        = χ none x * TauCeti.W1p.value w_top x +
            ∑ j : Fin m, χ (some (some j)) x * TauCeti.W1p.value w_top x := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hx_bd j
      _ = (χ none x + ∑ j : Fin m, χ (some (some j)) x) * TauCeti.W1p.value w_top x := by
          rw [← Finset.sum_mul, add_mul]
      _ = TauCeti.W1p.value w_top x := by rw [hsum1, one_mul]
  exact hs_eq ▸ hs_mem

end WeakDivLifting

/-! ### Elliptic $H^1$ Bounds and Rellich Boundary Trace Inequality -/

section RellichTrace

private lemma gradient_apply_eq_fderiv_local {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  calc gradient f x j
      = ⟪EuclideanSpace.single j (1 : ℝ), gradient f x⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro k _ hk; simp [EuclideanSpace.single, hk]
        · intro hk; exact (hk (Finset.mem_univ j)).elim
    _ = ⟪gradient f x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := real_inner_comm _ _
    _ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)
          (EuclideanSpace.single j 1) :=
        (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)).symm
    _ = fderiv ℝ f x (EuclideanSpace.single j 1) := by
        rw [gradient, LinearIsometryEquiv.apply_symm_apply]

private lemma fderivDivergence_gradient_eq_laplacian_local {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (gradient v) x = Δ v x := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb_j : b j = EuclideanSpace.single j 1 := by simp [b]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ gradient v y j) =
      fun y ↦ fderiv ℝ v y (b j) := funext fun y ↦ by
    rw [hb_j, gradient_apply_eq_fderiv_local]
  rw [hfun, hb_j]

private lemma fderivDivergence_smul_local {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (pj.contDiff.comp hF).differentiable one_ne_zero x
  have hprod : HasFDerivAt (fun y ↦ φ y * F y j)
      (φ x • fderiv ℝ (fun y ↦ F y j) x + F x j • fderiv ℝ φ x) x :=
    hφd.hasFDerivAt.fun_mul hFj.hasFDerivAt
  have heq : fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
      φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) +
        F x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun y ↦ φ y * F y j) x (EuclideanSpace.single j 1) = _
    rw [hprod.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hgrad_j : fderiv ℝ φ x (EuclideanSpace.single j 1) = gradient φ x j := by
    rw [← gradient_apply_eq_fderiv_local]
  rw [heq, hgrad_j]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma fderivDivergence_sub_local {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (pj.contDiff.comp hF).differentiable one_ne_zero x
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (pj.contDiff.comp hG).differentiable one_ne_zero x
  change fderiv ℝ (fun y ↦ F y j - G y j) x _ = _
  rw [fderiv_fun_sub hFj hGj]; simp

private lemma fderivDivergence_rellichField {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ ‖gradient u y‖ ^ 2 • V y -
        (2 * ⟪V y, gradient u y⟫_ℝ) • gradient u y) x =
      ‖gradient u x‖ ^ 2 * fderivDivergence V x -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single j 1) *
            gradient u x i * gradient u x j -
        2 * ⟪V x, gradient u x⟫_ℝ * Δ u x := by
  let E := EuclideanSpace ℝ (Fin n)
  have hgu : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
  have hn2 : ContDiff ℝ 1 (fun y ↦ ‖gradient u y‖ ^ 2) := hgu.norm_sq ℝ
  have h2in : ContDiff ℝ 1 (fun y ↦ 2 * ⟪V y, gradient u y⟫_ℝ) :=
    contDiff_const.mul (hV.inner ℝ hgu)
  have hF1 : ContDiff ℝ 1 (fun y ↦ ‖gradient u y‖ ^ 2 • V y) := hn2.smul hV
  have hF2 : ContDiff ℝ 1 (fun y ↦ (2 * ⟪V y, gradient u y⟫_ℝ) • gradient u y) :=
    h2in.smul hgu
  rw [fderivDivergence_sub_local hF1 hF2 x,
    fderivDivergence_smul_local hn2 hV x, fderivDivergence_smul_local h2in hgu x,
    fderivDivergence_gradient_eq_laplacian_local hu x]
  have hHu : ∀ i j : Fin n,
      fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single j 1) =
        TauCeti.PDE.hessianMatrix u x j i := by
    intro i j
    rw [show (fun y ↦ gradient u y i) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) from
        funext fun y ↦ gradient_apply_eq_fderiv_local u y i,
      TauCeti.PDE.hessianMatrix_apply,
      fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (differentiableAt_const _)]
    simp
  have hgu_sq_grad : ∀ j : Fin n, gradient (fun y ↦ ‖gradient u y‖ ^ 2) x j =
      2 * ∑ i : Fin n, TauCeti.PDE.hessianMatrix u x j i * gradient u x i := fun j ↦ by
    rw [gradient_apply_eq_fderiv_local]
    rw [show (fun y ↦ ‖gradient u y‖ ^ 2) = fun y ↦ ∑ i : Fin n, gradient u y i ^ 2 from
      funext fun y ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, gradient u y i ^ 2)
        (∑ i : Fin n, (2 * gradient u x i) • fderiv ℝ (fun y ↦ gradient u y i) x) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      let qi : E →L[ℝ] ℝ := EuclideanSpace.proj i
      have hui : DifferentiableAt ℝ (fun y ↦ gradient u y i) x :=
        (qi.contDiff.comp hgu).differentiable one_ne_zero x
      simpa [pow_one] using hui.hasFDerivAt.pow 2
    rw [hsum.fderiv, sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_apply, smul_eq_mul, hHu]; ring
  have h2in_grad : ∀ j : Fin n, gradient (fun y ↦ 2 * ⟪V y, gradient u y⟫_ℝ) x j =
      2 * ∑ i : Fin n, (fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single j 1) * gradient u x i +
        V x i * TauCeti.PDE.hessianMatrix u x j i) := fun j ↦ by
    rw [gradient_apply_eq_fderiv_local,
      fderiv_const_mul ((hV.inner ℝ hgu).differentiable one_ne_zero x) 2,
      smul_apply, smul_eq_mul]
    congr 1
    rw [show (fun y ↦ ⟪V y, gradient u y⟫_ℝ) = fun y ↦ ∑ i : Fin n, V y i * gradient u y i from
      funext fun y ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]]
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, V y i * gradient u y i)
        (∑ i : Fin n, (V x i • fderiv ℝ (fun y ↦ gradient u y i) x +
          gradient u x i • fderiv ℝ (fun y ↦ V y i) x)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      let qi : E →L[ℝ] ℝ := EuclideanSpace.proj i
      have hVi : DifferentiableAt ℝ (fun y ↦ V y i) x :=
        (qi.contDiff.comp hV).differentiable one_ne_zero x
      have hui : DifferentiableAt ℝ (fun y ↦ gradient u y i) x :=
        (qi.contDiff.comp hgu).differentiable one_ne_zero x
      exact hVi.hasFDerivAt.fun_mul hui.hasFDerivAt
    rw [hsum.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul, hHu]
      ring
  have hsymm : ∀ i j : Fin n,
      TauCeti.PDE.hessianMatrix u x j i = TauCeti.PDE.hessianMatrix u x i j := fun i j ↦
    congrFun (congrFun (TauCeti.PDE.hessianMatrix_isSymm hu.contDiffAt) i) j
  have h1_eq : ⟪gradient (fun y ↦ ‖gradient u y‖ ^ 2) x, V x⟫_ℝ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, hgu_sq_grad]
    have hrew : (∑ j : Fin n, V x j *
          (2 * ∑ i : Fin n, TauCeti.PDE.hessianMatrix u x j i * gradient u x i)) =
        ∑ j : Fin n, ∑ i : Fin n,
          2 * (TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm j i]; ring
    rw [hrew, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have h2_eq : ⟪gradient (fun y ↦ 2 * ⟪V y, gradient u y⟫_ℝ) x, gradient u x⟫_ℝ =
      (2 * ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single j 1) * gradient u x i * gradient u x j) +
      (2 * ∑ i : Fin n, ∑ j : Fin n,
        TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j) := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, h2in_grad]
    have hsplit : (∑ j : Fin n, gradient u x j *
          (2 * ∑ i : Fin n, (fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single j 1) *
            gradient u x i + V x i * TauCeti.PDE.hessianMatrix u x j i))) =
        (∑ j : Fin n, ∑ i : Fin n, 2 * (fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single j 1) *
          gradient u x i * gradient u x j)) +
        (∑ j : Fin n, ∑ i : Fin n,
          2 * (TauCeti.PDE.hessianMatrix u x j i * gradient u x j * V x i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hb1 : (∑ j : Fin n, ∑ i : Fin n, 2 * (fderiv ℝ (fun y ↦ V y i) x
          (EuclideanSpace.single j 1) * gradient u x i * gradient u x j)) =
        2 * ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fun y ↦ V y i) x
          (EuclideanSpace.single j 1) * gradient u x i * gradient u x j := by
      rw [Finset.sum_comm]
      calc ∑ x_1 : Fin n, ∑ y : Fin n, 2 * (fderiv ℝ (fun z ↦ V z x_1) x
              (EuclideanSpace.single y 1) * gradient u x x_1 * gradient u x y)
          = ∑ x_1 : Fin n, 2 * ∑ y : Fin n, fderiv ℝ (fun z ↦ V z x_1) x
              (EuclideanSpace.single y 1) * gradient u x x_1 * gradient u x y :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
        _ = 2 * ∑ x_1 : Fin n, ∑ y : Fin n, fderiv ℝ (fun z ↦ V z x_1) x
              (EuclideanSpace.single y 1) * gradient u x x_1 * gradient u x y :=
            (Finset.mul_sum ..).symm
    have hb2 : (∑ j : Fin n, ∑ i : Fin n,
          2 * (TauCeti.PDE.hessianMatrix u x j i * gradient u x j * V x i)) =
        2 * ∑ i : Fin n, ∑ j : Fin n,
          TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j := by
      calc ∑ i : Fin n, ∑ j : Fin n,
              2 * (TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j)
          = ∑ i : Fin n, 2 * ∑ j : Fin n,
              TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
        _ = 2 * ∑ i : Fin n, ∑ j : Fin n,
              TauCeti.PDE.hessianMatrix u x i j * gradient u x i * V x j :=
            (Finset.mul_sum ..).symm
    rw [hsplit, hb1, hb2]
  linarith [h1_eq, h2_eq]

/-- **Elliptic $L^2$ and $H^1$ bounds for $C^2$ Dirichlet functions via Poincaré.**
For any $n \ge 1$ and smooth bounded connected domain $\Omega \subset \mathbb{R}^n$, there exists
$C_{\mathrm{bulk}} > 0$ depending only on $\Omega$ such that every $v \in C^2(\mathbb{R}^n)$
vanishing on $\partial\Omega$ satisfies
$\int_\Omega v^2\,dx + \int_\Omega \|\nabla v\|^2\,dx \le C_{\mathrm{bulk}}
\int_\Omega (\Delta v)^2\,dx$. -/
theorem elliptic_h1_energy_le_of_contDiff_two_dirichlet {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    ∃ C_bulk > 0, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 v →
      (∀ x ∈ frontier Ω, v x = 0) →
      (∫ x in Ω, v x ^ 2) + (∫ x in Ω, ‖gradient v x‖ ^ 2) ≤
        C_bulk * (∫ x in Ω, Δ v x ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_ball : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let C_p : ℝ := 2 * R
  have hCp_pos : 0 < C_p := by positivity
  refine ⟨C_p ^ 4 + C_p ^ 2, by positivity, fun v hv hv_fr ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ωo : Opens E := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨w, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ωo) (p := 2) isOpen_univ
      (hv.of_le one_le_two).contDiffOn hΩ.isSmoothBoundedDomain.isCompact_closure
      subset_closure (subset_univ _)
  have hw_mem : w ∈ TauCeti.w1p0Submodule volume Ωo 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ.isBounded
      hv.continuous.continuousOn hv_fr hw_val
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ_ball hw_mem
  have hv_int_eq : (∫ x in Ω, v x ^ 2) = ‖TauCeti.W1p.value w‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae (hw_val.mono fun x hx ↦ by dsimp; rw [hx])
  have hgv_int_eq : (∫ x in Ω, ‖gradient v x‖ ^ 2) = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact integral_congr_ae (hw_grad.mono fun x hx ↦ by dsimp; rw [hx])
  have hpoinc_int : (∫ x in Ω, v x ^ 2) ≤ C_p ^ 2 * (∫ x in Ω, ‖gradient v x‖ ^ 2) := by
    rw [hv_int_eq, hgv_int_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
  have hgv_cd : ContDiff ℝ 1 (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hv.fderiv_right (m := 1) (by norm_num))
  have hF_cd : ContDiff ℝ 1 (fun x ↦ v x • gradient v x) := (hv.of_le one_le_two).smul hgv_cd
  have hdiv := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2
    (fun x ↦ v x • gradient v x) hF_cd
  have hdiv_eq : fderivDivergence (fun x ↦ v x • gradient v x) =
      fun x ↦ ‖gradient v x‖ ^ 2 + v x * Δ v x := funext fun x ↦ by
    rw [fderivDivergence_smul_local (hv.of_le one_le_two) hgv_cd x,
      fderivDivergence_gradient_eq_laplacian_local hv x, real_inner_self_eq_norm_sq]
  have hbd_zero : ∫ x in frontier Ω, ⟪v x • gradient v x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
      0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [hv_fr x hx]
  have hibp_eq : ∫ x in Ω, (‖gradient v x‖ ^ 2 + v x * Δ v x) = 0 := by
    rw [← hdiv_eq]; exact hdiv.2.2.trans hbd_zero
  have hv_int : IntegrableOn (fun x ↦ v x ^ 2) Ω volume :=
    ((hv.continuous.pow 2).continuousOn.integrableOn_compact
      hΩ.isSmoothBoundedDomain.isCompact_closure).mono_set subset_closure
  have hgv_int : IntegrableOn (fun x ↦ ‖gradient v x‖ ^ 2) Ω volume :=
    ((hgv_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      hΩ.isSmoothBoundedDomain.isCompact_closure).mono_set subset_closure
  have hΔv_cd : Continuous (Δ v) := hv.continuous_laplacian
  have hΔv_int : IntegrableOn (fun x ↦ Δ v x ^ 2) Ω volume :=
    ((hΔv_cd.pow 2).continuousOn.integrableOn_compact
      hΩ.isSmoothBoundedDomain.isCompact_closure).mono_set subset_closure
  have hvΔ_int : IntegrableOn (fun x ↦ v x * Δ v x) Ω volume :=
    ((hv.continuous.mul hΔv_cd).continuousOn.integrableOn_compact
      hΩ.isSmoothBoundedDomain.isCompact_closure).mono_set subset_closure
  have hnorm_sum : (∫ x in Ω, ‖gradient v x‖ ^ 2) + (∫ x in Ω, v x * Δ v x) = 0 := by
    rw [← integral_add hgv_int hvΔ_int]; exact hibp_eq
  have hpt_amgm : (∫ x in Ω, ‖gradient v x‖ ^ 2) ≤
      (1 / (2 * C_p ^ 2)) * (∫ x in Ω, v x ^ 2) + (C_p ^ 2 / 2) * (∫ x in Ω, Δ v x ^ 2) := by
    have hneg : ∫ x in Ω, ‖gradient v x‖ ^ 2 = ∫ x in Ω, -(v x * Δ v x) := by
      rw [integral_neg]; linarith
    rw [hneg, ← integral_const_mul, ← integral_const_mul, ← integral_add
      (hv_int.const_mul _) (hΔv_int.const_mul _)]
    refine setIntegral_mono_on hvΔ_int.neg ((hv_int.const_mul _).add (hΔv_int.const_mul _))
      hΩ.isOpen.measurableSet fun x _ ↦ ?_
    have hsq : 0 ≤ (v x + C_p ^ 2 * Δ v x) ^ 2 := sq_nonneg _
    have hdiv_pos : 0 < 2 * C_p ^ 2 := by positivity
    have hmul : 0 ≤ (1 / (2 * C_p ^ 2)) * v x ^ 2 + v x * Δ v x + (C_p ^ 2 / 2) * Δ v x ^ 2 := by
      have hid : (1 / (2 * C_p ^ 2)) * v x ^ 2 + v x * Δ v x + (C_p ^ 2 / 2) * Δ v x ^ 2 =
          (v x + C_p ^ 2 * Δ v x) ^ 2 / (2 * C_p ^ 2) := by
        field_simp; ring
      rw [hid]; exact div_nonneg hsq hdiv_pos.le
    linarith
  have hpoinc_mul : (1 / (2 * C_p ^ 2)) * (∫ x in Ω, v x ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x in Ω, ‖gradient v x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hpoinc_int (by positivity : 0 ≤ 1 / (2 * C_p ^ 2))
    have hid : (1 / (2 * C_p ^ 2)) * (C_p ^ 2 * ∫ x in Ω, ‖gradient v x‖ ^ 2) =
        (1 / 2 : ℝ) * ∫ x in Ω, ‖gradient v x‖ ^ 2 := by
      field_simp
    linarith
  have hgrad_le : (∫ x in Ω, ‖gradient v x‖ ^ 2) ≤ C_p ^ 2 * (∫ x in Ω, Δ v x ^ 2) := by
    linarith
  have hval_le : (∫ x in Ω, v x ^ 2) ≤ C_p ^ 4 * (∫ x in Ω, Δ v x ^ 2) := by
    calc (∫ x in Ω, v x ^ 2) ≤ C_p ^ 2 * (∫ x in Ω, ‖gradient v x‖ ^ 2) := hpoinc_int
      _ ≤ C_p ^ 2 * (C_p ^ 2 * ∫ x in Ω, Δ v x ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ = C_p ^ 4 * ∫ x in Ω, Δ v x ^ 2 := by ring
  nlinarith

/-- **Global Rellich boundary-trace inequality for $C^2$ Dirichlet functions on smooth domains.**
For every $n \ge 1$ and smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ with
Gauss--Green bundle $D$, there exists $C_{\mathrm{tr}} > 0$ depending only on $\Omega$ such that
every $v \in C^2(\mathbb{R}^n)$ vanishing on $\partial\Omega$ satisfies
$\int_{\partial\Omega} \langle \nabla v, \nu \rangle^2\,d\sigma \le C_{\mathrm{tr}}
\int_\Omega (\Delta v)^2\,dx$. -/
theorem boundary_norm_gradient_sq_le_mul_laplacian_sq {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    ∃ C_tr > 0, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 v →
      (∀ x ∈ frontier Ω, v x = 0) →
      (∫ x in frontier Ω, ⟪gradient v x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
        C_tr * (∫ x in Ω, Δ v x ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D_s := TauCeti.PDE.smoothNormalBundle hΩ.isSmoothBoundedDomain D
  have hGG_s :=
    TauCeti.PDE.isGaussGreenBoundaryDomain_smoothNormalBundle hΩ.isSmoothBoundedDomain hGG
  have hunit_s : ∀ x ∈ frontier Ω, ‖D_s.outwardNormal x‖ = 1 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG_s).2.2.2.2.2.2.1
  obtain ⟨ν_ext, hν_cd, hν_eq⟩ :=
    exists_smoothOutwardNormalExtension_of_smoothConnectedDomain hn hΩ hGG
  obtain ⟨C_bulk, hC_bulk_pos, hbulk_all⟩ :=
    elliptic_h1_energy_le_of_contDiff_two_dirichlet hn hΩ hGG
  let K := closure Ω
  have hK : IsCompact K := hΩ.isSmoothBoundedDomain.isCompact_closure
  have hK_ne : K.Nonempty := hΩ.nonempty.mono subset_closure
  have hν_div_cont : Continuous (fderivDivergence ν_ext) := by
    rw [fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    let pj : E →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ((pj.contDiff.comp (hν_cd.of_le (by simp))).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  obtain ⟨x_v, _, hx_v⟩ := hK.exists_isMaxOn hK_ne hν_cd.continuous.norm.continuousOn
  obtain ⟨x_d, _, hx_d⟩ := hK.exists_isMaxOn hK_ne hν_div_cont.abs.continuousOn
  let M_v : ℝ := max 0 ‖ν_ext x_v‖
  let M_d : ℝ := max 0 |fderivDivergence ν_ext x_d|
  have hM_v_nn : 0 ≤ M_v := le_max_left _ _
  have hM_d_nn : 0 ≤ M_d := le_max_left _ _
  have hν_bd : ∀ x ∈ K, ‖ν_ext x‖ ≤ M_v := fun x hx ↦ (hx_v hx).trans (le_max_right _ _)
  have hdiv_bd : ∀ x ∈ K, |fderivDivergence ν_ext x| ≤ M_d := fun x hx ↦
    (hx_d hx).trans (le_max_right _ _)
  have hpart_cont : ∀ i j : Fin n, Continuous (fun x : E ↦
      |fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1)|) := fun i j ↦ by
    let pi : E →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (((pi.contDiff.comp (hν_cd.of_le (by simp))).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).abs
  have hpart_sum_cont : Continuous (fun x : E ↦ ∑ i : Fin n, ∑ j : Fin n,
      |fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1)|) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ hpart_cont i j
  obtain ⟨x_p, _, hx_p⟩ := hK.exists_isMaxOn hK_ne hpart_sum_cont.continuousOn
  let M_p : ℝ := max 0 (∑ i : Fin n, ∑ j : Fin n,
    |fderiv ℝ (fun y ↦ ν_ext y i) x_p (EuclideanSpace.single j 1)|)
  have hM_p_nn : 0 ≤ M_p := le_max_left _ _
  have hpart_bd : ∀ x ∈ K, ∑ i : Fin n, ∑ j : Fin n,
      |fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1)| ≤ M_p := fun x hx ↦
    (hx_p hx).trans (le_max_right _ _)
  let C_A : ℝ := M_d + 2 * M_p + M_v ^ 2
  have hCA_nn : 0 ≤ C_A := by positivity
  let C_tr : ℝ := C_A * C_bulk + 1
  refine ⟨C_tr, by positivity, fun v hv hv_fr ↦ ?_⟩
  have hgv : ContDiff ℝ 1 (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hv.fderiv_right (m := 1) (by norm_num))
  let R_v : E → E := fun y ↦ ‖gradient v y‖ ^ 2 • ν_ext y -
    (2 * ⟪ν_ext y, gradient v y⟫_ℝ) • gradient v y
  have hR_cd : ContDiff ℝ 1 R_v :=
    ((hgv.norm_sq ℝ).smul (hν_cd.of_le (by simp))).sub
      ((contDiff_const.mul ((hν_cd.of_le (by simp)).inner ℝ hgv)).smul hgv)
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hGG_s).2.2.2.2.2.2.2 R_v hR_cd
  have hbd_eq : (∫ x in frontier Ω, ⟪R_v x, D_s.outwardNormal x⟫_ℝ ∂D_s.boundaryMeasure) =
      -(∫ x in frontier Ω, ⟪gradient v x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) := by
    have hfr_eq : ∫ x in frontier Ω, ⟪R_v x, D_s.outwardNormal x⟫_ℝ ∂D_s.boundaryMeasure =
        ∫ x in frontier Ω, -(⟪gradient v x, D_s.outwardNormal x⟫_ℝ ^ 2) ∂D_s.boundaryMeasure := by
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
      have halign : gradient v x = ⟪gradient v x, D_s.outwardNormal x⟫_ℝ • D_s.outwardNormal x :=
        TauCeti.PDE.gradient_eq_inner_smoothNormalBundle_of_eq_zero
          hΩ.isSmoothBoundedDomain D (hv.of_le one_le_two) hv_fr hx
      have hνx : ν_ext x = D_s.outwardNormal x := hν_eq x hx
      have hgnorm : ‖gradient v x‖ ^ 2 = ⟪gradient v x, D_s.outwardNormal x⟫_ℝ ^ 2 := by
        conv_lhs => rw [halign, norm_smul, hunit_s x hx, mul_one, Real.norm_eq_abs, sq_abs]
      have hin : ⟪D_s.outwardNormal x, gradient v x⟫_ℝ = ⟪gradient v x, D_s.outwardNormal x⟫_ℝ :=
        real_inner_comm _ _
      have hself : ⟪D_s.outwardNormal x, D_s.outwardNormal x⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hunit_s x hx, one_pow]
      dsimp only [R_v]
      rw [hνx, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hself, mul_one,
        hgnorm, hin]
      ring
    rw [hfr_eq, integral_neg, TauCeti.PDE.smoothNormalBundle_boundaryMeasure]
    congr 1
    refine setIntegral_congr_ae isClosed_frontier.measurableSet ?_
    filter_upwards [TauCeti.PDE.smoothNormalBundle_outwardNormal_ae_eq
      hΩ.isSmoothBoundedDomain hGG] with x hx _
    rw [hx]
  have hLHS_eq : (∫ x in frontier Ω, ⟪gradient v x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) =
      ∫ x in Ω, -fderivDivergence R_v x := by
    rw [integral_neg, hgg.2.2, hbd_eq, neg_neg]
  have hgv_int : IntegrableOn (fun x ↦ ‖gradient v x‖ ^ 2) Ω volume :=
    ((hgv.continuous.norm.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hΔ_int : IntegrableOn (fun x ↦ Δ v x ^ 2) Ω volume :=
    ((hv.continuous_laplacian.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hRHS_le : (∫ x in Ω, -fderivDivergence R_v x) ≤
      C_A * (∫ x in Ω, ‖gradient v x‖ ^ 2) + (∫ x in Ω, Δ v x ^ 2) := by
    rw [← integral_const_mul, ← integral_add (hgv_int.const_mul _) hΔ_int]
    refine setIntegral_mono_on hgg.1.neg ((hgv_int.const_mul _).add hΔ_int)
      hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hxK : x ∈ K := subset_closure hx
    have hdiv_R := fderivDivergence_rellichField (hν_cd.of_le (by simp)) hv x
    have h1 : |‖gradient v x‖ ^ 2 * fderivDivergence ν_ext x| ≤ M_d * ‖gradient v x‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiv_bd x hxK) (sq_nonneg _)
    have h2 : |2 * ∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1) *
            gradient v x i * gradient v x j| ≤
        2 * M_p * ‖gradient v x‖ ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos]
      have hsum_le : |∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1) *
              gradient v x i * gradient v x j| ≤
          M_p * ‖gradient v x‖ ^ 2 := by
        calc |∑ i : Fin n, ∑ j : Fin n,
                fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1) *
                  gradient v x i * gradient v x j|
            ≤ ∑ i : Fin n, |∑ j : Fin n,
                fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1) *
                  gradient v x i * gradient v x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                |fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1) *
                  gradient v x i * gradient v x j| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                |fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1)| *
                  ‖gradient v x‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hi : |gradient v x i| ≤ ‖gradient v x‖ :=
                (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)
              have hj : |gradient v x j| ≤ ‖gradient v x‖ :=
                (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ j)
              calc |gradient v x i| * |gradient v x j|
                  ≤ ‖gradient v x‖ * ‖gradient v x‖ :=
                    mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
                _ = ‖gradient v x‖ ^ 2 := (sq _).symm
          _ = (∑ i : Fin n, ∑ j : Fin n,
                |fderiv ℝ (fun y ↦ ν_ext y i) x (EuclideanSpace.single j 1)|) *
                ‖gradient v x‖ ^ 2 := by
              simp_rw [← Finset.sum_mul]
          _ ≤ M_p * ‖gradient v x‖ ^ 2 := mul_le_mul_of_nonneg_right (hpart_bd x hxK) (sq_nonneg _)
      linarith
    have h3 : |2 * ⟪ν_ext x, gradient v x⟫_ℝ * Δ v x| ≤
        M_v ^ 2 * ‖gradient v x‖ ^ 2 + Δ v x ^ 2 := by
      have hcs : |⟪ν_ext x, gradient v x⟫_ℝ| ≤ M_v * ‖gradient v x‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hν_bd x hxK) (norm_nonneg _))
      have habs : |2 * ⟪ν_ext x, gradient v x⟫_ℝ * Δ v x| ≤
          2 * (M_v * ‖gradient v x‖) * |Δ v x| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs two_pos.le) (abs_nonneg _)
      have hsq : 0 ≤ (M_v * ‖gradient v x‖ - |Δ v x|) ^ 2 := sq_nonneg _
      have hsq' : 2 * (M_v * ‖gradient v x‖) * |Δ v x| ≤
          M_v ^ 2 * ‖gradient v x‖ ^ 2 + Δ v x ^ 2 := by
        nlinarith [sq_abs (Δ v x)]
      exact habs.trans hsq'
    have hneg_le : -fderivDivergence R_v x ≤
        M_d * ‖gradient v x‖ ^ 2 + 2 * M_p * ‖gradient v x‖ ^ 2 +
          (M_v ^ 2 * ‖gradient v x‖ ^ 2 + Δ v x ^ 2) := by
      have ha1 := (abs_le.mp h1).1
      have ha2 := (abs_le.mp h2).2
      have ha3 := (abs_le.mp h3).2
      dsimp only [R_v]; rw [hdiv_R]
      linarith
    dsimp only [Pi.add_apply, C_A]; linarith
  have hbulk_v := hbulk_all v hv hv_fr
  have hv2_nn : 0 ≤ ∫ x in Ω, v x ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hgrad_le : ∫ x in Ω, ‖gradient v x‖ ^ 2 ≤ C_bulk * ∫ x in Ω, Δ v x ^ 2 := by linarith
  calc ∫ x in frontier Ω, ⟪gradient v x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure
      = ∫ x in Ω, -fderivDivergence R_v x := hLHS_eq
    _ ≤ C_A * (∫ x in Ω, ‖gradient v x‖ ^ 2) + (∫ x in Ω, Δ v x ^ 2) := hRHS_le
    _ ≤ C_A * (C_bulk * ∫ x in Ω, Δ v x ^ 2) + (∫ x in Ω, Δ v x ^ 2) := by
        gcongr
    _ = C_tr * (∫ x in Ω, Δ v x ^ 2) := by dsimp only [C_tr]; ring

end RellichTrace

end ParabolicInverseSource

end
