/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.PDE.MongeAmpere.DomainGeometry
public import PaperLib.Analysis.PDE.MongeAmpere.GlobalBounds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Basic

/-!
# Strict Boundary Convexity for Monge–Ampère Solutions

Pure-proof under standard Lean axioms that every convex `C²(Ω) ∩ C(closure Ω)` solution of `lam ≤
det D²u ≤ Lam` on a
bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) with `C³` boundary datum `φ` separates
strictly from every supporting affine plane anchored at a boundary point `x₀ ∈ frontier Ω`:
`ℓ(x) < u(x)` for all `x ∈ closure Ω \ {x₀}`.

The proof is completely elementary (zero compactness of solution families, zero Krein–Milman):
* `det_hessian_quadratic_decomp`: explicit Hessian quadratic form and determinant for axially
  symmetric quadratic barriers `a ‖x^⊥‖² + b ⟪x - m, e₁⟫² - d`.
* `no_double_boundary_contact`: a thin cylinder barrier around the chord `[z₁, z₂]` rules out
  two distinct boundary contact points via the smooth comparison principle.
* `no_exposed_interior_contact`: the TauCeti deep-point chord estimate
  `TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le` rules out an exposed interior contact
  point.
* `strict_convexity_at_boundary`: maximizing `‖x - x₀‖²` on the compact contact set produces an
  exposed contact point distinct from `x₀`, contradicting either boundary or interior exclusion.
-/

public section

open Filter Set Metric Topology MeasureTheory
open scoped Gradient InnerProductSpace NNReal ENNReal

namespace TauCeti.PDE

/-! ### Axially symmetric quadratic barriers and determinant formula -/

/-- Orthogonal decomposition of a squared norm along a unit vector `e₁`. -/
private lemma norm_sub_proj_sq {n : ℕ} {e₁ v : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) :
    ‖v - ⟪v, e₁⟫_ℝ • e₁‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, e₁⟫_ℝ ^ 2 := by
  have h1 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm e₁ v, h1]
  ring

/-- Hessian quadratic form and exact determinant of the axially symmetric quadratic barrier
`Q(x) = a ‖(x - m) - ⟪x - m, e₁⟫ e₁‖² + b ⟪x - m, e₁⟫² - d` for a unit vector `e₁` in `ℝⁿ`
(`n ≥ 1`). -/
theorem det_hessian_quadratic_decomp {n : ℕ} (hn : 0 < n)
    {e₁ m : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) (a b d : ℝ) :
    let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      a * ‖(x - m) - ⟪x - m, e₁⟫_ℝ • e₁‖ ^ 2 + b * ⟪x - m, e₁⟫_ℝ ^ 2 - d
    ContDiff ℝ 2 Q ∧
      (∀ x v, ⟪fderiv ℝ (∇ Q) x v, v⟫_ℝ =
        (2 * a) * ‖v - ⟪v, e₁⟫_ℝ • e₁‖ ^ 2 + (2 * b) * ⟪v, e₁⟫_ℝ ^ 2) ∧
      (∀ x, (fderiv ℝ (∇ Q) x).det = (2 * a) ^ (n - 1) * (2 * b)) := by
  intro Q
  have hQ_eq : Q = fun x ↦ a * ⟪x - m, x - m⟫_ℝ + (b - a) * ⟪x - m, e₁⟫_ℝ ^ 2 - d := by
    funext x
    dsimp only [Q]
    rw [norm_sub_proj_sq he₁, real_inner_self_eq_norm_sq]
    ring
  have hcd_sub : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
    contDiff_id.sub contDiff_const
  have hcd_Q : ContDiff ℝ 2 Q := by
    rw [hQ_eq]
    exact ((contDiff_const.mul (hcd_sub.inner ℝ hcd_sub)).add
      (contDiff_const.mul ((hcd_sub.inner ℝ contDiff_const).pow 2))).sub contDiff_const
  -- Constant Hessian operator `T v = (2 a) v + (2 (b - a) ⟪v, e₁⟫) e₁`.
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (innerSL ℝ e₁).smulRight e₁
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (2 * a) • ContinuousLinearMap.id ℝ _ + (2 * (b - a)) • proj
  have hT_apply : ∀ v, T v = (2 * a) • v + (2 * (b - a) * ⟪v, e₁⟫_ℝ) • e₁ := fun v ↦ by
    simp only [T, proj, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm, smul_smul]
  have hgrad_Q : ∀ x, ∇ Q x = T (x - m) := fun x ↦ by
    have hfd_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - m)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const m
    have hfd_norm : HasFDerivAt (fun y ↦ ⟪y - m, y - m⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - m))) x := by
      have h1 := hfd_sub.inner ℝ hfd_sub
      convert h1 using 1
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, real_inner_comm (x - m) v]
      ring
    have hfd_proj : HasFDerivAt (fun y ↦ ⟪y - m, e₁⟫_ℝ) (innerSL ℝ e₁) x := by
      have h1 := hfd_sub.inner ℝ (hasFDerivAt_const e₁ x)
      convert h1 using 1
      ext v
      simp [real_inner_comm]
    have hfd_sq : HasFDerivAt (fun y ↦ ⟪y - m, e₁⟫_ℝ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 * ⟪x - m, e₁⟫_ℝ) • e₁)) x := by
      have h1 : HasFDerivAt (fun y ↦ ⟪y - m, e₁⟫_ℝ * ⟪y - m, e₁⟫_ℝ) _ x :=
        hfd_proj.mul hfd_proj
      have heq : (fun y ↦ ⟪y - m, e₁⟫_ℝ ^ 2) = fun y ↦ ⟪y - m, e₁⟫_ℝ * ⟪y - m, e₁⟫_ℝ := by
        funext y; rw [sq]
      rw [heq]
      convert h1 using 1
      ext v
      simp only [add_apply, smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, smul_eq_mul]
      ring
    have hfd_Q : HasFDerivAt Q
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (T (x - m))) x := by
      rw [hQ_eq]
      have h1 := ((hfd_norm.const_mul a).fun_add (hfd_sq.const_mul (b - a))).sub_const d
      convert h1 using 1
      ext v
      simp only [hT_apply, InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
        inner_add_left, real_inner_smul_left, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd_Q).gradient
  have hfderiv_Q : ∀ x, fderiv ℝ (∇ Q) x = T := fun x ↦ by
    have hfun : ∇ Q = fun y ↦ T y - T m := by
      funext y; rw [hgrad_Q y, map_sub]
    rw [hfun]
    exact (T.hasFDerivAt.sub_const (T m)).fderiv
  refine ⟨hcd_Q, fun x v ↦ ?_, fun x ↦ ?_⟩
  · rw [hfderiv_Q x, hT_apply v, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm v e₁, norm_sub_proj_sq he₁]
    ring
  · rw [hfderiv_Q x]
    let i0 : Fin n := ⟨0, hn⟩
    let s : Set (Fin n) := {i0}
    let v0 : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ e₁
    have horth : Orthonormal ℝ (s.domRestrict v0) := by
      refine ⟨fun ⟨i, hi⟩ ↦ by simpa [v0] using he₁, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
      have hi0 : i = i0 := Set.mem_singleton_iff.mp hi
      have hj0 : j = i0 := Set.mem_singleton_iff.mp hj
      exact absurd (Subtype.ext (hi0.trans hj0.symm)) hij
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      simp
    obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hB0 : B i0 = e₁ := hB i0 (Set.mem_singleton i0)
    let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix B.toBasis B.toBasis T.toLinearMap
    have hM_diag : M = Matrix.diagonal (fun i : Fin n ↦ if i = i0 then 2 * b else 2 * a) := by
      ext i j
      have hMj : T (B j) = (if j = i0 then 2 * b else 2 * a) • B j := by
        by_cases hj : j = i0
        · subst hj
          simp only [↓reduceIte, hT_apply, hB0, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
            ← add_smul]
          congr 1; ring
        · simp only [hj, ↓reduceIte, hT_apply]
          have h0 : ⟪B j, e₁⟫_ℝ = 0 := by
            rw [← hB0]; exact B.orthonormal.2 hj
          simp [h0]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, show B.toBasis j = B j from rfl,
        show T.toLinearMap (B j) = T (B j) from rfl, hMj, map_smul, Finsupp.smul_apply,
        show B j = B.toBasis j from rfl, B.toBasis.repr_self, Finsupp.single_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    change LinearMap.det T.toLinearMap = _
    rw [← LinearMap.det_toMatrix B.toBasis T.toLinearMap]
    change M.det = _
    rw [hM_diag, Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [ite_true]
    have hprod : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then 2 * b else 2 * a) =
        (2 * a) ^ (n - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then 2 * b else 2 * a) =
          ∏ _i ∈ Finset.univ.erase i0, (2 * a) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod, mul_comm]

/-! ### Convexity extension to closure and boundary quadratic separation -/

/-- A function convex on an open set `Ω` and continuous on `closure Ω` is convex on `closure Ω`. -/
theorem convexOn_closure_of_convexOn_continuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : Convex ℝ Ω) (hf_conv : ConvexOn ℝ Ω f) (hf_cont : ContinuousOn f (closure Ω)) :
    ConvexOn ℝ (closure Ω) f := by
  refine ⟨hconv.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨sx, hsxΩ, hsx⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsyΩ, hsy⟩ := mem_closure_iff_seq_limit.mp hy
  have hsx' : Tendsto sx atTop (𝓝[closure Ω] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx
      (Eventually.of_forall fun k ↦ subset_closure (hsxΩ k))
  have hsy' : Tendsto sy atTop (𝓝[closure Ω] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy
      (Eventually.of_forall fun k ↦ subset_closure (hsyΩ k))
  let sz : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ a • sx k + b • sy k
  have hszΩ : ∀ k, sz k ∈ Ω := fun k ↦ hconv (hsxΩ k) (hsyΩ k) ha hb hab
  have hsz : Tendsto sz atTop (𝓝 (a • x + b • y)) :=
    (tendsto_const_nhds.smul hsx).add (tendsto_const_nhds.smul hsy)
  have hsz' : Tendsto sz atTop (𝓝[closure Ω] (a • x + b • y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsz
      (Eventually.of_forall fun k ↦ subset_closure (hszΩ k))
  have hz_cl : a • x + b • y ∈ closure Ω := hconv.closure hx hy ha hb hab
  have hlhs : Tendsto (fun k ↦ f (sz k)) atTop (𝓝 (f (a • x + b • y))) :=
    (hf_cont _ hz_cl).tendsto.comp hsz'
  have hrhs : Tendsto (fun k ↦ a * f (sx k) + b * f (sy k)) atTop (𝓝 (a * f x + b * f y)) :=
    (tendsto_const_nhds.mul ((hf_cont x hx).tendsto.comp hsx')).add
      (tendsto_const_nhds.mul ((hf_cont y hy).tendsto.comp hsy'))
  simpa only [smul_eq_mul] using
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ by
      simpa only [sz, smul_eq_mul] using hf_conv.2 (hsxΩ k) (hsyΩ k) ha hb hab)

/-- Subtracting an affine function `x ↦ c₀ + ⟪p, x⟫` from a `C²` function on an open set leaves
the Hessian `fderiv ℝ (∇ u)` unchanged. -/
theorem fderiv_gradient_sub_affine {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hopen : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    fderiv ℝ (∇ (fun y ↦ u y - (c₀ + ⟪p, y⟫_ℝ))) x = fderiv ℝ (∇ u) x := by
  have hgrad_ev : (∇ (fun y ↦ u y - (c₀ + ⟪p, y⟫_ℝ))) =ᶠ[𝓝 x] (fun y ↦ ∇ u y - p) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hud := (hu_cd.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)
    have hlin : HasGradientAt (fun z ↦ c₀ + ⟪p, z⟫_ℝ) p y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h0 : (fun z : EuclideanSpace ℝ (Fin n) ↦ c₀ + ⟪p, z⟫_ℝ) =
          fun z ↦ c₀ + innerSL ℝ p z := rfl
      have h1 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p = innerSL ℝ p := by
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      rw [h0, h1]
      exact (innerSL ℝ p).hasFDerivAt.const_add c₀
    have hsub : HasGradientAt (fun z ↦ u z - (c₀ + ⟪p, z⟫_ℝ)) (∇ u y - p) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact hud.hasGradientAt.hasFDerivAt.fun_sub hlin.hasFDerivAt
    exact hsub.gradient
  rw [hgrad_ev.fderiv_eq]
  have hdu : DifferentiableAt ℝ (∇ u) x := by
    have hcd := hu_cd.contDiffAt (hopen.mem_nhds hx)
    have h1 : ContDiff ℝ 1 (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff
    exact (h1.comp_contDiffAt x (hcd.fderiv_right (m := 1) (by norm_num))).differentiableAt
      one_ne_zero
  exact (hdu.hasFDerivAt.sub_const p).fderiv

/-- Upper quadratic bound on the inner-normal coordinate along `frontier Ω` near `x₀`. -/
theorem boundary_inner_le_quad {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {δ_W m_ρ M₂ : ℝ}
    (hW : IsOpen W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hm_ρ : 0 < m_ρ) (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hhess_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) (hx : x ∈ frontier Ω)
    (hdist : ‖x - x₀‖ ≤ δ_W) :
    ⟪x - x₀, innerNormal ρ x₀⟫_ℝ ≤ (M₂ / (2 * m_ρ)) * ‖x - x₀‖ ^ 2 := by
  have hseg_ball : segment ℝ x₀ x ⊆ closedBall x₀ δ_W :=
    (convex_closedBall x₀ δ_W).segment_subset
      (mem_closedBall_self ((norm_nonneg (x - x₀)).trans hdist))
      (by rwa [mem_closedBall, dist_eq_norm])
  have hseg : segment ℝ x₀ x ⊆ W := hseg_ball.trans (hballW x₀ (frontier_subset_closure hx₀))
  obtain ⟨ξ, hξ, htay⟩ := segment_taylor_two hW hρ2 hseg
  have hρx₀ : ρ x₀ = 0 := (hfr x₀ hx₀).1
  have hρx : ρ x = 0 := (hfr x hx).1
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hlin : ⟪∇ ρ x₀, x - x₀⟫_ℝ = -(‖∇ ρ x₀‖ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ) :=
    inner_gradient_eq_neg_norm_mul_innerNormal hgrad0
  have hquad_le : ⟪fderiv ℝ (∇ ρ) ξ (x - x₀), x - x₀⟫_ℝ ≤ M₂ * ‖x - x₀‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (fderiv ℝ (∇ ρ) ξ (x - x₀)) (x - x₀)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ ρ) ξ) (x - x₀)
    have h3 : ‖fderiv ℝ (∇ ρ) ξ‖ ≤ M₂ :=
      hhess_le x₀ (frontier_subset_closure hx₀) ξ (hseg_ball hξ)
    have h4 : ‖fderiv ℝ (∇ ρ) ξ (x - x₀)‖ ≤ M₂ * ‖x - x₀‖ :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    exact (le_abs_self _).trans (h1.trans (by nlinarith [norm_nonneg (x - x₀)]))
  have hgn : m_ρ ≤ ‖∇ ρ x₀‖ := hgrad_ge x₀ hx₀
  have hnorm_mul : ‖∇ ρ x₀‖ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ ≤ (1 / 2) * (M₂ * ‖x - x₀‖ ^ 2) := by
    linarith
  have hinner_nn : 0 ≤ ⟪x - x₀, innerNormal ρ x₀⟫_ℝ ∨ ⟪x - x₀, innerNormal ρ x₀⟫_ℝ < 0 :=
    le_or_gt 0 _
  rcases hinner_nn with hnn | hneg
  · have h1 : m_ρ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ ≤ (1 / 2) * (M₂ * ‖x - x₀‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right hgn hnn).trans hnorm_mul
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m_ρ)]
    linarith
  · have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans
      (hhess_le x₀ (frontier_subset_closure hx₀) x₀
        (mem_closedBall_self ((norm_nonneg (x - x₀)).trans hdist)))
    have hrhs : 0 ≤ (M₂ / (2 * m_ρ)) * ‖x - x₀‖ ^ 2 := by positivity
    linarith

/-- At any boundary contact point `z ∈ frontier Ω` of a supporting plane `ℓ(x) = c₀ + ⟪p, x⟫ ≤ u`,
the tangential gradient of `φ - ℓ` vanishes and `u - ℓ` grows at most quadratically on `frontier Ω`
near `z`. -/
private lemma boundary_contact_tangential_and_quad {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ Mφ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω) (hW : IsOpen W)
    (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_b : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : Set.EqOn u φ (frontier Ω))
    {c₀ : ℝ} {p z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (hsupp : ∀ x ∈ closure Ω, c₀ + ⟪p, x⟫_ℝ ≤ u x) (hcont : u z = c₀ + ⟪p, z⟫_ℝ) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ x ∈ frontier Ω, ‖x - z‖ ≤ δ_W → u x - (c₀ + ⟪p, x⟫_ℝ) ≤ C_q * ‖x - z‖ ^ 2 := by
  obtain ⟨_, G, _, _, _, _, hφ_tay2, _⟩ :=
    exists_boundary_taylor_data_of_contDiffOn_three hopen hne hconv hMφ hφ_c hφ_cd hφ_b
  obtain ⟨r_Ω, C_Ω, _, hr_Ω, hC_Ω, _, hgraph⟩ :=
    domain_boundary_graph hopen hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hgrad_ge hgrad_le hderiv_le
  let ν := innerNormal ρ z
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal (hfr z hz).2
  -- Show `⟪G z - p, w⟫ = 0` for all `w ⊥ ν`.
  have htang : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, ν⟫_ℝ = 0 → ⟪G z - p, w⟫_ℝ = 0 := by
    have hnonneg : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, ν⟫_ℝ = 0 → 0 ≤ ⟪G z - p, w⟫_ℝ := by
      intro w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let C_err : ℝ := C_Ω * ‖w‖ ^ 2 * ‖G z - p‖ + (Mφ / 2) * (‖w‖ + C_Ω * r_Ω * ‖w‖) ^ 2
      have hle_t : ∀ t : ℝ, 0 < t → t ≤ r_Ω / ‖w‖ → 0 ≤ ⟪G z - p, w⟫_ℝ + t * C_err := by
        intro t ht ht_le
        have htw_norm : ‖t • w‖ ≤ r_Ω := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          exact (mul_le_mul_of_nonneg_right ht_le hwn.le).trans_eq (div_mul_cancel₀ r_Ω hwn.ne')
        have htw_orth : ⟪t • w, ν⟫_ℝ = 0 := by rw [real_inner_smul_left, hw, mul_zero]
        obtain ⟨tstar, hq_fr, htstar_lb, htstar_ub, _⟩ := hgraph hz htw_orth htw_norm
        let q : EuclideanSpace ℝ (Fin n) := z + t • w + tstar • ν
        have hqz : q - z = t • w + tstar • ν := by simp only [q]; abel
        have htw_sq : ‖t • w‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
        have htstar_nn : 0 ≤ tstar := le_trans (by positivity) htstar_lb
        have htstar_le : tstar ≤ C_Ω * t ^ 2 * ‖w‖ ^ 2 := by
          rw [htw_sq] at htstar_ub; linarith
        have hqz_le : ‖q - z‖ ≤ t * (‖w‖ + C_Ω * r_Ω * ‖w‖) := by
          have h1 : ‖q - z‖ ≤ ‖t • w‖ + ‖tstar • ν‖ := by rw [hqz]; exact norm_add_le _ _
          have h2 : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
          have h3 : ‖tstar • ν‖ = tstar := by
            rw [norm_smul, Real.norm_of_nonneg htstar_nn, hν_norm, mul_one]
          have htw_r : t * ‖w‖ ≤ r_Ω := by rwa [h2] at htw_norm
          have h4 : tstar ≤ t * (C_Ω * r_Ω * ‖w‖) := by
            calc tstar ≤ C_Ω * t ^ 2 * ‖w‖ ^ 2 := htstar_le
              _ = C_Ω * (t * ‖w‖) * (t * ‖w‖) := by ring
              _ ≤ C_Ω * r_Ω * (t * ‖w‖) := by gcongr
              _ = t * (C_Ω * r_Ω * ‖w‖) := by ring
          linarith
        have hdiff_nn : 0 ≤ φ q - φ z - ⟪p, q - z⟫_ℝ := by
          have h1 := hsupp q (frontier_subset_closure hq_fr)
          have h2 : u q = φ q := hbdry hq_fr
          have h3 : u z = φ z := hbdry hz
          rw [inner_sub_right]
          linarith
        have htay := (abs_le.mp (hφ_tay2 q (frontier_subset_closure hq_fr) z
          (frontier_subset_closure hz))).2
        have hcomb : 0 ≤ ⟪G z - p, q - z⟫_ℝ + (Mφ / 2) * ‖q - z‖ ^ 2 := by
          rw [inner_sub_left]; linarith
        have hexp : ⟪G z - p, q - z⟫_ℝ = t * ⟪G z - p, w⟫_ℝ + tstar * ⟪G z - p, ν⟫_ℝ := by
          rw [hqz, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hterm1 : tstar * ⟪G z - p, ν⟫_ℝ ≤ t ^ 2 * (C_Ω * ‖w‖ ^ 2 * ‖G z - p‖) := by
          have h1 : ⟪G z - p, ν⟫_ℝ ≤ ‖G z - p‖ := by
            have := (abs_real_inner_le_norm (G z - p) ν).trans_eq (by rw [hν_norm, mul_one])
            exact (le_abs_self _).trans this
          have h2 : tstar * ⟪G z - p, ν⟫_ℝ ≤ tstar * ‖G z - p‖ :=
            mul_le_mul_of_nonneg_left h1 htstar_nn
          have h3 : tstar * ‖G z - p‖ ≤ (C_Ω * t ^ 2 * ‖w‖ ^ 2) * ‖G z - p‖ :=
            mul_le_mul_of_nonneg_right htstar_le (norm_nonneg _)
          linarith
        have hterm2 : (Mφ / 2) * ‖q - z‖ ^ 2 ≤
            t ^ 2 * ((Mφ / 2) * (‖w‖ + C_Ω * r_Ω * ‖w‖) ^ 2) := by
          have hsq : ‖q - z‖ ^ 2 ≤ (t * (‖w‖ + C_Ω * r_Ω * ‖w‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hqz_le 2
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Mφ / 2)
          linarith [show (Mφ / 2) * (t * (‖w‖ + C_Ω * r_Ω * ‖w‖)) ^ 2 =
            t ^ 2 * ((Mφ / 2) * (‖w‖ + C_Ω * r_Ω * ‖w‖) ^ 2) by ring]
        have htotal : 0 ≤ t * (⟪G z - p, w⟫_ℝ + t * C_err) := by
          dsimp only [C_err]; linarith
        exact nonneg_of_mul_nonneg_right htotal ht
      by_contra hlt_not
      have hlt : ⟪G z - p, w⟫_ℝ < 0 := lt_of_not_ge hlt_not
      have hC_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
      let t : ℝ := min (r_Ω / ‖w‖) ((-⟪G z - p, w⟫_ℝ) / (2 * (C_err + 1)))
      have ht_pos : 0 < t := lt_min (div_pos hr_Ω hwn) (div_pos (by linarith) (by linarith))
      have h1 := hle_t t ht_pos (min_le_left _ _)
      have h2 : t * C_err ≤ (-⟪G z - p, w⟫_ℝ) / 2 := by
        have ht_le : t ≤ (-⟪G z - p, w⟫_ℝ) / (2 * (C_err + 1)) := min_le_right _ _
        calc t * C_err ≤ ((-⟪G z - p, w⟫_ℝ) / (2 * (C_err + 1))) * C_err :=
              mul_le_mul_of_nonneg_right ht_le hC_nn
          _ ≤ ((-⟪G z - p, w⟫_ℝ) / (2 * (C_err + 1))) * (C_err + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
          _ = (-⟪G z - p, w⟫_ℝ) / 2 := by field_simp [show C_err + 1 ≠ 0 by linarith]
      linarith
    intro w hw
    have h1 := hnonneg w hw
    have h2 := hnonneg (-w) (by rw [inner_neg_left, hw, neg_zero])
    rw [inner_neg_right] at h2
    linarith
  -- Decompose `G z - p = α • ν` and apply `boundary_inner_le_quad`.
  let α : ℝ := ⟪G z - p, ν⟫_ℝ
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin n), ⟪G z - p, x - z⟫_ℝ = α * ⟪x - z, ν⟫_ℝ := fun x ↦ by
    let w : EuclideanSpace ℝ (Fin n) := (x - z) - ⟪x - z, ν⟫_ℝ • ν
    have hw : ⟪w, ν⟫_ℝ = 0 := by
      simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
      ring
    have hx_eq : x - z = w + ⟪x - z, ν⟫_ℝ • ν := by simp only [w]; abel
    conv_lhs => rw [hx_eq]
    rw [inner_add_right, htang w hw, zero_add, real_inner_smul_right, mul_comm]
  let C_q : ℝ := |α| * (M₂ / (2 * m_ρ)) + Mφ / 2 + 1
  have hC_q : 0 < C_q := by positivity
  refine ⟨C_q, hC_q, fun x hx hdist ↦ ?_⟩
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hquad_ν := boundary_inner_le_quad hW hρ2 hballW hfr hm_ρ hgrad_ge
    (fun y hy z' hz' ↦ (hderiv_le y hy z' hz').2.1) hz hx hdist
  have hinner_nn : 0 ≤ ⟪x - z, ν⟫_ℝ := by
    have hqc := (domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le
      hz (frontier_subset_closure hx)).1
    exact le_trans (by positivity) hqc
  have hα_term : α * ⟪x - z, ν⟫_ℝ ≤ |α| * ((M₂ / (2 * m_ρ)) * ‖x - z‖ ^ 2) := by
    calc α * ⟪x - z, ν⟫_ℝ ≤ |α| * ⟪x - z, ν⟫_ℝ :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hinner_nn
      _ ≤ |α| * ((M₂ / (2 * m_ρ)) * ‖x - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_ν (abs_nonneg α)
  have htay := (abs_le.mp (hφ_tay2 x (frontier_subset_closure hx) z
    (frontier_subset_closure hz))).2
  have hux : u x = φ x := hbdry hx
  have huz : u z = φ z := hbdry hz
  have hdiff_eq : u x - (c₀ + ⟪p, x⟫_ℝ) =
      (φ x - φ z - ⟪G z, x - z⟫_ℝ) + ⟪G z - p, x - z⟫_ℝ := by
    rw [hux, inner_sub_left, inner_sub_right, inner_sub_right]; linarith
  rw [hdiff_eq, hdecomp x]
  dsimp only [C_q]
  nlinarith [sq_nonneg ‖x - z‖]

/-! ### Exclusion of two distinct boundary contact points -/

/-- A chord `[z₁, z₂]` between two boundary points stays strictly inside `Ω` with explicit
quadratic depth `ρ(z₁ + t e₁) ≤ -(c/2) t (L - t)`. -/
private lemma chord_defining_le {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hz₁ : z₁ ∈ frontier Ω) (hz₂ : z₂ ∈ frontier Ω)
    (hne : z₁ ≠ z₂) {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ ‖z₂ - z₁‖) :
    let L := ‖z₂ - z₁‖
    let e₁ := L⁻¹ • (z₂ - z₁)
    ρ (z₁ + t • e₁) ≤ -(c / 2) * t * (L - t) := by
  intro L e₁
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖L⁻¹ • (z₂ - z₁)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, inv_mul_cancel₀ hL.ne']
  have hseg_cl : ∀ s ∈ Icc (0 : ℝ) L, z₁ + s • e₁ ∈ closure Ω := fun s hs ↦ by
    have heq : z₁ + s • e₁ = (1 - s / L) • z₁ + (s / L) • z₂ := by
      have h1 : s • e₁ = (s / L) • (z₂ - z₁) := by
        simp only [e₁, smul_smul, div_eq_mul_inv]
      rw [h1, smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact hconv.closure (frontier_subset_closure hz₁) (frontier_subset_closure hz₂)
      (sub_nonneg.mpr ((div_le_one hL).mpr hs.2)) (div_nonneg hs.1 hL.le) (sub_add_cancel 1 (s / L))
  have hseg_W : ∀ s ∈ Icc (0 : ℝ) L, z₁ + s • e₁ ∈ W := fun s hs ↦ hclW (hseg_cl s hs)
  -- Apply `segment_taylor_two` from `z := z₁ + t e₁` to `z₁` and `z₂`.
  let z : EuclideanSpace ℝ (Fin n) := z₁ + t • e₁
  have hz_mem : z ∈ closure Ω := hseg_cl t ⟨ht0, htL⟩
  have hseg₁ : segment ℝ z z₁ ⊆ W :=
    (hconv.closure.segment_subset hz_mem (frontier_subset_closure hz₁)).trans hclW
  have hseg₂ : segment ℝ z z₂ ⊆ W :=
    (hconv.closure.segment_subset hz_mem (frontier_subset_closure hz₂)).trans hclW
  obtain ⟨ξ₁, hξ₁, htay₁⟩ := segment_taylor_two hW hρ2 hseg₁
  obtain ⟨ξ₂, hξ₂, htay₂⟩ := segment_taylor_two hW hρ2 hseg₂
  have hz₁_sub : z₁ - z = (-t) • e₁ := by simp only [z, neg_smul]; abel
  have hz₂_sub : z₂ - z = (L - t) • e₁ := by
    have hLe : L • e₁ = z₂ - z₁ := by simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    calc z₂ - z = (z₂ - z₁) - t • e₁ := by simp only [z]; abel
      _ = L • e₁ - t • e₁ := by rw [← hLe]
      _ = (L - t) • e₁ := (sub_smul L t e₁).symm
  have hlb₁ : (c / 2) * t ^ 2 ≤ ρ z₁ - ρ z - ⟪∇ ρ z, (-t) • e₁⟫_ℝ := by
    have h1 := hhess ξ₁ (hseg₁ hξ₁) (z₁ - z)
    have hnorm : ‖z₁ - z‖ ^ 2 = t ^ 2 := by
      rw [hz₁_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, he₁_norm, mul_one]
    rw [hnorm] at h1
    rw [← hz₁_sub]
    linarith
  have hlb₂ : (c / 2) * (L - t) ^ 2 ≤ ρ z₂ - ρ z - ⟪∇ ρ z, (L - t) • e₁⟫_ℝ := by
    have h1 := hhess ξ₂ (hseg₂ hξ₂) (z₂ - z)
    have hnorm : ‖z₂ - z‖ ^ 2 = (L - t) ^ 2 := by
      rw [hz₂_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr htL), he₁_norm, mul_one]
    rw [hnorm] at h1
    rw [← hz₂_sub]
    linarith
  rw [(hfr z₁ hz₁).1, zero_sub, real_inner_smul_right] at hlb₁
  rw [(hfr z₂ hz₂).1, zero_sub, real_inner_smul_right] at hlb₂
  have hm₁ := mul_le_mul_of_nonneg_left hlb₁ (sub_nonneg.mpr htL)
  have hm₂ := mul_le_mul_of_nonneg_left hlb₂ ht0
  have hsum : L * ((c / 2) * t * (L - t)) ≤ L * (-ρ z) := by nlinarith
  have hneg := le_of_mul_le_mul_left hsum hL
  linarith

/-- Every boundary point `x ∈ frontier Ω` within perpendicular distance `r` of a chord `[z₁, z₂]`
lies within `K * r` of `z₁` or `z₂` for a positive constant `K` depending on the chord. -/
private lemma frontier_near_chord_endpoints {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c M₁ : ℝ}
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hc : 0 < c) (hM₁ : 0 < M₁)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hgrad_cl : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hz₁ : z₁ ∈ frontier Ω) (hz₂ : z₂ ∈ frontier Ω)
    (hz_ne : z₁ ≠ z₂) :
    let L : ℝ := ‖z₂ - z₁‖
    let e₁ : EuclideanSpace ℝ (Fin n) := L⁻¹ • (z₂ - z₁)
    let perp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
      (x - z₁) - ⟪x - z₁, e₁⟫_ℝ • e₁
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℝ}, 0 ≤ r → ∀ x ∈ frontier Ω, ‖perp x‖ ≤ r →
      ‖x - z₁‖ ≤ K * r ∨ ‖x - z₂‖ ≤ K * r := by
  intro L e₁ perp
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖L⁻¹ • (z₂ - z₁)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, inv_mul_cancel₀ hL.ne']
  let ν₁ := innerNormal ρ z₁
  let ν₂ := innerNormal ρ z₂
  have hν₁_norm : ‖ν₁‖ = 1 := norm_innerNormal (hfr z₁ hz₁).2
  have hν₂_norm : ‖ν₂‖ = 1 := norm_innerNormal (hfr z₂ hz₂).2
  let s₁ : ℝ := ⟪e₁, ν₁⟫_ℝ
  let s₂ : ℝ := ⟪-e₁, ν₂⟫_ℝ
  have hs₁_pos : 0 < s₁ := by
    have hqc := (domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le
      hz₁ (frontier_subset_closure hz₂)).1
    have h1 : ⟪z₂ - z₁, ν₁⟫_ℝ = L * s₁ := by
      have hLe : z₂ - z₁ = L • e₁ := by simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      rw [hLe, real_inner_smul_left]
    have h2 : 0 < L * s₁ := lt_of_lt_of_le (by positivity) (h1 ▸ hqc)
    exact pos_of_mul_pos_right h2 hL.le
  have hs₂_pos : 0 < s₂ := by
    have hqc := (domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le
      hz₂ (frontier_subset_closure hz₁)).1
    have h1 : ⟪z₁ - z₂, ν₂⟫_ℝ = L * s₂ := by
      have hLe : z₁ - z₂ = L • (-e₁) := by
        simp only [e₁, smul_neg, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; abel
      rw [hLe, real_inner_smul_left]
    have h2 : 0 < L * s₂ := lt_of_lt_of_le (by
      have : ‖z₁ - z₂‖ = L := by rw [norm_sub_rev]
      rw [this]; positivity) (h1 ▸ hqc)
    exact pos_of_mul_pos_right h2 hL.le
  have hρ_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ M₁ * ‖x - y‖ := fun x hx y hy ↦ by
    have hdiff : ∀ z ∈ closure Ω, DifferentiableAt ℝ ρ z := fun z hz ↦
      (hρ2.contDiffAt (hW.mem_nhds (hclW hz))).differentiableAt (by norm_num)
    have hbd : ∀ z ∈ closure Ω, ‖fderiv ℝ ρ z‖ ≤ M₁ := fun z hz ↦ by
      rw [show ‖fderiv ℝ ρ z‖ = ‖∇ ρ z‖ by rw [gradient, LinearIsometryEquiv.norm_map]]
      exact hgrad_cl z hz
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hconv.closure hy hx
  let K : ℝ := 1 + max (1 / s₁) (max (1 / s₂) (4 * M₁ / (c * L)))
  refine ⟨K, by positivity, fun {r} hr x hx hpr ↦ ?_⟩
  let t : ℝ := ⟪x - z₁, e₁⟫_ℝ
  have hx_eq : x - z₁ = t • e₁ + perp x := by simp only [perp, t]; abel
  by_cases ht0 : t < 0
  · left
    have hqc := (domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le
      hz₁ (frontier_subset_closure hx)).1
    have hnn : 0 ≤ ⟪x - z₁, ν₁⟫_ℝ := le_trans (by positivity) hqc
    rw [hx_eq, inner_add_left, real_inner_smul_left] at hnn
    have hpn : ⟪perp x, ν₁⟫_ℝ ≤ r := by
      have h1 := (abs_real_inner_le_norm (perp x) ν₁).trans_eq (by rw [hν₁_norm, mul_one])
      exact ((le_abs_self _).trans h1).trans hpr
    have hneg_t : -t ≤ (1 / s₁) * r := by
      rw [one_div_mul_eq_div, le_div_iff₀ hs₁_pos]; linarith
    have hnorm_le : ‖x - z₁‖ ≤ (-t) + r := by
      calc ‖x - z₁‖ = ‖t • e₁ + perp x‖ := by rw [hx_eq]
        _ ≤ ‖t • e₁‖ + ‖perp x‖ := norm_add_le _ _
        _ = (-t) + ‖perp x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht0, he₁_norm, mul_one]
        _ ≤ (-t) + r := by linarith
    have h1K : 1 + 1 / s₁ ≤ K := by
      have hmax := le_max_left (1 / s₁) (max (1 / s₂) (4 * M₁ / (c * L)))
      dsimp only [K]; linarith
    have hKr : (1 + 1 / s₁) * r ≤ K * r := mul_le_mul_of_nonneg_right h1K hr
    linarith
  · push Not at ht0
    by_cases htL : L < t
    · right
      have hqc := (domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le
        hz₂ (frontier_subset_closure hx)).1
      have hnn : 0 ≤ ⟪x - z₂, ν₂⟫_ℝ := le_trans (by positivity) hqc
      have hLe : z₂ - z₁ = L • e₁ := by
        simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      have hx2_eq : x - z₂ = (t - L) • e₁ + perp x := by
        calc x - z₂ = (x - z₁) - (z₂ - z₁) := by abel
          _ = (t • e₁ + perp x) - L • e₁ := by rw [hx_eq, hLe]
          _ = (t - L) • e₁ + perp x := by rw [sub_smul]; abel
      have hinner2 : ⟪x - z₂, ν₂⟫_ℝ = -(t - L) * s₂ + ⟪perp x, ν₂⟫_ℝ := by
        rw [hx2_eq, inner_add_left, real_inner_smul_left]
        simp only [s₂, inner_neg_left]; ring
      have hpn : ⟪perp x, ν₂⟫_ℝ ≤ r := by
        have h1 := (abs_real_inner_le_norm (perp x) ν₂).trans_eq (by rw [hν₂_norm, mul_one])
        exact ((le_abs_self _).trans h1).trans hpr
      have htL_le : t - L ≤ (1 / s₂) * r := by
        rw [one_div_mul_eq_div, le_div_iff₀ hs₂_pos]; linarith
      have hnorm_le : ‖x - z₂‖ ≤ (t - L) + r := by
        calc ‖x - z₂‖ = ‖(t - L) • e₁ + perp x‖ := by rw [hx2_eq]
          _ ≤ ‖(t - L) • e₁‖ + ‖perp x‖ := norm_add_le _ _
          _ = (t - L) + ‖perp x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
          _ ≤ (t - L) + r := by linarith
      have h2K : 1 + 1 / s₂ ≤ K := by
        dsimp only [K]
        have h1 := le_max_left (1 / s₂) (4 * M₁ / (c * L))
        have h2 := le_max_right (1 / s₁) (max (1 / s₂) (4 * M₁ / (c * L)))
        linarith
      have hKr : (1 + 1 / s₂) * r ≤ K * r := mul_le_mul_of_nonneg_right h2K hr
      linarith
    · push Not at htL
      let y : EuclideanSpace ℝ (Fin n) := z₁ + t • e₁
      have hy_cl : y ∈ closure Ω := by
        have heq : y = (1 - t / L) • z₁ + (t / L) • z₂ := by
          have h1 : t • e₁ = (t / L) • (z₂ - z₁) := by
            simp only [e₁, smul_smul, div_eq_mul_inv]
          rw [show y = z₁ + t • e₁ from rfl, h1, smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hconv.closure (frontier_subset_closure hz₁) (frontier_subset_closure hz₂)
          (sub_nonneg.mpr ((div_le_one hL).mpr htL)) (div_nonneg ht0 hL.le)
          (sub_add_cancel 1 (t / L))
      have hρ_y : ρ y ≤ -(c / 2) * t * (L - t) :=
        chord_defining_le hconv hW hclW hρ2 hfr hhess hz₁ hz₂ hz_ne ht0 htL
      have hxy : x - y = perp x := by simp only [y, perp, t]; abel
      have hlip := hρ_lip x (frontier_subset_closure hx) y hy_cl
      rw [(hfr x hx).1, zero_sub, abs_neg, hxy] at hlip
      have hprod_le : (c / 2) * t * (L - t) ≤ M₁ * r := by
        have h1 : -ρ y ≤ |ρ y| := neg_le_abs _
        have h2 : M₁ * ‖perp x‖ ≤ M₁ * r := mul_le_mul_of_nonneg_left hpr hM₁.le
        linarith
      have h3K : 1 + 4 * M₁ / (c * L) ≤ K := by
        dsimp only [K]
        have h1 := le_max_right (1 / s₂) (4 * M₁ / (c * L))
        have h2 := le_max_right (1 / s₁) (max (1 / s₂) (4 * M₁ / (c * L)))
        linarith
      have hKr : (1 + 4 * M₁ / (c * L)) * r ≤ K * r := mul_le_mul_of_nonneg_right h3K hr
      by_cases hhalf : t ≤ L / 2
      · left
        have ht_le : t ≤ (4 * M₁ / (c * L)) * r := by
          have hct : 0 ≤ (c / 2) * t := by positivity
          have h1 : (c / 2) * t * (L / 2) ≤ (c / 2) * t * (L - t) :=
            mul_le_mul_of_nonneg_left (by linarith) hct
          have h2 : (c * L) * t ≤ 4 * M₁ * r := by linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hL)]
          linarith
        have hnorm_le : ‖x - z₁‖ ≤ t + r := by
          calc ‖x - z₁‖ = ‖t • e₁ + perp x‖ := by rw [hx_eq]
            _ ≤ ‖t • e₁‖ + ‖perp x‖ := norm_add_le _ _
            _ = t + ‖perp x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0, he₁_norm, mul_one]
            _ ≤ t + r := by linarith
        linarith
      · right
        push Not at hhalf
        have hLt_le : L - t ≤ (4 * M₁ / (c * L)) * r := by
          have hcLt : 0 ≤ (c / 2) * (L - t) := mul_nonneg (by positivity) (sub_nonneg.mpr htL)
          have h1 : (c / 2) * (L - t) * (L / 2) ≤ (c / 2) * (L - t) * t :=
            mul_le_mul_of_nonneg_left hhalf.le hcLt
          have h2 : (c * L) * (L - t) ≤ 4 * M₁ * r := by linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hL)]
          linarith
        have hLe : z₂ - z₁ = L • e₁ := by
          simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
        have hx2_eq : x - z₂ = (-(L - t)) • e₁ + perp x := by
          calc x - z₂ = (x - z₁) - (z₂ - z₁) := by abel
            _ = (t • e₁ + perp x) - L • e₁ := by rw [hx_eq, hLe]
            _ = (-(L - t)) • e₁ + perp x := by rw [neg_smul, sub_smul]; abel
        have hnorm_le : ‖x - z₂‖ ≤ (L - t) + r := by
          calc ‖x - z₂‖ = ‖(-(L - t)) • e₁ + perp x‖ := by rw [hx2_eq]
            _ ≤ ‖(-(L - t)) • e₁‖ + ‖perp x‖ := norm_add_le _ _
            _ = (L - t) + ‖perp x‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
                  he₁_norm, mul_one]
            _ ≤ (L - t) + r := by linarith
        linarith

/-- A convex `C²` solution with `det D²u ≥ lam > 0` cannot touch a supporting plane at two distinct
boundary points `z₁ ≠ z₂ ∈ frontier Ω`. -/
theorem no_double_boundary_contact {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ lam Mφ : ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hlam : 0 < lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet_lo : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_b : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : Set.EqOn u φ (frontier Ω))
    {c₀ : ℝ} {p z₁ z₂ : EuclideanSpace ℝ (Fin n)}
    (hz₁ : z₁ ∈ frontier Ω) (hz₂ : z₂ ∈ frontier Ω) (hz_ne : z₁ ≠ z₂)
    (hsupp : ∀ x ∈ closure Ω, c₀ + ⟪p, x⟫_ℝ ≤ u x)
    (hcont₁ : u z₁ = c₀ + ⟪p, z₁⟫_ℝ) (hcont₂ : u z₂ = c₀ + ⟪p, z₂⟫_ℝ) : False := by
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  let L : ℝ := ‖z₂ - z₁‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  let e₁ : EuclideanSpace ℝ (Fin n) := L⁻¹ • (z₂ - z₁)
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖L⁻¹ • (z₂ - z₁)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, inv_mul_cancel₀ hL.ne']
  have he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
  let m : EuclideanSpace ℝ (Fin n) := z₁ + (L / 2) • e₁
  let perp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    (x - z₁) - ⟪x - z₁, e₁⟫_ℝ • e₁
  have hperp_m : ∀ x, perp x = (x - m) - ⟪x - m, e₁⟫_ℝ • e₁ := fun x ↦ by
    have h1 : x - m = (x - z₁) - (L / 2) • e₁ := by simp only [m]; abel
    rw [h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, one_pow,
      mul_one, sub_smul]
    simp only [perp]; abel
  have hρ_m : ρ m < 0 := by
    have h1 := chord_defining_le hconv hW hclW hρ2 hfr hhess hz₁ hz₂ hz_ne
      (by linarith : (0 : ℝ) ≤ L / 2) (by linarith : L / 2 ≤ L)
    dsimp only [m]
    nlinarith [sq_pos_of_pos hL]
  have hm_cl : m ∈ closure Ω := by
    have heq : m = (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ := by
      have hLe : (L / 2) • e₁ = (1 / 2 : ℝ) • (z₂ - z₁) := by
        simp only [e₁, smul_smul]; congr 1; field_simp [hL.ne']
      simp only [m, hLe, smul_sub]; module
    rw [heq]
    exact hconv.closure (frontier_subset_closure hz₁) (frontier_subset_closure hz₂)
      (by norm_num) (by norm_num) (by norm_num)
  have hm_Ω : m ∈ Ω := (hsign m (hclW hm_cl)).mpr hρ_m
  -- Quadratic upper bounds near `z₁` and `z₂` on `frontier Ω`.
  obtain ⟨Cq₁, hCq₁, hquad₁⟩ := boundary_contact_tangential_and_quad hopen hne hconv hW hclW hρ3
    hsign hfr hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hMφ hgrad_ge hgrad_le hderiv_le
    hφ_c hφ_cd hφ_b hbdry hz₁ hsupp hcont₁
  obtain ⟨Cq₂, hCq₂, hquad₂⟩ := boundary_contact_tangential_and_quad hopen hne hconv hW hclW hρ3
    hsign hfr hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hMφ hgrad_ge hgrad_le hderiv_le
    hφ_c hφ_cd hφ_b hbdry hz₂ hsupp hcont₂
  obtain ⟨K, hK_pos, hnear⟩ := frontier_near_chord_endpoints hconv hW hclW hρ2 hsign hfr hhess
    hc hM₁ hgrad_le (fun z hz ↦ (hderiv_le z hz z (mem_closedBall_self hδ_W.le)).1)
    hz₁ hz₂ hz_ne
  -- Choose `C₁` and sufficiently small radius `r > 0`.
  let C₁ : ℝ := max Cq₁ Cq₂ * K ^ 2
  have hC₁ : 0 < C₁ := by positivity
  let denom : ℝ := (4 * C₁) ^ (n - 1) * (64 * C₁ / L ^ 2)
  have hdenom : 0 < denom := by positivity
  let r : ℝ := min (δ_W / K) (min (L / (4 * K)) (Real.sqrt (lam / (2 * denom))))
  have hr : 0 < r := lt_min (div_pos hδ_W hK_pos)
    (lt_min (div_pos hL (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  have hr_δ : K * r ≤ δ_W := by
    have h1 : K * r ≤ K * (δ_W / K) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK_pos.le
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at h1
  have hr_L : K * r ≤ L / 4 := by
    have h1 : r ≤ L / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hK_pos.le
    rwa [show K * (L / (4 * K)) = L / 4 by field_simp [hK_pos.ne']] at h2
  have hr_det : denom * r ^ 2 ≤ lam / 2 := by
    have h1 : r ≤ Real.sqrt (lam / (2 * denom)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r ^ 2 ≤ lam / (2 * denom) := by
      calc r ^ 2 ≤ Real.sqrt (lam / (2 * denom)) ^ 2 := pow_le_pow_left₀ hr.le h1 2
        _ = lam / (2 * denom) := Real.sq_sqrt (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hdenom.le
    rwa [show denom * (lam / (2 * denom)) = lam / 2 by field_simp [hdenom.ne']] at h3
  -- Define `v(x) = u(x) - (c₀ + ⟪p, x⟫)` and cylinder `C_r = Ω ∩ {‖perp x‖ < r}`.
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (c₀ + ⟪p, x⟫_ℝ)
  let C_r : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | ‖perp x‖ < r}
  have hperp_cont : Continuous perp := by dsimp only [perp]; fun_prop
  have hC_open : IsOpen C_r := hopen.inter (isOpen_lt hperp_cont.norm continuous_const)
  have hC_sub : C_r ⊆ Ω := fun _ hx ↦ hx.1
  have hC_bdd : Bornology.IsBounded C_r := hbdd.subset hC_sub
  have hC_conv : Convex ℝ C_r := by
    change Convex ℝ (Ω ∩ {x | ‖perp x‖ < r})
    refine hconv.inter ?_
    intro x hx y hy a b ha hb hab
    have hlin : perp (a • x + b • y) = a • perp x + b • perp y := by
      have h1 : (a • x + b • y) - z₁ = a • (x - z₁) + b • (y - z₁) := by
        have hsum : (a + b) • z₁ = z₁ := by rw [hab, one_smul]
        calc (a • x + b • y) - z₁ = (a • x + b • y) - (a + b) • z₁ := by rw [hsum]
          _ = a • (x - z₁) + b • (y - z₁) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [perp, h1, inner_add_left, real_inner_smul_left]
      module
    calc ‖perp (a • x + b • y)‖ = ‖a • perp x + b • perp y‖ := by rw [hlin]
      _ ≤ ‖a • perp x‖ + ‖b • perp y‖ := norm_add_le _ _
      _ = a * ‖perp x‖ + b * ‖perp y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            subst ha0; subst hb1; simpa using hy
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * ‖perp x‖ < a * r := mul_lt_mul_of_pos_left hx ha_pos
            have h2 : b * ‖perp y‖ ≤ b * r := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
            linarith
      _ = r := by rw [← add_mul, hab, one_mul]
  -- Bound `v ≤ C₁ r²` on `frontier Ω ∩ {‖perp x‖ ≤ r}` and then on all of `closure C_r`.
  have hv_fr_Ω : ∀ x ∈ frontier Ω, ‖perp x‖ ≤ r → v x ≤ C₁ * r ^ 2 := fun x hx hpr ↦ by
    rcases hnear hr.le x hx hpr with h1 | h2
    · have hq := hquad₁ x hx (h1.trans hr_δ)
      have hsq : ‖x - z₁‖ ^ 2 ≤ (K * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hle : Cq₁ * ‖x - z₁‖ ^ 2 ≤ max Cq₁ Cq₂ * (K * r) ^ 2 :=
        mul_le_mul (le_max_left _ _) hsq (sq_nonneg _) (by positivity)
      exact hq.trans (by dsimp only [C₁]; linarith)
    · have hq := hquad₂ x hx (h2.trans hr_δ)
      have hsq : ‖x - z₂‖ ^ 2 ≤ (K * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hle : Cq₂ * ‖x - z₂‖ ^ 2 ≤ max Cq₁ Cq₂ * (K * r) ^ 2 :=
        mul_le_mul (le_max_right _ _) hsq (sq_nonneg _) (by positivity)
      exact hq.trans (by dsimp only [C₁]; linarith)
  have hv_cont : ContinuousOn v (closure Ω) :=
    hu_c.sub (continuousOn_const.add (continuous_const.inner continuous_id).continuousOn)
  have hv_conv_Ω : ConvexOn ℝ Ω v := by
    refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hu_conv.2 hx hy ha hb hab
    have hcab : (a + b) * c₀ = c₀ := by rw [hab, one_mul]
    simp only [v, smul_eq_mul, inner_add_right, real_inner_smul_right] at h1 ⊢
    linarith
  have hv_conv_cl : ConvexOn ℝ (closure Ω) v :=
    convexOn_closure_of_convexOn_continuousOn hconv hv_conv_Ω hv_cont
  have hv_le_cl : ∀ x ∈ closure Ω, ‖perp x‖ ≤ r → v x ≤ C₁ * r ^ 2 := fun x hx hpr ↦ by
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨t₁, ht₁, _, hfr₁⟩ := ma_ray_exit_frontier hopen hbdd hxΩ he₁_ne
      obtain ⟨t₂, ht₂, _, hfr₂⟩ := ma_ray_exit_frontier hopen hbdd hxΩ (neg_ne_zero.mpr he₁_ne)
      have hperp_shift : ∀ s : ℝ, perp (x + s • e₁) = perp x := fun s ↦ by
        have h1 : (x + s • e₁) - z₁ = (x - z₁) + s • e₁ := by abel
        simp only [perp, h1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          he₁_norm, one_pow, mul_one, add_smul]
        abel
      have hq₁_le : v (x + t₁ • e₁) ≤ C₁ * r ^ 2 :=
        hv_fr_Ω _ hfr₁ (by rw [hperp_shift]; exact hpr)
      have hq₂_le : v (x + t₂ • (-e₁)) ≤ C₁ * r ^ 2 := by
        have heq : x + t₂ • (-e₁) = x + (-t₂) • e₁ := by rw [smul_neg, neg_smul]
        exact hv_fr_Ω _ hfr₂ (by rw [heq, hperp_shift]; exact hpr)
      have hsum : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by
        field_simp [show t₁ + t₂ ≠ 0 by linarith]; ring
      have hcomb : (t₂ / (t₁ + t₂)) • (x + t₁ • e₁) +
          (t₁ / (t₁ + t₂)) • (x + t₂ • (-e₁)) = x := by
        have hcoeff : (t₂ / (t₁ + t₂)) * t₁ - (t₁ / (t₁ + t₂)) * t₂ = 0 := by ring
        calc (t₂ / (t₁ + t₂)) • (x + t₁ • e₁) + (t₁ / (t₁ + t₂)) • (x + t₂ • (-e₁))
            = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • x +
              ((t₂ / (t₁ + t₂)) * t₁ - (t₁ / (t₁ + t₂)) * t₂) • e₁ := by module
          _ = x := by rw [hsum, one_smul, hcoeff, zero_smul, add_zero]
      have hcv := hv_conv_cl.2 (frontier_subset_closure hfr₁) (frontier_subset_closure hfr₂)
        (div_nonneg ht₂.le (by linarith)) (div_nonneg ht₁.le (by linarith)) hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have h1 : (t₂ / (t₁ + t₂)) * v (x + t₁ • e₁) ≤ (t₂ / (t₁ + t₂)) * (C₁ * r ^ 2) :=
        mul_le_mul_of_nonneg_left hq₁_le (div_nonneg ht₂.le (by linarith))
      have h2 : (t₁ / (t₁ + t₂)) * v (x + t₂ • (-e₁)) ≤ (t₁ / (t₁ + t₂)) * (C₁ * r ^ 2) :=
        mul_le_mul_of_nonneg_left hq₂_le (div_nonneg ht₁.le (by linarith))
      have hsum' : (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) * (C₁ * r ^ 2) = C₁ * r ^ 2 := by
        rw [hsum, one_mul]
      linarith
    · exact hv_fr_Ω x (by rw [frontier, hopen.interior_eq]; exact ⟨hx, hxΩ⟩) hpr
  -- Quadratic barrier `b_r(x) = 2 C₁ ‖perp x‖² + (32 C₁ r² / L²) ⟪x - m, e₁⟫² - C₁ r²`.
  let a_b : ℝ := 2 * C₁
  let b_b : ℝ := 32 * C₁ * r ^ 2 / L ^ 2
  let d_b : ℝ := C₁ * r ^ 2
  let b_r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    a_b * ‖(x - m) - ⟪x - m, e₁⟫_ℝ • e₁‖ ^ 2 + b_b * ⟪x - m, e₁⟫_ℝ ^ 2 - d_b
  obtain ⟨hb_cd_all, hb_hess, hb_det⟩ := det_hessian_quadratic_decomp hn he₁_norm a_b b_b d_b
  have hb_conv : ConvexOn ℝ C_r b_r :=
    convexOn_of_contDiffOn_two_inner_nonneg hC_open hC_conv hb_cd_all.contDiffOn fun x _ w ↦ by
      rw [hb_hess x w]
      have ha_nn : 0 ≤ a_b := by positivity
      have hb_nn : 0 ≤ b_b := by positivity
      positivity
  -- Compare `v` and `b_r` on `frontier C_r`.
  have hfr_le : ∀ x ∈ frontier C_r, v x ≤ b_r x := fun x hx ↦ by
    have hx_clΩ : x ∈ closure Ω := closure_mono hC_sub hx.1
    have hx_pr : ‖perp x‖ ≤ r := by
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | ‖perp y‖ ≤ r} :=
        isClosed_le hperp_cont.norm continuous_const
      have hsub_r : C_r ⊆ {y : EuclideanSpace ℝ (Fin n) | ‖perp y‖ ≤ r} :=
        fun y hy ↦ le_of_lt hy.2
      exact closure_minimal hsub_r hclosed hx.1
    have hv_le : v x ≤ C₁ * r ^ 2 := hv_le_cl x hx_clΩ hx_pr
    have hb_eq : b_r x = 2 * C₁ * ‖perp x‖ ^ 2 + b_b * ⟪x - m, e₁⟫_ℝ ^ 2 - C₁ * r ^ 2 := by
      simp only [b_r, a_b, d_b, hperp_m]
    rw [hb_eq]
    by_cases hlat : ‖perp x‖ = r
    · rw [hlat]
      have hterm : 0 ≤ b_b * ⟪x - m, e₁⟫_ℝ ^ 2 := by positivity
      linarith
    · have hlt : ‖perp x‖ < r := lt_of_le_of_ne hx_pr hlat
      have hx_not_Ω : x ∉ Ω := fun hxΩ ↦ hx.2 (by rw [hC_open.interior_eq]; exact ⟨hxΩ, hlt⟩)
      have hx_frΩ : x ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨hx_clΩ, hx_not_Ω⟩
      have hinner_sq : L ^ 2 / 16 ≤ ⟪x - m, e₁⟫_ℝ ^ 2 := by
        rcases hnear hr.le x hx_frΩ hx_pr with h1 | h2
        · have hdiff : x - m = (x - z₁) - (L / 2) • e₁ := by simp only [m]; abel
          have hinn : ⟪x - m, e₁⟫_ℝ ≤ -(L / 4) := by
            rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm,
              one_pow, mul_one]
            have hle : ⟪x - z₁, e₁⟫_ℝ ≤ K * r :=
              ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq
                (by rw [he₁_norm, mul_one]))).trans h1
            linarith
          nlinarith
        · have hLe : z₂ - z₁ = L • e₁ := by
            simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
          have hdiff : x - m = (x - z₂) + (L / 2) • e₁ := by
            calc x - m = (x - z₂) + (z₂ - z₁) - (L / 2) • e₁ := by simp only [m]; abel
              _ = (x - z₂) + L • e₁ - (L / 2) • e₁ := by rw [hLe]
              _ = (x - z₂) + (L / 2) • e₁ := by module
          have hinn : L / 4 ≤ ⟪x - m, e₁⟫_ℝ := by
            rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm,
              one_pow, mul_one]
            have hge : -(K * r) ≤ ⟪x - z₂, e₁⟫_ℝ := by
              have hle : |⟪x - z₂, e₁⟫_ℝ| ≤ K * r :=
                ((abs_real_inner_le_norm _ _).trans_eq (by rw [he₁_norm, mul_one])).trans h2
              linarith [(abs_le.mp hle).1]
            linarith
          nlinarith
      have hterm : 2 * C₁ * r ^ 2 ≤ b_b * ⟪x - m, e₁⟫_ℝ ^ 2 := by
        have h1 : b_b * (L ^ 2 / 16) ≤ b_b * ⟪x - m, e₁⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left hinner_sq (by positivity)
        have h2 : b_b * (L ^ 2 / 16) = 2 * C₁ * r ^ 2 := by
          dsimp only [b_b]; field_simp [hL.ne']; ring
        linarith
      have hperp_nn : 0 ≤ 2 * C₁ * ‖perp x‖ ^ 2 := by positivity
      linarith
  -- Determinant comparison `det D² b_r ≤ det D² v` on `C_r`.
  have hv_cd : ContDiffOn ℝ 2 v C_r :=
    (hu_cd.mono hC_sub).sub (contDiffOn_const.add (contDiff_const.inner ℝ contDiff_id).contDiffOn)
  have hdet_le : ∀ x ∈ C_r, (fderiv ℝ (∇ b_r) x).det ≤ (fderiv ℝ (∇ v) x).det := fun x hx ↦ by
    have hfd_eq : fderiv ℝ (∇ v) x = fderiv ℝ (∇ u) x :=
      fderiv_gradient_sub_affine hopen hu_cd c₀ p (hC_sub hx)
    rw [hfd_eq, hb_det x]
    have hcalc : (2 * a_b) ^ (n - 1) * (2 * b_b) = denom * r ^ 2 := by
      dsimp only [a_b, b_b, denom]; ring
    rw [hcalc]
    linarith [hdet_lo x (hC_sub hx)]
  -- Apply smooth comparison `le_of_det_le_of_le_frontier` and evaluate at `m ∈ C_r`.
  have hcomp := le_of_det_le_of_le_frontier hn hC_open hC_bdd hb_conv
    (hv_conv_Ω.subset hC_sub hC_conv)
    hb_cd_all.continuous.continuousOn (hv_cont.mono (closure_mono hC_sub))
    hb_cd_all.contDiffOn hv_cd hdet_le hfr_le
  have hm_C : m ∈ C_r := ⟨hm_Ω, by rw [hperp_m m]; simp [hr]⟩
  have hvm_le := hcomp m (subset_closure hm_C)
  have hbm : b_r m = -(C₁ * r ^ 2) := by simp [b_r, d_b]
  have hvm_nn : 0 ≤ v m := by
    have := hsupp m (subset_closure hm_Ω); dsimp only [v]; linarith
  have hcr_pos : 0 < C₁ * r ^ 2 := by positivity
  linarith

/-! ### Exclusion of exposed interior contact points -/

/-- A convex `C²` solution with `lam ≤ det D²u ≤ Lam` (`0 < lam ≤ Lam`) cannot have an exposed
interior contact point `e ∈ Ω` in a contact set `Σ = {x ∈ closure Ω | u x = c₀ + ⟪p, x⟫}` that
contains another point `w ≠ e`. -/
theorem no_exposed_interior_contact {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam Lam : ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam)
    {c₀ : ℝ} {p e w ν : EuclideanSpace ℝ (Fin n)}
    (he_Ω : e ∈ Ω) (hw_cl : w ∈ closure Ω) (hw_ne : w ≠ e)
    (hsupp : ∀ x ∈ closure Ω, c₀ + ⟪p, x⟫_ℝ ≤ u x)
    (he_eq : u e = c₀ + ⟪p, e⟫_ℝ) (hw_eq : u w = c₀ + ⟪p, w⟫_ℝ)
    (hexp : ∀ x ∈ closure Ω, u x = c₀ + ⟪p, x⟫_ℝ → x ≠ e → ⟪ν, x - e⟫_ℝ < 0) : False := by
  classical
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    let v0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ u x - (c₀ + ⟪p, x⟫_ℝ)
    have hv0_cont : ContinuousOn v0 (closure Ω) :=
      hu_c.sub (continuousOn_const.add (continuous_const.inner continuous_id).continuousOn)
    have hv0_nn : ∀ x ∈ closure Ω, 0 ≤ v0 x := fun x hx ↦ by
      dsimp only [v0]; linarith [hsupp x hx]
    have hv0_conv_Ω : ConvexOn ℝ Ω v0 := by
      refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h1 := hu_conv.2 hx hy ha hb hab
      have hcab : (a + b) * c₀ = c₀ := by rw [hab, one_mul]
      simp only [v0, smul_eq_mul, inner_add_right, real_inner_smul_right] at h1 ⊢
      linarith
    have hv0_conv_cl : ConvexOn ℝ (closure Ω) v0 :=
      convexOn_closure_of_convexOn_continuousOn hconv hv0_conv_Ω hv0_cont
    have hw_neg : ⟪ν, w - e⟫_ℝ < 0 := hexp w hw_cl hw_eq hw_ne
    have hwe_pos : 0 < ⟪ν, e - w⟫_ℝ := by
      have : e - w = -(w - e) := by abel
      rw [this, inner_neg_right]; linarith
    let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ ⟪ν, x - e⟫_ℝ
    have hg_cont : Continuous g := by fun_prop
    -- Separate `S_contact ∩ frontier Ω` strictly below `e` along `ν`.
    let S_fr : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ frontier Ω | v0 x = 0}
    have hcl_compact : IsCompact (closure Ω) :=
      isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    have hfr_compact : IsCompact (frontier Ω) :=
      hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hS_fr_compact : IsCompact S_fr := by
      have hclosed : IsClosed S_fr := by
        have h1 : S_fr = frontier Ω ∩ (closure Ω ∩ v0 ⁻¹' {0}) := by
          ext x; simp only [S_fr, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, frontier_subset_closure h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [h1]
        exact isClosed_frontier.inter
          (hv0_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
      exact hfr_compact.of_isClosed_subset hclosed (fun _ hx ↦ hx.1)
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ⟪ν, e - w⟫_ℝ / 2 ∧
        ∀ x ∈ S_fr, ⟪ν, x - e⟫_ℝ + δ < 0 := by
      by_cases hne_fr : S_fr.Nonempty
      · obtain ⟨x_max, hx_max, hmax⟩ := hS_fr_compact.exists_isMaxOn hne_fr hg_cont.continuousOn
        have hx_ne : x_max ≠ e := fun hEq ↦ by
          have : e ∈ frontier Ω := hEq ▸ hx_max.1
          rw [frontier, hopen.interior_eq] at this
          exact this.2 he_Ω
        have hx_max_eq : u x_max = c₀ + ⟪p, x_max⟫_ℝ := by
          have h0 : v0 x_max = 0 := hx_max.2
          dsimp only [v0] at h0; linarith
        have hmax_neg : ⟪ν, x_max - e⟫_ℝ < 0 :=
          hexp x_max (frontier_subset_closure hx_max.1) hx_max_eq hx_ne
        let δ : ℝ := min ((-⟪ν, x_max - e⟫_ℝ) / 2) (⟪ν, e - w⟫_ℝ / 2)
        refine ⟨δ, lt_min (by linarith) (by linarith), min_le_right _ _, fun x hx ↦ ?_⟩
        have hle : ⟪ν, x - e⟫_ℝ ≤ ⟪ν, x_max - e⟫_ℝ := hmax hx
        have hδ_le : δ ≤ (-⟪ν, x_max - e⟫_ℝ) / 2 := min_le_left _ _
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne_fr
        exact ⟨⟪ν, e - w⟫_ℝ / 2, half_pos hwe_pos, le_rfl,
          fun x hx ↦ by rw [hne_fr] at hx; exact hx.elim⟩
    obtain ⟨δ, hδ_pos, hδ_le, hS_fr_neg⟩ := hδ_ex
    -- Get the universal deep-point chord constant `C_E` from TauCeti.
    obtain ⟨C_E, hCE⟩ := TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le
      (E := EuclideanSpace ℝ (Fin (m + 1))) (volume : Measure _)
    have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
    let t₀ : ℝ := lam / (2 * ((C_E : ℝ) + 1) * Lam * 2 ^ (m + 1))
    have ht₀_pos : 0 < t₀ := by positivity
    let α : ℝ := min δ (t₀ * δ / 4)
    have hα_pos : 0 < α := lt_min hδ_pos (by positivity)
    -- Compactness gives positive lower bounds `η_fr`, `η_α` for `v0`.
    let K_fr : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ frontier Ω | 0 ≤ g x + δ}
    have hK_fr_comp : IsCompact K_fr :=
      hfr_compact.of_isClosed_subset
        (isClosed_frontier.inter (isClosed_le continuous_const (hg_cont.add continuous_const)))
        (fun _ hx ↦ hx.1)
    have hη_fr_ex : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K_fr, η ≤ v0 x := by
      by_cases hne_k : K_fr.Nonempty
      · obtain ⟨x₀, hx₀, hmin⟩ := hK_fr_comp.exists_isMinOn hne_k
          (hv0_cont.mono (fun x hx ↦ frontier_subset_closure hx.1))
        have hpos : 0 < v0 x₀ := by
          have hnn := hv0_nn x₀ (frontier_subset_closure hx₀.1)
          refine lt_of_le_of_ne hnn fun h0 ↦ ?_
          have := hS_fr_neg x₀ ⟨hx₀.1, h0.symm⟩
          have hx₀2 : 0 ≤ ⟪ν, x₀ - e⟫_ℝ + δ := hx₀.2
          linarith
        exact ⟨v0 x₀, hpos, fun x hx ↦ hmin hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne_k
        exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hne_k] at hx; exact hx.elim⟩
    obtain ⟨η_fr, hη_fr_pos, hη_fr⟩ := hη_fr_ex
    let K_α : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ closure Ω | α ≤ g x}
    have hK_α_comp : IsCompact K_α :=
      hcl_compact.of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const hg_cont))
        (fun _ hx ↦ hx.1)
    have hη_α_ex : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K_α, η ≤ v0 x := by
      by_cases hne_k : K_α.Nonempty
      · obtain ⟨x₀, hx₀, hmin⟩ := hK_α_comp.exists_isMinOn hne_k (hv0_cont.mono (fun _ hx ↦ hx.1))
        have hpos : 0 < v0 x₀ := by
          have hnn := hv0_nn x₀ hx₀.1
          refine lt_of_le_of_ne hnn fun h0 ↦ ?_
          have hx₀2 : α ≤ ⟪ν, x₀ - e⟫_ℝ := hx₀.2
          have hx₀_ne : x₀ ≠ e := fun hEq ↦ by
            rw [hEq, sub_self, inner_zero_right] at hx₀2; linarith
          have := hexp x₀ hx₀.1 (by dsimp only [v0] at h0; linarith) hx₀_ne
          linarith
        exact ⟨v0 x₀, hpos, fun x hx ↦ hmin hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne_k
        exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hne_k] at hx; exact hx.elim⟩
    obtain ⟨η_α, hη_α_pos, hη_α⟩ := hη_α_ex
    -- Uniform bound on `|⟪ν, x - e⟫ + δ|` on `closure Ω`.
    obtain ⟨R, hR⟩ := hbdd.closure.subset_closedBall e
    let M_ν : ℝ := ‖ν‖ * max R 0 + δ + 1
    have hM_ν_pos : 0 < M_ν := by positivity
    have hlin_le : ∀ x ∈ closure Ω, ⟪ν, x - e⟫_ℝ + δ ≤ M_ν := fun x hx ↦ by
      have hxR : ‖x - e‖ ≤ max R 0 :=
        (by simpa [mem_closedBall, dist_eq_norm] using hR hx : ‖x - e‖ ≤ R).trans (le_max_left R 0)
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm ν (x - e))
      have h2 : ‖ν‖ * ‖x - e‖ ≤ ‖ν‖ * max R 0 := mul_le_mul_of_nonneg_left hxR (norm_nonneg ν)
      dsimp only [M_ν]; linarith
    -- Choose one small `ε > 0` and set `v_ε(x) = v0(x) - ε (⟪ν, x - e⟫ + δ)`.
    let ε : ℝ := min (η_fr / (2 * M_ν)) (η_α / (2 * M_ν))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_fr : ε * M_ν < η_fr := by
      have h1 : ε * M_ν ≤ (η_fr / (2 * M_ν)) * M_ν :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hM_ν_pos.le
      rw [show η_fr / (2 * M_ν) * M_ν = η_fr / 2 by field_simp [hM_ν_pos.ne']] at h1
      linarith
    have hε_α : ε * M_ν < η_α := by
      have h1 : ε * M_ν ≤ (η_α / (2 * M_ν)) * M_ν :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hM_ν_pos.le
      rw [show η_α / (2 * M_ν) * M_ν = η_α / 2 by field_simp [hM_ν_pos.ne']] at h1
      linarith
    let v_ε : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ v0 x - ε * (⟪ν, x - e⟫_ℝ + δ)
    let G_ε : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ Ω | v_ε x < 0}
    have hlin_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ε * (⟪ν, x - e⟫_ℝ + δ)) := by fun_prop
    have hv_ε_cont : ContinuousOn v_ε (closure Ω) := hv0_cont.sub hlin_cont.continuousOn
    have hG_open : IsOpen G_ε := by
      have heq : G_ε = Ω ∩ {x | v_ε x < 0} := rfl
      have hcont_Ω : ContinuousOn v_ε Ω := hv_ε_cont.mono subset_closure
      exact hcont_Ω.isOpen_inter_preimage hopen isOpen_Iio
    have hG_sub : G_ε ⊆ Ω := fun _ hx ↦ hx.1
    have hG_bdd : Bornology.IsBounded G_ε := hbdd.subset hG_sub
    have hv_ε_conv_Ω : ConvexOn ℝ Ω v_ε := by
      refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h1 := hv0_conv_Ω.2 hx hy ha hb hab
      have hsub : (a • x + b • y) - e = a • (x - e) + b • (y - e) := by
        have hsum : (a + b) • e = e := by rw [hab, one_smul]
        calc (a • x + b • y) - e = (a • x + b • y) - (a + b) • e := by rw [hsum]
          _ = a • (x - e) + b • (y - e) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hcab : (a + b) * (ε * δ) = ε * δ := by rw [hab, one_mul]
      simp only [v_ε, hsub, inner_add_right, real_inner_smul_right, smul_eq_mul] at h1 ⊢
      linarith
    have hG_conv : Convex ℝ G_ε := by
      intro x hx y hy a b ha hb hab
      refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
      have hcv := hv_ε_conv_Ω.2 hx.1 hy.1 ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hcv
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1; linarith [hy.2]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * v_ε x < 0 := mul_neg_of_pos_of_neg ha_pos hx.2
        have h2 : b * v_ε y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.2.le
        linarith
    -- `v_ε > 0` on `frontier Ω` and on `K_α`, hence `v_ε = 0` on `frontier G_ε` and
    -- `⟪ν, x - e⟫ < α` on `G_ε`.
    have hv_ε_fr_pos : ∀ x ∈ frontier Ω, 0 < v_ε x := fun x hx ↦ by
      by_cases hneg : ⟪ν, x - e⟫_ℝ + δ < 0
      · have h1 := hv0_nn x (frontier_subset_closure hx)
        dsimp only [v_ε]; nlinarith
      · push Not at hneg
        have h1 := hη_fr x ⟨hx, hneg⟩
        have h2 := hlin_le x (frontier_subset_closure hx)
        have h3 : ε * (⟪ν, x - e⟫_ℝ + δ) ≤ ε * M_ν := mul_le_mul_of_nonneg_left h2 hε_pos.le
        dsimp only [v_ε]; linarith
    have hv_ε_Kα_pos : ∀ x ∈ K_α, 0 < v_ε x := fun x hx ↦ by
      have h1 := hη_α x hx
      have h2 := hlin_le x hx.1
      have h3 : ε * (⟪ν, x - e⟫_ℝ + δ) ≤ ε * M_ν := mul_le_mul_of_nonneg_left h2 hε_pos.le
      dsimp only [v_ε]; linarith
    have hG_lt_α : ∀ x ∈ G_ε, ⟪ν, x - e⟫_ℝ < α := fun x hx ↦ by
      by_contra hge
      push Not at hge
      have := hv_ε_Kα_pos x ⟨subset_closure hx.1, hge⟩
      linarith [hx.2]
    have hG_fr_zero : ∀ x ∈ frontier G_ε, v_ε x = 0 := fun x hx ↦ by
      have hx_clΩ : x ∈ closure Ω := closure_mono hG_sub hx.1
      have hle0 : v_ε x ≤ 0 := by
        obtain ⟨seq, hseqG, hlim⟩ := mem_closure_iff_seq_limit.mp hx.1
        have hlim' : Tendsto seq atTop (𝓝[closure Ω] x) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Eventually.of_forall fun k ↦ subset_closure (hG_sub (hseqG k)))
        exact le_of_tendsto ((hv_ε_cont x hx_clΩ).tendsto.comp hlim')
          (Eventually.of_forall fun k ↦ (hseqG k).2.le)
      have hx_Ω : x ∈ Ω := by
        by_contra hx_not
        have hx_fr : x ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨hx_clΩ, hx_not⟩
        linarith [hv_ε_fr_pos x hx_fr]
      have hge0 : 0 ≤ v_ε x := by
        by_contra hlt
        push Not at hlt
        exact hx.2 (by rw [hG_open.interior_eq]; exact ⟨hx_Ω, hlt⟩)
      linarith
    -- Points `e ∈ G_ε` and `z = (1 - θ) e + θ w ∈ G_ε` with `⟪ν, e - z⟫ = δ / 2`.
    let h_val : ℝ := ε * δ
    let k_val : ℝ := 2 * ε * δ
    have he_G : e ∈ G_ε := by
      refine ⟨he_Ω, ?_⟩
      have hv0_e : v0 e = 0 := by dsimp only [v0]; linarith
      simp only [v_ε, hv0_e, sub_self, inner_zero_right, zero_add, zero_sub]
      linarith [mul_pos hε_pos hδ_pos]
    have hve_le : v_ε e ≤ -h_val := by
      have hv0_e : v0 e = 0 := by dsimp only [v0]; linarith
      simp only [v_ε, h_val, hv0_e, sub_self, inner_zero_right, zero_add, zero_sub, le_refl]
    have hlow_G : ∀ x ∈ G_ε, -k_val ≤ v_ε x := fun x hx ↦ by
      have h1 : ⟪ν, x - e⟫_ℝ < δ := (hG_lt_α x hx).trans_le (min_le_left _ _)
      have h2 := hv0_nn x (subset_closure hx.1)
      dsimp only [v_ε, k_val]
      nlinarith
    let θ : ℝ := δ / (2 * ⟪ν, e - w⟫_ℝ)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    let z : EuclideanSpace ℝ (Fin (m + 1)) := (1 - θ) • e + θ • w
    have hz_Ω : z ∈ Ω := by
      have hz_eq : z = (1 - (1 - θ)) • w + (1 - θ) • e := by
        simp only [z, sub_sub_cancel]; abel
      rw [hz_eq]
      exact combo_mem_open_convex_of_mem_closure hopen hconv hw_cl he_Ω
        (sub_pos.mpr hθ_lt) (by linarith)
    have hv0_z : v0 z = 0 := by
      have hcv := hv0_conv_cl.2 (subset_closure he_Ω) hw_cl (by linarith) hθ_pos.le
        (sub_add_cancel 1 θ)
      have hv0_e : v0 e = 0 := by dsimp only [v0]; linarith
      have hv0_w : v0 w = 0 := by dsimp only [v0]; linarith
      rw [smul_eq_mul, smul_eq_mul, hv0_e, hv0_w] at hcv
      have hnn := hv0_nn z (subset_closure hz_Ω)
      dsimp only [z] at hnn ⊢
      linarith
    have hz_inn : ⟪ν, z - e⟫_ℝ = -(δ / 2) := by
      have hze : z - e = θ • (w - e) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
      rw [hze, real_inner_smul_right]
      have hneg : ⟪ν, w - e⟫_ℝ = -⟪ν, e - w⟫_ℝ := by
        rw [show w - e = -(e - w) by abel, inner_neg_right]
      rw [hneg]
      dsimp only [θ]
      field_simp [hwe_pos.ne']
    have hz_G : z ∈ G_ε := by
      refine ⟨hz_Ω, ?_⟩
      simp only [v_ε, hv0_z, hz_inn]
      nlinarith [mul_pos hε_pos hδ_pos]
    -- Monge–Ampère measure bounds on `G_ε` (since `v_ε` differs from `u` by an affine function).
    have hv_ε_cd : ContDiffOn ℝ 2 v_ε G_ε := by
      have h1 : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          c₀ + ⟪p, x⟫_ℝ) G_ε :=
        contDiffOn_const.add (contDiff_const.inner ℝ contDiff_id).contDiffOn
      have h2 : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ε * (⟪ν, x - e⟫_ℝ + δ)) G_ε :=
        contDiffOn_const.mul ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add
          contDiff_const).contDiffOn
      exact ((hu_cd.mono hG_sub).sub h1).sub h2
    have hdet_vε : ∀ x ∈ G_ε, lam ≤ (fderiv ℝ (∇ v_ε) x).det ∧
        (fderiv ℝ (∇ v_ε) x).det ≤ Lam := fun x hx ↦ by
      have hv_eq : v_ε = fun y ↦
          u y - ((c₀ + ε * (δ - ⟪ν, e⟫_ℝ)) + ⟪p + ε • ν, y⟫_ℝ) := by
        funext y
        simp only [v_ε, v0, inner_add_left, real_inner_smul_left, inner_sub_right]
        ring
      have hfd_eq : fderiv ℝ (∇ v_ε) x = fderiv ℝ (∇ u) x := by
        rw [hv_eq]
        exact fderiv_gradient_sub_affine hopen hu_cd (c₀ + ε * (δ - ⟪ν, e⟫_ℝ)) (p + ε • ν)
          (hG_sub hx)
      rw [hfd_eq]
      exact hdet x (hG_sub hx)
    obtain ⟨hMA_lo, hMA_hi⟩ := mongeAmpereMeasure_bounds_of_det_bounds hG_open
      (hv_ε_conv_Ω.subset hG_sub hG_conv) hv_ε_cd hdet_vε
    let lam_nn : ℝ≥0 := lam.toNNReal
    let Lam_nn : ℝ≥0 := Lam.toNNReal
    have hlam_coe : (lam_nn : ℝ) = lam := Real.coe_toNNReal lam hlam.le
    have hLam_coe : (Lam_nn : ℝ) = Lam := Real.coe_toNNReal Lam hLam.le
    have hlam_eq : ENNReal.ofReal lam = (lam_nn : ℝ≥0∞) := by
      rw [← hlam_coe, ENNReal.ofReal_coe_nnreal]
    have hLam_eq : ENNReal.ofReal Lam = (Lam_nn : ℝ≥0∞) := by
      rw [← hLam_coe, ENNReal.ofReal_coe_nnreal]
    have hMA_lo' : (lam_nn : ℝ≥0∞) • (volume : Measure _).restrict G_ε ≤
        TauCeti.mongeAmpereMeasure (volume : Measure _)
          (fun x ↦ if x ∈ G_ε then (v_ε x : EReal) else ⊤) := by
      rw [← hlam_eq]; exact hMA_lo
    have hMA_hi' : TauCeti.mongeAmpereMeasure (volume : Measure _)
        (fun x ↦ if x ∈ G_ε then (v_ε x : EReal) else ⊤) G_ε ≤
        (Lam_nn : ℝ≥0∞) * (volume : Measure _) G_ε := by
      have h1 := Measure.le_iff'.1 hMA_hi G_ε
      rw [← hLam_eq]
      simpa [Measure.restrict_apply_self] using h1
    -- Apply `TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le` to obtain contradiction!
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
    have hstrict : (C_E : ℝ) * (Lam_nn : ℝ) * k_val ^ Module.finrank ℝ
        (EuclideanSpace ℝ (Fin (m + 1))) * t₀ <
        (lam_nn : ℝ) * h_val ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [hfinrank, hlam_coe, hLam_coe]
      have hkh : k_val = 2 * h_val := by dsimp only [k_val, h_val]; ring
      have hh_pos : 0 < h_val := mul_pos hε_pos hδ_pos
      rw [hkh, mul_pow]
      have hcalc : (C_E : ℝ) * Lam * (2 ^ (m + 1) * h_val ^ (m + 1)) * t₀ =
          ((C_E : ℝ) / (2 * ((C_E : ℝ) + 1))) * (lam * h_val ^ (m + 1)) := by
        dsimp only [t₀]
        have h1 : (2 : ℝ) * ((C_E : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp [h1, hLam.ne', h2]
      rw [hcalc]
      have hlt1 : (C_E : ℝ) / (2 * ((C_E : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [C_E.coe_nonneg]
      exact mul_lt_of_lt_one_left (by positivity) hlt1
    have hmem := hCE G_ε v_ε lam_nn Lam_nn h_val k_val hG_open hG_bdd
      (hv_ε_conv_Ω.subset hG_sub hG_conv) (hv_ε_cont.mono (closure_mono hG_sub))
      hG_fr_zero hlow_G hMA_lo' hMA_hi' e he_G (mul_pos hε_pos hδ_pos).le hve_le
      z hz_G t₀ ht₀_pos.le hstrict
    have hgt_α : α < ⟪ν, (e + t₀ • (e - z)) - e⟫_ℝ := by
      rw [add_sub_cancel_left, real_inner_smul_right]
      have hez : ⟪ν, e - z⟫_ℝ = δ / 2 := by
        rw [show e - z = -(z - e) by abel, inner_neg_right, hz_inn, neg_neg]
      rw [hez]
      have hα_le : α ≤ t₀ * δ / 4 := min_le_right _ _
      nlinarith [mul_pos ht₀_pos hδ_pos]
    linarith [hG_lt_α _ hmem]

/-! ### Strict separation from boundary supporting planes -/

/-- **Strict boundary convexity** for convex `C²(Ω) ∩ C(closure Ω)` solutions of
`lam ≤ det D²u ≤ Lam` (`0 < lam ≤ Lam`) on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ`
(`n ≥ 1`): every supporting affine plane `ℓ(x) = φ x₀ + ⟪p, x - x₀⟫ ≤ u x` anchored at
`x₀ ∈ frontier Ω` stays strictly below `u` at every `x ∈ closure Ω \ {x₀}`. -/
theorem strict_convexity_at_boundary {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ lam Lam Mφ : ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_b : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : Set.EqOn u φ (frontier Ω))
    {x₀ p : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (hsupp : ∀ x ∈ closure Ω, φ x₀ + ⟪p, x - x₀⟫_ℝ ≤ u x) :
    ∀ x ∈ closure Ω, x ≠ x₀ → φ x₀ + ⟪p, x - x₀⟫_ℝ < u x := by
  intro y hy hy_ne
  by_contra hnot
  push Not at hnot
  have hy_eq : u y = φ x₀ + ⟪p, y - x₀⟫_ℝ := le_antisymm hnot (hsupp y hy)
  let c₀ : ℝ := φ x₀ - ⟪p, x₀⟫_ℝ
  have hℓ_eq : ∀ x, φ x₀ + ⟪p, x - x₀⟫_ℝ = c₀ + ⟪p, x⟫_ℝ := fun x ↦ by
    dsimp only [c₀]; rw [inner_sub_right]; ring
  have hsupp' : ∀ x ∈ closure Ω, c₀ + ⟪p, x⟫_ℝ ≤ u x := fun x hx ↦ by
    rw [← hℓ_eq x]; exact hsupp x hx
  have hx₀_eq : u x₀ = c₀ + ⟪p, x₀⟫_ℝ := by
    rw [← hℓ_eq x₀, sub_self, inner_zero_right, add_zero]; exact hbdry hx₀
  let S_contact : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure Ω | u x = c₀ + ⟪p, x⟫_ℝ}
  have hS_comp : IsCompact S_contact := by
    have hcl_comp : IsCompact (closure Ω) :=
      isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    have hdiff_cont : ContinuousOn (fun x ↦ u x - (c₀ + ⟪p, x⟫_ℝ)) (closure Ω) :=
      hu_c.sub (continuousOn_const.add (continuous_const.inner continuous_id).continuousOn)
    have hEq : S_contact = closure Ω ∩ (fun x ↦ u x - (c₀ + ⟪p, x⟫_ℝ)) ⁻¹' {0} := by
      ext x; simp [S_contact, sub_eq_zero]
    rw [hEq]
    exact hcl_comp.of_isClosed_subset
      (hdiff_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
      Set.inter_subset_left
  have hy_S : y ∈ S_contact := ⟨hy, by rw [← hℓ_eq y]; exact hy_eq⟩
  obtain ⟨e, he_S, he_max⟩ := hS_comp.exists_isMaxOn ⟨y, hy_S⟩
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  have he_ne_x₀ : e ≠ x₀ := fun hEq ↦ by
    have h1 : ‖y - x₀‖ ^ 2 ≤ ‖e - x₀‖ ^ 2 := he_max hy_S
    rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero] at h1
    have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne))
    linarith
  have hexp : ∀ x ∈ closure Ω, u x = c₀ + ⟪p, x⟫_ℝ → x ≠ e → ⟪e - x₀, x - e⟫_ℝ < 0 := by
    intro x hx hx_eq hx_ne
    have hmax_x : ‖x - x₀‖ ^ 2 ≤ ‖e - x₀‖ ^ 2 := he_max ⟨hx, hx_eq⟩
    have hsplit : x - x₀ = (x - e) + (e - x₀) := by abel
    have hexpand : ‖x - x₀‖ ^ 2 =
        ‖x - e‖ ^ 2 + 2 * ⟪e - x₀, x - e⟫_ℝ + ‖e - x₀‖ ^ 2 := by
      rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (x - e) (e - x₀)]
      ring
    have hpos : 0 < ‖x - e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne))
    linarith
  by_cases he_Ω : e ∈ Ω
  · exact no_exposed_interior_contact hn hopen hbdd hconv hlam hlamLam hu_c hu_cd hu_conv hdet
      he_Ω (frontier_subset_closure hx₀) he_ne_x₀.symm hsupp' he_S.2 hx₀_eq hexp
  · have he_fr : e ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨he_S.1, he_Ω⟩
    exact no_double_boundary_contact hn hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hlam hMφ hgrad_ge hgrad_le hderiv_le hu_c hu_cd hu_conv
      (fun x hx ↦ (hdet x hx).1) hφ_c hφ_cd hφ_b hbdry hx₀ he_fr he_ne_x₀.symm hsupp' hx₀_eq he_S.2

end TauCeti.PDE
