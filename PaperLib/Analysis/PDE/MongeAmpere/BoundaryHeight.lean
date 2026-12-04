module

public import PaperLib.Analysis.PDE.MongeAmpere.SavinDomain
public import TauCeti.Analysis.Convex.Section.Basic

import PaperLib.Analysis.PDE.MongeAmpere.SavinStrict
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Boundary Section Height Lower Bound `(E1)` and Global `L¹` Laplacian Bound

This module establishes the first boundary pillar of the global `W^{2, 1+ε}` Monge–Ampère
estimate (De Philippis–Figalli–Savin 2013; Schmidt 2013; Savin 2013):

* `exists_boundary_section_height_lower_bound`: the sharp quadratic height lower bound
  `h_max(x₀) ≥ c_H (-ρ(x₀))²` via sheared ellipsoid quadratic barriers, together with
  compact containment `closure (S(x₀, h)) ⊆ Ω` and strip confinement `-ρ y ≥ c_strip (-ρ x₀)²`
  on `S(x₀, h)` for `h ≤ (c_H / 2) (-ρ x₀)²`;
* `exists_global_lintegral_laplacian_le`: the global `L¹` Laplacian bound
  `∫⁻_Ω Δ u ≤ ENNReal.ofReal C_L1_glob` via Green's first identity and the homothety strip
  volume bound from `DomainGeometry`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Sheared ellipsoid determinant and quadratic bowl comparison -/

section ShearedEllipsoid

/-- Determinant of the sheared ellipsoid linear map
`L(v) = (4 / s) ⟪v, e₁⟫ e₁ + (4 / r) (v - (⟪v, e₁⟫ / s) d)` where `‖e₁‖ = 1` and `⟪d, e₁⟫ = s`. -/
private lemma sheared_linearMap_det {n : ℕ} (hn : 0 < n)
    {e₁ d : EuclideanSpace ℝ (Fin n)} {s r : ℝ}
    (he₁ : ‖e₁‖ = 1) (hd : ⟪d, e₁⟫_ℝ = s) (hs : 0 < s) (_hr : 0 < r) :
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((4 / s) • (ContinuousLinearMap.smulRight
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) e₁) e₁)) +
      ((4 / r) • (ContinuousLinearMap.id ℝ _ -
        ContinuousLinearMap.smulRight
          ((s⁻¹) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) e₁) d))
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det =
      (4 / s) * (4 / r) ^ (n - 1) := by
  intro L
  let E := EuclideanSpace ℝ (Fin n)
  set i₀ : Fin n := ⟨0, hn⟩
  set e₀ : E := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [show e₀ = EuclideanSpace.basisFun (Fin n) ℝ i₀ from
      (EuclideanSpace.basisFun_apply (Fin n) ℝ i₀).symm]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i₀
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_unit he₀ he₁
  let b : OrthonormalBasis (Fin n) ℝ E := (EuclideanSpace.basisFun (Fin n) ℝ).map R
  have hb0 : b i₀ = e₁ := by
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]; exact hR
  have hL_apply : ∀ v : E,
      L v = (4 / s * ⟪v, e₁⟫_ℝ) • e₁ + (4 / r) • (v - (s⁻¹ * ⟪v, e₁⟫_ℝ) • d) := fun v ↦ by
    simp only [L, add_apply, smul_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm e₁ v, smul_smul, smul_eq_mul]
  have hmat_entry : ∀ i j : Fin n,
      LinearMap.toMatrix b.toBasis b.toBasis (L : E →ₗ[ℝ] E) i j = ⟪b i, L (b j)⟫_ℝ :=
    fun i j ↦ by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
        OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  have hupper : Matrix.BlockTriangular
      (LinearMap.toMatrix b.toBasis b.toBasis (L : E →ₗ[ℝ] E)).transpose id := by
    intro i j hij
    change j < i at hij
    have hi_ne : i ≠ i₀ := fun hi ↦ by
      rw [hi] at hij
      exact Nat.not_lt_zero (j : ℕ) hij
    have hi_orth : ⟪b i, e₁⟫_ℝ = 0 := by
      rw [← hb0]; exact b.orthonormal.2 hi_ne
    have hLb : L (b i) = (4 / r) • b i := by
      rw [hL_apply (b i), hi_orth, mul_zero, mul_zero, zero_smul, zero_smul, zero_add, sub_zero]
    rw [Matrix.transpose_apply, hmat_entry j i, hLb, real_inner_smul_right,
      b.orthonormal.2 (ne_of_lt hij), mul_zero]
  rw [← LinearMap.det_toMatrix b.toBasis, ← Matrix.det_transpose,
    Matrix.det_of_isUpperTriangular hupper]
  have hdiag : ∀ i : Fin n,
      (LinearMap.toMatrix b.toBasis b.toBasis (L : E →ₗ[ℝ] E)).transpose i i =
        if i = i₀ then 4 / s else 4 / r := fun i ↦ by
    rw [Matrix.transpose_apply, hmat_entry i i]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      rw [hb0, hL_apply e₁, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
        mul_one, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁,
        one_pow, mul_one, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        he₁, one_pow, real_inner_smul_right, real_inner_comm d e₁, hd, inv_mul_cancel₀ hs.ne',
        sub_self, mul_zero, add_zero]
    · simp only [hi, ↓reduceIte]
      have hi_orth : ⟪b i, e₁⟫_ℝ = 0 := by rw [← hb0]; exact b.orthonormal.2 hi
      rw [hL_apply (b i), hi_orth, mul_zero, mul_zero, zero_smul, zero_smul, zero_add,
        sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one]
  simp_rw [hdiag]
  rw [Finset.prod_ite, Finset.filter_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬i = i₀)).card = n - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
  rw [hcard]

/-- Analytic properties of the quadratic bowl `Q(y) = h_bd + K * (‖L (y - m)‖² - 1)`:
`C²` smoothness, convexity on an open convex set `E_δ`, and constant Hessian determinant
`(2 * K) ^ n * (det L) ^ 2`. -/
private lemma quadratic_bowl_props {n : ℕ}
    {E_δ : Set (EuclideanSpace ℝ (Fin n))} (hE_open : IsOpen E_δ) (hE_conv : Convex ℝ E_δ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin n)) {h_bd K : ℝ} (hK_pos : 0 < K) :
    let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ h_bd + K * (‖L (y - m)‖ ^ 2 - 1)
    ContDiff ℝ 2 Q ∧ ConvexOn ℝ E_δ Q ∧
      ∀ y, (fderiv ℝ (∇ Q) y).det =
        (2 * K) ^ n * ((L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det) ^ 2 := by
  intro Q
  let E := EuclideanSpace ℝ (Fin n)
  have hQ_grad : ∀ y : E, ∇ Q y = (2 * K) • (L.adjoint (L (y - m))) := fun y ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ L (z - m)) L y :=
      (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const m)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have h2 : HasFDerivAt (fun z : E ↦ ‖L (z - m)‖ ^ 2)
        ((2 : ℝ) • ((InnerProductSpace.toDual ℝ E) (L (y - m))).comp L) y := by
      have hfn : (fun z : E ↦ ‖L (z - m)‖ ^ 2) = fun z ↦ ⟪L (z - m), L (z - m)⟫_ℝ := by
        ext z; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfn]
      refine (h1.inner ℝ h1).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm (L (y - m)) (L v), smul_eq_mul]
      ring
    have hfd : HasFDerivAt Q
        ((InnerProductSpace.toDual ℝ E) ((2 * K) • (L.adjoint (L (y - m))))) y := by
      refine (((h2.sub_const 1).const_mul K).const_add h_bd).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hQ_hess : ∀ y : E, fderiv ℝ (∇ Q) y = (2 * K) • (L.adjoint.comp L) := fun y ↦ by
    have hfn : ∇ Q = fun z : E ↦ (2 * K) • (L.adjoint (L (z - m))) := funext hQ_grad
    rw [hfn]
    have hsub : HasFDerivAt (fun z : E ↦ z - m) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const m
    have hcomp : HasFDerivAt (fun z : E ↦ L.adjoint (L (z - m))) (L.adjoint.comp L) y :=
      ((L.adjoint.comp L).hasFDerivAt.comp y hsub).congr_fderiv (ContinuousLinearMap.comp_id _)
    exact (hcomp.const_smul (2 * K)).fderiv
  have hQ_cd2 : ContDiff ℝ 2 Q := by
    have h1 : ContDiff ℝ 2 (fun z : E ↦ L (z - m)) :=
      L.contDiff.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ 2 (fun z : E ↦ ⟪L (z - m), L (z - m)⟫_ℝ) := h1.inner ℝ h1
    have hfn : Q = fun z : E ↦ h_bd + K * (⟪L (z - m), L (z - m)⟫_ℝ - 1) := by
      ext z; simp only [Q, real_inner_self_eq_norm_sq]
    rw [hfn]
    exact contDiff_const.add (contDiff_const.mul (h2.sub contDiff_const))
  have hQ_conv : ConvexOn ℝ E_δ Q :=
    convexOn_of_hessian_nonneg hE_open hE_conv hQ_cd2.contDiffOn fun y _ v ↦ by
      let v' : E := v
      change 0 ≤ ⟪fderiv ℝ (∇ Q) y v', v'⟫_ℝ
      rw [hQ_hess y]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      positivity
  have hQ_det : ∀ y : E, (fderiv ℝ (∇ Q) y).det = (2 * K) ^ n * ((L : E →ₗ[ℝ] E).det) ^ 2 :=
    fun y ↦ by
      rw [hQ_hess y]
      have hcoe : (((2 * K) • (L.adjoint.comp L) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          (2 * K) • ((L.adjoint : E →ₗ[ℝ] E).comp (L : E →ₗ[ℝ] E)) := rfl
      change (((2 * K) • (L.adjoint.comp L) : E →L[ℝ] E) : E →ₗ[ℝ] E).det =
        (2 * K) ^ n * ((L : E →ₗ[ℝ] E).det) ^ 2
      rw [hcoe, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, LinearMap.det_comp]
      have hadj : (L.adjoint : E →ₗ[ℝ] E) = LinearMap.adjoint (L : E →ₗ[ℝ] E) := rfl
      rw [hadj, LinearMap.det_adjoint, star_trivial, ← sq]
  exact ⟨hQ_cd2, hQ_conv, hQ_det⟩

/-- Sheared ellipsoid quadratic bowl comparison: if `w ≥ 0` is convex `C²` with `det D²w ≥ lam`
on `Ω`, `w(x₀) = 0`, `w ≤ h_bd` on `{p_δ + y' | y' ⊥ e₁, ‖y'‖ ≤ r_δ} ⊆ Ω`, and `x₀ ∈ Ω` with
`⟪x₀ - p_δ, e₁⟫ = s > 0`, then `h_bd ≥ (1/2) (lam/2)^(1/n) ((4/s)(4/r_δ)^(n-1))^(-2/n)`. -/
private lemma sheared_ellipsoid_height_lower_bound {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ p_δ e₁ : EuclideanSpace ℝ (Fin n)} {s r_δ h_bd lam : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hw_conv : ConvexOn ℝ Ω w) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hw_nonneg : ∀ y ∈ Ω, 0 ≤ w y)
    (hdet : ∀ y ∈ Ω, lam ≤ (fderiv ℝ (∇ w) y).det)
    (hx₀ : x₀ ∈ Ω) (hwx₀ : w x₀ = 0)
    (he₁ : ‖e₁‖ = 1) (hs : 0 < s) (hds : ⟪x₀ - p_δ, e₁⟫_ℝ = s)
    (hr_δ : 0 < r_δ) (hlam : 0 < lam)
    (hdisc : ∀ y' : EuclideanSpace ℝ (Fin n),
      ⟪y', e₁⟫_ℝ = 0 → ‖y'‖ ≤ r_δ → p_δ + y' ∈ Ω ∧ w (p_δ + y') ≤ h_bd) :
    (1 / 2) * (lam / 2) ^ ((n : ℝ)⁻¹) *
      ((4 / s) * (4 / r_δ) ^ (n - 1)) ^ (-(2 : ℝ) / n) ≤ h_bd := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let E := EuclideanSpace ℝ (Fin n)
  set d : E := x₀ - p_δ
  set m : E := (1 / 2 : ℝ) • (x₀ + p_δ)
  set L : E →L[ℝ] E :=
    ((4 / s) • (ContinuousLinearMap.smulRight ((InnerProductSpace.toDual ℝ E) e₁) e₁)) +
    ((4 / r_δ) • (ContinuousLinearMap.id ℝ E -
      ContinuousLinearMap.smulRight ((s⁻¹) • (InnerProductSpace.toDual ℝ E) e₁) d))
  have hL_apply : ∀ v : E,
      L v = (4 * (⟪v, e₁⟫_ℝ / s)) • e₁ + (4 / r_δ) • (v - (⟪v, e₁⟫_ℝ / s) • d) := fun v ↦ by
    simp only [L, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm e₁ v, smul_eq_mul, smul_smul]
    congr 1
    · congr 1; ring
    · congr 2; congr 1; ring
  have hdetL : (L : E →ₗ[ℝ] E).det = (4 / s) * (4 / r_δ) ^ (n - 1) :=
    sheared_linearMap_det hn he₁ hds hs hr_δ
  have hdetL_pos : 0 < (L : E →ₗ[ℝ] E).det := by rw [hdetL]; positivity
  set K : ℝ := (1 / 2) * (lam / 2) ^ ((n : ℝ)⁻¹) * ((L : E →ₗ[ℝ] E).det) ^ (-(2 : ℝ) / n)
  have hK_pos : 0 < K := by positivity
  set E_δ : Set E := {y | ‖L (y - m)‖ < 1}
  have hE_open : IsOpen E_δ := isOpen_lt
    (L.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
  have hE_closed_sub : ∀ y : E, ‖L (y - m)‖ ≤ 1 → y ∈ Ω ∧ w y ≤ h_bd := fun y hy ↦ by
    set α : ℝ := ⟪y - m, e₁⟫_ℝ / s
    set v_orth : E := (y - m) - α • d
    have hv_orth : ⟪v_orth, e₁⟫_ℝ = 0 := by
      dsimp only [v_orth, α]
      rw [inner_sub_left, real_inner_smul_left, hds, div_mul_cancel₀ _ hs.ne', sub_self]
    have hnorm_sq : ‖L (y - m)‖ ^ 2 = (4 * α) ^ 2 + (4 / r_δ) ^ 2 * ‖v_orth‖ ^ 2 := by
      have hL_eq : L (y - m) = (4 * α) • e₁ + (4 / r_δ) • v_orth := hL_apply (y - m)
      rw [hL_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁, mul_one,
        sq_abs, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left,
        real_inner_smul_right, real_inner_comm v_orth e₁, hv_orth]
      ring
    have hα_abs : |α| ≤ 1 / 4 := by
      have h1 : (4 * α) ^ 2 ≤ 1 := by
        have hsq : ‖L (y - m)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (L (y - m))]
        nlinarith [sq_nonneg ((4 / r_δ) * ‖v_orth‖)]
      have h2 : |4 * α| ≤ 1 := by nlinarith [sq_abs (4 * α), abs_nonneg (4 * α)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2; linarith
    have hv_le : ‖v_orth‖ ≤ r_δ / 4 := by
      have h1 : (4 / r_δ) ^ 2 * ‖v_orth‖ ^ 2 ≤ 1 := by
        have hsq : ‖L (y - m)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (L (y - m))]
        nlinarith [sq_nonneg (4 * α)]
      have h2 : (4 / r_δ * ‖v_orth‖) ^ 2 ≤ 1 := by linarith
      have h3 : 4 / r_δ * ‖v_orth‖ ≤ 1 := by nlinarith [norm_nonneg v_orth]
      rw [div_mul_eq_mul_div, div_le_iff₀ hr_δ] at h3; linarith
    have hwa_pos : 1 / 4 ≤ 1 / 2 + α := by linarith [(abs_le.1 hα_abs).1]
    have hwb_pos : 1 / 4 ≤ 1 / 2 - α := by linarith [(abs_le.1 hα_abs).2]
    set q' : E := (1 / 2 - α)⁻¹ • v_orth
    have hq'_orth : ⟪q', e₁⟫_ℝ = 0 := by
      dsimp only [q']; rw [real_inner_smul_left, hv_orth, mul_zero]
    have hq'_norm : ‖q'‖ ≤ r_δ := by
      dsimp only [q']
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 - α)⁻¹ * ‖v_orth‖ ≤ 4 * (r_δ / 4) := by
            have hinv : (1 / 2 - α)⁻¹ ≤ 4 := (inv_le_comm₀ (by linarith) (by norm_num)).2
              (by linarith)
            exact mul_le_mul hinv hv_le (norm_nonneg _) (by norm_num)
        _ = r_δ := by ring
    obtain ⟨hqΩ, hqw⟩ := hdisc q' hq'_orth hq'_norm
    have hy_comb : y = (1 / 2 + α) • x₀ + (1 / 2 - α) • (p_δ + q') := by
      have hne : (1 / 2 - α : ℝ) ≠ 0 := by linarith
      dsimp only [q', v_orth, m, d]
      rw [smul_add, smul_inv_smul₀ hne]
      module
    have hyΩ : y ∈ Ω := by
      rw [hy_comb]
      exact hΩc hx₀ hqΩ (by linarith) (by linarith) (by ring)
    have hwy : w y ≤ h_bd := by
      rw [hy_comb]
      have hcv := hw_conv.2 hx₀ hqΩ (show (0 : ℝ) ≤ 1 / 2 + α by linarith)
        (show (0 : ℝ) ≤ 1 / 2 - α by linarith) (by ring)
      simp only [smul_eq_mul, hwx₀, mul_zero, zero_add] at hcv
      have hhbd_nn : 0 ≤ h_bd := le_trans (hw_nonneg _ hqΩ) hqw
      calc w ((1 / 2 + α) • x₀ + (1 / 2 - α) • (p_δ + q'))
          ≤ (1 / 2 - α) * w (p_δ + q') := hcv
        _ ≤ 1 * h_bd := mul_le_mul (by linarith) hqw (hw_nonneg _ hqΩ) zero_le_one
        _ = h_bd := one_mul _
    exact ⟨hyΩ, hwy⟩
  have hclE_sub : closure E_δ ⊆ {y | ‖L (y - m)‖ ≤ 1} :=
    closure_minimal (fun _ hy ↦ show ‖L (_ - m)‖ ≤ 1 from le_of_lt hy)
      (isClosed_le (L.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const)
  have hclE_Ω : closure E_δ ⊆ Ω := fun y hy ↦ (hE_closed_sub y (hclE_sub hy)).1
  have hE_sub_Ω : E_δ ⊆ Ω := subset_closure.trans hclE_Ω
  have hE_bdd : Bornology.IsBounded E_δ := hΩb.subset hE_sub_Ω
  have hE_conv : Convex ℝ E_δ := fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ by
    change ‖L (s₁ • a + s₂ • b - m)‖ < 1
    have hid : s₁ • a + s₂ • b - m = s₁ • (a - m) + s₂ • (b - m) := by
      have : m = (s₁ + s₂) • m := by rw [hsum, one_smul]
      conv_lhs => rw [this]
      module
    rw [hid, map_add, map_smul, map_smul]
    calc ‖s₁ • L (a - m) + s₂ • L (b - m)‖
        ≤ ‖s₁ • L (a - m)‖ + ‖s₂ • L (b - m)‖ := norm_add_le _ _
      _ = s₁ * ‖L (a - m)‖ + s₂ * ‖L (b - m)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁, Real.norm_of_nonneg hs₂]
      _ < s₁ * 1 + s₂ * 1 := by
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
          · simp only [zero_mul, zero_add] at hsum ⊢; rw [hsum, one_mul, one_mul]; exact hb
          · rcases eq_or_lt_of_le hs₂ with rfl | hs₂p
            · simp only [add_zero, zero_mul] at hsum ⊢; rw [hsum, one_mul, one_mul]; exact ha
            · exact add_lt_add (mul_lt_mul_of_pos_left ha hs₁p) (mul_lt_mul_of_pos_left hb hs₂p)
      _ = 1 := by linarith
  -- Quadratic bowl `Q(y) = h_bd + K * (‖L(y - m)‖² - 1)`.
  set Q : E → ℝ := fun y ↦ h_bd + K * (‖L (y - m)‖ ^ 2 - 1)
  have hQ_props := quadratic_bowl_props hE_open hE_conv L m (h_bd := h_bd) hK_pos
  have hQ_cd2 : ContDiff ℝ 2 Q := hQ_props.1
  have hQ_conv : ConvexOn ℝ E_δ Q := hQ_props.2.1
  have hQ_det_raw : ∀ y : E, (fderiv ℝ (∇ Q) y).det =
      (2 * K) ^ n * ((L : E →ₗ[ℝ] E).det) ^ 2 := hQ_props.2.2
  have hQ_det : ∀ y : E, (fderiv ℝ (∇ Q) y).det = lam / 2 := fun y ↦ by
    rw [hQ_det_raw y]
    have h2K : 2 * K = (lam / 2) ^ ((n : ℝ)⁻¹) * ((L : E →ₗ[ℝ] E).det) ^ (-(2 : ℝ) / n) := by
      dsimp only [K]; ring
    rw [h2K, mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne',
      ← Real.rpow_natCast (((L : E →ₗ[ℝ] E).det) ^ (-(2 : ℝ) / n)) n,
      ← Real.rpow_mul hdetL_pos.le,
      show (-(2 : ℝ) / n) * n = -(2 : ℝ) by field_simp [Nat.cast_ne_zero.2 hn.ne'],
      Real.rpow_neg hdetL_pos.le, Real.rpow_two, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hdetL_pos.ne'), mul_one]
  -- Compare `Q` and `w` on `E_δ` via Monge–Ampère comparison.
  classical
  have hMA_le :
      mongeAmpereMeasure volume (fun y ↦ if y ∈ E_δ then (Q y : EReal) else ⊤) ≤
      mongeAmpereMeasure volume (fun y ↦ if y ∈ E_δ then (w y : EReal) else ⊤) := by
    have hd_Q : DifferentiableOn ℝ Q E_δ := (hQ_cd2.differentiable two_ne_zero).differentiableOn
    have hd2_Q : DifferentiableOn ℝ (∇ Q) E_δ := fun y _ ↦
      ((hQ_cd2.contDiffAt.eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).differentiableWithinAt
    have hd_w : DifferentiableOn ℝ w E_δ := fun y hy ↦
      ((hw_cd.contDiffAt (hΩo.mem_nhds (hE_sub_Ω hy))).differentiableAt
        two_ne_zero).differentiableWithinAt
    have hd2_w : DifferentiableOn ℝ (∇ w) E_δ := fun y hy ↦
      (((hw_cd.contDiffAt (hΩo.mem_nhds (hE_sub_Ω hy))).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).differentiableWithinAt
    rw [mongeAmpereMeasure_ite_eq_withDensity_det volume hE_open hQ_conv hd_Q hd2_Q,
      mongeAmpereMeasure_ite_eq_withDensity_det volume hE_open
        (hw_conv.subset hE_sub_Ω hE_conv) hd_w hd2_w]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_restrict_mem hE_open.measurableSet] with y hy _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hQ_det y]; linarith [hdet y (hE_sub_Ω hy)]
  have hfr_le : ∀ z ∈ frontier E_δ, w z ≤ Q z := fun z hz ↦ by
    have hle1 : ‖L (z - m)‖ ≤ 1 := hclE_sub hz.1
    have hge1 : 1 ≤ ‖L (z - m)‖ := by
      have hnot : z ∉ E_δ := by rw [← hE_open.interior_eq]; exact hz.2
      exact not_lt.1 hnot
    have heq1 : ‖L (z - m)‖ = 1 := le_antisymm hle1 hge1
    have hQz : Q z = h_bd := by dsimp only [Q]; rw [heq1]; ring
    rw [hQz]
    exact (hE_closed_sub z hle1).2
  have hm_mem : m ∈ E_δ := by change ‖L (m - m)‖ < 1; simp
  have hwm_le : w m ≤ Q m :=
    le_of_mongeAmpereMeasure_le_of_le_frontier volume hE_open hE_bdd hQ_conv
      (hw_conv.subset hE_sub_Ω hE_conv) hQ_cd2.continuous.continuousOn
      (hw_cd.continuousOn.mono hclE_Ω) hMA_le hfr_le hm_mem
  have hQm : Q m = h_bd - K := by simp [Q]; ring
  have hwm_nn : 0 ≤ w m := hw_nonneg m (hE_sub_Ω hm_mem)
  rw [hQm] at hwm_le
  have hK_le : K ≤ h_bd := by linarith
  simpa only [K, hdetL] using hK_le

end ShearedEllipsoid

/-! ### Pillar 1: `(E1)` Boundary section height lower bound -/

section BoundaryHeightLowerBound

/-- From a frontier lower bound `w z ≥ H₀` on `w(y) = u(y) - u(x₀) - ⟪∇ u x₀, y - x₀⟫` and a
global gradient bound `‖∇ u‖ ≤ L₀` on `Ω`:
1. Every section `S(x₀, h)` with `0 < h < H₀` satisfies `closure S ⊆ Ω`.
2. Every section `S(x₀, h)` with `0 < h ≤ H₀ / 2` lies inside the boundary-separated set
   `{y ∈ Ω | ((-ρ x_int) / D_Ω) * (H₀ / (4 * L₀)) ≤ -ρ y}`. -/
private lemma convexSection_subset_strip_of_frontier_lower_bound {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u : EuclideanSpace ℝ (Fin n) → ℝ} {c L₀ D_Ω : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W) (hc : 0 < c)
    (hfrρ : ∀ z ∈ frontier Ω, ρ z = 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hL₀_pos : 0 < L₀) (hgrad_bd : ∀ y ∈ Ω, ‖∇ u y‖ ≤ L₀)
    {x_int : EuclideanSpace ℝ (Fin n)} (hx_int : x_int ∈ Ω) (hρint_neg : ρ x_int < 0)
    (hDΩ_pos : 0 < D_Ω) (hDΩ_ge : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖a - b‖ ≤ D_Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {H₀ : ℝ} (_hH₀ : 0 < H₀)
    (hfr_bound : ∀ z ∈ frontier Ω, H₀ ≤ u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ) :
    (∀ h : ℝ, 0 < h → h < H₀ →
      closure (convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h) ⊆ Ω) ∧
    (∀ h : ℝ, 0 < h → h ≤ H₀ / 2 →
      ∀ y ∈ convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h,
        ((-ρ x_int) / D_Ω) * (H₀ / (4 * L₀)) ≤ -ρ y) := by
  let E := EuclideanSpace ℝ (Fin n)
  set w : E → ℝ := fun y ↦ u y - u x₀ - ⟪∇ u x₀, y - x₀⟫_ℝ
  have hw_cont : ContinuousOn w (closure Ω) :=
    (hu_c.sub continuousOn_const).sub
      (continuousOn_const.inner (continuousOn_id.sub continuousOn_const))
  have hS_iff : ∀ h y, y ∈ convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h ↔
      y ∈ Ω ∧ w y < h := fun h y ↦ by
    simp only [mem_convexSection_iff, w, ContinuousLinearMap.coe_coe,
      ((hu_cd.contDiffAt (hΩo.mem_nhds hx₀)).differentiableAt
        two_ne_zero).hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, map_sub, inner_sub_right]
    constructor <;> rintro ⟨hy, hlt⟩ <;> exact ⟨hy, by linarith⟩
  have hcl_all : ∀ h : ℝ, 0 < h → h < H₀ →
      closure (convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h) ⊆ Ω := fun h _ hh_lt ↦ by
    set S := convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h
    have hS_sub : S ⊆ Ω := convexSection_subset
    intro y hy
    have hy_cl : y ∈ closure Ω := closure_mono hS_sub hy
    have hwy_le : w y ≤ h := by
      have hnb : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
      refine le_of_tendsto ((hw_cont y hy_cl).mono (hS_sub.trans subset_closure)) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((hS_iff h z).1 hz).2.le
    by_contra hyΩ
    have hy_fr : y ∈ frontier Ω := ⟨hy_cl, by rwa [hΩo.interior_eq]⟩
    linarith [hfr_bound y hy_fr]
  have hρ_conv : ConvexOn ℝ (closure Ω) ρ := by
    refine ⟨hΩc.closure, fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    set p := s₁ • a + s₂ • b
    have hp_cl : p ∈ closure Ω := hΩc.closure ha hb hs₁ hs₂ hsum
    have hseg_a : ∀ τ ∈ Icc (0 : ℝ) 1, p + τ • (a - p) ∈ W := fun τ hτ ↦ by
      have h1 := hΩc.closure hp_cl ha (sub_nonneg.2 hτ.2) hτ.1 (by ring)
      have hid : (1 - τ) • p + τ • a = p + τ • (a - p) := by module
      rw [hid] at h1; exact hclW h1
    have hseg_b : ∀ τ ∈ Icc (0 : ℝ) 1, p + τ • (b - p) ∈ W := fun τ hτ ↦ by
      have h1 := hΩc.closure hp_cl hb (sub_nonneg.2 hτ.2) hτ.1 (by ring)
      have hid : (1 - τ) • p + τ • b = p + τ • (b - p) := by module
      rw [hid] at h1; exact hclW h1
    obtain ⟨⟨ξ₁, hξ₁, hEq₁⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 hseg_a
    obtain ⟨⟨ξ₂, hξ₂, hEq₂⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 hseg_b
    have ha_ge : ρ p + ⟪∇ ρ p, a - p⟫_ℝ ≤ ρ a := by
      have h1 := hhessρ _ (hseg_a ξ₁ (Ioo_subset_Icc_self hξ₁)) (a - p)
      have h2 : 0 ≤ c * ‖a - p‖ ^ 2 := by positivity
      linarith
    have hb_ge : ρ p + ⟪∇ ρ p, b - p⟫_ℝ ≤ ρ b := by
      have h1 := hhessρ _ (hseg_b ξ₂ (Ioo_subset_Icc_self hξ₂)) (b - p)
      have h2 : 0 ≤ c * ‖b - p‖ ^ 2 := by positivity
      linarith
    have hcomb : s₁ * ⟪∇ ρ p, a - p⟫_ℝ + s₂ * ⟪∇ ρ p, b - p⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hid : s₁ • (a - p) + s₂ • (b - p) = 0 := by
        have hp_eq : (s₁ + s₂) • p = p := by rw [hsum, one_smul]
        calc s₁ • (a - p) + s₂ • (b - p)
            = (s₁ • a + s₂ • b) - (s₁ + s₂) • p := by module
          _ = p - p := by rw [hp_eq]
          _ = 0 := sub_self p
      rw [hid, inner_zero_right]
    simp only [smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left ha_ge hs₁
    have h2 := mul_le_mul_of_nonneg_left hb_ge hs₂
    have h3 : s₁ * ρ p + s₂ * ρ p = ρ p := by rw [← add_mul, hsum, one_mul]
    linarith only [h1, h2, h3, hcomb]
  have hw_lip_Ω : ∀ a ∈ Ω, ∀ b ∈ Ω, w b - w a ≤ (2 * L₀) * ‖b - a‖ := by
    have hdw : DifferentiableOn ℝ w Ω := fun x hx ↦ by
      have hu_d := (hu_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt two_ne_zero
      have hlin : DifferentiableAt ℝ (fun y : E ↦ ⟪∇ u x₀, y - x₀⟫_ℝ) x :=
        ((InnerProductSpace.toDual ℝ E) (∇ u x₀)).differentiableAt.comp x
          (differentiableAt_id.sub (differentiableAt_const x₀))
      exact ((hu_d.sub (differentiableAt_const _)).sub hlin).differentiableWithinAt
    have hfd_bd : ∀ x ∈ Ω, ‖fderivWithin ℝ w Ω x‖ ≤ 2 * L₀ := fun x hx ↦ by
      rw [fderivWithin_of_isOpen hΩo hx]
      have hu_d := (hu_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt two_ne_zero
      have hfd_u : HasFDerivAt u ((InnerProductSpace.toDual ℝ E) (∇ u x)) x :=
        hu_d.hasGradientAt.hasFDerivAt
      have hfd_lin : HasFDerivAt (fun y : E ↦ ⟪∇ u x₀, y - x₀⟫_ℝ)
          ((InnerProductSpace.toDual ℝ E) (∇ u x₀)) x :=
        (((InnerProductSpace.toDual ℝ E) (∇ u x₀)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
      have hfd_w : HasFDerivAt w ((InnerProductSpace.toDual ℝ E) (∇ u x - ∇ u x₀)) x :=
        ((hfd_u.sub_const (u x₀)).sub hfd_lin).congr_fderiv (map_sub _ _ _).symm
      rw [hfd_w.fderiv, LinearIsometryEquiv.norm_map]
      exact (norm_sub_le _ _).trans (by linarith [hgrad_bd x hx, hgrad_bd x₀ hx₀])
    intro a ha b hb
    have hmv := hΩc.norm_image_sub_le_of_norm_fderivWithin_le hdw hfd_bd ha hb
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hmv)
  have hw_lip : ∀ a ∈ Ω, ∀ b ∈ closure Ω, w b - w a ≤ (2 * L₀) * ‖b - a‖ := fun a ha b hb ↦ by
    have hnb : (𝓝[Ω] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
    have hl : Tendsto (fun q : E ↦ w q - w a) (𝓝[Ω] b) (𝓝 (w b - w a)) :=
      ((hw_cont b hb).mono subset_closure).sub tendsto_const_nhds
    have hr : Tendsto (fun q : E ↦ (2 * L₀) * ‖q - a‖) (𝓝[Ω] b) (𝓝 ((2 * L₀) * ‖b - a‖)) :=
      ((((continuous_id.sub continuous_const).norm.tendsto b).mono_left
        nhdsWithin_le_nhds).const_mul (2 * L₀))
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hw_lip_Ω a ha q hq
  refine ⟨hcl_all, fun h _ hh_le y hyS ↦ ?_⟩
  have hyΩ : y ∈ Ω := ((hS_iff h y).1 hyS).1
  have hwy : w y < h := ((hS_iff h y).1 hyS).2
  have hdist_fr : ∀ z ∈ frontier Ω, H₀ / (4 * L₀) ≤ ‖z - y‖ := fun z hz ↦ by
    have h1 := hw_lip y hyΩ z (frontier_subset_closure hz)
    have h2 := hfr_bound z hz
    have h3 : H₀ / 2 ≤ (2 * L₀) * ‖z - y‖ := by linarith only [h1, h2, hwy, hh_le]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * L₀)]
    linarith only [h3]
  rcases eq_or_ne y x_int with hy_eq | hne
  · set e₀ : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h1 : ‖e₀‖ = 1 := by
        rw [show e₀ = EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩ from
          (EuclideanSpace.basisFun_apply (Fin n) ℝ ⟨0, hn⟩).symm]
        exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
      rw [h0, norm_zero] at h1
      norm_num at h1
    obtain ⟨t_e, _, hz_fr, _⟩ := exists_ray_hit_frontier hΩo hΩb hx_int he₀_ne
    have hd1 := hdist_fr _ hz_fr
    rw [hy_eq] at hd1 ⊢
    have hd2 : ‖(x_int + t_e • e₀) - x_int‖ ≤ D_Ω :=
      hDΩ_ge _ (frontier_subset_closure hz_fr) _ (subset_closure hx_int)
    have hdiv : (H₀ / (4 * L₀)) / D_Ω ≤ 1 := (div_le_one hDΩ_pos).2 (hd1.trans hd2)
    calc ((-ρ x_int) / D_Ω) * (H₀ / (4 * L₀))
        = (-ρ x_int) * ((H₀ / (4 * L₀)) / D_Ω) := by ring
      _ ≤ (-ρ x_int) * 1 := mul_le_mul_of_nonneg_left hdiv (by linarith only [hρint_neg])
      _ = -ρ x_int := mul_one _
  · set v := y - x_int
    have hv_ne : v ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨t_hit, ht_pos_hit, hfr_hit, _⟩ := exists_ray_hit_frontier hΩo hΩb hx_int hv_ne
    set z := x_int + t_hit • v
    have h1_lt_t : 1 < t_hit := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hfr_hit.2 (by rw [hΩo.interior_eq]; simpa [z, v] using hyΩ)
      · have hy_out : z ∈ Ω := by
          have h1 := hΩc hx_int hyΩ (sub_nonneg.2 hlt.le) ht_pos_hit.le (by ring)
          have hid : (1 - t_hit) • x_int + t_hit • y = z := by dsimp only [z, v]; module
          rwa [hid] at h1
        exact hfr_hit.2 (by rwa [hΩo.interior_eq])
    set θ : ℝ := t_hit⁻¹
    have hθ_pos : 0 < θ := inv_pos.2 ht_pos_hit
    have hθ_lt1 : θ < 1 := inv_lt_one_of_one_lt₀ h1_lt_t
    have hy_eq : y = (1 - θ) • x_int + θ • z := by
      dsimp only [z, v, θ]
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos_hit.ne', one_smul]
      module
    have hzy_eq : z - y = (1 - θ) • (z - x_int) := by rw [hy_eq]; module
    have hzy_le : ‖z - y‖ ≤ (1 - θ) * D_Ω := by
      rw [hzy_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ_lt1.le)]
      exact mul_le_mul_of_nonneg_left
        (hDΩ_ge z (frontier_subset_closure hfr_hit) x_int (subset_closure hx_int))
        (sub_nonneg.2 hθ_lt1.le)
    have h1mθ_ge : (H₀ / (4 * L₀)) / D_Ω ≤ 1 - θ :=
      (div_le_iff₀ hDΩ_pos).2 ((hdist_fr z hfr_hit).trans hzy_le)
    have hρy : ρ y ≤ (1 - θ) * ρ x_int := by
      have hcv := hρ_conv.2 (subset_closure hx_int) (frontier_subset_closure hfr_hit)
        (sub_nonneg.2 hθ_lt1.le) hθ_pos.le (by ring)
      rw [← hy_eq, hfrρ z hfr_hit] at hcv
      simpa only [smul_eq_mul, mul_zero, add_zero] using hcv
    calc ((-ρ x_int) / D_Ω) * (H₀ / (4 * L₀))
        = (-ρ x_int) * ((H₀ / (4 * L₀)) / D_Ω) := by ring
      _ ≤ (-ρ x_int) * (1 - θ) :=
          mul_le_mul_of_nonneg_left h1mθ_ge (by linarith only [hρint_neg])
      _ ≤ -ρ y := by linarith only [hρy]

/-- **Boundary section height lower bound `(E1)`**.
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), for every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` with `lam ≤ det D²u ≤ Lam` and `u = φ` on `frontier Ω` (`φ` `C³`
bounded by `Mφ`), there exist universal constants `c_H > 0` and `c_strip > 0` such that for
every `x₀ ∈ Ω`:
1. `u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ ≥ c_H * (-ρ x₀) ^ 2` for all `z ∈ frontier Ω`;
2. for every `0 < h < c_H * (-ρ x₀) ^ 2`, `closure (S(x₀, h)) ⊆ Ω`;
3. for every `0 < h ≤ (c_H / 2) * (-ρ x₀) ^ 2` and `y ∈ S(x₀, h)`,
   `c_strip * (-ρ x₀) ^ 2 ≤ -ρ y`. -/
theorem exists_boundary_section_height_lower_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ c_H c_strip : ℝ, 0 < c_H ∧ 0 < c_strip ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ x₀ ∈ Ω,
          (∀ z ∈ frontier Ω, c_H * (-ρ x₀) ^ 2 ≤ u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ) ∧
          (∀ h : ℝ, 0 < h → h < c_H * (-ρ x₀) ^ 2 →
            closure (convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h) ⊆ Ω) ∧
          (∀ h : ℝ, 0 < h → h ≤ (c_H / 2) * (-ρ x₀) ^ 2 →
            ∀ y ∈ convexSection Ω u x₀ (fderiv ℝ u x₀).toLinearMap h,
              c_strip * (-ρ x₀) ^ 2 ≤ -ρ y) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨x_int, hx_int⟩ := hΩne
  have hρint_neg : ρ x_int < 0 := (hsign x_int (hclW (subset_closure hx_int))).1 hx_int
  obtain ⟨_, _, _, L₀, _, _, _, hL₀_pos, hglob⟩ :=
    exists_global_barrier_and_grad_bounds hn hΩo hΩb hΩc hWo hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hLam hMφ
  obtain ⟨c_g, M_g, M_H, _, δ_W, r_slice, c_slice, hcg_pos, hcg_Mg, hMH_pos, _, hδW_pos,
    hr_slice_pos, hc_slice_pos, hcg_le, hMg_le, hball_bds, hgeom⟩ :=
    exists_uniformConvex_geometry hn hΩo hΩb ⟨x_int, hx_int⟩ hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hcg_pos hcg_Mg
  set D_Ω : ℝ := max 1 (diam (closure Ω))
  have hDΩ_pos : 0 < D_Ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C₁ : ℝ := Mφ * M_g / c + Mφ + L₀
  have hC₁_pos : 0 < C₁ := by positivity
  set c_4 : ℝ := (1 / 2) * (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹) *
    (8 * (4 / c_slice) ^ (n - 1)) ^ (-(2 : ℝ) / n)
  have hc4_pos : 0 < c_4 := by positivity
  set c_5 : ℝ := min (min (1 / (2 * D_Ω)) (r_slice / D_Ω ^ 2))
    ((c_4 / (2 * C₁)) ^ n * lam)
  have hc5_pos : 0 < c_5 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set c_H_t : ℝ := (c_4 / 2) * lam ^ ((n : ℝ)⁻¹) * c_5 ^ (1 - (n : ℝ)⁻¹)
  have hcHt_pos : 0 < c_H_t := by positivity
  set c_H : ℝ := c_H_t / M_g ^ 2
  have hcH_pos : 0 < c_H := by positivity
  set c_strip : ℝ := ((-ρ x_int) / D_Ω) * (c_H / (4 * L₀))
  have hcstrip_pos : 0 < c_strip := by
    have : 0 < -ρ x_int := by linarith only [hρint_neg]
    positivity
  refine ⟨c_H, c_strip, hcH_pos, hcstrip_pos,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry x₀ hx₀ ↦ ?_⟩
  have hgrad_all : ∀ y ∈ Ω, ‖∇ u y‖ ≤ L₀ :=
    (hglob hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_b hbdry).2.2
  have hL₀_bd : ‖∇ u x₀‖ ≤ L₀ := hgrad_all x₀ hx₀
  obtain ⟨g_φ, _, _, hgφ_bd, _, _, hgφ_tay, _⟩ :=
    exists_grad_hess_extension_of_contDiffOn_three hΩo hΩc hMφ hφ_c hφ_cd hφ_b
  -- Define `w(y) = u y - u x₀ - ⟪∇ u x₀, y - x₀⟫`.
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y - u x₀ - ⟪∇ u x₀, y - x₀⟫_ℝ
  have hw_cont : ContinuousOn w (closure Ω) :=
    (hu_c.sub continuousOn_const).sub
      (continuousOn_const.inner (continuousOn_id.sub continuousOn_const))
  have hw_cd : ContDiffOn ℝ 2 w Ω :=
    (hu_cd.sub contDiffOn_const).sub
      (contDiffOn_const.inner ℝ (contDiffOn_id.sub contDiffOn_const))
  have hw_conv : ConvexOn ℝ Ω w := by
    refine ⟨hΩc, fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    have hcv := hu_conv.2 ha hb hs₁ hs₂ hsum
    have hlin : ⟪∇ u x₀, s₁ • a + s₂ • b - x₀⟫_ℝ =
        s₁ * ⟪∇ u x₀, a - x₀⟫_ℝ + s₂ * ⟪∇ u x₀, b - x₀⟫_ℝ := by
      have hid : s₁ • a + s₂ • b - x₀ = s₁ • (a - x₀) + s₂ • (b - x₀) := by
        have : x₀ = (s₁ + s₂) • x₀ := by rw [hsum, one_smul]
        conv_lhs => rw [this]
        module
      rw [hid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [w, smul_eq_mul] at hcv ⊢
    have hux : u x₀ = s₁ * u x₀ + s₂ * u x₀ := by rw [← add_mul, hsum, one_mul]
    linarith
  have hw_nonneg_Ω : ∀ y ∈ Ω, 0 ≤ w y := fun y hy ↦ by
    have h1 := fderiv_sub_le_of_convexOn hΩo hu_conv hx₀
      ((hu_cd.contDiffAt (hΩo.mem_nhds hx₀)).differentiableAt two_ne_zero) hy
    rw [((hu_cd.contDiffAt (hΩo.mem_nhds hx₀)).differentiableAt
      two_ne_zero).hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply] at h1
    dsimp only [w]; linarith
  have hcomp_fr : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨t, _, hfr, _⟩ := exists_ray_hit_frontier hΩo hΩb hx₀
      (v := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (by simp)
    exact ⟨_, hfr⟩
  obtain ⟨z₀, hz₀_fr, hz₀_min⟩ := hcomp_fr.exists_isMinOn hfr_ne
    (hw_cont.mono frontier_subset_closure)
  set h_min : ℝ := w z₀
  set g₀ := ∇ ρ z₀
  set e₁ := -(‖g₀‖⁻¹ • g₀)
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.2 (hfrρ z₀ hz₀_fr).2
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  -- Step 1: Tangent orthogonality `⟪g_φ z₀ - ∇ u x₀, v⟫ = 0` for all `v ⊥ e₁`.
  have horth_diff : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, e₁⟫_ℝ = 0 →
      ⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ = 0 := by
    have hone_side : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ⟪v, e₁⟫_ℝ = 0 →
        0 ≤ ⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ := fun v hvn hve1 ↦ by
      have hvg₀ : ⟪v, g₀⟫_ℝ = 0 := by
        dsimp only [e₁] at hve1
        rw [inner_neg_right, real_inner_smul_right, neg_eq_zero, mul_eq_zero] at hve1
        exact hve1.resolve_left (inv_ne_zero hg₀_pos.ne')
      have hcurv := exists_boundary_curve_point hΩo hWo hρ3 hc hcg_pos hMH_pos hδW_pos hsign
        hhessρ (hfrρ z₀ hz₀_fr).1 (hcg_le z₀ hz₀_fr)
        (hball_bds z₀ (frontier_subset_closure hz₀_fr)).1
        (fun y hy ↦ ((hball_bds z₀ (frontier_subset_closure hz₀_fr)).2 y hy).1) hvn hvg₀
      have hge_s : ∀ᶠ s : ℝ in 𝓝[>] 0,
          -((Mφ + L₀) * (M_H / c_g) + (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2) * s ≤
            ⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ := by
        filter_upwards [hcurv, self_mem_nhdsWithin] with s ⟨t, ht, hpt_fr⟩ hspos
        set p := z₀ + s • v + t • e₁
        have hp_sub : p - z₀ = s • v + t • e₁ := by dsimp only [p]; module
        have hw_ge : 0 ≤ w p - w z₀ := sub_nonneg.2 (hz₀_min hpt_fr)
        have hwp_eq : w p - w z₀ = (φ p - φ z₀ - ⟪g_φ z₀, p - z₀⟫_ℝ) +
            ⟪g_φ z₀ - ∇ u x₀, p - z₀⟫_ℝ := by
          dsimp only [w]
          rw [hbdry hpt_fr, hbdry hz₀_fr, inner_sub_left]
          have : (p - x₀) - (z₀ - x₀) = p - z₀ := by abel
          have hsub_in : ⟪∇ u x₀, p - x₀⟫_ℝ - ⟪∇ u x₀, z₀ - x₀⟫_ℝ = ⟪∇ u x₀, p - z₀⟫_ℝ := by
            rw [← inner_sub_right, this]
          linarith
        have htay := (abs_le.1 (hgφ_tay z₀ (frontier_subset_closure hz₀_fr) p
          (frontier_subset_closure hpt_fr))).2
        have hnorm_p : ‖p - z₀‖ ≤ s * (1 + (M_H / c_g) * s) := by
          rw [hp_sub]
          calc ‖s • v + t • e₁‖ ≤ ‖s • v‖ + ‖t • e₁‖ := norm_add_le _ _
            _ = s + t := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hspos.le,
                  Real.norm_of_nonneg ht.1.le, hvn, he₁_norm, mul_one, mul_one]
            _ ≤ s + (M_H / c_g) * s ^ 2 := by linarith [ht.2]
            _ = s * (1 + (M_H / c_g) * s) := by ring
        have hnorm_sq : ‖p - z₀‖ ^ 2 ≤ s ^ 2 * (1 + (M_H / c_g) * s) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hnorm_p 2
          rwa [mul_pow] at this
        have hinner_p : ⟪g_φ z₀ - ∇ u x₀, p - z₀⟫_ℝ =
            s * ⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ + t * ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ := by
          rw [hp_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hte1 : t * ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ ≤ (Mφ + L₀) * (M_H / c_g) * s ^ 2 := by
          have h1 : ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ ≤ Mφ + L₀ := by
            calc ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ
                ≤ |⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ| := le_abs_self _
              _ ≤ ‖g_φ z₀ - ∇ u x₀‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖g_φ z₀‖ + ‖∇ u x₀‖) * 1 := by
                  rw [he₁_norm]
                  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) zero_le_one
              _ ≤ Mφ + L₀ := by
                  linarith [(hgφ_bd z₀ (frontier_subset_closure hz₀_fr)).1, hL₀_bd]
          calc t * ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ
              ≤ t * (Mφ + L₀) := mul_le_mul_of_nonneg_left h1 ht.1.le
            _ ≤ ((M_H / c_g) * s ^ 2) * (Mφ + L₀) :=
                mul_le_mul_of_nonneg_right ht.2.le (by positivity)
            _ = (Mφ + L₀) * (M_H / c_g) * s ^ 2 := by ring
        have hcomb : 0 ≤ s * ⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ +
            ((Mφ + L₀) * (M_H / c_g) + (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2) * s ^ 2 := by
          have hmt : (Mφ / 2) * ‖p - z₀‖ ^ 2 ≤
              (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2 * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : (0 : ℝ) ≤ Mφ / 2)
            linarith
          linarith [hw_ge, hwp_eq, htay, hinner_p, hte1, hmt]
        have hdiv : 0 ≤ ⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ +
            ((Mφ + L₀) * (M_H / c_g) + (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2) * s := by
          have hmul : 0 ≤ s * (⟪g_φ z₀ - ∇ u x₀, v⟫_ℝ +
              ((Mφ + L₀) * (M_H / c_g) + (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2) * s) := by
            linarith
          exact nonneg_of_mul_nonneg_right hmul hspos
        linarith
      have htend : Tendsto (fun s : ℝ ↦
          -((Mφ + L₀) * (M_H / c_g) + (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2) * s)
          (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun s : ℝ ↦
            -((Mφ + L₀) * (M_H / c_g) + (Mφ / 2) * (1 + (M_H / c_g) * s) ^ 2) * s) := by
          fun_prop
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hge_s
    intro v hv
    rcases eq_or_ne v 0 with rfl | hne
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hne
    set u_v := ‖v‖⁻¹ • v
    have huv_n : ‖u_v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have huv_o : ⟪u_v, e₁⟫_ℝ = 0 := by rw [real_inner_smul_left, hv, mul_zero]
    have hpos := hone_side u_v huv_n huv_o
    have hneg := hone_side (-u_v) (by rw [norm_neg, huv_n])
      (by rw [inner_neg_left, huv_o, neg_zero])
    rw [inner_neg_right] at hneg
    have hzero : ⟪g_φ z₀ - ∇ u x₀, u_v⟫_ℝ = 0 := le_antisymm (by linarith) hpos
    rw [real_inner_smul_right, mul_eq_zero] at hzero
    exact hzero.resolve_left (inv_ne_zero hvn.ne')
  -- Step 2: Global linear upper bound `w y ≤ h_min + C₁ * ⟪y - z₀, e₁⟫_ℝ` on `Ω`.
  have hw_lin_fr : ∀ z ∈ frontier Ω, w z ≤ h_min + C₁ * ⟪z - z₀, e₁⟫_ℝ := fun z hz ↦ by
    have hdiff : w z - h_min = (φ z - φ z₀ - ⟪g_φ z₀, z - z₀⟫_ℝ) +
        ⟪g_φ z₀ - ∇ u x₀, z - z₀⟫_ℝ := by
      dsimp only [w, h_min]
      rw [hbdry hz, hbdry hz₀_fr, inner_sub_left]
      have : (z - x₀) - (z₀ - x₀) = z - z₀ := by abel
      have hsub_in : ⟪∇ u x₀, z - x₀⟫_ℝ - ⟪∇ u x₀, z₀ - x₀⟫_ℝ = ⟪∇ u x₀, z - z₀⟫_ℝ := by
        rw [← inner_sub_right, this]
      linarith
    have htay := (abs_le.1 (hgφ_tay z₀ (frontier_subset_closure hz₀_fr) z
      (frontier_subset_closure hz))).2
    have hquad_z := (hgeom z₀ hz₀_fr).1 z (frontier_subset_closure hz)
    have hnorm_sq : ‖z - z₀‖ ^ 2 ≤ (2 * M_g / c) * ⟪z - z₀, e₁⟫_ℝ := by
      have h1 := hquad_z.2.2.2.1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M_g / c)
      refine le_trans ?_ h2
      have hcancel : (2 * M_g / c) * (c / (2 * M_g)) = 1 := by
        field_simp [hc.ne', hMg_pos.ne']
      rw [← mul_assoc, hcancel, one_mul]
    have hperp : ⟪(z - z₀) - ⟪z - z₀, e₁⟫_ℝ • e₁, e₁⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hdecomp : ⟪g_φ z₀ - ∇ u x₀, z - z₀⟫_ℝ =
        ⟪z - z₀, e₁⟫_ℝ * ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ := by
      have hid : z - z₀ = ⟪z - z₀, e₁⟫_ℝ • e₁ + ((z - z₀) - ⟪z - z₀, e₁⟫_ℝ • e₁) := by abel
      conv_lhs => rw [hid]
      rw [inner_add_right, real_inner_smul_right, horth_diff _ hperp, add_zero]
    have hinner_nn : 0 ≤ ⟪z - z₀, e₁⟫_ℝ := le_trans (by positivity) hquad_z.2.2.2.1
    have hcoeff : ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ ≤ Mφ + L₀ := by
      calc ⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ
          ≤ |⟪g_φ z₀ - ∇ u x₀, e₁⟫_ℝ| := le_abs_self _
        _ ≤ ‖g_φ z₀ - ∇ u x₀‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖g_φ z₀‖ + ‖∇ u x₀‖) * 1 := by
            rw [he₁_norm]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) zero_le_one
        _ ≤ Mφ + L₀ := by
            linarith [(hgφ_bd z₀ (frontier_subset_closure hz₀_fr)).1, hL₀_bd]
    have h1 : (Mφ / 2) * ‖z - z₀‖ ^ 2 ≤ (Mφ * M_g / c) * ⟪z - z₀, e₁⟫_ℝ := by
      calc (Mφ / 2) * ‖z - z₀‖ ^ 2
          ≤ (Mφ / 2) * ((2 * M_g / c) * ⟪z - z₀, e₁⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        _ = (Mφ * M_g / c) * ⟪z - z₀, e₁⟫_ℝ := by ring
    have h2 : ⟪g_φ z₀ - ∇ u x₀, z - z₀⟫_ℝ ≤ (Mφ + L₀) * ⟪z - z₀, e₁⟫_ℝ := by
      rw [hdecomp]
      exact (mul_le_mul_of_nonneg_left hcoeff hinner_nn).trans_eq (mul_comm _ _)
    dsimp only [C₁]; linarith
  have hw_lin_cl : ∀ y ∈ Ω, w y ≤ h_min + C₁ * ⟪y - z₀, e₁⟫_ℝ := fun y hy ↦ by
    set f : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ w p - h_min - C₁ * ⟪p - z₀, e₁⟫_ℝ
    have hf_conv : ConvexOn ℝ Ω f := by
      refine ⟨hΩc, fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
      have hcv := hw_conv.2 ha hb hs₁ hs₂ hsum
      have hlin : ⟪s₁ • a + s₂ • b - z₀, e₁⟫_ℝ =
          s₁ * ⟪a - z₀, e₁⟫_ℝ + s₂ * ⟪b - z₀, e₁⟫_ℝ := by
        have hid : s₁ • a + s₂ • b - z₀ = s₁ • (a - z₀) + s₂ • (b - z₀) := by
          have : z₀ = (s₁ + s₂) • z₀ := by rw [hsum, one_smul]
          conv_lhs => rw [this]
          module
        rw [hid, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [f, smul_eq_mul] at hcv ⊢
      have hhmin : h_min = s₁ * h_min + s₂ * h_min := by rw [← add_mul, hsum, one_mul]
      rw [hlin]; linarith
    have hf_cont : ContinuousOn f (closure Ω) :=
      (hw_cont.sub continuousOn_const).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inner continuousOn_const))
    have hf_fr : ∀ z ∈ frontier Ω, f z ≤ 0 := fun z hz ↦ by
      dsimp only [f]; linarith [hw_lin_fr z hz]
    have hfy := nonpos_of_convexOn_of_frontier_nonpos hn hΩo hΩb hf_conv hf_cont hf_fr hy
    dsimp only [f] at hfy; linarith
  -- Step 3: Apply sheared ellipsoid comparison with `δ = c_5 * t²`.
  set t : ℝ := ⟪x₀ - z₀, e₁⟫_ℝ
  have hρx₀_neg : ρ x₀ < 0 := (hsign x₀ (hclW (subset_closure hx₀))).1 hx₀
  have hρx₀_pos : 0 < -ρ x₀ := neg_pos.2 hρx₀_neg
  have ht_ge : (-ρ x₀) / M_g ≤ t := by
    have h1 := (hgeom z₀ hz₀_fr).1 x₀ (subset_closure hx₀)
    exact (div_le_iff₀ hMg_pos).2 (by linarith [h1.2.2.1])
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht_le_D : t ≤ D_Ω := by
    calc t ≤ |⟪x₀ - z₀, e₁⟫_ℝ| := le_abs_self _
      _ ≤ ‖x₀ - z₀‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ = dist x₀ z₀ := by rw [he₁_norm, mul_one, dist_eq_norm]
      _ ≤ diam (closure Ω) :=
          dist_le_diam_of_mem hΩb.isCompact_closure.isBounded
            (subset_closure hx₀) (frontier_subset_closure hz₀_fr)
      _ ≤ D_Ω := le_max_right _ _
  set δ : ℝ := c_5 * t ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ t / 2 := by
    have hc5_1 : c_5 ≤ 1 / (2 * D_Ω) := (min_le_left _ _).trans (min_le_left _ _)
    calc δ = c_5 * t * t := by dsimp only [δ]; ring
      _ ≤ (1 / (2 * D_Ω)) * D_Ω * t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hc5_1 ht_le_D ht_pos.le (by positivity)) ht_pos.le
      _ = t / 2 := by field_simp [hDΩ_pos.ne']
  have hδ_le_rslice : δ ≤ r_slice := by
    have hc5_2 : c_5 ≤ r_slice / D_Ω ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
    calc δ ≤ (r_slice / D_Ω ^ 2) * D_Ω ^ 2 :=
          mul_le_mul hc5_2 (pow_le_pow_left₀ ht_pos.le ht_le_D 2) (sq_nonneg t) (by positivity)
      _ = r_slice := div_mul_cancel₀ _ (pow_ne_zero 2 hDΩ_pos.ne')
  set p_δ := z₀ + δ • e₁
  set r_δ := c_slice * Real.sqrt δ
  have hr_δ_pos : 0 < r_δ := by positivity
  have hw_det : ∀ y ∈ Ω, lam ≤ (fderiv ℝ (∇ w) y).det := fun y hy ↦ by
    have hgrad_eq : ∇ w =ᶠ[𝓝 y] fun z ↦ ∇ u z - ∇ u x₀ := by
      filter_upwards [hΩo.mem_nhds hy] with z hz
      have hdu := (hu_cd.contDiffAt (hΩo.mem_nhds hz)).differentiableAt two_ne_zero
      have hfd : HasFDerivAt w ((InnerProductSpace.toDual ℝ _) (∇ u z - ∇ u x₀)) z := by
        have hlin : HasFDerivAt (fun p ↦ ⟪∇ u x₀, p - x₀⟫_ℝ)
            ((InnerProductSpace.toDual ℝ _) (∇ u x₀)) z := by
          have hfn : (fun p : EuclideanSpace ℝ (Fin n) ↦ ⟪∇ u x₀, p - x₀⟫_ℝ) =
              ((InnerProductSpace.toDual ℝ _) (∇ u x₀)) ∘ (fun p ↦ p - x₀) := rfl
          rw [hfn]
          exact (((InnerProductSpace.toDual ℝ _) (∇ u x₀)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
        exact ((hdu.hasGradientAt.hasFDerivAt.sub_const (u x₀)).sub hlin).congr_fderiv
          (map_sub _ _ _).symm
      exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
    have hfd_eq : fderiv ℝ (∇ w) y = fderiv ℝ (∇ u) y := by
      rw [hgrad_eq.fderiv_eq]
      exact (((hu_cd.contDiffAt (hΩo.mem_nhds hy)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds.hasFDerivAt.sub_const (∇ u x₀)).fderiv
    rw [hfd_eq]; exact (hdet y hy).1
  have hds : ⟪x₀ - p_δ, e₁⟫_ℝ = t - δ := by
    dsimp only [p_δ, t]
    rw [show x₀ - (z₀ + δ • e₁) = (x₀ - z₀) - δ • e₁ by abel, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
  have hdisc : ∀ y' : EuclideanSpace ℝ (Fin n),
      ⟪y', e₁⟫_ℝ = 0 → ‖y'‖ ≤ r_δ → p_δ + y' ∈ Ω ∧ w (p_δ + y') ≤ h_min + C₁ * δ :=
    fun y' hy'orth hy'norm ↦ by
      have hmem : p_δ + y' ∈ Ω :=
        (hgeom z₀ hz₀_fr).2.2 δ ⟨hδ_pos, hδ_le_rslice⟩ y' hy'orth hy'norm
      have hinner : ⟪p_δ + y' - z₀, e₁⟫_ℝ = δ := by
        dsimp only [p_δ]
        rw [show z₀ + δ • e₁ + y' - z₀ = δ • e₁ + y' by abel, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, hy'orth]; ring
      have hwle := hw_lin_cl (p_δ + y') hmem
      rw [hinner] at hwle
      exact ⟨hmem, hwle⟩
  have htd_pos : 0 < t - δ := by linarith
  have hellip := sheared_ellipsoid_height_lower_bound hn hΩo hΩb hΩc hw_conv hw_cd
    hw_nonneg_Ω hw_det hx₀ (by simp [w]) he₁_norm htd_pos hds hr_δ_pos hlam hdisc
  -- Estimate the RHS lower bound in terms of `t²` and absorb `C₁ * δ`.
  have hdet_upper : (4 / (t - δ)) * (4 / r_δ) ^ (n - 1) ≤
      (8 * (4 / c_slice) ^ (n - 1)) * (t⁻¹ * (Real.sqrt δ)⁻¹ ^ (n - 1)) := by
    have h1 : 4 / (t - δ) ≤ 8 * t⁻¹ := by
      rw [div_le_iff₀ htd_pos]
      have : 8 * t⁻¹ * (t - δ) = 8 * (1 - δ / t) := by field_simp [ht_pos.ne']
      rw [this]
      have : δ / t ≤ 1 / 2 := (div_le_iff₀ ht_pos).2 (by linarith)
      linarith
    have h2 : (4 / r_δ) ^ (n - 1) = (4 / c_slice) ^ (n - 1) * (Real.sqrt δ)⁻¹ ^ (n - 1) := by
      dsimp only [r_δ]
      rw [← mul_pow]; congr 1; ring
    rw [h2]
    calc (4 / (t - δ)) * ((4 / c_slice) ^ (n - 1) * (Real.sqrt δ)⁻¹ ^ (n - 1))
        ≤ (8 * t⁻¹) * ((4 / c_slice) ^ (n - 1) * (Real.sqrt δ)⁻¹ ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (8 * (4 / c_slice) ^ (n - 1)) * (t⁻¹ * (Real.sqrt δ)⁻¹ ^ (n - 1)) := by ring
  have hpow_ge : c_4 * lam ^ ((n : ℝ)⁻¹) * (t ^ ((2 : ℝ) / n) * δ ^ (1 - (n : ℝ)⁻¹)) ≤
      (1 / 2) * (lam / 2) ^ ((n : ℝ)⁻¹) *
        ((4 / (t - δ)) * (4 / r_δ) ^ (n - 1)) ^ (-(2 : ℝ) / n) := by
    have hanti : ((8 * (4 / c_slice) ^ (n - 1)) * (t⁻¹ * (Real.sqrt δ)⁻¹ ^ (n - 1))) ^
        (-(2 : ℝ) / n) ≤ ((4 / (t - δ)) * (4 / r_δ) ^ (n - 1)) ^ (-(2 : ℝ) / n) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdet_upper
        (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
    have hsplit : ((8 * (4 / c_slice) ^ (n - 1)) * (t⁻¹ * (Real.sqrt δ)⁻¹ ^ (n - 1))) ^
        (-(2 : ℝ) / n) =
        (8 * (4 / c_slice) ^ (n - 1)) ^ (-(2 : ℝ) / n) *
          (t ^ ((2 : ℝ) / n) * δ ^ (1 - (n : ℝ)⁻¹)) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have ht_eq : (t⁻¹) ^ (-(2 : ℝ) / n) = t ^ ((2 : ℝ) / n) := by
        rw [Real.inv_rpow ht_pos.le, neg_div, Real.rpow_neg ht_pos.le, inv_inv]
      have hδ_eq : ((Real.sqrt δ)⁻¹ ^ (n - 1)) ^ (-(2 : ℝ) / n) = δ ^ (1 - (n : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast (Real.sqrt δ)⁻¹ (n - 1),
          ← Real.rpow_mul (by positivity), Real.inv_rpow (Real.sqrt_nonneg δ),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
        congr 1
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        rw [hn1]
        field_simp [Nat.cast_ne_zero.2 hn.ne']
      rw [ht_eq, hδ_eq]
    rw [hsplit] at hanti
    have hlam_split : (lam / 2) ^ ((n : ℝ)⁻¹) = lam ^ ((n : ℝ)⁻¹) * (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹) := by
      rw [div_eq_mul_one_div, Real.mul_rpow hlam.le (by norm_num)]
    calc c_4 * lam ^ ((n : ℝ)⁻¹) * (t ^ ((2 : ℝ) / n) * δ ^ (1 - (n : ℝ)⁻¹))
        = (1 / 2) * (lam / 2) ^ ((n : ℝ)⁻¹) *
            ((8 * (4 / c_slice) ^ (n - 1)) ^ (-(2 : ℝ) / n) *
              (t ^ ((2 : ℝ) / n) * δ ^ (1 - (n : ℝ)⁻¹))) := by
          dsimp only [c_4]; rw [hlam_split]; ring
      _ ≤ (1 / 2) * (lam / 2) ^ ((n : ℝ)⁻¹) *
            ((4 / (t - δ)) * (4 / r_δ) ^ (n - 1)) ^ (-(2 : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hanti (by positivity)
  have htδ_eq : t ^ ((2 : ℝ) / n) * δ ^ (1 - (n : ℝ)⁻¹) = c_5 ^ (1 - (n : ℝ)⁻¹) * t ^ 2 := by
    calc t ^ ((2 : ℝ) / n) * δ ^ (1 - (n : ℝ)⁻¹)
        = t ^ ((2 : ℝ) / n) * (c_5 ^ (1 - (n : ℝ)⁻¹) * (t ^ 2) ^ (1 - (n : ℝ)⁻¹)) := by
          dsimp only [δ]; rw [Real.mul_rpow hc5_pos.le (sq_nonneg t)]
      _ = c_5 ^ (1 - (n : ℝ)⁻¹) * (t ^ ((2 : ℝ) / n) * (t ^ (2 : ℝ)) ^ (1 - (n : ℝ)⁻¹)) := by
          rw [Real.rpow_two]; ring
      _ = c_5 ^ (1 - (n : ℝ)⁻¹) * t ^ ((2 : ℝ) / n + 2 * (1 - (n : ℝ)⁻¹)) := by
          rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      _ = c_5 ^ (1 - (n : ℝ)⁻¹) * t ^ (2 : ℝ) := by
          congr 2; field_simp [Nat.cast_ne_zero.2 hn.ne']; ring
      _ = c_5 ^ (1 - (n : ℝ)⁻¹) * t ^ 2 := by rw [Real.rpow_two]
  have habsorb : C₁ * c_5 ≤ (c_4 / 2) * lam ^ ((n : ℝ)⁻¹) * c_5 ^ (1 - (n : ℝ)⁻¹) := by
    have hc5_3 : c_5 ≤ (c_4 / (2 * C₁)) ^ n * lam := min_le_right _ _
    have hpow := Real.rpow_le_rpow hc5_pos.le hc5_3 (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    rw [Real.mul_rpow (by positivity) hlam.le,
      ← Real.rpow_natCast (c_4 / (2 * C₁)) n, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), Real.rpow_one] at hpow
    have hmul : C₁ * c_5 ^ ((n : ℝ)⁻¹) ≤ (c_4 / 2) * lam ^ ((n : ℝ)⁻¹) := by
      have h1 := mul_le_mul_of_nonneg_left hpow hC₁_pos.le
      refine h1.trans_eq ?_; field_simp [hC₁_pos.ne']
    have hsplit_c5 : c_5 = c_5 ^ ((n : ℝ)⁻¹) * c_5 ^ (1 - (n : ℝ)⁻¹) := by
      rw [← Real.rpow_add hc5_pos, add_sub_cancel, Real.rpow_one]
    calc C₁ * c_5 = (C₁ * c_5 ^ ((n : ℝ)⁻¹)) * c_5 ^ (1 - (n : ℝ)⁻¹) := by
          conv_lhs => rw [hsplit_c5]
          ring
      _ ≤ ((c_4 / 2) * lam ^ ((n : ℝ)⁻¹)) * c_5 ^ (1 - (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
  have hhmin_ge : c_H * (-ρ x₀) ^ 2 ≤ h_min := by
    have h1 : c_H_t * t ^ 2 ≤ h_min := by
      have h2 : c_4 * lam ^ ((n : ℝ)⁻¹) * c_5 ^ (1 - (n : ℝ)⁻¹) * t ^ 2 ≤
          h_min + C₁ * c_5 * t ^ 2 := by
        have htr := hpow_ge.trans hellip
        rw [htδ_eq] at htr
        dsimp only [δ] at htr
        linarith only [htr]
      have h3 : C₁ * c_5 * t ^ 2 ≤ c_H_t * t ^ 2 :=
        mul_le_mul_of_nonneg_right habsorb (sq_nonneg t)
      have h4 : c_4 * lam ^ ((n : ℝ)⁻¹) * c_5 ^ (1 - (n : ℝ)⁻¹) * t ^ 2 = 2 * (c_H_t * t ^ 2) := by
        dsimp only [c_H_t]; ring
      linarith only [h2, h3, h4]
    have h2 : c_H * (-ρ x₀) ^ 2 ≤ c_H_t * t ^ 2 := by
      have hsq : ((-ρ x₀) / M_g) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge 2
      rw [div_pow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hcHt_pos.le
      have heq : c_H * (-ρ x₀) ^ 2 = c_H_t * ((-ρ x₀) ^ 2 / M_g ^ 2) := by
        dsimp only [c_H]; ring
      linarith only [hmul, heq]
    exact h2.trans h1
  have hfr_bound : ∀ z ∈ frontier Ω, c_H * (-ρ x₀) ^ 2 ≤ w z := fun z hz ↦
    hhmin_ge.trans (hz₀_min hz)
  have hDΩ_ge : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖a - b‖ ≤ D_Ω := fun a ha b hb ↦ by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem hΩb.closure ha hb).trans (le_max_right _ _)
  obtain ⟨hcl_all, hstrip_all⟩ :=
    convexSection_subset_strip_of_frontier_lower_bound hn hΩo hΩb hΩc hWo hclW hρ3 hc
      (fun z hz ↦ (hfrρ z hz).1) hhessρ hu_c hu_cd hL₀_pos hgrad_all hx_int hρint_neg hDΩ_pos
      hDΩ_ge hx₀ (by positivity : 0 < c_H * (-ρ x₀) ^ 2) hfr_bound
  refine ⟨hfr_bound, hcl_all, fun h hh hh_le y hyS ↦ ?_⟩
  have h1 := hstrip_all h hh (by linarith only [hh_le]) y hyS
  have heq : ((-ρ x_int) / D_Ω) * (c_H * (-ρ x₀) ^ 2 / (4 * L₀)) = c_strip * (-ρ x₀) ^ 2 := by
    dsimp only [c_strip]; ring
  linarith only [h1, heq]

end BoundaryHeightLowerBound

/-! ### Global `L¹` Laplacian bound -/

section GlobalLaplacianL1

/-- **Global `L¹` Laplacian bound**: for every convex `u ∈ C(closure Ω) ∩ C²(Ω)` with
`det D²u ≤ Lam` and `C³` boundary datum `φ` bounded by `Mφ` on a bounded uniformly convex `C³`
domain `Ω`, we have `∫⁻ x in Ω, ENNReal.ofReal (Δ u x) ∂volume ≤ ENNReal.ofReal C_L1_glob`. -/
theorem exists_global_lintegral_laplacian_le {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {Lam Mφ : ℝ} (hLam : 0 < Lam) (hMφ : 0 ≤ Mφ) :
    ∃ C_L1_glob : ℝ, 0 < C_L1_glob ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∫⁻ x in Ω, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal C_L1_glob := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨_, _, _, L₀, _, _, _, hL₀_pos, hglob⟩ :=
    exists_global_barrier_and_grad_bounds hn hΩo hΩb hΩc hWo hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hLam hMφ
  obtain ⟨c_g, M_g, _, _, _, _, _, hcg_pos, hcg_Mg, _, _, _, _, _, _, hMg_le, _, _⟩ :=
    exists_uniformConvex_geometry hn hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ
  obtain ⟨C_vol, hCvol_pos, hvol_strip⟩ :=
    measure_boundary_strip_le hn hΩo hΩb hΩne hΩc hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign hhessρ
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hcg_pos hcg_Mg
  obtain ⟨M_ρ0, hMρ0⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
    (hρ3.continuousOn.mono hclW)
  set M_ρ : ℝ := max 1 M_ρ0
  have hMρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_L1_glob : ℝ := 4 * L₀ * M_g * C_vol + 1
  refine ⟨C_L1_glob, by positivity, fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hgrad_bd : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀ :=
    (hglob hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry).2.2
  have hΔ_nonneg : ∀ x ∈ Ω, 0 ≤ Δ u x := fun x hx ↦
    (norm_iteratedFDeriv_two_le_laplacian hΩo hu_conv hu_cd hx).1
  -- Uniform bound on `{y ∈ Ω | ρ y ≤ -2 ε}` for every `ε ∈ (0, 1]`.
  have hsub_le : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ x in {y ∈ Ω | ρ y ≤ -(2 * ε)}, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal C_L1_glob := by
    intro ε hε hε1
    classical
    set x₀ : ℝ := -(M_ρ + 2)
    set r₁ : ℝ := M_ρ + 2 - 2 * ε
    set R₁ : ℝ := M_ρ + 2 - ε
    have hrR : r₁ < R₁ := by dsimp only [r₁, R₁]; linarith
    set K : ℝ≥0 := (2 / ε).toNNReal
    have hK_val : (K : ℝ) = 2 / ε := Real.coe_toNNReal _ (by positivity)
    have hK_gt : (R₁ - r₁)⁻¹ < (K : ℝ) := by
      rw [hK_val, show R₁ - r₁ = ε by dsimp only [R₁, r₁]; ring, inv_eq_one_div]
      exact div_lt_div_of_pos_right (by norm_num) hε
    obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_supp, hχ_lip⟩ :=
      TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith x₀ hrR hK_gt
    set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ Ω then χ (ρ x) else 0
    set Kset : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure Ω | ρ x ≤ -ε}
    have hK_closed : IsClosed Kset :=
      (hρ3.continuousOn.mono hclW).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have hK_sub_Ω : Kset ⊆ Ω := fun x hx ↦
      (hsign x (hclW hx.1)).2 (by linarith [hx.2])
    have hsupp_sub : Function.support ψ ⊆ Kset := fun x hx ↦ by
      have hxΩ : x ∈ Ω := by_contra fun h ↦ hx (by simp only [ψ, h, ↓reduceIte])
      have hχne : χ (ρ x) ≠ 0 := by simpa [ψ, hxΩ] using hx
      have hball : ρ x ∈ ball x₀ R₁ := hχ_supp hχne
      rw [Real.ball_eq_Ioo] at hball
      refine ⟨subset_closure hxΩ, ?_⟩
      have : x₀ + R₁ = -ε := by dsimp only [x₀, R₁]; ring
      linarith [hball.2]
    have htsupp : tsupport ψ ⊆ Ω := (closure_minimal hsupp_sub hK_closed).trans hK_sub_Ω
    have hψ_cpt : HasCompactSupport ψ :=
      (hΩb.isCompact_closure.of_isClosed_subset hK_closed (fun _ hx ↦ hx.1)).of_isClosed_subset
        isClosed_closure (closure_minimal hsupp_sub hK_closed)
    have hψ_cd : ContDiff ℝ 1 ψ := by
      refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · have heq : ψ =ᶠ[𝓝 x] fun y ↦ χ (ρ y) :=
          Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦ by simp only [ψ, hy, ↓reduceIte]
        exact ((hχ_cd.of_le (by norm_num)).contDiffAt.comp x
          ((hρ3.of_le (by norm_num)).contDiffAt
            (hWo.mem_nhds (hclW (subset_closure hx))))).congr_of_eventuallyEq heq
      · have hxnot : x ∈ Ksetᶜ := fun h ↦ hx (hK_sub_Ω h)
        have heq : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxnot) fun y hy ↦ by
            by_contra hne; exact hy (hsupp_sub hne)
        exact contDiffAt_const.congr_of_eventuallyEq heq
    have hgreen := integral_mul_laplacian_eq_neg_integral_inner_gradient_on hΩo hu_cd
      hψ_cd hψ_cpt htsupp
    have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ by
      dsimp only [ψ]; split_ifs
      · exact (hχ_range ⟨ρ x, rfl⟩).1
      · exact le_rfl
    have hρ_lo : ∀ x ∈ Ω, -M_ρ ≤ ρ x := fun x hx ↦ by
      have h1 : |ρ x| ≤ M_ρ0 := by
        simpa [Real.norm_eq_abs] using hMρ0 x (subset_closure hx)
      linarith [(abs_le.1 h1).1, le_max_right (1 : ℝ) M_ρ0]
    have hψ_one_on : ∀ x ∈ Ω, ρ x ≤ -(2 * ε) → ψ x = 1 := fun x hx hρx ↦ by
      simp only [ψ, hx, ↓reduceIte]
      have hmem : ρ x ∈ closedBall x₀ r₁ := by
        rw [Real.closedBall_eq_Icc]
        have hlo := hρ_lo x hx
        have h1 : x₀ - r₁ = -(2 * M_ρ + 4 - 2 * ε) := by dsimp only [x₀, r₁]; ring
        have h2 : x₀ + r₁ = -(2 * ε) := by dsimp only [x₀, r₁]; ring
        exact ⟨by linarith, by linarith⟩
      exact hχ_one hmem
    set S_strip : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ Ω | -(2 * ε) < ρ y}
    have hS_open : IsOpen S_strip :=
      (hρ3.continuousOn.mono (subset_closure.trans hclW)).isOpen_inter_preimage hΩo isOpen_Ioi
    have hbd_inner : ∀ x ∈ Ω, -⟪∇ u x, ∇ ψ x⟫_ℝ ≤
        S_strip.indicator (fun _ ↦ L₀ * (2 / ε) * M_g) x := fun x hx ↦ by
      by_cases hxS : x ∈ S_strip
      · rw [indicator_of_mem hxS]
        have heq : ψ =ᶠ[𝓝 x] χ ∘ ρ :=
          Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦ by
            simp only [ψ, hy, ↓reduceIte, Function.comp_apply]
        have hρd := (hρ3.contDiffAt (hWo.mem_nhds (hclW (subset_closure hx)))).differentiableAt
          (by norm_num)
        have hχd := (hχ_cd.of_le (m := 1) (by norm_num)).differentiable one_ne_zero (ρ x)
        have hngψ : ‖∇ ψ x‖ ≤ (2 / ε) * M_g := by
          rw [norm_gradient_eq_norm_fderiv, heq.fderiv_eq, fderiv_comp x hχd hρd]
          calc ‖(fderiv ℝ χ (ρ x)).comp (fderiv ℝ ρ x)‖
              ≤ ‖fderiv ℝ χ (ρ x)‖ * ‖fderiv ℝ ρ x‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (K : ℝ) * ‖∇ ρ x‖ := by
                rw [norm_gradient_eq_norm_fderiv]
                exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hχ_lip)
                  (norm_nonneg _)
            _ ≤ (2 / ε) * M_g := by
                rw [hK_val]; exact mul_le_mul_of_nonneg_left (hMg_le x (subset_closure hx))
                  (by positivity)
        calc -⟪∇ u x, ∇ ψ x⟫_ℝ ≤ |⟪∇ u x, ∇ ψ x⟫_ℝ| := neg_le_abs _
          _ ≤ ‖∇ u x‖ * ‖∇ ψ x‖ := abs_real_inner_le_norm _ _
          _ ≤ L₀ * ((2 / ε) * M_g) :=
              mul_le_mul (hgrad_bd x hx) hngψ (norm_nonneg _) hL₀_pos.le
          _ = L₀ * (2 / ε) * M_g := by ring
      · rw [indicator_of_notMem hxS]
        have hρx_le : ρ x ≤ -(2 * ε) := not_lt.1 (fun h ↦ hxS ⟨hx, h⟩)
        have hχd0 : deriv χ (ρ x) = 0 := by
          have hlo := hρ_lo x hx
          have hconst : ∀ᶠ t : ℝ in 𝓝[<] (ρ x), χ t = 1 := by
            have hlt_nhds : ∀ᶠ t : ℝ in 𝓝[<] (ρ x), t ∈ Ioo (x₀ - r₁) (ρ x) :=
              Ioo_mem_nhdsLT (by dsimp only [x₀, r₁]; linarith)
            filter_upwards [hlt_nhds] with t ht
            exact hχ_one (by
              rw [Real.closedBall_eq_Icc]
              have h2 : x₀ + r₁ = -(2 * ε) := by dsimp only [x₀, r₁]; ring
              exact ⟨ht.1.le, ht.2.le.trans (by linarith)⟩)
          have h1 : HasDerivWithinAt χ 0 (Iio (ρ x)) (ρ x) :=
            (hasDerivWithinAt_const (ρ x) (Iio (ρ x)) (1 : ℝ)).congr_of_eventuallyEq hconst
              (hχ_one (by
                rw [Real.closedBall_eq_Icc]
                have h1 : x₀ - r₁ = -(2 * M_ρ + 4 - 2 * ε) := by dsimp only [x₀, r₁]; ring
                have h2 : x₀ + r₁ = -(2 * ε) := by dsimp only [x₀, r₁]; ring
                exact ⟨by linarith, by linarith⟩))
          have h2 := ((hχ_cd.of_le (m := 1) (by norm_num)).differentiable one_ne_zero
            (ρ x)).hasDerivAt.hasDerivWithinAt (s := Iio (ρ x))
          exact (h2.derivWithin (uniqueDiffWithinAt_Iio (ρ x))).symm.trans
            (h1.derivWithin (uniqueDiffWithinAt_Iio (ρ x)))
        have hfd0 : fderiv ℝ ψ x = 0 := by
          have heq : ψ =ᶠ[𝓝 x] χ ∘ ρ :=
            Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦ by
              simp only [ψ, hy, ↓reduceIte, Function.comp_apply]
          have hρd := (hρ3.contDiffAt (hWo.mem_nhds (hclW (subset_closure hx)))).differentiableAt
            (by norm_num)
          have hχd := (hχ_cd.of_le (m := 1) (by norm_num)).differentiable one_ne_zero (ρ x)
          have hχf0 : fderiv ℝ χ (ρ x) = 0 := by
            have hhd : HasDerivAt χ 0 (ρ x) := by rw [← hχd0]; exact hχd.hasDerivAt
            simpa using hhd.hasFDerivAt.fderiv
          rw [heq.fderiv_eq, fderiv_comp x hχd hρd, hχf0, ContinuousLinearMap.zero_comp]
        have hg0 : ∇ ψ x = 0 := by simp [gradient, hfd0]
        rw [hg0, inner_zero_right, neg_zero]
    have hK_cpt : IsCompact Kset :=
      hΩb.isCompact_closure.of_isClosed_subset hK_closed (fun _ hx ↦ hx.1)
    have hint_L : IntegrableOn (fun x ↦ ψ x * Δ u x) Ω := by
      have hcont : ContinuousOn (fun x ↦ ψ x * Δ u x) Kset :=
        hψ_cd.continuous.continuousOn.mul ((hu_cd.continuousOn_laplacian hΩo).mono hK_sub_Ω)
      have hint_K : IntegrableOn (fun x ↦ ψ x * Δ u x) Kset := hcont.integrableOn_compact hK_cpt
      exact ((integrableOn_iff_integrable_of_support_subset (s := Kset)
        (fun x hx ↦ hsupp_sub fun h0 ↦ hx (by simp [h0]))).1 hint_K).integrableOn
    have hint_R : IntegrableOn (fun x ↦ -⟪∇ u x, ∇ ψ x⟫_ℝ) Ω := by
      have hcont : ContinuousOn (fun x ↦ -⟪∇ u x, ∇ ψ x⟫_ℝ) Kset := by
        have hgu : ContinuousOn (∇ u) Ω :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
            (hu_cd.continuousOn_fderiv_of_isOpen hΩo (by norm_num))
        have hgψ : Continuous (∇ ψ) :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
        exact ((hgu.mono hK_sub_Ω).inner hgψ.continuousOn).neg
      have hint_K : IntegrableOn (fun x ↦ -⟪∇ u x, ∇ ψ x⟫_ℝ) Kset :=
        hcont.integrableOn_compact hK_cpt
      refine ((integrableOn_iff_integrable_of_support_subset (s := Kset) fun x hx ↦ ?_).1
        hint_K).integrableOn
      by_contra hxK
      have hψ0 : ψ =ᶠ[𝓝 x] Function.const _ (0 : ℝ) :=
        Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxK) fun y hy ↦ by
          by_contra hne; exact hy (hsupp_sub hne)
      have hg0 : ∇ ψ x = 0 := by rw [hψ0.gradient_eq, gradient_const]
      exact hx (by simp [hg0])
    have hint_ind : IntegrableOn (S_strip.indicator (fun _ ↦ L₀ * (2 / ε) * M_g)) Ω :=
      (integrableOn_const (hs := hΩb.measure_lt_top.ne)).indicator hS_open.measurableSet
    have hint_le : ∫ x in Ω, ψ x * Δ u x ≤ (L₀ * (2 / ε) * M_g) * (volume S_strip).toReal := by
      calc ∫ x in Ω, ψ x * Δ u x = ∫ x in Ω, -⟪∇ u x, ∇ ψ x⟫_ℝ := by
            rw [hgreen, integral_neg]
        _ ≤ ∫ x in Ω, S_strip.indicator (fun _ ↦ L₀ * (2 / ε) * M_g) x :=
            setIntegral_mono_on hint_R hint_ind hΩo.measurableSet hbd_inner
        _ = (L₀ * (2 / ε) * M_g) * (volume S_strip).toReal := by
            rw [setIntegral_indicator hS_open.measurableSet,
              inter_eq_right.2 (show S_strip ⊆ Ω from fun _ hx ↦ hx.1), setIntegral_const,
              smul_eq_mul, Measure.real_def, mul_comm]
    have hvol_real : (volume S_strip).toReal ≤ C_vol * (2 * ε) := by
      have h1 := hvol_strip (2 * ε) (by positivity)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hreal_le : ∫ x in Ω, ψ x * Δ u x ≤ C_L1_glob := by
      calc ∫ x in Ω, ψ x * Δ u x
          ≤ (L₀ * (2 / ε) * M_g) * (volume S_strip).toReal := hint_le
        _ ≤ (L₀ * (2 / ε) * M_g) * (C_vol * (2 * ε)) :=
            mul_le_mul_of_nonneg_left hvol_real (by positivity)
        _ = 4 * L₀ * M_g * C_vol := by field_simp [hε.ne']; ring
        _ ≤ C_L1_glob := by dsimp only [C_L1_glob]; linarith
    have hK2_meas : MeasurableSet {y ∈ Ω | ρ y ≤ -(2 * ε)} := by
      have hcl : IsClosed {y ∈ closure Ω | ρ y ≤ -(2 * ε)} :=
        (hρ3.continuousOn.mono hclW).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      have heq : {y ∈ Ω | ρ y ≤ -(2 * ε)} = Ω ∩ {y ∈ closure Ω | ρ y ≤ -(2 * ε)} := by
        ext y; exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, subset_closure hy, h⟩, fun ⟨hy, _, h⟩ ↦ ⟨hy, h⟩⟩
      rw [heq]; exact hΩo.measurableSet.inter hcl.measurableSet
    calc ∫⁻ x in {y ∈ Ω | ρ y ≤ -(2 * ε)}, ENNReal.ofReal (Δ u x)
        ≤ ∫⁻ x in Ω, ENNReal.ofReal (ψ x * Δ u x) :=
          (setLIntegral_mono_ae' hK2_meas
            (ae_of_all _ fun x hx ↦ by rw [hψ_one_on x hx.1 hx.2, one_mul])).trans
            (lintegral_mono_set (show {y ∈ Ω | ρ y ≤ -(2 * ε)} ⊆ Ω from fun _ hx ↦ hx.1))
      _ = ENNReal.ofReal (∫ x in Ω, ψ x * Δ u x) :=
          (ofReal_integral_eq_lintegral_ofReal hint_L
            (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦
              mul_nonneg (hψ_nonneg x) (hΔ_nonneg x hx))).symm
      _ ≤ ENNReal.ofReal C_L1_glob := ENNReal.ofReal_le_ofReal hreal_le
  -- Exhaust `Ω = ⋃ k : ℕ, {y ∈ Ω | ρ y ≤ -2 / (k + 2)}` and apply monotone convergence.
  set U : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ {y ∈ Ω | ρ y ≤ -(2 * (1 / ((k : ℝ) + 2)))}
  have hU_mono : Monotone U := fun a b hab y hy ↦ by
    refine ⟨hy.1, hy.2.trans ?_⟩
    have h1 : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
    have h2 : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  have hU_union : ⋃ k : ℕ, U k = Ω := by
    ext x; simp only [mem_iUnion, U, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      have hneg : 0 < -ρ x := neg_pos.2 ((hsign x (hclW (subset_closure hx))).1 hx)
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / (-ρ x))
      refine ⟨k, hx, ?_⟩
      have h1 : 2 / ((k : ℝ) + 2) < -ρ x := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 2 < (k : ℝ) * (-ρ x) := (div_lt_iff₀ hneg).1 hk
        nlinarith
      rw [mul_one_div]; linarith
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (Δ u x))
  have hmeas_U : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦ by
    have hcl : IsClosed {y ∈ closure Ω | ρ y ≤ -(2 * (1 / ((k : ℝ) + 2)))} :=
      (hρ3.continuousOn.mono hclW).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have heq : U k = Ω ∩ {y ∈ closure Ω | ρ y ≤ -(2 * (1 / ((k : ℝ) + 2)))} := by
      ext y; exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, subset_closure hy, h⟩, fun ⟨hy, _, h⟩ ↦ ⟨hy, h⟩⟩
    rw [heq]; exact hΩo.measurableSet.inter hcl.measurableSet
  calc ∫⁻ x in Ω, ENNReal.ofReal (Δ u x)
      = μ Ω := (withDensity_apply _ hΩo.measurableSet).symm
    _ = μ (⋃ k : ℕ, U k) := by rw [hU_union]
    _ = ⨆ k : ℕ, μ (U k) := hU_mono.measure_iUnion
    _ ≤ ENNReal.ofReal C_L1_glob := iSup_le fun k ↦ by
        rw [withDensity_apply _ (hmeas_U k)]
        exact hsub_le (1 / ((k : ℝ) + 2)) (by positivity)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))

end GlobalLaplacianL1

end TauCeti.PDE.MongeAmpere
