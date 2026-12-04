/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ClosureTaylor
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Rigid-Motion Normalization and Tangential Boundary Identities

This module provides Householder rigid-motion normalizations at boundary points `x₀ ∈ frontier Ω`,
affine-isometry invariance of `mongeAmpereDet` and Fréchet derivatives, quadratic boundary geometry
bounds, 1D IVT boundary curves, and the exact tangential first- and second-derivative identities on
`frontier Ω` for classical `C²` solutions of Dirichlet problems on uniformly convex `C²` domains.
-/

public section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix RealInnerProductSpace

section RigidNormalization

/-- Householder reflection across the hyperplane orthogonal to a nonzero vector `u`. -/
@[expose] noncomputable def householderReflection {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : u ≠ 0) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ x - (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring }
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    have hinner : ⟪u, f x⟫_ℝ = -⟪u, x⟫_ℝ := by
      change ⟪u, x - (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u⟫_ℝ = -⟪u, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hu2]
      ring
    change f x - (2 * ⟪u, f x⟫_ℝ / ‖u‖ ^ 2) • u = x
    rw [hinner, show 2 * -⟪u, x⟫_ℝ / ‖u‖ ^ 2 = -(2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    let c : ℝ := 2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2
    have hc : c * ‖u‖ ^ 2 = 2 * ⟪u, x⟫_ℝ := div_mul_cancel₀ _ hu2
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x - c • u‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      calc ‖x‖ ^ 2 - 2 * (c * ⟪u, x⟫_ℝ) + c ^ 2 * ‖u‖ ^ 2
          = ‖x‖ ^ 2 - 2 * c * ⟪u, x⟫_ℝ + c * (c * ‖u‖ ^ 2) := by ring
        _ = ‖x‖ ^ 2 - 2 * c * ⟪u, x⟫_ℝ + c * (2 * ⟪u, x⟫_ℝ) := by rw [hc]
        _ = ‖x‖ ^ 2 := by ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm

theorem householderReflection_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    householderReflection u hu x = x - (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := rfl

theorem householderReflection_eq_self_of_inner_zero {n : ℕ} {u x : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (h0 : ⟪u, x⟫_ℝ = 0) : householderReflection u hu x = x := by
  simp [householderReflection_apply, h0]

theorem householderReflection_sub_apply {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (hab : a ≠ b) (hnorm : ‖a‖ = ‖b‖) :
    householderReflection (a - b) (sub_ne_zero.2 hab) a = b := by
  have hne : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hab)
  rw [householderReflection_apply]
  have hnum : 2 * ⟪a - b, a⟫_ℝ = ‖a - b‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hnorm, real_inner_comm b a]
    ring
  rw [hnum, div_self (pow_ne_zero 2 hne), one_smul]
  abel

/-- Existence of a linear isometry sending `e₀` to any prescribed unit vector `ν`. -/
theorem exists_linearIsometryEquiv_map_unit {n : ℕ} (hn : 0 < n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Q (EuclideanSpace.single ⟨0, hn⟩ 1) = ν := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  by_cases h : e₀ = ν
  · exact ⟨LinearIsometryEquiv.refl ℝ _, h⟩
  · refine ⟨householderReflection (e₀ - ν) (sub_ne_zero.2 h),
      householderReflection_sub_apply h ?_⟩
    simp [e₀, hν]

/-- Existence of a linear isometry sending `(e₀, e₁)` to any orthonormal pair `(ν, ξ)` when
`n ≥ 2`. -/
theorem exists_linearIsometryEquiv_map_unit_pair {n : ℕ} (hn : 2 ≤ n)
    {ν ξ : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (hξ : ‖ξ‖ = 1) (horth : ⟪ν, ξ⟫_ℝ = 0) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Q (EuclideanSpace.single ⟨0, by omega⟩ 1) = ν ∧
      Q (EuclideanSpace.single ⟨1, hn⟩ 1) = ξ := by
  have hn0 : 0 < n := by omega
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, hn⟩ 1
  obtain ⟨Q₁, hQ₁⟩ := exists_linearIsometryEquiv_map_unit hn0 hν
  let ξ₁ : EuclideanSpace ℝ (Fin n) := Q₁.symm ξ
  have hξ₁_norm : ‖ξ₁‖ = 1 := by simp [ξ₁, hξ]
  have hξ₁_orth : ⟪e₀, ξ₁⟫_ℝ = 0 := by
    have := Q₁.inner_map_map e₀ ξ₁
    rw [hQ₁, LinearIsometryEquiv.apply_symm_apply] at this
    linarith
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  by_cases h : e₁ = ξ₁
  · refine ⟨Q₁, hQ₁, ?_⟩
    change Q₁ e₁ = ξ
    rw [h]
    exact Q₁.apply_symm_apply ξ
  · let Q₂ := householderReflection (e₁ - ξ₁) (sub_ne_zero.2 h)
    have hQ₂_e0 : Q₂ e₀ = e₀ := by
      refine householderReflection_eq_self_of_inner_zero _ ?_
      rw [inner_sub_left, real_inner_comm e₀ e₁, real_inner_comm e₀ ξ₁, he01, hξ₁_orth, sub_self]
    have hQ₂_e1 : Q₂ e₁ = ξ₁ :=
      householderReflection_sub_apply h (by simp [e₁, hξ₁_norm])
    refine ⟨Q₂.trans Q₁, ?_, ?_⟩
    · change Q₁ (Q₂ e₀) = ν; rw [hQ₂_e0, hQ₁]
    · change Q₁ (Q₂ e₁) = ξ; rw [hQ₂_e1]; exact Q₁.apply_symm_apply ξ

/-- First Fréchet derivative of composition with an affine isometry `y ↦ x₀ + Q y`. -/
theorem fderiv_comp_affineIsometry {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f (x₀ + Q y)) :
    fderiv ℝ (fun z ↦ f (x₀ + Q z)) y = (fderiv ℝ f (x₀ + Q y)).comp Q.toContinuousLinearMap := by
  have hT : HasFDerivAt (fun z ↦ x₀ + Q z) Q.toContinuousLinearMap y := by
    simpa using (Q.toContinuousLinearMap.hasFDerivAt (x := y)).const_add x₀
  exact (hf.hasFDerivAt.comp y hT).fderiv

/-- Second Fréchet derivative of composition with an affine isometry `y ↦ x₀ + Q y`. -/
theorem fderiv_fderiv_comp_affineIsometry {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f (x₀ + Q y)) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ fun z ↦ f (x₀ + Q z)) y v w =
      fderiv ℝ (fderiv ℝ f) (x₀ + Q y) (Q v) (Q w) := by
  have hT_cont : Continuous (fun z ↦ x₀ + Q z) := continuous_const.add Q.continuous
  have hev : fderiv ℝ (fun z ↦ f (x₀ + Q z)) =ᶠ[𝓝 y]
      fun z ↦ (fderiv ℝ f (x₀ + Q z)).comp Q.toContinuousLinearMap := by
    filter_upwards [hT_cont.continuousAt.preimage_mem_nhds (hf.eventually (by norm_num))] with z hz
    have hcd : ContDiffAt ℝ 2 f (x₀ + Q z) := hz
    exact fderiv_comp_affineIsometry Q (hcd.differentiableAt two_ne_zero)
  rw [hev.fderiv_eq (𝕜 := ℝ)]
  have hD1 : DifferentiableAt ℝ (fderiv ℝ f) (x₀ + Q y) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hT : HasFDerivAt (fun z ↦ x₀ + Q z) Q.toContinuousLinearMap y := by
    simpa using (Q.toContinuousLinearMap.hasFDerivAt (x := y)).const_add x₀
  let compQ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip
      Q.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun z ↦ compQ (fderiv ℝ f (x₀ + Q z)))
      (compQ.comp ((fderiv ℝ (fderiv ℝ f) (x₀ + Q y)).comp Q.toContinuousLinearMap)) y :=
    compQ.hasFDerivAt.comp y (hD1.hasFDerivAt.comp y hT)
  have heq : (fun z ↦ (fderiv ℝ f (x₀ + Q z)).comp Q.toContinuousLinearMap) =
      fun z ↦ compQ (fderiv ℝ f (x₀ + Q z)) := rfl
  rw [heq, hcomp.fderiv]
  rfl

/-- Orthogonal invariance of `mongeAmpereDet` under affine isometries `y ↦ x₀ + Q y`. -/
theorem mongeAmpereDet_comp_affineIsometry {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f (x₀ + Q y)) :
    mongeAmpereDet (fun z ↦ f (x₀ + Q z)) y = mongeAmpereDet f (x₀ + Q y) := by
  let O : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k j ↦ (Q (EuclideanSpace.single j 1)) k
  have hO_orth : Oᵀ * O = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, O]
    have hinner : ∑ k : Fin n, (Q (EuclideanSpace.single i 1)) k *
        (Q (EuclideanSpace.single j 1)) k =
        ⟪Q (EuclideanSpace.single i 1), Q (EuclideanSpace.single j 1)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, Q.inner_map_map, EuclideanSpace.inner_single_left]
    by_cases hij : i = j <;> simp [hij]
  have hH_eq : mongeAmpereHessian (fun z ↦ f (x₀ + Q z)) y =
      Oᵀ * mongeAmpereHessian f (x₀ + Q y) * O := by
    ext i j
    rw [mongeAmpereHessian_apply, fderiv_fderiv_comp_affineIsometry Q hf]
    have hexp : ∀ v : EuclideanSpace ℝ (Fin n), v = ∑ k : Fin n, v k • EuclideanSpace.single k 1 :=
      fun v ↦ by ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs =>
      rw [hexp (Q (EuclideanSpace.single i 1)), hexp (Q (EuclideanSpace.single j 1))]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      mongeAmpereHessian_apply, O, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian, hH_eq,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdetO : O.det * O.det = 1 := by
    have := congr_arg Matrix.det hO_orth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  calc O.det * (mongeAmpereHessian f (x₀ + Q y)).det * O.det
      = (O.det * O.det) * (mongeAmpereHessian f (x₀ + Q y)).det := by ring
    _ = (mongeAmpereHessian f (x₀ + Q y)).det := by rw [hdetO, one_mul]

/-- Norm invariance of `iteratedFDeriv` under affine isometries `y ↦ x₀ + Q y`. -/
theorem norm_iteratedFDeriv_comp_affineIsometry {n : ℕ} (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ y : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (fun z ↦ f (x₀ + Q z)) y‖ = ‖iteratedFDeriv ℝ m f (x₀ + Q y)‖ := by
  have heq : (fun z ↦ f (x₀ + Q z)) = (fun z ↦ f (x₀ + z)) ∘ Q := rfl
  rw [heq, Q.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_left]

/-- Gradient transformation under affine isometries `y ↦ x₀ + Q y`. -/
theorem grad_comp_affineIsometry {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f (x₀ + Q y)) :
    ∇ (fun z ↦ f (x₀ + Q z)) y = Q.symm (∇ f (x₀ + Q y)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_comp_affineIsometry Q hf,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (x₀ + Q y) (Q v) = ⟪Q.symm (∇ f (x₀ + Q y)), v⟫_ℝ
  rw [← InnerProductSpace.toDual_symm_apply (E := EuclideanSpace ℝ (Fin n)), ← gradient,
    ← Q.inner_map_map (Q.symm (∇ f (x₀ + Q y))) v, LinearIsometryEquiv.apply_symm_apply]

/-- Quadratic lower bound `y₀ ≥ (c_ρ / 2) ‖y‖²` on `closure Ω` for a normalized convex domain
with defining function `ρ` satisfying `ρ(0) = 0`, `Dρ(0)(y) = -y₀`, and `D²ρ ≥ c_ρ I`. -/
theorem normalized_closure_y0_ge {n : ℕ} (hn : 0 < n) {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ W)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, hn⟩)
    (hρ_lo : ∀ x ∈ closure Ω, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v) :
    ∀ y ∈ closure Ω, (c_ρ / 2) * ‖y‖ ^ 2 ≤ y ⟨0, hn⟩ := fun y hy ↦ by
  have hρ_le : ρ y ≤ 0 := by
    have hcl : closure Ω = Ω ∪ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq, union_sdiff_cancel subset_closure]
    rw [hcl] at hy
    rcases hy with hmem | hfr
    · exact ((hΩ_eq y (hW_cl (subset_closure hmem))).1 hmem).le
    · exact (hfr_ρ y hfr).le
  have hρ_d1 : ContDiffOn ℝ 1 (fderiv ℝ ρ) W := hρ_cd.fderiv_of_isOpen (m := 1) hW_open le_rfl
  have hρ_d2 : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) W :=
    (hρ_d1.fderiv_of_isOpen (m := 0) hW_open (by norm_num)).continuousOn
  obtain ⟨θ, hθ, htay⟩ := closure_taylor_two hΩ_open hΩ_conv
    (hρ_cd.continuousOn.mono hW_cl) (hρ_cd.mono (subset_closure.trans hW_cl))
    (hρ_d1.continuousOn.mono hW_cl) (fun _ _ ↦ rfl) (hρ_d2.mono hW_cl) (fun _ _ ↦ rfl)
    (frontier_subset_closure h0_fr) hy
  have hz_cl : (1 - θ) • (0 : EuclideanSpace ℝ (Fin n)) + θ • y ∈ closure Ω :=
    hΩ_conv.closure (frontier_subset_closure h0_fr) hy (sub_nonneg.2 hθ.2) hθ.1 (by ring)
  rw [hfr_ρ 0 h0_fr, sub_zero, hgrad0 y] at htay
  have hlo := hρ_lo _ hz_cl y
  linarith

/-- Quadratic upper bound `y₀ ≤ (M_ρ / 2) ‖y‖²` on `frontier Ω` for a normalized convex domain. -/
theorem normalized_frontier_y0_le {n : ℕ} (hn : 0 < n) {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {M_ρ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, hn⟩)
    (hρ_hi : ∀ x ∈ closure Ω, ∀ v, fderiv ℝ (fderiv ℝ ρ) x v v ≤ M_ρ * ‖v‖ ^ 2) :
    ∀ y ∈ frontier Ω, y ⟨0, hn⟩ ≤ (M_ρ / 2) * ‖y‖ ^ 2 := fun y hy ↦ by
  have hρ_d1 : ContDiffOn ℝ 1 (fderiv ℝ ρ) W := hρ_cd.fderiv_of_isOpen (m := 1) hW_open le_rfl
  have hρ_d2 : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) W :=
    (hρ_d1.fderiv_of_isOpen (m := 0) hW_open (by norm_num)).continuousOn
  obtain ⟨θ, hθ, htay⟩ := closure_taylor_two hΩ_open hΩ_conv
    (hρ_cd.continuousOn.mono hW_cl) (hρ_cd.mono (subset_closure.trans hW_cl))
    (hρ_d1.continuousOn.mono hW_cl) (fun _ _ ↦ rfl) (hρ_d2.mono hW_cl) (fun _ _ ↦ rfl)
    (frontier_subset_closure h0_fr) (frontier_subset_closure hy)
  have hz_cl : (1 - θ) • (0 : EuclideanSpace ℝ (Fin n)) + θ • y ∈ closure Ω :=
    hΩ_conv.closure (frontier_subset_closure h0_fr) (frontier_subset_closure hy)
      (sub_nonneg.2 hθ.2) hθ.1 (by ring)
  rw [hfr_ρ y hy, hfr_ρ 0 h0_fr, sub_zero, hgrad0 y] at htay
  have hhi := hρ_hi _ hz_cl y
  linarith

/-- The inner normal ray `t • e₀` enters `Ω` for all sufficiently small `t > 0`. -/
theorem normalized_inner_ray_mem {n : ℕ} (hn : 0 < n) {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W) (hρ_cd : ContDiffOn ℝ 2 ρ W)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, hn⟩) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, t • EuclideanSpace.single ⟨0, hn⟩ 1 ∈ Ω := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0_W : (0 : EuclideanSpace ℝ (Fin n)) ∈ W := hW_cl (frontier_subset_closure h0_fr)
  have hd : HasDerivAt (fun t : ℝ ↦ ρ (t • e₀)) (-1) (0 : ℝ) := by
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ 0) ((0 : ℝ) • e₀) := by
      rw [zero_smul]
      exact ((hρ_cd.contDiffAt (hW_open.mem_nhds h0_W)).differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ (0 : ℝ) := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e₀
    have h3 : HasDerivAt (fun t : ℝ ↦ ρ (t • e₀)) (fderiv ℝ ρ 0 e₀) (0 : ℝ) :=
      h1.comp_hasDerivAt (0 : ℝ) h2
    exact h3.congr_deriv (by rw [hgrad0 e₀]; simp [e₀])
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (ρ (t • e₀) - ρ 0)) (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (ρ (t • e₀) - ρ 0) < 0 :=
    (hlim.mono_left hmono).eventually (Iio_mem_nhds (by norm_num))
  have hW_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • e₀ ∈ W := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • e₀) (0 : ℝ) :=
      (continuous_id.smul continuous_const).continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (by simpa using hW_open.mem_nhds h0_W)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hneg.and hW_ev)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hball : t ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  obtain ⟨hquot, htW⟩ := hδ ⟨hball, ht.1⟩
  rw [hfr_ρ 0 h0_fr, sub_zero] at hquot
  have hρ_neg : ρ (t • e₀) < 0 := by nlinarith [inv_pos.2 ht.1]
  exact (hΩ_eq _ htW).2 hρ_neg

/-- Helper ball for `normalized_boundary_curve`: extracts a small ball `ball 0 r ⊆ W` with
local Hessian bounds, second-order Taylor expansion of `ρ`, and frontier characterization. -/
private lemma normalized_boundary_curve_ball {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ : ℝ}
    (hΩ_open : IsOpen Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, hn⟩)
    (hρ_lo0 : ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) 0 v v)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1) :
    let M₀ : ℝ := ‖fderiv ℝ (fderiv ℝ ρ) 0‖ + 1
    ∃ r > 0,
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
        z ∈ W ∧ ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ M₀ ∧ c_ρ / 2 ≤ fderiv ℝ (fderiv ℝ ρ) z v v) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ∃ θ ∈ Ioo (0 : ℝ) 1,
          ρ z = -z ⟨0, hn⟩ + (1 / 2) * fderiv ℝ (fderiv ℝ ρ) (θ • z) z z) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ρ z = 0 → z ∈ frontier Ω) := by
  intro M₀
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0_W : (0 : EuclideanSpace ℝ (Fin n)) ∈ W := hW_cl (frontier_subset_closure h0_fr)
  have hρ_d1 : ContDiffOn ℝ 1 (fderiv ℝ ρ) W := hρ_cd.fderiv_of_isOpen (m := 1) hW_open le_rfl
  have hρ_d2 : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) W :=
    (hρ_d1.fderiv_of_isOpen (m := 0) hW_open (by norm_num)).continuousOn
  have hd2_at : ContinuousAt (fderiv ℝ (fderiv ℝ ρ)) 0 :=
    hρ_d2.continuousAt (hW_open.mem_nhds h0_W)
  have hd1_at : ContinuousAt (fderiv ℝ ρ) 0 :=
    hρ_d1.continuousOn.continuousAt (hW_open.mem_nhds h0_W)
  have hev_ball : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      z ∈ W ∧ ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ M₀ ∧
      c_ρ / 2 ≤ fderiv ℝ (fderiv ℝ ρ) z v v ∧ fderiv ℝ ρ z e₀ ≤ -(1 / 2) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), z ∈ W := hW_open.mem_nhds h0_W
    have h2 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ (fderiv ℝ ρ) z‖ < M₀ :=
      hd2_at.norm.tendsto.eventually (Iio_mem_nhds (by dsimp [M₀]; linarith))
    have h3 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), c_ρ / 2 < fderiv ℝ (fderiv ℝ ρ) z v v := by
      have hc : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ ρ) z v v) 0 :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            v).continuous)).continuousAt.comp hd2_at
      have h0_gt : c_ρ / 2 < fderiv ℝ (fderiv ℝ ρ) 0 v v := by
        have := hρ_lo0 v; rw [hv_norm] at this; linarith
      exact hc.tendsto.eventually (Ioi_mem_nhds h0_gt)
    have h4 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), fderiv ℝ ρ z e₀ < -(1 / 2) := by
      have hc : ContinuousAt (fun z ↦ fderiv ℝ ρ z e₀) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.continuousAt.comp hd1_at
      have h0_lt : fderiv ℝ ρ 0 e₀ < -(1 / 2) := by
        rw [hgrad0 e₀]; simp [e₀]; norm_num
      exact hc.tendsto.eventually (Iio_mem_nhds h0_lt)
    filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2.le, hz3.le, hz4.le⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1 hev_ball
  refine ⟨r, hr_pos, fun z hz ↦ ⟨(hr_sub hz).1, (hr_sub hz).2.1, (hr_sub hz).2.2.1⟩, ?_, ?_⟩
  · intro z hz
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, τ • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := fun τ hτ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hτ.2).trans_lt (by simpa using hz)
    have hsegW : ∀ τ ∈ Icc (0 : ℝ) 1, τ • z ∈ W := fun τ hτ ↦ (hr_sub (hseg τ hτ)).1
    have hd_line : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ s • z) z τ := fun τ ↦ by
      simpa using (hasDerivAt_id' τ).smul_const z
    have hg1 : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ρ (s • z)) (fderiv ℝ ρ (τ • z) z) τ := fun τ hτ ↦
      ((hρ_cd.contDiffAt (hW_open.mem_nhds (hsegW τ hτ))).differentiableAt
        two_ne_zero).hasFDerivAt.comp_hasDerivAt τ (hd_line τ)
    have hg2 : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ fderiv ℝ ρ (s • z) z)
          (fderiv ℝ (fderiv ℝ ρ) (τ • z) z z) τ := fun τ hτ ↦ by
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
      have hD2 := ((hρ_d1.contDiffAt (hW_open.mem_nhds (hsegW τ hτ))).differentiableAt
        one_ne_zero).hasFDerivAt
      simpa [ev, Function.comp_def] using (ev.hasFDerivAt.comp (τ • z) hD2).comp_hasDerivAt τ
        (hd_line τ)
    obtain ⟨θ, hθ, htay⟩ := exists_taylor2_on_Icc
      (fun τ hτ ↦ (hg1 τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg2 τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hg1 τ (Ioo_subset_Icc_self hτ))
      (fun τ hτ ↦ hg2 τ (Ioo_subset_Icc_self hτ))
    refine ⟨θ, hθ, ?_⟩
    simp only [one_smul, zero_smul, hfr_ρ 0 h0_fr, hgrad0 z] at htay
    linarith
  · intro z hz hρz
    have hzW : z ∈ W := (hr_sub hz).1
    have hnot : z ∉ Ω := fun hm ↦ by linarith [(hΩ_eq z hzW).1 hm]
    have hcl : z ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hdz : HasDerivAt (fun τ : ℝ ↦ ρ (z + τ • e₀)) (fderiv ℝ ρ z e₀) (0 : ℝ) := by
        have h1 : HasFDerivAt ρ (fderiv ℝ ρ z) (z + (0 : ℝ) • e₀) := by
          rw [zero_smul, add_zero]
          exact ((hρ_cd.contDiffAt (hW_open.mem_nhds hzW)).differentiableAt two_ne_zero).hasFDerivAt
        have h2 : HasDerivAt (fun τ : ℝ ↦ z + τ • e₀) e₀ (0 : ℝ) := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e₀).const_add z
        exact h1.comp_hasDerivAt (0 : ℝ) h2
      have hlim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (ρ (z + τ • e₀) - ρ z))
          (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ ρ z e₀)) := by
        simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hdz
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
      have hneg_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ⁻¹ * (ρ (z + τ • e₀) - ρ z) < 0 :=
        (hlim.mono_left hmono).eventually (Iio_mem_nhds (by linarith [(hr_sub hz).2.2.2]))
      have hW_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), z + τ • e₀ ∈ W ∧ τ < ε := by
        have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), z + τ • e₀ ∈ W := by
          have hc : Continuous (fun τ : ℝ ↦ z + τ • e₀) :=
            continuous_const.add (continuous_id.smul continuous_const)
          exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by simpa using hW_open.mem_nhds hzW)
        have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
        exact h1.and h2
      have hpos_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (0 : ℝ) < τ := self_mem_nhdsWithin
      obtain ⟨τ, hτ_pos, hquot, hτW, hτε⟩ := (hpos_ev.and (hneg_ev.and hW_ev)).exists
      rw [hρz, sub_zero] at hquot
      have hρ_neg : ρ (z + τ • e₀) < 0 := by nlinarith [inv_pos.2 hτ_pos]
      refine ⟨z + τ • e₀, (hΩ_eq _ hτW).2 hρ_neg, ?_⟩
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hτ_pos]
      simpa [e₀] using hτε
    rw [frontier, hΩ_open.interior_eq]
    exact ⟨hcl, hnot⟩

private lemma normalized_boundary_curve_exists {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ r : ℝ}
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1) (hv0 : v ⟨0, hn⟩ = 0)
    (hr_sub : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, z ∈ W ∧
      ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ ‖fderiv ℝ (fderiv ℝ ρ) 0‖ + 1 ∧
      (c_ρ / 2) ≤ fderiv ℝ (fderiv ℝ ρ) z v v)
    (hρ_tay : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∃ θ ∈ Ioo (0 : ℝ) 1,
        ρ z = -z ⟨0, hn⟩ + (1 / 2) * fderiv ℝ (fderiv ℝ ρ) (θ • z) z z)
    (hzero_fr : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ρ z = 0 → z ∈ frontier Ω) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let M₀ : ℝ := ‖fderiv ℝ (fderiv ℝ ρ) 0‖ + 1
    let δ : ℝ := min (r / 2) (1 / (2 * M₀))
    ∀ t ∈ Ioo (0 : ℝ) δ,
      ∃ s ∈ Ioo (0 : ℝ) (M₀ * t ^ 2), s • e₀ + t • v ∈ frontier Ω := by
  intro e₀ M₀ δ t ht
  have hM₀_pos : 0 < M₀ := by positivity
  have hnorm_orth : ∀ a b : ℝ, ‖a • e₀ + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    have hev : ⟪e₀, v⟫_ℝ = 0 := by simp [e₀, EuclideanSpace.inner_single_left, hv0]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, hev, hv_norm]
    simp [e₀]
  have hM_sq_bound : (M₀ * t) ^ 2 ≤ 1 / 4 := by
    have h1 : t < 1 / (2 * M₀) := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have h2 : M₀ * t < 1 / 2 := by
      linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M₀)).1 h1]
    nlinarith [mul_pos hM₀_pos ht.1]
  have hnorm_2t : ∀ a ∈ Icc (0 : ℝ) (M₀ * t ^ 2),
      ‖a • e₀ + t • v‖ ≤ 2 * t ∧ ‖a • e₀ + t • v‖ ^ 2 ≤ (5 / 4) * t ^ 2 := fun a ha ↦ by
    have ha_sq : a ^ 2 ≤ (M₀ * t ^ 2) ^ 2 := sq_le_sq' (by nlinarith [ha.1, hM₀_pos]) ha.2
    have hsq : ‖a • e₀ + t • v‖ ^ 2 ≤ (5 / 4) * t ^ 2 := by
      rw [hnorm_orth]; nlinarith [sq_nonneg t]
    exact ⟨by nlinarith [norm_nonneg (a • e₀ + t • v), ht.1], hsq⟩
  have ht_r : t < r / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have hmem_ball : ∀ a ∈ Icc (0 : ℝ) (M₀ * t ^ 2),
      a • e₀ + t • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := fun a ha ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [(hnorm_2t a ha).1]
  have hpos0 : 0 < ρ ((0 : ℝ) • e₀ + t • v) := by
    obtain ⟨θ, hθ, htay⟩ := hρ_tay _ (hmem_ball 0 ⟨le_rfl, by positivity⟩)
    have hθ_ball : θ • ((0 : ℝ) • e₀ + t • v) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ.1]
      have h1 := hmem_ball 0 ⟨le_rfl, by positivity⟩
      rw [Metric.mem_ball, dist_zero_right] at h1
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le).trans_lt h1
    have hcoord : ((0 : ℝ) • e₀ + t • v) ⟨0, hn⟩ = 0 := by simp [hv0]
    rw [hcoord, neg_zero, zero_add] at htay
    have hlo := (hr_sub _ hθ_ball).2.2
    have hquad : fderiv ℝ (fderiv ℝ ρ) (θ • ((0 : ℝ) • e₀ + t • v))
        ((0 : ℝ) • e₀ + t • v) ((0 : ℝ) • e₀ + t • v) =
        t ^ 2 * fderiv ℝ (fderiv ℝ ρ) (θ • ((0 : ℝ) • e₀ + t • v)) v v := by
      simp only [zero_smul, zero_add, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hquad] at htay
    nlinarith [sq_pos_of_pos ht.1]
  have hneg1 : ρ ((M₀ * t ^ 2) • e₀ + t • v) < 0 := by
    let z₁ := (M₀ * t ^ 2) • e₀ + t • v
    obtain ⟨θ, hθ, htay⟩ := hρ_tay z₁ (hmem_ball _ ⟨by positivity, le_rfl⟩)
    have hθ_ball : θ • z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ.1]
      have h1 := hmem_ball _ ⟨by positivity, le_rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at h1
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le).trans_lt h1
    have hcoord : z₁ ⟨0, hn⟩ = M₀ * t ^ 2 := by simp [z₁, e₀, hv0]
    have hquad_le : fderiv ℝ (fderiv ℝ ρ) (θ • z₁) z₁ z₁ ≤ M₀ * ‖z₁‖ ^ 2 := by
      calc fderiv ℝ (fderiv ℝ ρ) (θ • z₁) z₁ z₁
          ≤ |fderiv ℝ (fderiv ℝ ρ) (θ • z₁) z₁ z₁| := le_abs_self _
        _ = ‖fderiv ℝ (fderiv ℝ ρ) (θ • z₁) z₁ z₁‖ := rfl
        _ ≤ ‖fderiv ℝ (fderiv ℝ ρ) (θ • z₁) z₁‖ * ‖z₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ ρ) (θ • z₁)‖ * ‖z₁‖) * ‖z₁‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ ρ) (θ • z₁)‖ * ‖z₁‖ ^ 2 := by ring
        _ ≤ M₀ * ‖z₁‖ ^ 2 := mul_le_mul_of_nonneg_right (hr_sub _ hθ_ball).2.1 (sq_nonneg _)
    have hz1_sq := (hnorm_2t _ ⟨by positivity, le_rfl⟩).2
    rw [hcoord] at htay
    nlinarith [sq_pos_of_pos ht.1]
  have hcont_s : ContinuousOn (fun a : ℝ ↦ ρ (a • e₀ + t • v)) (Icc 0 (M₀ * t ^ 2)) :=
    hρ_cd.continuousOn.comp
      ((continuous_id.smul continuous_const).add continuous_const).continuousOn
      (fun a ha ↦ (hr_sub _ (hmem_ball a ha)).1)
  obtain ⟨a, ha_Icc, ha_zero⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ M₀ * t ^ 2)
    hcont_s ⟨hneg1.le, hpos0.le⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha_Icc.1 fun h0 ↦ by rw [← h0] at ha_zero; linarith
  have ha_lt : a < M₀ * t ^ 2 := lt_of_le_of_ne ha_Icc.2 fun h1 ↦ by rw [h1] at ha_zero; linarith
  exact ⟨a, ⟨ha_pos, ha_lt⟩, hzero_fr _ (hmem_ball a ha_Icc) ha_zero⟩

/-- 1D IVT boundary curve in a normalized domain: for any unit tangent `v` (`v₀ = 0`), there is a
curve `s(t) • e₀ + t • v ∈ frontier Ω` for small `t > 0` with `s(t) / t² → (1/2) D²ρ(0)(v, v)`. -/
theorem normalized_boundary_curve {n : ℕ} (hn : 0 < n) {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ : ℝ}
    (hΩ_open : IsOpen Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, hn⟩)
    (hρ_lo0 : ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) 0 v v)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1) (hv0 : v ⟨0, hn⟩ = 0) :
    ∃ (δ : ℝ) (s : ℝ → ℝ), 0 < δ ∧
      (∀ t ∈ Ioo (0 : ℝ) δ,
        0 < s t ∧ s t < (‖fderiv ℝ (fderiv ℝ ρ) 0‖ + 1) * t ^ 2 ∧
        s t • EuclideanSpace.single ⟨0, hn⟩ 1 + t • v ∈ frontier Ω) ∧
      Tendsto (fun t ↦ s t / t ^ 2) (𝓝[>] 0) (𝓝 ((1 / 2) * fderiv ℝ (fderiv ℝ ρ) 0 v v)) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let M₀ : ℝ := ‖fderiv ℝ (fderiv ℝ ρ) 0‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨r, hr_pos, hr_sub, hρ_tay, hzero_fr⟩ :=
    normalized_boundary_curve_ball hn hΩ_open hW_open hW_cl hρ_cd hc_ρ hΩ_eq hfr_ρ h0_fr
      hgrad0 hρ_lo0 hv_norm
  let δ : ℝ := min (r / 2) (1 / (2 * M₀))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hexists := normalized_boundary_curve_exists hn hρ_cd hc_ρ hv_norm hv0
    hr_sub hρ_tay hzero_fr
  classical
  let s : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo (0 : ℝ) δ then (hexists t ht).choose else 0
  have hs_props : ∀ t ∈ Ioo (0 : ℝ) δ,
      0 < s t ∧ s t < M₀ * t ^ 2 ∧ s t • e₀ + t • v ∈ frontier Ω := fun t ht ↦ by
    have hspec := (hexists t ht).choose_spec
    simp only [s, ht, ↓reduceDIte]
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  refine ⟨δ, s, hδ_pos, hs_props, ?_⟩
  have hρ_d1 : ContDiffOn ℝ 1 (fderiv ℝ ρ) W := hρ_cd.fderiv_of_isOpen (m := 1) hW_open le_rfl
  have hd2_at : ContinuousAt (fderiv ℝ (fderiv ℝ ρ)) (0 : EuclideanSpace ℝ (Fin n)) :=
    ((hρ_d1.fderiv_of_isOpen (m := 0) hW_open (by norm_num)).continuousOn).continuousAt
      (hW_open.mem_nhds (hW_cl (frontier_subset_closure h0_fr)))
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1 hd2_at (ε / 4) (by positivity)
  let δ' : ℝ := min δ (min (η / 2) (ε / (6 * M₀ ^ 2)))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ', hδ'_pos, fun t ht_Ioi ht_dist ↦ ?_⟩
  have ht_pos : 0 < t := ht_Ioi
  have ht_lt_δ' : t < δ' := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have ht_Ioo : t ∈ Ioo (0 : ℝ) δ := ⟨ht_pos, lt_of_lt_of_le ht_lt_δ' (min_le_left _ _)⟩
  obtain ⟨hs_pos, hs_lt, hs_fr⟩ := hs_props t ht_Ioo
  have hMt_lt : M₀ * t < 1 / 2 := by
    have h1 : t < 1 / (2 * M₀) := lt_of_lt_of_le ht_Ioo.2 (min_le_right _ _)
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M₀)).1 h1]
  let z : EuclideanSpace ℝ (Fin n) := s t • e₀ + t • v
  have hz_le : ‖z‖ ≤ 2 * t := by
    have h1 : ‖s t • e₀‖ = s t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, he0_norm, mul_one]
    have h2 : ‖t • v‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one]
    have hst_le : s t ≤ t := by nlinarith
    exact (norm_add_le _ _).trans (by rw [h1, h2]; linarith)
  have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have ht_r : t < r / 2 := lt_of_lt_of_le ht_Ioo.2 (min_le_left _ _)
    linarith
  obtain ⟨θ, hθ, htay⟩ := hρ_tay z hz_ball
  have hcoord : z ⟨0, hn⟩ = s t := by simp [z, e₀, hv0]
  rw [hfr_ρ z hs_fr, hcoord] at htay
  let w : EuclideanSpace ℝ (Fin n) := (s t / t) • e₀ + v
  have hz_eq : z = t • w := by
    dsimp [z, w]; rw [smul_add, smul_smul, mul_div_cancel₀ _ ht_pos.ne']
  have hst_eq : s t / t ^ 2 = (1 / 2) * fderiv ℝ (fderiv ℝ ρ) (θ • z) w w := by
    have hquad : fderiv ℝ (fderiv ℝ ρ) (θ • z) z z =
        t ^ 2 * fderiv ℝ (fderiv ℝ ρ) (θ • z) w w := by
      rw [hz_eq]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hs_val : s t = (1 / 2) * (t ^ 2 * fderiv ℝ (fderiv ℝ ρ) (θ • z) w w) := by linarith
    rw [hs_val]; field_simp [ht_pos.ne']
  rw [hst_eq, Real.dist_eq]
  set A := fderiv ℝ (fderiv ℝ ρ) (θ • z)
  set A₀ := fderiv ℝ (fderiv ℝ ρ) 0
  have hst_div : s t / t < M₀ * t := by rw [div_lt_iff₀ ht_pos]; nlinarith
  have hwv : w - v = (s t / t) • e₀ := by dsimp [w]; abel
  have hnorm_wv : ‖w - v‖ = s t / t := by
    rw [hwv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos ht_pos), he0_norm, mul_one]
  have hnorm_w : ‖w‖ ≤ 2 := by
    calc ‖w‖ = ‖(s t / t) • e₀ + v‖ := rfl
      _ ≤ ‖(s t / t) • e₀‖ + ‖v‖ := norm_add_le _ _
      _ = s t / t + 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos ht_pos),
            he0_norm, mul_one, hv_norm]
      _ ≤ 2 := by linarith
  have hθz_lt : dist (θ • z) (0 : EuclideanSpace ℝ (Fin n)) < η := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ.1]
    have ht_η : t < η / 2 :=
      lt_of_lt_of_le ht_lt_δ' ((min_le_right _ _).trans (min_le_left _ _))
    calc θ * ‖z‖ ≤ 1 * (2 * t) := mul_le_mul hθ.2.le hz_le (norm_nonneg _) zero_le_one
      _ < η := by linarith
  have hA_diff : ‖A - A₀‖ < ε / 4 := by simpa [dist_eq_norm] using hη hθz_lt
  have hA₀_le : ‖A₀‖ ≤ M₀ := by dsimp [M₀, A₀]; linarith
  have hsplit : A w w - A₀ v v = (A - A₀) w w + A₀ (w - v) w + A₀ v (w - v) := by
    have h1 : A w w - A₀ w w = (A - A₀) w w := by simp
    have h2 : A₀ w w - A₀ v v = A₀ (w - v) w + A₀ v (w - v) := by
      simp [map_sub, sub_apply]
    linarith
  have hbil : ∀ (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (a b : EuclideanSpace ℝ (Fin n)), |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := fun B a b ↦
    calc |B a b| = ‖B a b‖ := rfl
      _ ≤ ‖B a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _)
  have h1 : |(A - A₀) w w| ≤ 4 * ‖A - A₀‖ := by
    have := hbil (A - A₀) w w
    have hww : ‖w‖ * ‖w‖ ≤ 4 := by nlinarith [norm_nonneg w]
    nlinarith [norm_nonneg (A - A₀)]
  have h2 : |A₀ (w - v) w| ≤ 2 * M₀ * (s t / t) := by
    have h0 : 0 ≤ s t / t := (div_pos hs_pos ht_pos).le
    calc |A₀ (w - v) w| ≤ ‖A₀‖ * ‖w - v‖ * ‖w‖ := hbil A₀ (w - v) w
      _ = ‖A₀‖ * (s t / t) * ‖w‖ := by rw [hnorm_wv]
      _ ≤ M₀ * (s t / t) * 2 := by
          refine mul_le_mul ?_ hnorm_w (norm_nonneg w) (by positivity)
          exact mul_le_mul_of_nonneg_right hA₀_le h0
      _ = 2 * M₀ * (s t / t) := by ring
  have h3 : |A₀ v (w - v)| ≤ M₀ * (s t / t) := by
    have h0 : 0 ≤ s t / t := (div_pos hs_pos ht_pos).le
    calc |A₀ v (w - v)| ≤ ‖A₀‖ * ‖v‖ * ‖w - v‖ := hbil A₀ v (w - v)
      _ = ‖A₀‖ * 1 * (s t / t) := by rw [hv_norm, hnorm_wv]
      _ ≤ M₀ * 1 * (s t / t) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA₀_le zero_le_one) h0
      _ = M₀ * (s t / t) := by ring
  have hM_bound : 3 * M₀ * (s t / t) < ε / 2 := by
    have ht_ε : t < ε / (6 * M₀ ^ 2) :=
      lt_of_lt_of_le ht_lt_δ' ((min_le_right _ _).trans (min_le_right _ _))
    have h6 : 6 * M₀ ^ 2 * t < ε := by
      linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * M₀ ^ 2)).1 ht_ε]
    have : 3 * M₀ * (s t / t) < 3 * M₀ * (M₀ * t) :=
      mul_lt_mul_of_pos_left hst_div (by positivity)
    linarith
  have hdiff_abs : |A w w - A₀ v v| < 2 * ε := by
    rw [hsplit]
    have htri : |(A - A₀) w w + A₀ (w - v) w + A₀ v (w - v)| ≤
        |(A - A₀) w w| + |A₀ (w - v) w| + |A₀ v (w - v)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hfac : |(1 / 2) * A w w - (1 / 2) * A₀ v v| = (1 / 2) * |A w w - A₀ v v| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hfac]
  linarith

/-- Exact tangential first- and second-derivative identities at `0 ∈ frontier Ω` of a normalized
domain when `u = φ` on `frontier Ω`. -/
theorem boundary_tangential_grad_and_hessian {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ : ℝ}
    {D1u D1φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u D2φ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, hn⟩)
    (hρ_lo0 : ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) 0 v v)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hD1φ_c : ContinuousOn D1φ (closure Ω)) (hD1φ_eq : ∀ x ∈ Ω, D1φ x = fderiv ℝ φ x)
    (hD2φ_c : ContinuousOn D2φ (closure Ω)) (hD2φ_eq : ∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x)
    (hbdry : EqOn u φ (frontier Ω))
    {v : EuclideanSpace ℝ (Fin n)} (hv0 : v ⟨0, hn⟩ = 0) :
    D1u 0 v = D1φ 0 v ∧
    D2u 0 v v = D2φ 0 v v -
      (D1u 0 (EuclideanSpace.single ⟨0, hn⟩ 1) - D1φ 0 (EuclideanSpace.single ⟨0, hn⟩ 1)) *
        fderiv ℝ (fderiv ℝ ρ) 0 v v := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  by_cases hv : v = 0
  · subst hv; simp
  suffices hunit : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → w ⟨0, hn⟩ = 0 →
      D1u 0 w = D1φ 0 w ∧
      D2u 0 w w = D2φ 0 w w - (D1u 0 e₀ - D1φ 0 e₀) * fderiv ℝ (fderiv ℝ ρ) 0 w w by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hw0 : w ⟨0, hn⟩ = 0 := by simp [w, hv0]
    obtain ⟨h1, h2⟩ := hunit w hw_norm hw0
    have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    rw [hv_eq]
    constructor
    · simp only [map_smul, smul_eq_mul, h1]
    · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h2]; ring
  intro w hw_norm hw0
  obtain ⟨δ, s, hδ_pos, hs_props, hs_lim⟩ :=
    normalized_boundary_curve hn hΩ_open hW_open hW_cl hρ_cd hc_ρ hΩ_eq hfr_ρ h0_fr hgrad0 hρ_lo0
      hw_norm hw0
  let h : EuclideanSpace ℝ (Fin n) → ℝ := u - φ
  let D1h : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := D1u - D1φ
  let D2h : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := D2u - D2φ
  have hD1h_eq : ∀ x ∈ Ω, D1h x = fderiv ℝ h x := fun x hx ↦ by
    change D1u x - D1φ x = fderiv ℝ (fun y ↦ u y - φ y) x
    rw [hD1u_eq x hx, hD1φ_eq x hx]
    exact (fderiv_fun_sub
      ((hu_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero)
      ((hφ_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero)).symm
  have hD2h_eq : ∀ x ∈ Ω, D2h x = fderiv ℝ (fderiv ℝ h) x := fun x hx ↦ by
    have hev : fderiv ℝ h =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y - fderiv ℝ φ y := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy
      exact fderiv_fun_sub
        ((hu_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero)
        ((hφ_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero)
    have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
    have hφ1 : ContDiffOn ℝ 1 (fderiv ℝ φ) Ω := hφ_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
    change D2u x - D2φ x = fderiv ℝ (fderiv ℝ h) x
    rw [hD2u_eq x hx, hD2φ_eq x hx, hev.fderiv_eq (𝕜 := ℝ)]
    exact (fderiv_fun_sub
      ((hu1.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero)
      ((hφ1.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero)).symm
  have htay_t : ∀ t ∈ Ioo (0 : ℝ) δ, ∃ z ∈ closure Ω,
      ‖z‖ ≤ ‖s t • e₀ + t • w‖ ∧
      0 = D1h 0 (s t • e₀ + t • w) +
        (1 / 2) * D2h z (s t • e₀ + t • w) (s t • e₀ + t • w) := fun t ht ↦ by
    obtain ⟨_, _, hfr⟩ := hs_props t ht
    obtain ⟨θ, hθ, htay⟩ := closure_taylor_two hΩ_open hΩ_conv
      (hu_cont.sub hφ_cont) (hu_cd.sub hφ_cd)
      (hD1u_c.sub hD1φ_c) hD1h_eq (hD2u_c.sub hD2φ_c) hD2h_eq
      (frontier_subset_closure h0_fr) (frontier_subset_closure hfr)
    refine ⟨(1 - θ) • 0 + θ • (s t • e₀ + t • w),
      hΩ_conv.closure (frontier_subset_closure h0_fr) (frontier_subset_closure hfr)
        (sub_nonneg.2 hθ.2) hθ.1 (by ring), ?_, ?_⟩
    · rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    · have hh0 : (u - φ) 0 = 0 := sub_eq_zero.2 (hbdry h0_fr)
      have hhx : (u - φ) (s t • e₀ + t • w) = 0 := sub_eq_zero.2 (hbdry hfr)
      change (u - φ) (s t • e₀ + t • w) = (u - φ) 0 + D1h 0 (s t • e₀ + t • w - 0) +
        (1 / 2) * D2h ((1 - θ) • 0 + θ • (s t • e₀ + t • w))
          (s t • e₀ + t • w - 0) (s t • e₀ + t • w - 0) at htay
      rw [hhx, hh0, zero_add, sub_zero] at htay
      exact htay
  classical
  let zf : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if ht : t ∈ Ioo (0 : ℝ) δ then (htay_t t ht).choose else 0
  have hst_div_t : Tendsto (fun t ↦ s t / t) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ (s t / t ^ 2) * t) (𝓝[>] 0)
        (𝓝 (((1 / 2) * fderiv ℝ (fderiv ℝ ρ) 0 w w) * 0)) :=
      hs_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    field_simp [ht_ne]
  have hvec_lim : Tendsto (fun t ↦ (s t / t) • e₀ + w) (𝓝[>] 0) (𝓝 w) := by
    simpa using (hst_div_t.smul_const e₀).add tendsto_const_nhds
  have hzf_lim : Tendsto zf (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).abs.mul hvec_lim.norm))
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    have hspec := (htay_t t ht).choose_spec
    simp only [zf, ht, ↓reduceDIte]
    have hfac : s t • e₀ + t • w = t • ((s t / t) • e₀ + w) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ht.1.ne']
    calc ‖(htay_t t ht).choose‖ ≤ ‖s t • e₀ + t • w‖ := hspec.2.1
      _ = |t| * ‖(s t / t) • e₀ + w‖ := by rw [hfac, norm_smul, Real.norm_eq_abs]
  have hD2_lim : Tendsto (fun t ↦ D2h (zf t) ((s t / t) • e₀ + w) ((s t / t) • e₀ + w))
      (𝓝[>] 0) (𝓝 (D2h 0 w w)) := by
    have hzf_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), zf t ∈ closure Ω := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      simp only [zf, ht, ↓reduceDIte]
      exact (htay_t t ht).choose_spec.1
    have hD2_pt : Tendsto (fun t ↦ D2h (zf t)) (𝓝[>] 0) (𝓝 (D2h 0)) :=
      ((hD2u_c.sub hD2φ_c) 0 (frontier_subset_closure h0_fr)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hzf_lim, hzf_mem⟩)
    have hD2_1 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hD2_pt.prodMk_nhds hvec_lim)
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD2_1.prodMk_nhds hvec_lim)
  have h1_zero : D1h 0 w = 0 := by
    have hlim0 : Tendsto (fun t ↦ (s t / t) * D1h 0 e₀ + D1h 0 w +
        (1 / 2) * t * D2h (zf t) ((s t / t) • e₀ + w) ((s t / t) • e₀ + w))
        (𝓝[>] 0) (𝓝 (0 * D1h 0 e₀ + D1h 0 w + (1 / 2) * 0 * D2h 0 w w)) :=
      ((hst_div_t.mul tendsto_const_nhds).add tendsto_const_nhds).add
        ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul hD2_lim)
    simp only [zero_mul, zero_add, mul_zero, add_zero] at hlim0
    have hev0 : (fun t ↦ (s t / t) * D1h 0 e₀ + D1h 0 w +
        (1 / 2) * t * D2h (zf t) ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      let zt := (htay_t t ht).choose
      have hspec : 0 = D1h 0 (s t • e₀ + t • w) +
          (1 / 2) * D2h zt (s t • e₀ + t • w) (s t • e₀ + t • w) :=
        (htay_t t ht).choose_spec.2.2
      have hzf_eq : zf t = zt := by simp only [zf, ht, ↓reduceDIte, zt]
      simp only [hzf_eq, Pi.zero_apply]
      have hfac : s t • e₀ + t • w = t • ((s t / t) • e₀ + w) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ht.1.ne']
      have hlin : D1h 0 (s t • e₀ + t • w) = s t * D1h 0 e₀ + t * D1h 0 w := by
        simp [map_add, map_smul]
      have hbil : D2h zt (s t • e₀ + t • w) (s t • e₀ + t • w) =
          t ^ 2 * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w) := by
        rw [hfac]
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlin, hbil] at hspec
      have hmul_t : t * ((s t / t) * D1h 0 e₀ + D1h 0 w +
          (1 / 2) * t * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) = 0 := by
        calc t * ((s t / t) * D1h 0 e₀ + D1h 0 w +
              (1 / 2) * t * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w))
            = (t * (s t / t)) * D1h 0 e₀ + t * D1h 0 w +
              (1 / 2) * (t ^ 2 * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) := by ring
          _ = s t * D1h 0 e₀ + t * D1h 0 w +
              (1 / 2) * (t ^ 2 * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) := by
              rw [mul_div_cancel₀ _ ht.1.ne']
          _ = 0 := hspec.symm
      exact (mul_eq_zero.1 hmul_t).resolve_left ht.1.ne'
    exact (tendsto_nhds_unique (tendsto_const_nhds.congr' hev0.symm) hlim0).symm
  have h2_zero : (1 / 2) * fderiv ℝ (fderiv ℝ ρ) 0 w w * D1h 0 e₀ + (1 / 2) * D2h 0 w w = 0 := by
    have hlim2 : Tendsto (fun t ↦ (s t / t ^ 2) * D1h 0 e₀ +
        (1 / 2) * D2h (zf t) ((s t / t) • e₀ + w) ((s t / t) • e₀ + w))
        (𝓝[>] 0) (𝓝 ((1 / 2) * fderiv ℝ (fderiv ℝ ρ) 0 w w * D1h 0 e₀ + (1 / 2) * D2h 0 w w)) :=
      (hs_lim.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hD2_lim)
    have hev2 : (fun t ↦ (s t / t ^ 2) * D1h 0 e₀ +
        (1 / 2) * D2h (zf t) ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      let zt := (htay_t t ht).choose
      have hspec : 0 = D1h 0 (s t • e₀ + t • w) +
          (1 / 2) * D2h zt (s t • e₀ + t • w) (s t • e₀ + t • w) :=
        (htay_t t ht).choose_spec.2.2
      have hzf_eq : zf t = zt := by simp only [zf, ht, ↓reduceDIte, zt]
      simp only [hzf_eq, Pi.zero_apply]
      have hfac : s t • e₀ + t • w = t • ((s t / t) • e₀ + w) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ht.1.ne']
      have hlin : D1h 0 (s t • e₀ + t • w) = s t * D1h 0 e₀ := by
        simp [map_add, map_smul, h1_zero]
      have hbil : D2h zt (s t • e₀ + t • w) (s t • e₀ + t • w) =
          t ^ 2 * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w) := by
        rw [hfac]
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlin, hbil] at hspec
      have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.1.ne'
      have hmul_t2 : t ^ 2 * ((s t / t ^ 2) * D1h 0 e₀ +
          (1 / 2) * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) = 0 := by
        calc t ^ 2 * ((s t / t ^ 2) * D1h 0 e₀ +
              (1 / 2) * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w))
            = (t ^ 2 * (s t / t ^ 2)) * D1h 0 e₀ +
              (1 / 2) * (t ^ 2 * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) := by ring
          _ = s t * D1h 0 e₀ +
              (1 / 2) * (t ^ 2 * D2h zt ((s t / t) • e₀ + w) ((s t / t) • e₀ + w)) := by
              rw [mul_div_cancel₀ _ ht2_ne]
          _ = 0 := hspec.symm
      exact (mul_eq_zero.1 hmul_t2).resolve_left ht2_ne
    exact tendsto_nhds_unique hlim2 (tendsto_const_nhds.congr' hev2.symm)
  have h1_eq : D1u 0 w = D1φ 0 w := by
    have hsub : D1u 0 w - D1φ 0 w = 0 := h1_zero
    linarith
  have h2_eq : D2u 0 w w = D2φ 0 w w - (D1u 0 e₀ - D1φ 0 e₀) * fderiv ℝ (fderiv ℝ ρ) 0 w w := by
    have hD1h_e0 : D1h 0 e₀ = D1u 0 e₀ - D1φ 0 e₀ := rfl
    have hD2h_ww : D2h 0 w w = D2u 0 w w - D2φ 0 w w := rfl
    rw [hD1h_e0, hD2h_ww] at h2_zero
    linarith
  exact ⟨h1_eq, h2_eq⟩

/-- On any uniformly convex `C²` domain with defining function `ρ`, if `u = φ` on `frontier Ω`
then `D1(u - φ)` is parallel to `Dρ` at every boundary point `x₀ ∈ frontier Ω`. -/
theorem boundary_grad_parallel_to_normal {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ : ℝ}
    {D1u D1φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u D2φ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hρ_lo : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hD1φ_c : ContinuousOn D1φ (closure Ω)) (hD1φ_eq : ∀ x ∈ Ω, D1φ x = fderiv ℝ φ x)
    (hD2φ_c : ContinuousOn D2φ (closure Ω)) (hD2φ_eq : ∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x)
    (hbdry : EqOn u φ (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) (ξ : EuclideanSpace ℝ (Fin n)) :
    D1u x₀ ξ - D1φ x₀ ξ =
      ((D1u x₀ (∇ ρ x₀) - D1φ x₀ (∇ ρ x₀)) / ‖∇ ρ x₀‖ ^ 2) * fderiv ℝ ρ x₀ ξ := by
  have hg_ne : ∇ ρ x₀ ≠ 0 := (hfr_ρ x₀ hx₀).2
  have hg_pos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.2 hg_ne
  let ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg_pos),
      inv_mul_cancel₀ hg_pos.ne']
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_unit hn hν_norm
  let T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Q.toHomeomorph.trans (Homeomorph.addLeft x₀)
  have hT_apply : ∀ y, T y = x₀ + Q y := fun _ ↦ rfl
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' Ω
  let W' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' W
  let ρ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖∇ ρ x₀‖⁻¹ * ρ (x₀ + Q y)
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (x₀ + Q y)
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ (x₀ + Q y)
  let compQ1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip
      Q.toContinuousLinearMap
  let compQ2 :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ _ _ _).flip Q.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ _ _ _) compQ1)
  let D1u' := fun y ↦ compQ1 (D1u (x₀ + Q y))
  let D1φ' := fun y ↦ compQ1 (D1φ (x₀ + Q y))
  let D2u' := fun y ↦ compQ2 (D2u (x₀ + Q y))
  let D2φ' := fun y ↦ compQ2 (D2φ (x₀ + Q y))
  have hcl_eq : closure Ω' = T ⁻¹' closure Ω := (T.preimage_closure Ω).symm
  have hfr_eq : frontier Ω' = T ⁻¹' frontier Ω := (T.preimage_frontier Ω).symm
  have hT_cd : ContDiff ℝ 2 (fun y ↦ x₀ + Q y) :=
    contDiff_const.add Q.toContinuousLinearMap.contDiff
  have h0_fr' : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω' := by
    rw [hfr_eq, mem_preimage, hT_apply, map_zero, add_zero]; exact hx₀
  have hΩ'_open : IsOpen Ω' := hΩ_open.preimage T.continuous
  have hW'_open : IsOpen W' := hW_open.preimage T.continuous
  have hΩ'_conv : Convex ℝ Ω' := by
    intro a ha b hb s t hs ht hst
    have hlin : x₀ + Q (s • a + t • b) = s • (x₀ + Q a) + t • (x₀ + Q b) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have hx0 : s • x₀ + t • x₀ = x₀ := by rw [← add_smul, hst, one_smul]
      calc x₀ + (s • Q a + t • Q b) = (s • x₀ + t • x₀) + (s • Q a + t • Q b) := by rw [hx0]
        _ = (s • x₀ + s • Q a) + (t • x₀ + t • Q b) := by abel
    change x₀ + Q (s • a + t • b) ∈ Ω
    rw [hlin]
    exact hΩ_conv ha hb hs ht hst
  have hgrad0' : ∀ v, fderiv ℝ ρ' 0 v = -v ⟨0, hn⟩ := fun v ↦ by
    have hρ_diff : DifferentiableAt ℝ ρ (x₀ + Q 0) :=
      (hρ_cd.contDiffAt (hW_open.mem_nhds (hW_cl (frontier_subset_closure
        (by simpa [map_zero, add_zero] using hx₀))))).differentiableAt two_ne_zero
    have hcomp_diff : DifferentiableAt ℝ (fun z ↦ ρ (x₀ + Q z)) 0 :=
      hρ_diff.comp 0 (Q.toContinuousLinearMap.differentiableAt.const_add x₀)
    have hfd : fderiv ℝ ρ' 0 = ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fun z ↦ ρ (x₀ + Q z)) 0 :=
      fderiv_const_mul hcomp_diff _
    rw [hfd, smul_apply, fderiv_comp_affineIsometry Q hρ_diff, ContinuousLinearMap.comp_apply]
    change ‖∇ ρ x₀‖⁻¹ * fderiv ℝ ρ (x₀ + Q 0) (Q v) = -v ⟨0, hn⟩
    rw [map_zero, add_zero,
      ← InnerProductSpace.toDual_symm_apply (E := EuclideanSpace ℝ (Fin n)), ← gradient]
    have hQ_v : ⟪∇ ρ x₀, Q v⟫_ℝ = -‖∇ ρ x₀‖ * v ⟨0, hn⟩ := by
      have hgrad_eq : ∇ ρ x₀ = -(‖∇ ρ x₀‖ • ν) := by
        dsimp [ν]; rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      calc ⟪∇ ρ x₀, Q v⟫_ℝ = ⟪-(‖∇ ρ x₀‖ • ν), Q v⟫_ℝ := congrArg (fun a ↦ ⟪a, Q v⟫_ℝ) hgrad_eq
        _ = -(‖∇ ρ x₀‖ * ⟪Q (EuclideanSpace.single ⟨0, hn⟩ 1), Q v⟫_ℝ) := by
            rw [← hQ, inner_neg_left, real_inner_smul_left]
        _ = -(‖∇ ρ x₀‖ * ⟪EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), v⟫_ℝ) := by rw [Q.inner_map_map]
        _ = -‖∇ ρ x₀‖ * v ⟨0, hn⟩ := by simp [EuclideanSpace.inner_single_left]
    rw [hQ_v]
    field_simp [hg_pos.ne']
  have hρ'_lo0 : ∀ v, (c_ρ / ‖∇ ρ x₀‖) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ') 0 v v := fun v ↦ by
    have h0_W : x₀ + Q 0 ∈ W := by
      simpa [map_zero, add_zero] using hW_cl (frontier_subset_closure hx₀)
    have hρ_at : ContDiffAt ℝ 2 ρ (x₀ + Q 0) := hρ_cd.contDiffAt (hW_open.mem_nhds h0_W)
    have hcomp_cd : ContDiffAt ℝ 2 (fun z ↦ ρ (x₀ + Q z)) 0 := hρ_at.comp 0 hT_cd.contDiffAt
    have hev : fderiv ℝ ρ' =ᶠ[𝓝 0] fun z ↦ ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fun w ↦ ρ (x₀ + Q w)) z := by
      filter_upwards [hcomp_cd.eventually (by norm_num)] with z hz
      exact fderiv_const_mul (hz.differentiableAt two_ne_zero) _
    have hD1_diff : DifferentiableAt ℝ (fderiv ℝ fun w ↦ ρ (x₀ + Q w)) 0 :=
      (hcomp_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hfd2 : fderiv ℝ (fun z ↦ ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fun w ↦ ρ (x₀ + Q w)) z) 0 =
        ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fderiv ℝ fun w ↦ ρ (x₀ + Q w)) 0 :=
      (hD1_diff.hasFDerivAt.const_smul ‖∇ ρ x₀‖⁻¹).fderiv
    rw [hev.fderiv_eq (𝕜 := ℝ), hfd2,
      smul_apply, smul_apply, smul_eq_mul, fderiv_fderiv_comp_affineIsometry Q hρ_at]
    have hlo := hρ_lo (x₀ + Q 0) h0_W (Q v)
    rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left, Q.norm_map] at hlo
    rw [div_mul_eq_mul_div, div_le_iff₀ hg_pos]
    calc c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) (x₀ + Q 0) (Q v) (Q v) := hlo
      _ = ‖∇ ρ x₀‖⁻¹ * fderiv ℝ (fderiv ℝ ρ) (x₀ + Q 0) (Q v) (Q v) * ‖∇ ρ x₀‖ := by
          field_simp [hg_pos.ne']
  have hD1u'_eq : ∀ y ∈ Ω', D1u' y = fderiv ℝ u' y := fun y hy ↦ by
    have hy' : x₀ + Q y ∈ Ω := hy
    change (D1u (x₀ + Q y)).comp Q.toContinuousLinearMap = fderiv ℝ (fun z ↦ u (x₀ + Q z)) y
    rw [hD1u_eq (x₀ + Q y) hy', fderiv_comp_affineIsometry Q
      ((hu_cd.contDiffAt (hΩ_open.mem_nhds hy')).differentiableAt two_ne_zero)]
  have hD1φ'_eq : ∀ y ∈ Ω', D1φ' y = fderiv ℝ φ' y := fun y hy ↦ by
    have hy' : x₀ + Q y ∈ Ω := hy
    change (D1φ (x₀ + Q y)).comp Q.toContinuousLinearMap = fderiv ℝ (fun z ↦ φ (x₀ + Q z)) y
    rw [hD1φ_eq (x₀ + Q y) hy', fderiv_comp_affineIsometry Q
      ((hφ_cd.contDiffAt (hΩ_open.mem_nhds hy')).differentiableAt two_ne_zero)]
  have hD2u'_eq : ∀ y ∈ Ω', D2u' y = fderiv ℝ (fderiv ℝ u') y := fun y hy ↦ by
    have hy' : x₀ + Q y ∈ Ω := hy
    ext v₁ v₂
    change D2u (x₀ + Q y) (Q v₁) (Q v₂) = fderiv ℝ (fderiv ℝ fun z ↦ u (x₀ + Q z)) y v₁ v₂
    rw [hD2u_eq (x₀ + Q y) hy', fderiv_fderiv_comp_affineIsometry Q
      (hu_cd.contDiffAt (hΩ_open.mem_nhds hy'))]
  have hD2φ'_eq : ∀ y ∈ Ω', D2φ' y = fderiv ℝ (fderiv ℝ φ') y := fun y hy ↦ by
    have hy' : x₀ + Q y ∈ Ω := hy
    ext v₁ v₂
    change D2φ (x₀ + Q y) (Q v₁) (Q v₂) = fderiv ℝ (fderiv ℝ fun z ↦ φ (x₀ + Q z)) y v₁ v₂
    rw [hD2φ_eq (x₀ + Q y) hy', fderiv_fderiv_comp_affineIsometry Q
      (hφ_cd.contDiffAt (hΩ_open.mem_nhds hy'))]
  let w : EuclideanSpace ℝ (Fin n) := ξ - (fderiv ℝ ρ x₀ ξ / ‖∇ ρ x₀‖ ^ 2) • ∇ ρ x₀
  let v : EuclideanSpace ℝ (Fin n) := Q.symm w
  have hv0 : v ⟨0, hn⟩ = 0 := by
    have hinner : ⟪EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), v⟫_ℝ = 0 := by
      rw [← Q.inner_map_map, hQ, LinearIsometryEquiv.apply_symm_apply]
      dsimp [ν, w]
      rw [inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq,
        show ⟪∇ ρ x₀, ξ⟫_ℝ = fderiv ℝ ρ x₀ ξ from by
          rw [gradient, InnerProductSpace.toDual_symm_apply]]
      field_simp [hg_pos.ne']; ring
    simpa [EuclideanSpace.inner_single_left] using hinner
  have htan : D1u' 0 v = D1φ' 0 v := (boundary_tangential_grad_and_hessian hn hΩ'_open hΩ'_conv
    hW'_open (by rw [hcl_eq]; exact preimage_mono hW_cl)
    (contDiffOn_const.mul (hρ_cd.comp hT_cd.contDiffOn (fun _ hy ↦ hy)))
    (div_pos hc_ρ hg_pos)
    (fun y hy ↦ by
      have hy' : x₀ + Q y ∈ W := hy
      change x₀ + Q y ∈ Ω ↔ ‖∇ ρ x₀‖⁻¹ * ρ (x₀ + Q y) < 0
      rw [hΩ_eq (x₀ + Q y) hy', mul_neg_iff]
      have hinv_pos : 0 < ‖∇ ρ x₀‖⁻¹ := inv_pos.2 hg_pos
      exact ⟨fun h ↦ Or.inl ⟨hinv_pos, h⟩, fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ by linarith)⟩)
    (fun y hy ↦ by
      rw [hfr_eq] at hy
      change ‖∇ ρ x₀‖⁻¹ * ρ (T y) = 0
      rw [(hfr_ρ (T y) hy).1, mul_zero])
    h0_fr' hgrad0' hρ'_lo0
    (hu_cont.comp T.continuous.continuousOn (by rw [hcl_eq]; exact fun _ hy ↦ hy))
    (hu_cd.comp hT_cd.contDiffOn (fun _ hy ↦ hy))
    (compQ1.continuous.continuousOn.comp (hD1u_c.comp T.continuous.continuousOn
      (by rw [hcl_eq]; exact fun _ hy ↦ hy)) (fun _ _ ↦ mem_univ _))
    hD1u'_eq
    (compQ2.continuous.continuousOn.comp (hD2u_c.comp T.continuous.continuousOn
      (by rw [hcl_eq]; exact fun _ hy ↦ hy)) (fun _ _ ↦ mem_univ _))
    hD2u'_eq
    (hφ_cont.comp T.continuous.continuousOn (by rw [hcl_eq]; exact fun _ hy ↦ hy))
    (hφ_cd.comp hT_cd.contDiffOn (fun _ hy ↦ hy))
    (compQ1.continuous.continuousOn.comp (hD1φ_c.comp T.continuous.continuousOn
      (by rw [hcl_eq]; exact fun _ hy ↦ hy)) (fun _ _ ↦ mem_univ _))
    hD1φ'_eq
    (compQ2.continuous.continuousOn.comp (hD2φ_c.comp T.continuous.continuousOn
      (by rw [hcl_eq]; exact fun _ hy ↦ hy)) (fun _ _ ↦ mem_univ _))
    hD2φ'_eq
    (fun y hy ↦ by rw [hfr_eq] at hy; exact hbdry hy) hv0).1
  have hD1_w : D1u x₀ w = D1φ x₀ w := by
    change D1u (x₀ + Q 0) (Q v) = D1φ (x₀ + Q 0) (Q v) at htan
    simpa [v, map_zero, add_zero] using htan
  have hξ_eq : ξ = w + (fderiv ℝ ρ x₀ ξ / ‖∇ ρ x₀‖ ^ 2) • ∇ ρ x₀ := by dsimp [w]; abel
  conv_lhs => rw [hξ_eq]
  simp only [map_add, map_smul, smul_eq_mul, hD1_w]
  ring

end RigidNormalization

end TauCeti.PDE

end
