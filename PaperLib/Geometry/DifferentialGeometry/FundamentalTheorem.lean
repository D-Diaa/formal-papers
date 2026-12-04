/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fundamental Theorem of Space Curves (Uniqueness) and Circular Helix Congruence

Building on `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`,
`PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix`, and
`PaperLib.Geometry.DifferentialGeometry.Lancret`, this module establishes the uniqueness part of
the Fundamental Theorem of Space Curves in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$) and
congruence of constant-curvature, constant-torsion unit-speed curves to canonical circular helices:

1. **Right-handed frame alignment in $\mathrm{SO}(3)$**: any two right-handed orthonormal frames
   $(t_1, n_1, b_1)$ and $(t_2, n_2, b_2)$ (`InnerProductGeometry.IsRightHandedFrame3`) are
   related by a unique orientation-preserving linear isometry `ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³` with `det = 1`
   (equivalently lying in `TauCeti.specialOrthogonalGroup ℝ³`). Proper orthogonal maps preserve
   `cross3`, `curveBinormal`, and `frenetTorsion`.
2. **Fundamental Theorem of Space Curves (Uniqueness)**: any two $C^3$ unit-speed space curves on
   an open interval $(a, b)$ (or on $\mathbb{R}$) with the same strictly positive curvature and the
   same torsion differ by a proper Euclidean rigid motion $x \mapsto \rho(x) + c$ ($\det \rho = 1$).
3. **Canonical unit-speed circular helix and congruence**: `InnerProductGeometry.unitSpeedHelix`
   reparametrizes `InnerProductGeometry.circularHelix` by arc length for given $(\kappa, \tau)$;
   `InnerProductGeometry.IsUnitSpeedHelix` characterizes $C^3$ unit-speed helices with curvature
   $\kappa > 0$ and torsion $\tau$, proves that every such curve is properly rigid-motion congruent
   to `unitSpeedHelix κ τ`, proves injectivity and closed range for $\tau \neq 0$, and provides
   domain-authentic positive and negative witnesses.

## Main declarations

- `InnerProductGeometry.IsRightHandedFrame3.toOrthonormalBasis`,
  `InnerProductGeometry.IsRightHandedFrame3.equiv`,
  `InnerProductGeometry.IsRightHandedFrame3.det_equiv_eq_one`,
  `InnerProductGeometry.IsRightHandedFrame3.existsUnique_linearIsometryEquiv_det_one`:
  $\mathrm{SO}(3)$ alignment of right-handed frames.
- `InnerProductGeometry.cross3_linearIsometryEquiv_of_det_one`,
  `InnerProductGeometry.curveBinormal_rigidMotion_of_det_one`,
  `InnerProductGeometry.frenetTorsion_rigidMotion_of_det_one`:
  proper rigid-motion invariance of `cross3`, `curveBinormal`, and `frenetTorsion`.
- `InnerProductGeometry.existsUnique_rigidMotion_of_frenet_eqOn_Ioo`,
  `InnerProductGeometry.exists_rigidMotion_of_frenet_eq`:
  uniqueness part of the Fundamental Theorem of Space Curves.
- `InnerProductGeometry.unitSpeedHelix`, `InnerProductGeometry.IsUnitSpeedHelix`,
  `InnerProductGeometry.isUnitSpeedHelix_unitSpeedHelix`,
  `InnerProductGeometry.IsUnitSpeedHelix.exists_rigidMotion_eq_unitSpeedHelix`,
  `InnerProductGeometry.IsUnitSpeedHelix.injective`,
  `InnerProductGeometry.IsUnitSpeedHelix.isClosed_range`:
  canonical unit-speed circular helix and rigid-motion congruence.
-/

public section

open Filter Matrix Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

namespace InnerProductGeometry

section FundamentalTheoremCurves

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivAt_zero_on_Ioo_ft {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private lemma det_stdBasis_eq_tripleProduct3 (u v w : ℝ³) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] = tripleProduct3 u v w := by
  rw [← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
    ← tripleProduct3_eq_volumeForm]

namespace IsRightHandedFrame3

/-- The orthonormal basis of `EuclideanSpace ℝ (Fin 3)` formed by a right-handed frame
`(t, n, b)`. -/
noncomputable def toOrthonormalBasis {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    OrthonormalBasis (Fin 3) ℝ ℝ³ :=
  (basisOfOrthonormalOfCardEqFinrank hf.orthonormal (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hf.orthonormal)

/-- Coordinate vector of `IsRightHandedFrame3.toOrthonormalBasis` at `0`. -/
@[simp, grind =]
theorem toOrthonormalBasis_zero {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    hf.toOrthonormalBasis 0 = t := by
  simp [toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Coordinate vector of `IsRightHandedFrame3.toOrthonormalBasis` at `1`. -/
@[simp, grind =]
theorem toOrthonormalBasis_one {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    hf.toOrthonormalBasis 1 = n := by
  simp [toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Coordinate vector of `IsRightHandedFrame3.toOrthonormalBasis` at `2`. -/
@[simp, grind =]
theorem toOrthonormalBasis_two {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    hf.toOrthonormalBasis 2 = b := by
  simp [toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Evaluation of `IsRightHandedFrame3.toOrthonormalBasis` at any `i : Fin 3`. -/
theorem toOrthonormalBasis_apply {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) (i : Fin 3) :
    hf.toOrthonormalBasis i = ![t, n, b] i := by
  fin_cases i <;> simp

/-- The unique linear isometry equivalence `ℝ³ ≃ₗᵢ[ℝ] ℝ³` mapping a right-handed frame
`(t₁, n₁, b₁)` to `(t₂, n₂, b₂)`. -/
noncomputable def equiv {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  hf₁.toOrthonormalBasis.equiv hf₂.toOrthonormalBasis (Equiv.refl (Fin 3))

/-- `IsRightHandedFrame3.equiv` sends `t₁` to `t₂`. -/
@[simp, grind =]
theorem equiv_apply_t {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    hf₁.equiv hf₂ t₁ = t₂ := by
  simpa [equiv] using hf₁.toOrthonormalBasis.equiv_apply_basis hf₂.toOrthonormalBasis
    (Equiv.refl (Fin 3)) 0

/-- `IsRightHandedFrame3.equiv` sends `n₁` to `n₂`. -/
@[simp, grind =]
theorem equiv_apply_n {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    hf₁.equiv hf₂ n₁ = n₂ := by
  simpa [equiv] using hf₁.toOrthonormalBasis.equiv_apply_basis hf₂.toOrthonormalBasis
    (Equiv.refl (Fin 3)) 1

/-- `IsRightHandedFrame3.equiv` sends `b₁` to `b₂`. -/
@[simp, grind =]
theorem equiv_apply_b {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    hf₁.equiv hf₂ b₁ = b₂ := by
  simpa [equiv] using hf₁.toOrthonormalBasis.equiv_apply_basis hf₂.toOrthonormalBasis
    (Equiv.refl (Fin 3)) 2

private lemma stdBasis_det_toOrthonormalBasis {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i : Fin 3 ↦ hf.toOrthonormalBasis i) =
      1 := by
  have hfun : (fun i : Fin 3 ↦ hf.toOrthonormalBasis i) = ![t, n, b] :=
    funext hf.toOrthonormalBasis_apply
  rw [hfun, det_stdBasis_eq_tripleProduct3, hf.tripleProduct3_eq_one]

/-- The frame-aligning linear isometry `IsRightHandedFrame3.equiv hf₁ hf₂` has determinant `1`. -/
@[simp, grind =]
theorem det_equiv_eq_one {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    (hf₁.equiv hf₂).toLinearMap.det = 1 := by
  let e₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h1 := stdBasis_det_toOrthonormalBasis hf₁
  have h2 := stdBasis_det_toOrthonormalBasis hf₂
  have hcomp :
      e₀.det ((hf₁.equiv hf₂).toLinearMap ∘ fun i : Fin 3 ↦ hf₁.toOrthonormalBasis i) =
        (hf₁.equiv hf₂).toLinearMap.det *
          e₀.det (fun i : Fin 3 ↦ hf₁.toOrthonormalBasis i) :=
    e₀.det_comp (hf₁.equiv hf₂).toLinearMap (fun i ↦ hf₁.toOrthonormalBasis i)
  have heq :
      ((hf₁.equiv hf₂).toLinearMap ∘ fun i : Fin 3 ↦ hf₁.toOrthonormalBasis i) =
        (fun i : Fin 3 ↦ hf₂.toOrthonormalBasis i) := by
    ext i
    fin_cases i
    · change ((hf₁.equiv hf₂) (hf₁.toOrthonormalBasis 0)).ofLp _ = _
      simp
    · change ((hf₁.equiv hf₂) (hf₁.toOrthonormalBasis 1)).ofLp _ = _
      simp
    · change ((hf₁.equiv hf₂) (hf₁.toOrthonormalBasis 2)).ofLp _ = _
      simp
  rw [heq, h2, h1, mul_one] at hcomp
  exact hcomp.symm

/-- Viewed as a unitary operator, `IsRightHandedFrame3.equiv hf₁ hf₂` belongs to
`TauCeti.specialOrthogonalGroup ℝ³`. -/
theorem unitary_equiv_mem_specialOrthogonalGroup {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    Unitary.linearIsometryEquiv.symm (hf₁.equiv hf₂) ∈ TauCeti.specialOrthogonalGroup ℝ³ := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff, ContinuousLinearMap.det]
  exact hf₁.det_equiv_eq_one hf₂

/-- Existence and uniqueness of an orientation-preserving linear isometry of $\mathbb{R}^3$
carrying one right-handed orthonormal frame `(t₁, n₁, b₁)` to another `(t₂, n₂, b₂)`. -/
theorem existsUnique_linearIsometryEquiv_det_one {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    ∃! ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      ρ.toLinearMap.det = 1 ∧ ρ t₁ = t₂ ∧ ρ n₁ = n₂ ∧ ρ b₁ = b₂ := by
  refine ⟨hf₁.equiv hf₂, ⟨hf₁.det_equiv_eq_one hf₂, hf₁.equiv_apply_t hf₂,
    hf₁.equiv_apply_n hf₂, hf₁.equiv_apply_b hf₂⟩, ?_⟩
  rintro ρ ⟨_, hρt, hρn, hρb⟩
  have hlin : ρ.toLinearMap = (hf₁.equiv hf₂).toLinearMap :=
    hf₁.toOrthonormalBasis.toBasis.ext fun i ↦ by
      fin_cases i <;> simp [hρt, hρn, hρb]
  exact LinearIsometryEquiv.ext fun x ↦ LinearMap.congr_fun hlin x

end IsRightHandedFrame3

/-- Any proper orthogonal linear isometry $\rho : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$
($\det \rho = 1$) preserves the Euclidean cross product:
$\rho(u) \times \rho(v) = \rho(u \times v)$. -/
theorem cross3_linearIsometryEquiv_of_det_one {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hdet : ρ.toLinearMap.det = 1) (u v : ℝ³) :
    cross3 (ρ u) (ρ v) = ρ (cross3 u v) := by
  let e₀ : Module.Basis (Fin 3) ℝ ℝ³ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hinner : ∀ y : ℝ³, ⟪y, cross3 (ρ u) (ρ v) - ρ (cross3 u v)⟫ = 0 := fun y ↦ by
    obtain ⟨x, rfl⟩ := ρ.surjective y
    have htri : tripleProduct3 (ρ x) (ρ u) (ρ v) = tripleProduct3 x u v := by
      rw [← det_stdBasis_eq_tripleProduct3, ← det_stdBasis_eq_tripleProduct3]
      have hmap : e₀.det (ρ.toLinearMap ∘ ![x, u, v]) = ρ.toLinearMap.det * e₀.det ![x, u, v] :=
        e₀.det_comp ρ.toLinearMap ![x, u, v]
      have hvec : (ρ.toLinearMap ∘ ![x, u, v]) = ![ρ x, ρ u, ρ v] := by
        ext i; fin_cases i <;> rfl
      change e₀.det ![ρ x, ρ u, ρ v] = e₀.det ![x, u, v]
      rw [← hvec, hmap, hdet, one_mul]
    rw [inner_sub_right, ← tripleProduct3_def, htri, tripleProduct3_def,
      ← ρ.inner_map_map x (cross3 u v), sub_self]
  have hzero := hinner (cross3 (ρ u) (ρ v) - ρ (cross3 u v))
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero
  exact hzero

private lemma deriv_rigidMotion_ft {f : ℝ → ℝ³} {s : ℝ} (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun r ↦ ρ (f r) + c) s = ρ (deriv f s) :=
  ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).add_const c).deriv

/-- Proper Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$) map the binormal
$B_\gamma(t)$ to $\rho(B_\gamma(t))$ whenever $\gamma$ is $C^2$ at $t$. -/
theorem curveBinormal_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ} {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hdet : ρ.toLinearMap.det = 1) (c : ℝ³) (hγ : ContDiffAt ℝ 2 γ t) :
    curveBinormal (fun s ↦ ρ (γ s) + c) t = ρ (curveBinormal γ t) := by
  have hT := curveTangent_rigidMotion ρ.toLinearIsometry c (hγ.differentiableAt (by norm_num))
  have hN := principalNormal_rigidMotion ρ.toLinearIsometry c hγ
  change curveTangent (fun s ↦ ρ (γ s) + c) t = ρ (curveTangent γ t) at hT
  change principalNormal (fun s ↦ ρ (γ s) + c) t = ρ (principalNormal γ t) at hN
  rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, hT, hN,
    cross3_linearIsometryEquiv_of_det_one hdet]

/-- Proper Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$) preserve the Frenet
torsion $\tau_\gamma(t)$ whenever $\gamma$ is $C^3$ at $t$ with $\gamma'(t) \neq 0$ and
$(\gamma''(t))^\perp \neq 0$. -/
theorem frenetTorsion_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ} {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hdet : ρ.toLinearMap.det = 1) (c : ℝ³) (hγ : ContDiffAt ℝ 3 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetTorsion (fun s ↦ ρ (γ s) + c) t = frenetTorsion γ t := by
  have hBdiff : DifferentiableAt ℝ (curveBinormal γ) t :=
    (hasDerivAt_curveBinormal hγ hreg hacc).differentiableAt
  have hev : curveBinormal (fun s ↦ ρ (γ s) + c) =ᶠ[nhds t] fun s ↦ ρ (curveBinormal γ s) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact curveBinormal_rigidMotion_of_det_one hdet c (hs.of_le (by norm_num))
  have hBderiv : deriv (curveBinormal (fun s ↦ ρ (γ s) + c)) t = ρ (deriv (curveBinormal γ) t) := by
    rw [hev.deriv_eq]
    exact (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hBdiff.hasDerivAt).deriv
  have hN := principalNormal_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
  change principalNormal (fun s ↦ ρ (γ s) + c) t = ρ (principalNormal γ t) at hN
  rw [frenetTorsion_def, frenetTorsion_def,
    deriv_rigidMotion_ft ρ c (hγ.differentiableAt (by norm_num)),
    hBderiv, hN, ρ.norm_map, ρ.inner_map_map]

/-- **Uniqueness of Frenet–Serret frame solutions on an open interval**: if two moving triples
$(T_1, N_1, B_1)$ and $(T_2, N_2, B_2)$ satisfy the same Frenet–Serret differential system on
$(a, b)$ and agree at a point $s_0 \in (a, b)$, then they agree everywhere on $(a, b)$. -/
theorem frenet_frame_ode_eqOn_Ioo {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {T₁ N₁ B₁ T₂ N₂ B₂ : ℝ → ℝ³} {v κ τ : ℝ → ℝ}
    (hT₁ : ∀ s ∈ Ioo a b, HasDerivAt T₁ ((v s * κ s) • N₁ s) s)
    (hN₁ : ∀ s ∈ Ioo a b, HasDerivAt N₁ (-(v s * κ s) • T₁ s + (v s * τ s) • B₁ s) s)
    (hB₁ : ∀ s ∈ Ioo a b, HasDerivAt B₁ (-(v s * τ s) • N₁ s) s)
    (hT₂ : ∀ s ∈ Ioo a b, HasDerivAt T₂ ((v s * κ s) • N₂ s) s)
    (hN₂ : ∀ s ∈ Ioo a b, HasDerivAt N₂ (-(v s * κ s) • T₂ s + (v s * τ s) • B₂ s) s)
    (hB₂ : ∀ s ∈ Ioo a b, HasDerivAt B₂ (-(v s * τ s) • N₂ s) s)
    (hT0 : T₁ s₀ = T₂ s₀) (hN0 : N₁ s₀ = N₂ s₀) (hB0 : B₁ s₀ = B₂ s₀) :
    ∀ s ∈ Ioo a b, T₁ s = T₂ s ∧ N₁ s = N₂ s ∧ B₁ s = B₂ s := by
  let E : ℝ → ℝ := fun s ↦
    ⟪T₁ s - T₂ s, T₁ s - T₂ s⟫ + ⟪N₁ s - N₂ s, N₁ s - N₂ s⟫ + ⟪B₁ s - B₂ s, B₁ s - B₂ s⟫
  have hE_deriv : ∀ s ∈ Ioo a b, HasDerivAt E 0 s := fun s hs ↦ by
    have hdT_sub := (hT₁ s hs).sub (hT₂ s hs)
    have hdN_sub := (hN₁ s hs).sub (hN₂ s hs)
    have hdB_sub := (hB₁ s hs).sub (hB₂ s hs)
    have hdT := hdT_sub.inner ℝ hdT_sub
    have hdN := hdN_sub.inner ℝ hdN_sub
    have hdB := hdB_sub.inner ℝ hdB_sub
    refine ((hdT.add hdN).add hdB).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    simp only [← smul_sub, ← sub_add_sub_comm]
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (N₁ s - N₂ s) (T₁ s - T₂ s),
      real_inner_comm (B₁ s - B₂ s) (N₁ s - N₂ s)]
    ring
  intro s hs
  have hEs : E s = E s₀ := eq_of_hasDerivAt_zero_on_Ioo_ft hE_deriv hs hs₀
  have hE0 : E s₀ = 0 := by simp [E, hT0, hN0, hB0]
  rw [hE0] at hEs
  have hE_sq : ‖T₁ s - T₂ s‖ ^ 2 + ‖N₁ s - N₂ s‖ ^ 2 + ‖B₁ s - B₂ s‖ ^ 2 = 0 := by
    simpa [E, real_inner_self_eq_norm_sq] using hEs
  have hTsq : ‖T₁ s - T₂ s‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖T₁ s - T₂ s‖, sq_nonneg ‖N₁ s - N₂ s‖,
      sq_nonneg ‖B₁ s - B₂ s‖]
  have hNsq : ‖N₁ s - N₂ s‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖T₁ s - T₂ s‖, sq_nonneg ‖N₁ s - N₂ s‖,
      sq_nonneg ‖B₁ s - B₂ s‖]
  have hBsq : ‖B₁ s - B₂ s‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖T₁ s - T₂ s‖, sq_nonneg ‖N₁ s - N₂ s‖,
      sq_nonneg ‖B₁ s - B₂ s‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hTsq)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hNsq)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hBsq))⟩

private lemma unitSpeed_frenet_ode_on_Ioo {a b : ℝ} {α : ℝ → ℝ³}
    (hα : ContDiffOn ℝ 3 α (Ioo a b)) (hs : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hκpos : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    (∀ s ∈ Ioo a b,
      HasDerivAt (curveTangent α) (frenetCurvature α s • principalNormal α s) s) ∧
    (∀ s ∈ Ioo a b, HasDerivAt (principalNormal α)
      (-frenetCurvature α s • curveTangent α s + frenetTorsion α s • curveBinormal α s) s) ∧
    (∀ s ∈ Ioo a b, HasDerivAt (curveBinormal α)
      (-frenetTorsion α s • principalNormal α s) s) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  refine ⟨fun s hu ↦ ?_, fun s hu ↦ ?_, fun s hu ↦ ?_⟩
  · have hcd : ContDiffAt ℝ 2 α s := (hα.contDiffAt (hopen.mem_nhds hu)).of_le (by norm_num)
    have hreg := (frenetCurvature_pos_iff.mp (hκpos s hu)).1
    simpa [hs s hu] using hasDerivAt_curveTangent hcd hreg
  · have hcd := hα.contDiffAt (hopen.mem_nhds hu)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκpos s hu)
    simpa [hs s hu] using hasDerivAt_principalNormal hcd hreg hacc
  · have hcd := hα.contDiffAt (hopen.mem_nhds hu)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκpos s hu)
    simpa [hs s hu] using hasDerivAt_curveBinormal hcd hreg hacc

private lemma rigidMotion_frenet_invariants_on_Ioo {a b : ℝ} {α : ℝ → ℝ³}
    (hα : ContDiffOn ℝ 3 α (Ioo a b)) (hs : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hκpos : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hdet : ρ.toLinearMap.det = 1) (c : ℝ³) :
    let α' : ℝ → ℝ³ := fun s ↦ ρ (α s) + c
    ContDiffOn ℝ 3 α' (Ioo a b) ∧
    (∀ s ∈ Ioo a b, ‖deriv α' s‖ = 1) ∧
    (∀ s ∈ Ioo a b, frenetCurvature α' s = frenetCurvature α s) ∧
    (∀ s ∈ Ioo a b, frenetTorsion α' s = frenetTorsion α s) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  refine ⟨(ρ.toContinuousLinearMap.contDiff.comp_contDiffOn hα).add contDiffOn_const, ?_, ?_, ?_⟩
  · intro s hu
    have hcd := hα.contDiffAt (hopen.mem_nhds hu)
    rw [deriv_rigidMotion_ft ρ c (hcd.differentiableAt (by norm_num)), ρ.norm_map, hs s hu]
  · intro s hu
    have hcd : ContDiffAt ℝ 2 α s := (hα.contDiffAt (hopen.mem_nhds hu)).of_le (by norm_num)
    exact frenetCurvature_rigidMotion ρ.toLinearIsometry c hcd
  · intro s hu
    have hcd := hα.contDiffAt (hopen.mem_nhds hu)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκpos s hu)
    exact frenetTorsion_rigidMotion_of_det_one hdet c hcd hreg hacc

/-- **Fundamental Theorem of Space Curves (Uniqueness on an open interval)**:
let $\alpha_1, \alpha_2 : \mathbb{R} \to \mathbb{R}^3$ be $C^3$ unit-speed curves on an open
interval $(a, b)$ containing $s_0$ having the same strictly positive curvature and the same torsion
on $(a, b)$. Then there exist a unique proper orthogonal linear isometry
$\rho : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$ ($\det \rho = 1$) and a unique translation
vector $c \in \mathbb{R}^3$ such that $\alpha_2(s) = \rho(\alpha_1(s)) + c$ for all $s \in (a, b)$.
-/
theorem existsUnique_rigidMotion_of_frenet_eqOn_Ioo {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {α₁ α₂ : ℝ → ℝ³} (hα₁ : ContDiffOn ℝ 3 α₁ (Ioo a b)) (hα₂ : ContDiffOn ℝ 3 α₂ (Ioo a b))
    (hs₁ : ∀ s ∈ Ioo a b, ‖deriv α₁ s‖ = 1) (hs₂ : ∀ s ∈ Ioo a b, ‖deriv α₂ s‖ = 1)
    (hκpos : ∀ s ∈ Ioo a b, 0 < frenetCurvature α₁ s)
    (hκeq : ∀ s ∈ Ioo a b, frenetCurvature α₁ s = frenetCurvature α₂ s)
    (hτeq : ∀ s ∈ Ioo a b, frenetTorsion α₁ s = frenetTorsion α₂ s) :
    ∃! p : (ℝ³ ≃ₗᵢ[ℝ] ℝ³) × ℝ³,
      p.1.toLinearMap.det = 1 ∧ ∀ s ∈ Ioo a b, α₂ s = p.1 (α₁ s) + p.2 := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hf_frame₁ : ∀ s ∈ Ioo a b,
      IsRightHandedFrame3 (curveTangent α₁ s) (principalNormal α₁ s) (curveBinormal α₁ s) :=
    fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκpos s hs)
      exact isRightHandedFrame3_frenetFrame hreg hacc
  have hf_frame₂ : ∀ s ∈ Ioo a b,
      IsRightHandedFrame3 (curveTangent α₂ s) (principalNormal α₂ s) (curveBinormal α₂ s) :=
    fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp ((hκeq s hs) ▸ hκpos s hs)
      exact isRightHandedFrame3_frenetFrame hreg hacc
  let ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := (hf_frame₁ s₀ hs₀).equiv (hf_frame₂ s₀ hs₀)
  let c : ℝ³ := α₂ s₀ - ρ (α₁ s₀)
  have hdet : ρ.toLinearMap.det = 1 := (hf_frame₁ s₀ hs₀).det_equiv_eq_one (hf_frame₂ s₀ hs₀)
  let α₁' : ℝ → ℝ³ := fun s ↦ ρ (α₁ s) + c
  obtain ⟨hα₁', hspd₁', hκ₁', hτ₁'⟩ :=
    rigidMotion_frenet_invariants_on_Ioo hα₁ hs₁ hκpos hdet c
  have hκpos₁' : ∀ s ∈ Ioo a b, 0 < frenetCurvature α₁' s := fun s hs ↦
    (hκ₁' s hs).symm ▸ hκpos s hs
  have hκpos₂ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α₂ s := fun s hs ↦
    (hκeq s hs) ▸ hκpos s hs
  obtain ⟨hT₁', hN₁', hB₁'⟩ := unitSpeed_frenet_ode_on_Ioo hα₁' hspd₁' hκpos₁'
  obtain ⟨hT₂, hN₂, hB₂⟩ := unitSpeed_frenet_ode_on_Ioo hα₂ hs₂ hκpos₂
  have hT_eq : ∀ s ∈ Ioo a b, curveTangent α₁' s = curveTangent α₂ s := fun s hs ↦ by
    have hode := frenet_frame_ode_eqOn_Ioo hs₀
      (T₁ := curveTangent α₁') (N₁ := principalNormal α₁') (B₁ := curveBinormal α₁')
      (T₂ := curveTangent α₂) (N₂ := principalNormal α₂) (B₂ := curveBinormal α₂)
      (v := fun _ ↦ 1) (κ := frenetCurvature α₂) (τ := frenetTorsion α₂)
      (fun u hu ↦ by simpa [hκ₁' u hu, hκeq u hu] using hT₁' u hu)
      (fun u hu ↦ by simpa [hκ₁' u hu, hτ₁' u hu, hκeq u hu, hτeq u hu] using hN₁' u hu)
      (fun u hu ↦ by simpa [hτ₁' u hu, hτeq u hu] using hB₁' u hu)
      (fun u hu ↦ by simpa using hT₂ u hu)
      (fun u hu ↦ by simpa using hN₂ u hu)
      (fun u hu ↦ by simpa using hB₂ u hu)
      (by
        have hT := curveTangent_rigidMotion ρ.toLinearIsometry c
          ((hα₁.contDiffAt (hopen.mem_nhds hs₀)).differentiableAt (by norm_num))
        change curveTangent α₁' s₀ = ρ (curveTangent α₁ s₀) at hT
        rw [hT]
        exact (hf_frame₁ s₀ hs₀).equiv_apply_t (hf_frame₂ s₀ hs₀))
      (by
        have hN := principalNormal_rigidMotion ρ.toLinearIsometry c
          ((hα₁.contDiffAt (hopen.mem_nhds hs₀)).of_le (by norm_num))
        change principalNormal α₁' s₀ = ρ (principalNormal α₁ s₀) at hN
        rw [hN]
        exact (hf_frame₁ s₀ hs₀).equiv_apply_n (hf_frame₂ s₀ hs₀))
      (by
        rw [curveBinormal_rigidMotion_of_det_one hdet c
          ((hα₁.contDiffAt (hopen.mem_nhds hs₀)).of_le (by norm_num))]
        exact (hf_frame₁ s₀ hs₀).equiv_apply_b (hf_frame₂ s₀ hs₀))
    exact (hode s hs).1
  have hd_eq : ∀ s ∈ Ioo a b, deriv α₁' s = deriv α₂ s := fun s hs ↦ by
    have hcd₁ := hα₁.contDiffAt (hopen.mem_nhds hs)
    have hspd₁' : ‖deriv α₁' s‖ = 1 := by
      rw [deriv_rigidMotion_ft ρ c (hcd₁.differentiableAt (by norm_num)), ρ.norm_map, hs₁ s hs]
    have hTs := hT_eq s hs
    rw [curveTangent_def, curveTangent_def, hspd₁', hs₂ s hs, inv_one, one_smul, one_smul] at hTs
    exact hTs
  have hdiff_has : ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ α₂ u - α₁' u) 0 s := fun s hs ↦ by
    have h2 := ((hα₂.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have h1 := ((hα₁'.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have hsub := h2.sub h1
    change HasDerivAt (fun u ↦ α₂ u - α₁' u) (deriv α₂ s - deriv α₁' s) s at hsub
    simpa [hd_eq s hs] using hsub
  have hcongr : ∀ s ∈ Ioo a b, α₂ s = ρ (α₁ s) + c := fun s hs ↦ by
    have h0 := eq_of_hasDerivAt_zero_on_Ioo_ft hdiff_has hs hs₀
    have hs₀_val : α₂ s₀ - α₁' s₀ = 0 := by simp [α₁', c]
    rw [hs₀_val, sub_eq_zero] at h0
    exact h0
  refine ⟨(ρ, c), ⟨hdet, hcongr⟩, ?_⟩
  rintro ⟨ρ', c'⟩ ⟨hdet', heq'⟩
  have hev : (fun s ↦ ρ' (α₁ s) + c') =ᶠ[nhds s₀] α₂ :=
    Filter.eventually_of_mem (hopen.mem_nhds hs₀) fun s hs ↦ (heq' s hs).symm
  have hα₁_at : ContDiffAt ℝ 3 α₁ s₀ := hα₁.contDiffAt (hopen.mem_nhds hs₀)
  have hTρ' : ρ' (curveTangent α₁ s₀) = curveTangent α₂ s₀ := by
    have h1 : curveTangent (fun s ↦ ρ' (α₁ s) + c') s₀ = ρ' (curveTangent α₁ s₀) := by
      simpa using curveTangent_rigidMotion ρ'.toLinearIsometry c'
        (hα₁_at.differentiableAt (by norm_num))
    have h2 : curveTangent (fun s ↦ ρ' (α₁ s) + c') s₀ = curveTangent α₂ s₀ := by
      simp only [curveTangent_def, hev.deriv_eq]
    exact h1.symm.trans h2
  have hNρ' : ρ' (principalNormal α₁ s₀) = principalNormal α₂ s₀ := by
    have h1 : principalNormal (fun s ↦ ρ' (α₁ s) + c') s₀ = ρ' (principalNormal α₁ s₀) := by
      simpa using principalNormal_rigidMotion ρ'.toLinearIsometry c'
        (hα₁_at.of_le (by norm_num))
    have h2 : principalNormal (fun s ↦ ρ' (α₁ s) + c') s₀ = principalNormal α₂ s₀ := by
      have hev_d : deriv (fun s ↦ ρ' (α₁ s) + c') =ᶠ[nhds s₀] deriv α₂ := hev.deriv
      simp only [principalNormal_def, curveNormalAccel_def, hev.deriv_eq, hev_d.deriv_eq]
    exact h1.symm.trans h2
  have hBρ' : ρ' (curveBinormal α₁ s₀) = curveBinormal α₂ s₀ := by
    rw [curveBinormal_eq_cross3, ← cross3_linearIsometryEquiv_of_det_one hdet',
      hTρ', hNρ', ← curveBinormal_eq_cross3]
  have hρ_uniq := (hf_frame₁ s₀ hs₀).existsUnique_linearIsometryEquiv_det_one (hf_frame₂ s₀ hs₀)
  have hρ_eq : ρ' = ρ :=
    hρ_uniq.unique ⟨hdet', hTρ', hNρ', hBρ'⟩
      ⟨hdet, (hf_frame₁ s₀ hs₀).equiv_apply_t (hf_frame₂ s₀ hs₀),
        (hf_frame₁ s₀ hs₀).equiv_apply_n (hf_frame₂ s₀ hs₀),
        (hf_frame₁ s₀ hs₀).equiv_apply_b (hf_frame₂ s₀ hs₀)⟩
  have hc_eq : c' = c := by
    have hpt := heq' s₀ hs₀
    rw [hρ_eq] at hpt
    dsimp only [c]
    rw [hpt, add_sub_cancel_left]
  exact Prod.ext hρ_eq hc_eq

/-- **Fundamental Theorem of Space Curves (Uniqueness on $\mathbb{R}$)**:
if two globally $C^3$ unit-speed space curves $\alpha_1, \alpha_2 : \mathbb{R} \to \mathbb{R}^3$
satisfy $\kappa_{\alpha_1}(s) = \kappa_{\alpha_2}(s) > 0$ and
$\tau_{\alpha_1}(s) = \tau_{\alpha_2}(s)$ for all $s \in \mathbb{R}$, then there exist a unique
proper orthogonal linear isometry $\rho : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$
($\det \rho = 1$) and a unique translation $c \in \mathbb{R}^3$ such that
$\alpha_2(s) = \rho(\alpha_1(s)) + c$ for all $s \in \mathbb{R}$. -/
theorem existsUnique_rigidMotion_of_frenet_eq
    {α₁ α₂ : ℝ → ℝ³} (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 3 α₂)
    (hs₁ : ∀ s : ℝ, ‖deriv α₁ s‖ = 1) (hs₂ : ∀ s : ℝ, ‖deriv α₂ s‖ = 1)
    (hκpos : ∀ s : ℝ, 0 < frenetCurvature α₁ s)
    (hκeq : ∀ s : ℝ, frenetCurvature α₁ s = frenetCurvature α₂ s)
    (hτeq : ∀ s : ℝ, frenetTorsion α₁ s = frenetTorsion α₂ s) :
    ∃! p : (ℝ³ ≃ₗᵢ[ℝ] ℝ³) × ℝ³,
      p.1.toLinearMap.det = 1 ∧ ∀ s : ℝ, α₂ s = p.1 (α₁ s) + p.2 := by
  have h1 := existsUnique_rigidMotion_of_frenet_eqOn_Ioo (a := -1) (b := 1) (s₀ := 0)
    ⟨by norm_num, by norm_num⟩ hα₁.contDiffOn hα₂.contDiffOn
    (fun s _ ↦ hs₁ s) (fun s _ ↦ hs₂ s)
    (fun s _ ↦ hκpos s) (fun s _ ↦ hκeq s) (fun s _ ↦ hτeq s)
  obtain ⟨⟨ρ, c⟩, ⟨hdet, _⟩, huniq⟩ := h1
  refine ⟨(ρ, c), ⟨hdet, fun s ↦ ?_⟩, ?_⟩
  · let R : ℝ := |s| + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hs_mem : s ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩
    obtain ⟨⟨ρR, cR⟩, ⟨hdetR, hcongrR⟩, _⟩ :=
      existsUnique_rigidMotion_of_frenet_eqOn_Ioo (a := -R) (b := R) (s₀ := 0) h0_mem
        hα₁.contDiffOn hα₂.contDiffOn
        (fun u _ ↦ hs₁ u) (fun u _ ↦ hs₂ u)
        (fun u _ ↦ hκpos u) (fun u _ ↦ hκeq u) (fun u _ ↦ hτeq u)
    have hsub : Ioo (-1 : ℝ) 1 ⊆ Ioo (-R) R := fun u hu ↦
      ⟨by linarith [hu.1, abs_nonneg s], by linarith [hu.2, abs_nonneg s]⟩
    have hp_eq : (ρR, cR) = (ρ, c) := huniq (ρR, cR) ⟨hdetR, fun u hu ↦ hcongrR u (hsub hu)⟩
    have hs_eq := hcongrR s hs_mem
    rwa [Prod.ext_iff.mp hp_eq |>.1, Prod.ext_iff.mp hp_eq |>.2] at hs_eq
  · rintro p ⟨hpdet, hpeq⟩
    exact huniq p ⟨hpdet, fun u _ ↦ hpeq u⟩

/-- Existential form of `InnerProductGeometry.existsUnique_rigidMotion_of_frenet_eq`. -/
theorem exists_rigidMotion_of_frenet_eq
    {α₁ α₂ : ℝ → ℝ³} (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 3 α₂)
    (hs₁ : ∀ s : ℝ, ‖deriv α₁ s‖ = 1) (hs₂ : ∀ s : ℝ, ‖deriv α₂ s‖ = 1)
    (hκpos : ∀ s : ℝ, 0 < frenetCurvature α₁ s)
    (hκeq : ∀ s : ℝ, frenetCurvature α₁ s = frenetCurvature α₂ s)
    (hτeq : ∀ s : ℝ, frenetTorsion α₁ s = frenetTorsion α₂ s) :
    ∃ (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
      ρ.toLinearMap.det = 1 ∧ ∀ s : ℝ, α₂ s = ρ (α₁ s) + c := by
  obtain ⟨⟨ρ, c⟩, ⟨hdet, heq⟩, _⟩ :=
    existsUnique_rigidMotion_of_frenet_eq hα₁ hα₂ hs₁ hs₂ hκpos hκeq hτeq
  exact ⟨ρ, c, hdet, heq⟩

/-! ### Positive Linear Reparametrization and Unit-Speed Circular Helices -/

private lemma deriv_comp_mul_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {c t : ℝ} (hf : DifferentiableAt ℝ f (c * t)) :
    deriv (fun s ↦ f (c * s)) t = c • deriv f (c * t) := by
  have h1 : HasDerivAt (fun s ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact (HasFDerivAt.comp_hasDerivAt t hf.hasDerivAt.hasFDerivAt h1).deriv

private lemma deriv_comp_mul_left_fn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {c : ℝ} (hf : Differentiable ℝ f) :
    deriv (fun s ↦ f (c * s)) = fun s ↦ c • deriv f (c * s) :=
  funext fun s ↦ deriv_comp_mul_left (hf (c * s))

private lemma deriv_smul_comp_mul_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {a c t : ℝ} (hg : DifferentiableAt ℝ g (c * t)) :
    deriv (fun s ↦ a • g (c * s)) t = (a * c) • deriv g (c * t) := by
  have h1 : HasDerivAt (fun s ↦ g (c * s)) (c • deriv g (c * t)) t := by
    have hcomp := hg.hasDerivAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).const_mul c)
    convert hcomp using 1
    · rfl
    · simp
  have h2 := h1.const_smul a
  change HasDerivAt (fun s ↦ a • g (c * s)) (a • (c • deriv g (c * t))) t at h2
  rw [h2.deriv, smul_smul]

private lemma deriv2_comp_mul_left {f : ℝ → ℝ³} {c t : ℝ} (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun s ↦ f (c * s))) t = (c ^ 2) • deriv (deriv f) (c * t) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    (ContDiff.deriv' (n := 1) hf).differentiable one_ne_zero
  rw [deriv_comp_mul_left_fn hf1, deriv_smul_comp_mul_left (hf2 (c * t)), pow_two]

private lemma deriv3_comp_mul_left {f : ℝ → ℝ³} {c t : ℝ} (hf : ContDiff ℝ 3 f) :
    deriv (deriv (deriv (fun s ↦ f (c * s)))) t =
      (c ^ 3) • deriv (deriv (deriv f)) (c * t) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    (ContDiff.deriv' (n := 1) (ContDiff.deriv' (n := 2) hf)).differentiable one_ne_zero
  have hfun : deriv (deriv (fun s ↦ f (c * s))) = fun s ↦ (c ^ 2) • deriv (deriv f) (c * s) :=
    funext fun s ↦ deriv2_comp_mul_left hf2
  rw [hfun, deriv_smul_comp_mul_left (hf3 (c * t)), show c ^ 2 * c = c ^ 3 by ring]

/-- Positive constant-speed reparametrization $s \mapsto \gamma(c s)$ ($c > 0$) preserves Frenet
curvature: $\kappa_{\gamma(c \cdot)}(t) = \kappa_\gamma(c t)$. -/
theorem frenetCurvature_comp_mul_left {γ : ℝ → ℝ³} {c t : ℝ}
    (hc : 0 < c) (hγ : ContDiff ℝ 2 γ) :
    frenetCurvature (fun s ↦ γ (c * s)) t = frenetCurvature γ (c * t) := by
  rw [frenetCurvature_eq_norm_crossProduct_div, frenetCurvature_eq_norm_crossProduct_div,
    deriv_comp_mul_left (hγ.differentiable (by norm_num) _),
    deriv2_comp_mul_left hγ,
    ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hc.le, mul_pow]
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc.ne'
  have hpow : c * c ^ 2 = c ^ 3 := by ring
  rw [hpow, mul_div_mul_left _ _ hc3]

/-- Positive constant-speed reparametrization $s \mapsto \gamma(c s)$ ($c > 0$) preserves Frenet
torsion: $\tau_{\gamma(c \cdot)}(t) = \tau_\gamma(c t)$ at regular points with nonzero normal
acceleration. -/
theorem frenetTorsion_comp_mul_left {γ : ℝ → ℝ³} {c t : ℝ}
    (hc : 0 < c) (hγ : ContDiff ℝ 3 γ)
    (hreg : deriv γ (c * t) ≠ 0) (hacc : curveNormalAccel γ (c * t) ≠ 0) :
    frenetTorsion (fun s ↦ γ (c * s)) t = frenetTorsion γ (c * t) := by
  have hγs : ContDiff ℝ 3 (fun s ↦ γ (c * s)) :=
    hγ.comp (contDiff_const.mul contDiff_id)
  have hreg_s : deriv (fun s ↦ γ (c * s)) t ≠ 0 := by
    rw [deriv_comp_mul_left (hγ.differentiable (by norm_num) _)]
    exact smul_ne_zero hc.ne' hreg
  have hκ_pos : 0 < frenetCurvature (fun s ↦ γ (c * s)) t := by
    rw [frenetCurvature_comp_mul_left hc (hγ.of_le (by norm_num))]
    exact frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩
  have hacc_s : curveNormalAccel (fun s ↦ γ (c * s)) t ≠ 0 :=
    (frenetCurvature_pos_iff.mp hκ_pos).2
  rw [frenetTorsion_eq_inner_crossProduct_div hγs.contDiffAt hreg_s hacc_s,
    frenetTorsion_eq_inner_crossProduct_div hγ.contDiffAt hreg hacc,
    deriv_comp_mul_left (hγ.differentiable (by norm_num) _),
    deriv2_comp_mul_left (hγ.of_le (by norm_num)),
    deriv3_comp_mul_left hγ,
    ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul,
    real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow]
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc.ne'
  have hnum : (c * c ^ 2) * (c ^ 3 *
      ⟪toLp 2 (ofLp (deriv γ (c * t)) ⨯₃ ofLp (deriv (deriv γ) (c * t))),
        deriv (deriv (deriv γ)) (c * t)⟫) =
      c ^ 6 * ⟪toLp 2 (ofLp (deriv γ (c * t)) ⨯₃ ofLp (deriv (deriv γ) (c * t))),
        deriv (deriv (deriv γ)) (c * t)⟫ := by ring
  have hden : (c * c ^ 2) ^ 2 *
      ‖toLp 2 (ofLp (deriv γ (c * t)) ⨯₃ ofLp (deriv (deriv γ) (c * t)))‖ ^ 2 =
      c ^ 6 * ‖toLp 2 (ofLp (deriv γ (c * t)) ⨯₃ ofLp (deriv (deriv γ) (c * t)))‖ ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc6]

/-- The canonical unit-speed circular helix of curvature $\kappa$ and torsion $\tau$ in
$\mathbb{R}^3$:
$\gamma_{\kappa, \tau}(s) = (a \cos(s \sqrt{\kappa^2 + \tau^2}),\;
a \sin(s \sqrt{\kappa^2 + \tau^2}),\; b s \sqrt{\kappa^2 + \tau^2})$,
where $a = \kappa / (\kappa^2 + \tau^2)$ and $b = \tau / (\kappa^2 + \tau^2)$. -/
noncomputable def unitSpeedHelix (κ τ s : ℝ) : ℝ³ :=
  circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)) (s * √(κ ^ 2 + τ ^ 2))

/-- Definitional unfolding of `InnerProductGeometry.unitSpeedHelix`. -/
lemma unitSpeedHelix_def (κ τ s : ℝ) :
    unitSpeedHelix κ τ s =
      circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)) (s * √(κ ^ 2 + τ ^ 2)) := by
  rfl

/-- First coordinate of `InnerProductGeometry.unitSpeedHelix`. -/
@[simp, grind =]
lemma unitSpeedHelix_apply_zero (κ τ s : ℝ) :
    (unitSpeedHelix κ τ s).ofLp 0 =
      (κ / (κ ^ 2 + τ ^ 2)) * Real.cos (s * √(κ ^ 2 + τ ^ 2)) := by
  simp [unitSpeedHelix_def]

/-- Second coordinate of `InnerProductGeometry.unitSpeedHelix`. -/
@[simp, grind =]
lemma unitSpeedHelix_apply_one (κ τ s : ℝ) :
    (unitSpeedHelix κ τ s).ofLp 1 =
      (κ / (κ ^ 2 + τ ^ 2)) * Real.sin (s * √(κ ^ 2 + τ ^ 2)) := by
  simp [unitSpeedHelix_def]

/-- Third coordinate of `InnerProductGeometry.unitSpeedHelix`. -/
@[simp, grind =]
lemma unitSpeedHelix_apply_two (κ τ s : ℝ) :
    (unitSpeedHelix κ τ s).ofLp 2 =
      (τ / (κ ^ 2 + τ ^ 2)) * (s * √(κ ^ 2 + τ ^ 2)) := by
  simp [unitSpeedHelix_def]

/-- `InnerProductGeometry.unitSpeedHelix κ τ` is $C^n$ for every $n$. -/
theorem contDiff_unitSpeedHelix (κ τ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (unitSpeedHelix κ τ) := by
  rw [show unitSpeedHelix κ τ =
      fun s ↦ circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)) (√(κ ^ 2 + τ ^ 2) * s)
      from funext fun s ↦ by rw [unitSpeedHelix_def, mul_comm]]
  exact (contDiff_circularHelix _ _).comp (contDiff_const.mul contDiff_id)

/-- Whenever $\kappa^2 + \tau^2 > 0$, `InnerProductGeometry.unitSpeedHelix κ τ` has unit speed at
every $s \in \mathbb{R}$. -/
theorem norm_deriv_unitSpeedHelix {κ τ : ℝ} (hkt : 0 < κ ^ 2 + τ ^ 2) (s : ℝ) :
    ‖deriv (unitSpeedHelix κ τ) s‖ = 1 := by
  have hfun : unitSpeedHelix κ τ =
      fun u ↦ circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)) (√(κ ^ 2 + τ ^ 2) * u) :=
    funext fun u ↦ by rw [unitSpeedHelix_def, mul_comm]
  rw [hfun, deriv_comp_mul_left
    ((contDiff_circularHelix _ _ (n := 1)).differentiable one_ne_zero _),
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm_circ :
      ‖deriv (circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)))
          (√(κ ^ 2 + τ ^ 2) * s)‖ = (√(κ ^ 2 + τ ^ 2))⁻¹ := by
    have ha2b2 : (κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2 = (κ ^ 2 + τ ^ 2)⁻¹ := by
      field_simp [hkt.ne']
    have hsq :
        ‖deriv (circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)))
            (√(κ ^ 2 + τ ^ 2) * s)‖ ^ 2 = ((√(κ ^ 2 + τ ^ 2))⁻¹) ^ 2 := by
      let a := κ / (κ ^ 2 + τ ^ 2)
      let b := τ / (κ ^ 2 + τ ^ 2)
      let t := √(κ ^ 2 + τ ^ 2) * s
      have h0 : HasDerivAt (fun x ↦ a * Real.cos x) (-(a * Real.sin t)) t := by
        simpa [mul_comm] using ((Real.hasDerivAt_cos t).const_mul a).congr_deriv (by ring)
      have h1 : HasDerivAt (fun x ↦ a * Real.sin x) (a * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul a
      have h2 : HasDerivAt (fun x ↦ b * x) b t := by
        simpa using (hasDerivAt_id' t).const_mul b
      have hd_has : HasDerivAt (circularHelix a b)
          (toLp 2 ![-(a * Real.sin t), a * Real.cos t, b]) t := by
        rw [funext (circularHelix_def a b), ← hasDerivWithinAt_univ,
          hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
        intro i
        have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
            ContinuousLinearMap.toSpanSingleton ℝ
              (toLp 2 ![-(a * Real.sin t), a * Real.cos t, b] : ℝ³) =
            ContinuousLinearMap.toSpanSingleton ℝ
              ((![-(a * Real.sin t), a * Real.cos t, b] : Fin 3 → ℝ) i) := by ext; simp
        rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      rw [hd_has.deriv, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      rw [inv_pow, Real.sq_sqrt hkt.le]
      change (-(a * Real.sin t)) ^ 2 + (a * Real.cos t) ^ 2 + b ^ 2 = (κ ^ 2 + τ ^ 2)⁻¹
      linear_combination a ^ 2 * hsc + ha2b2
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hnorm_circ, mul_inv_cancel₀ (Real.sqrt_pos.mpr hkt).ne']

/-- For $\kappa > 0$, `InnerProductGeometry.unitSpeedHelix κ τ` has constant Frenet curvature
$\kappa$ at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem frenetCurvature_unitSpeedHelix {κ : ℝ} (hκ : 0 < κ) (τ s : ℝ) :
    frenetCurvature (unitSpeedHelix κ τ) s = κ := by
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have ha : 0 < κ / (κ ^ 2 + τ ^ 2) := div_pos hκ hkt
  have hfun : unitSpeedHelix κ τ =
      fun u ↦ circularHelix (κ / (κ ^ 2 + τ ^ 2)) (τ / (κ ^ 2 + τ ^ 2)) (√(κ ^ 2 + τ ^ 2) * u) :=
    funext fun u ↦ by rw [unitSpeedHelix_def, mul_comm]
  rw [hfun, frenetCurvature_comp_mul_left (Real.sqrt_pos.mpr hkt) (contDiff_circularHelix _ _),
    frenetCurvature_circularHelix ha]
  field_simp [hkt.ne']

/-- For $\kappa > 0$, `InnerProductGeometry.unitSpeedHelix κ τ` has constant Frenet torsion $\tau$
at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem frenetTorsion_unitSpeedHelix {κ : ℝ} (hκ : 0 < κ) (τ s : ℝ) :
    frenetTorsion (unitSpeedHelix κ τ) s = τ := by
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have ha : 0 < κ / (κ ^ 2 + τ ^ 2) := div_pos hκ hkt
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  have hreg : deriv (circularHelix a b) (√(κ ^ 2 + τ ^ 2) * s) ≠ 0 :=
    deriv_circularHelix_ne_zero ha b _
  have hκ_pos : 0 < frenetCurvature (circularHelix a b) (√(κ ^ 2 + τ ^ 2) * s) := by
    rw [frenetCurvature_circularHelix ha]
    exact div_pos ha (by positivity)
  have hacc : curveNormalAccel (circularHelix a b) (√(κ ^ 2 + τ ^ 2) * s) ≠ 0 :=
    (frenetCurvature_pos_iff.mp hκ_pos).2
  have hfun : unitSpeedHelix κ τ = fun u ↦ circularHelix a b (√(κ ^ 2 + τ ^ 2) * u) :=
    funext fun u ↦ by rw [unitSpeedHelix_def, mul_comm]
  rw [hfun, frenetTorsion_comp_mul_left (Real.sqrt_pos.mpr hkt) (contDiff_circularHelix a b)
    hreg hacc, frenetTorsion_circularHelix ha]
  dsimp [a, b]
  field_simp [hkt.ne']

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a **unit-speed circular helix** of
curvature $\kappa$ and torsion $\tau$ if $\kappa > 0$, $\gamma$ is $C^3$, $\|\gamma'(s)\| = 1$
everywhere, $\kappa_\gamma(s) = \kappa$ everywhere, and $\tau_\gamma(s) = \tau$ everywhere. -/
def IsUnitSpeedHelix (γ : ℝ → ℝ³) (κ τ : ℝ) : Prop :=
  0 < κ ∧ ContDiff ℝ 3 γ ∧ (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
    (∀ s : ℝ, frenetCurvature γ s = κ) ∧ (∀ s : ℝ, frenetTorsion γ s = τ)

/-- Definitional unfolding of `InnerProductGeometry.IsUnitSpeedHelix`. -/
lemma isUnitSpeedHelix_def (γ : ℝ → ℝ³) (κ τ : ℝ) :
    IsUnitSpeedHelix γ κ τ =
      (0 < κ ∧ ContDiff ℝ 3 γ ∧ (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
        (∀ s : ℝ, frenetCurvature γ s = κ) ∧ (∀ s : ℝ, frenetTorsion γ s = τ)) := by
  rfl

/-- Logical equivalence for `InnerProductGeometry.IsUnitSpeedHelix`. -/
@[simp, grind =]
lemma isUnitSpeedHelix_iff {γ : ℝ → ℝ³} {κ τ : ℝ} :
    IsUnitSpeedHelix γ κ τ ↔
      0 < κ ∧ ContDiff ℝ 3 γ ∧ (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
        (∀ s : ℝ, frenetCurvature γ s = κ) ∧ (∀ s : ℝ, frenetTorsion γ s = τ) := by
  rfl

/-- For $\kappa > 0$ and any $\tau \in \mathbb{R}$, `InnerProductGeometry.unitSpeedHelix κ τ` is a
unit-speed circular helix of curvature $\kappa$ and torsion $\tau$. -/
theorem isUnitSpeedHelix_unitSpeedHelix {κ : ℝ} (hκ : 0 < κ) (τ : ℝ) :
    IsUnitSpeedHelix (unitSpeedHelix κ τ) κ τ :=
  ⟨hκ, contDiff_unitSpeedHelix κ τ,
    fun s ↦ norm_deriv_unitSpeedHelix (by positivity) s,
    fun s ↦ frenetCurvature_unitSpeedHelix hκ τ s,
    fun s ↦ frenetTorsion_unitSpeedHelix hκ τ s⟩

/-- **Circular helix congruence**: every $C^3$ unit-speed space curve $\gamma : \mathbb{R} \to
\mathbb{R}^3$ with constant curvature $\kappa > 0$ and constant torsion $\tau$ differs from the
canonical helix `InnerProductGeometry.unitSpeedHelix κ τ` by a proper Euclidean rigid motion
$x \mapsto \rho(x) + c$ ($\det \rho = 1$). -/
theorem IsUnitSpeedHelix.exists_rigidMotion_eq_unitSpeedHelix {γ : ℝ → ℝ³} {κ τ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) :
    ∃ (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
      ρ.toLinearMap.det = 1 ∧ ∀ s : ℝ, γ s = ρ (unitSpeedHelix κ τ s) + c := by
  rcases hγ with ⟨hκ, hcd, hspd, hκeq, hτeq⟩
  have hstd := isUnitSpeedHelix_unitSpeedHelix hκ τ
  exact exists_rigidMotion_of_frenet_eq hstd.2.1 hcd hstd.2.2.1 hspd
    (fun s ↦ by rw [hstd.2.2.2.1 s]; exact hκ)
    (fun s ↦ by rw [hstd.2.2.2.1 s, hκeq s])
    (fun s ↦ by rw [hstd.2.2.2.2 s, hτeq s])

/-- When $\tau \neq 0$, a unit-speed circular helix $\gamma$ is injective on $\mathbb{R}$. -/
theorem IsUnitSpeedHelix.injective {γ : ℝ → ℝ³} {κ τ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : τ ≠ 0) : Function.Injective γ := by
  obtain ⟨ρ, c, _, heq⟩ := hγ.exists_rigidMotion_eq_unitSpeedHelix
  intro s₁ s₂ hsame
  have hstd : unitSpeedHelix κ τ s₁ = unitSpeedHelix κ τ s₂ :=
    ρ.injective (add_right_cancel ((heq s₁).symm.trans (hsame.trans (heq s₂))))
  have h2 := congrArg (fun v : ℝ³ ↦ v.ofLp 2) hstd
  simp only [unitSpeedHelix_apply_two] at h2
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by linarith [sq_pos_of_ne_zero hτ, sq_nonneg κ]
  have hfac : (τ / (κ ^ 2 + τ ^ 2)) * √(κ ^ 2 + τ ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero hτ hkt.ne') (Real.sqrt_pos.mpr hkt).ne'
  have h2' : s₁ * ((τ / (κ ^ 2 + τ ^ 2)) * √(κ ^ 2 + τ ^ 2)) =
      s₂ * ((τ / (κ ^ 2 + τ ^ 2)) * √(κ ^ 2 + τ ^ 2)) := by
    linarith
  exact mul_right_cancel₀ hfac h2'

/-- When $\tau \neq 0$, the image `Set.range γ` of a unit-speed circular helix is closed in
$\mathbb{R}^3$. -/
theorem IsUnitSpeedHelix.isClosed_range {γ : ℝ → ℝ³} {κ τ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : τ ≠ 0) : IsClosed (Set.range γ) := by
  obtain ⟨ρ, c, _, heq⟩ := hγ.exists_rigidMotion_eq_unitSpeedHelix
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  let slope : ℝ := (τ / (κ ^ 2 + τ ^ 2)) * √(κ ^ 2 + τ ^ 2)
  have hslope : slope ≠ 0 := mul_ne_zero (div_ne_zero hτ hkt.ne') (Real.sqrt_pos.mpr hkt).ne'
  let g : ℝ³ → ℝ := fun v ↦ v.ofLp 2 / slope
  have hg_cont : Continuous g :=
    ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))).div_const slope
  have hg_left : ∀ t : ℝ, g (unitSpeedHelix κ τ t) = t := fun t ↦ by
    simp only [g, unitSpeedHelix_apply_two]
    have hmul : τ / (κ ^ 2 + τ ^ 2) * (t * √(κ ^ 2 + τ ^ 2)) = t * slope := by
      dsimp [slope]; ring
    rw [hmul, mul_div_cancel_right₀ t hslope]
  have hstd_closed : IsClosed (Set.range (unitSpeedHelix κ τ)) := by
    have hset : Set.range (unitSpeedHelix κ τ) = {y : ℝ³ | unitSpeedHelix κ τ (g y) = y} := by
      ext y
      exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp [hg_left t], fun hy ↦ ⟨g y, hy⟩⟩
    rw [hset]
    exact isClosed_eq ((contDiff_unitSpeedHelix κ τ (n := 1)).continuous.comp hg_cont) continuous_id
  have hrange : Set.range γ = (fun v ↦ ρ v + c) '' Set.range (unitSpeedHelix κ τ) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs ▸ (heq s).symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, (heq s).trans hs⟩⟩
  rw [hrange]
  let φ : ℝ³ ≃ₜ ℝ³ := ρ.toHomeomorph.trans (Homeomorph.addRight c)
  change IsClosed (φ '' Set.range (unitSpeedHelix κ τ))
  exact φ.isClosed_image.mpr hstd_closed

/-- Positive witness: `unitSpeedHelix 1 1` is a genuine unit-speed helix of curvature `1` and
torsion `1`. -/
theorem exists_isUnitSpeedHelix_pos :
    ∃ γ : ℝ → ℝ³, IsUnitSpeedHelix γ 1 1 :=
  ⟨unitSpeedHelix 1 1, isUnitSpeedHelix_unitSpeedHelix one_pos 1⟩

/-- When $\tau = 0$ and $\kappa > 0$, `InnerProductGeometry.unitSpeedHelix κ 0` is
$2\pi/\kappa$-periodic on $\mathbb{R}$. -/
theorem unitSpeedHelix_zero_periodic {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    unitSpeedHelix κ 0 (s + 2 * Real.pi / κ) = unitSpeedHelix κ 0 s := by
  have hsqrt : √(κ ^ 2 + (0 : ℝ) ^ 2) = κ := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hκ.le]
  have harg : (s + 2 * Real.pi / κ) * √(κ ^ 2 + (0 : ℝ) ^ 2) =
      s * √(κ ^ 2 + (0 : ℝ) ^ 2) + 2 * Real.pi := by
    rw [hsqrt]
    field_simp [hκ.ne']
  ext i
  fin_cases i
  · change (unitSpeedHelix κ 0 (s + 2 * Real.pi / κ)).ofLp 0 = (unitSpeedHelix κ 0 s).ofLp 0
    rw [unitSpeedHelix_apply_zero, unitSpeedHelix_apply_zero, harg, Real.cos_add_two_pi]
  · change (unitSpeedHelix κ 0 (s + 2 * Real.pi / κ)).ofLp 1 = (unitSpeedHelix κ 0 s).ofLp 1
    rw [unitSpeedHelix_apply_one, unitSpeedHelix_apply_one, harg, Real.sin_add_two_pi]
  · change (unitSpeedHelix κ 0 (s + 2 * Real.pi / κ)).ofLp 2 = (unitSpeedHelix κ 0 s).ofLp 2
    simp [unitSpeedHelix_apply_two]

/-- Sharpness witness for $\tau \neq 0$: when $\tau = 0$ and $\kappa > 0$,
`unitSpeedHelix κ 0` is $2\pi/\kappa$-periodic and not injective. -/
theorem not_injective_unitSpeedHelix_zero {κ : ℝ} (hκ : 0 < κ) :
    ¬ Function.Injective (unitSpeedHelix κ 0) := by
  intro hinj
  have hpi : (2 * Real.pi / κ : ℝ) = 0 := by
    have h0 := hinj (by simpa using unitSpeedHelix_zero_periodic hκ 0)
    linarith
  exact (div_pos (mul_pos two_pos Real.pi_pos) hκ).ne' hpi

/-- Negative witness: `twistedCubicCurve` is not a unit-speed circular helix for any
$(\kappa, \tau)$. -/
theorem not_isUnitSpeedHelix_twistedCubicCurve (κ τ : ℝ) :
    ¬ IsUnitSpeedHelix twistedCubicCurve κ τ := by
  intro ⟨_, _, hspd, _⟩
  have h1 := hspd 1
  have hd1 : deriv twistedCubicCurve 1 = toLp 2 ![1, 1, 1] := by
    rw [funext twistedCubicCurve_def]
    have ha : HasDerivAt (fun t : ℝ ↦ (toLp 2 ![t, t ^ 2 / 2, t ^ 3 / 3] : ℝ³))
        (toLp 2 ![1, 1, 1]) 1 := by
      rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
        hasFDerivWithinAt_euclidean]
      intro i
      have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
          ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![1, 1, 1] : ℝ³) =
          ContinuousLinearMap.toSpanSingleton ℝ ((![1, 1, 1] : Fin 3 → ℝ) i) := by ext; simp
      rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
      fin_cases i
      · exact hasDerivAt_id' 1
      · simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
      · simpa using (hasDerivAt_pow 3 (1 : ℝ)).div_const 3
    exact ha.deriv
  rw [hd1] at h1
  have hsq : ‖(toLp 2 ![1, 1, 1] : ℝ³)‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    norm_num
  rw [h1, one_pow] at hsq
  norm_num at hsq

end FundamentalTheoremCurves

end InnerProductGeometry
