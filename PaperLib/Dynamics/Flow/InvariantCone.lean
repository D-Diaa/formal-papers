/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Flow.PoincareSection
public import PaperLib.Geometry.Finsler.LorentzFinsler.EulerHomogeneity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Ray

import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Elementary Invariant Cones and Poincaré Half-Maps for Two-Zone PWL Systems

Foundational mathematical infrastructure for invariant cones of positively $1$-homogeneous
two-zone piecewise linear (PWL) systems on real vector and normed spaces `E`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Open rays and the unit-sphere section bijection**: `Dynamics.rayOf`, `Dynamics.coneRaySet`,
   `Dynamics.rayOf_eq_rayOf_iff` (bridging open rays to Mathlib's canonical `SameRay ℝ`),
   `Dynamics.coneSphereSection`, and the explicit bijection `Dynamics.coneRaySetEquivSphereSection`
   between open rays `R(v)` of a positive cone `C` and its intersection `C ∩ Metric.sphere 0 1`
   with the unit sphere, together with the conic reconstruction
   `C \ {0} = {γ • g | g ∈ C ∩ sphere 0 1, 0 < γ}`.
2. **Two-zone homogeneous PWL systems and Poincaré half-maps**: `Dynamics.pwlNegZone`,
   `Dynamics.pwlPosZone`, the switching hyperplane `Dynamics.poincareSection ℓ 0` (reused from
   `PaperLib.Dynamics.Flow.PoincareSection`), `Dynamics.pwlVectorField`, `Dynamics.pwlEntryNeg`,
   `Dynamics.pwlEntryPos`, `Dynamics.pwlFirstReturnTimeNeg`, `Dynamics.pwlFirstReturnTimePos`,
   `Dynamics.pwlHalfMapNeg`, `Dynamics.pwlHalfMapPos`, `Dynamics.pwlPoincareMap`, positive
   homogeneity of zones, vector field, return times (degree 0), and Poincaré maps (degree 1),
   transversal entry into `Σ⁺`, Euler's radial eigenvector identity, and local hyperplane/normal
   rank deficiency of `fderiv ℝ`.
3. **Elementary ($1$-crossing) invariant cones and harmonic oscillator witness**:
   `Dynamics.IsElementaryInvariantCone`, `Dynamics.IsPwlElementaryInvariantCone`,
   `Dynamics.harmonicOscillatorRot`, and an exact $2\pi$-periodic $1$-crossing invariant cone
   witness on `EuclideanSpace ℝ (Fin 2)` with `μ = 1` and crossing times `π`.

## Main definitions

- `Dynamics.rayOf`, `Dynamics.coneRaySet`, `Dynamics.coneSphereSection`,
  `Dynamics.coneRaySetEquivSphereSection`: open rays, ray set, unit sphere section, and canonical
  ray-to-sphere bijection for positive cones.
- `Dynamics.pwlNegZone`, `Dynamics.pwlPosZone`, `Dynamics.pwlVectorField`,
  `Dynamics.pwlEntryNeg`, `Dynamics.pwlEntryPos`: two-zone PWL zones, vector field, and entry sets.
- `Dynamics.HasPwlFirstReturnNeg`, `Dynamics.HasPwlFirstReturnPos`,
  `Dynamics.pwlFirstReturnTimeNeg`, `Dynamics.pwlFirstReturnTimePos`,
  `Dynamics.pwlHalfMapNeg`, `Dynamics.pwlHalfMapPos`, `Dynamics.pwlPoincareMap`:
  first-return predicates, return times, Poincaré half-maps, and return map.
- `Dynamics.IsElementaryInvariantCone`, `Dynamics.IsPwlElementaryInvariantCone`:
  abstract and two-zone PWL elementary ($1$-crossing) invariant cones.
- `Dynamics.harmonicOscillatorRot`: planar $\pi / 2$ rotation generator on
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `Dynamics.rayOf_eq_rayOf_iff`, `Dynamics.cone_sdiff_zero_eq_smul_sphereSection`:
  characterization of open-ray equality via `SameRay ℝ` and conic sphere reconstruction.
- `Dynamics.pwl_stateSpace_partition`, `Dynamics.isPosCone_poincareSection_zero`,
  `Dynamics.isPosHomogeneousOn_pwlVectorField`, `Dynamics.pwlFirstReturnTimeNeg_pos`,
  `Dynamics.pwlFirstReturnTimePos_pos`, `Dynamics.map_pwlHalfMapNeg_eq_zero`,
  `Dynamics.map_pwlHalfMapPos_eq_zero`, `Dynamics.pwlFirstReturnTimeNeg_smul`,
  `Dynamics.pwlFirstReturnTimePos_smul`, `Dynamics.pwlHalfMapNeg_smul`,
  `Dynamics.pwlHalfMapPos_smul`, `Dynamics.pwlPoincareMap_smul`,
  `Dynamics.pwlHalfMapNeg_mem_pwlEntryPos`, `Dynamics.fderiv_pwlPoincareMap_apply_self`,
  `Dynamics.fderiv_eq_zero_of_const_along`, `Dynamics.map_fderiv_eq_zero_of_range_subset_ker`:
  homogeneity, attainment, transversal entry, and derivative properties of two-zone PWL Poincaré
  maps.
- `Dynamics.IsElementaryInvariantCone.iterate_eq_pow_smul`,
  `Dynamics.harmonicOscillator_poincare_witness`: geometric scaling of iterates and $2$-dimensional
  harmonic oscillator witness.

## References

- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  **7**, Springer-Verlag, New York, 2001, Ch. 3 (§3.4), ISBN 0-387-95116-4,
  doi:10.1007/978-1-4613-0003-8.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983, §1.5,
  ISBN 0-387-90819-6, doi:10.1007/978-1-4612-1140-2.
-/

public section

open PaperLib.LorentzFinsler Metric NormedSpace Real Set

namespace Dynamics

/-! ### 1. Ray Equivalence and Unit-Sphere Section -/

section RayEquivalence

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Open ray `{α • v | 0 < α}` generated by a vector `v : E`. -/
@[expose] def rayOf (v : E) : Set E := {w : E | ∃ α : ℝ, 0 < α ∧ w = α • v}

/-- Definitional equality for `Dynamics.rayOf`. -/
theorem rayOf_def (v : E) : rayOf v = {w : E | ∃ α : ℝ, 0 < α ∧ w = α • v} := rfl

/-- Membership characterization for `Dynamics.rayOf`. -/
@[simp, grind =]
theorem mem_rayOf_iff {v w : E} : w ∈ rayOf v ↔ ∃ α : ℝ, 0 < α ∧ w = α • v := Iff.rfl

/-- Every vector belongs to the open ray it generates. -/
theorem self_mem_rayOf (v : E) : v ∈ rayOf v := ⟨1, one_pos, (one_smul ℝ v).symm⟩

/-- Positive scalar multiples preserve membership in an open ray. -/
theorem smul_mem_rayOf {v w : E} (hw : w ∈ rayOf v) {α : ℝ} (hα : 0 < α) :
    α • w ∈ rayOf v := by
  obtain ⟨β, hβ, rfl⟩ := hw
  exact ⟨α * β, mul_pos hα hβ, smul_smul α β v⟩

/-- Scaling a generator by a strictly positive scalar leaves its open ray unchanged. -/
theorem rayOf_smul {v : E} {β : ℝ} (hβ : 0 < β) : rayOf (β • v) = rayOf v := by
  ext w
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α * β, mul_pos hα hβ, smul_smul α β v⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α / β, div_pos hα hβ, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hβ.ne']

/-- Two nonzero vectors generate the same open ray iff they satisfy Mathlib's `SameRay ℝ`. -/
theorem rayOf_eq_rayOf_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    rayOf u = rayOf v ↔ SameRay ℝ u v := by
  constructor
  · intro h
    have hmem : u ∈ rayOf v := h ▸ self_mem_rayOf u
    obtain ⟨β, hβ, rfl⟩ := hmem
    exact SameRay.sameRay_pos_smul_left v hβ
  · intro h
    obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := h.exists_pos hu hv
    have huv : u = (r₁⁻¹ * r₂) • v := by
      rw [← inv_smul_smul₀ hr₁.ne' u, heq, smul_smul]
    rw [huv]
    exact rayOf_smul (mul_pos (inv_pos.mpr hr₁) hr₂)

/-- The ray set `ℛ(C) = {R(v) | v ∈ C \ {0}}` of a subset `C : Set E`. -/
@[expose] def coneRaySet (C : Set E) : Set (Set E) :=
  {R : Set E | ∃ v ∈ C, v ≠ 0 ∧ R = rayOf v}

/-- Definitional equality for `Dynamics.coneRaySet`. -/
theorem coneRaySet_def (C : Set E) :
    coneRaySet C = {R : Set E | ∃ v ∈ C, v ≠ 0 ∧ R = rayOf v} := rfl

/-- Membership characterization for `Dynamics.coneRaySet`. -/
@[simp, grind =]
theorem mem_coneRaySet_iff {C : Set E} {R : Set E} :
    R ∈ coneRaySet C ↔ ∃ v ∈ C, v ≠ 0 ∧ R = rayOf v := Iff.rfl

end Algebraic

/-- The unit sphere section `𝒢_sph(C) = C ∩ S_E` of a subset `C : Set E`. -/
@[expose] def coneSphereSection {E : Type*} [NormedAddCommGroup E] (C : Set E) : Set E :=
  C ∩ Metric.sphere (0 : E) 1

/-- Definitional equality for `Dynamics.coneSphereSection`. -/
theorem coneSphereSection_def {E : Type*} [NormedAddCommGroup E] (C : Set E) :
    coneSphereSection C = C ∩ Metric.sphere (0 : E) 1 := rfl

/-- Membership characterization for `Dynamics.coneSphereSection`. -/
@[simp, grind =]
theorem mem_coneSphereSection_iff {E : Type*} [NormedAddCommGroup E] {C : Set E} {g : E} :
    g ∈ coneSphereSection C ↔ g ∈ C ∧ ‖g‖ = 1 := by
  simp [coneSphereSection]

/-- Every element of a unit sphere section is nonzero. -/
theorem ne_zero_of_mem_coneSphereSection {E : Type*} [NormedAddCommGroup E] {C : Set E} {g : E}
    (hg : g ∈ coneSphereSection C) : g ≠ 0 := by
  intro h0
  have h1 := (mem_coneSphereSection_iff.mp hg).2
  rw [h0, norm_zero] at h1
  norm_num at h1

section SphereEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalizing a nonzero vector in a positive cone `C` produces a point in
`coneSphereSection C`. -/
theorem smul_inv_norm_mem_coneSphereSection {C : Set E} (hC : IsPosCone C)
    {v : E} (hvC : v ∈ C) (hv0 : v ≠ 0) : ‖v‖⁻¹ • v ∈ coneSphereSection C := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rw [mem_coneSphereSection_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
    inv_mul_cancel₀ hnorm.ne']
  exact ⟨hC hvC (inv_pos.mpr hnorm), rfl⟩

/-- On any positive cone `C`, the ray-to-sphere map `R(v) ↦ ‖v‖⁻¹ • v` defines a canonical
bijection between the ray set `coneRaySet C` and the unit sphere section `coneSphereSection C`. -/
@[expose] noncomputable def coneRaySetEquivSphereSection {C : Set E} (hC : IsPosCone C) :
    coneRaySet C ≃ coneSphereSection C where
  toFun R :=
    let v := Classical.choose R.2
    let hv := Classical.choose_spec R.2
    ⟨‖v‖⁻¹ • v, smul_inv_norm_mem_coneSphereSection hC hv.1 hv.2.1⟩
  invFun g :=
    ⟨rayOf g.1, g.1, (mem_coneSphereSection_iff.mp g.2).1,
      ne_zero_of_mem_coneSphereSection g.2, rfl⟩
  left_inv R := by
    apply Subtype.ext
    dsimp only
    let v := Classical.choose R.2
    have hv : v ∈ C ∧ v ≠ 0 ∧ (R : Set E) = rayOf v := Classical.choose_spec R.2
    have hv0 : v ≠ 0 := hv.2.1
    calc rayOf (‖v‖⁻¹ • v)
        = rayOf v := rayOf_smul (inv_pos.mpr (norm_pos_iff.mpr hv0))
      _ = (R : Set E) := hv.2.2.symm
  right_inv g := by
    apply Subtype.ext
    dsimp only
    let R : coneRaySet C :=
      ⟨rayOf g.1, g.1, (mem_coneSphereSection_iff.mp g.2).1,
        ne_zero_of_mem_coneSphereSection g.2, rfl⟩
    let v := Classical.choose R.2
    have hv : v ∈ C ∧ v ≠ 0 ∧ (R : Set E) = rayOf v := Classical.choose_spec R.2
    have hg0 : g.1 ≠ 0 := ne_zero_of_mem_coneSphereSection g.2
    have hsr : SameRay ℝ g.1 v := (rayOf_eq_rayOf_iff hg0 hv.2.1).mp hv.2.2
    have hinv := (sameRay_iff_inv_norm_smul_eq_of_ne hg0 hv.2.1).mp hsr
    have hgn : ‖g.1‖ = 1 := (mem_coneSphereSection_iff.mp g.2).2
    rw [hgn, inv_one, one_smul] at hinv
    exact hinv.symm

/-- Evaluation of `coneRaySetEquivSphereSection` on the open ray `rayOf v`. -/
@[simp]
theorem coe_coneRaySetEquivSphereSection_apply {C : Set E} (hC : IsPosCone C)
    {v : E} (hvC : v ∈ C) (hv0 : v ≠ 0) :
    ((coneRaySetEquivSphereSection hC ⟨rayOf v, v, hvC, hv0, rfl⟩ : coneSphereSection C) : E) =
      ‖v‖⁻¹ • v := by
  dsimp only [coneRaySetEquivSphereSection]
  set w := Classical.choose (⟨v, hvC, hv0, rfl⟩ : ∃ x ∈ C, x ≠ 0 ∧ rayOf v = rayOf x)
  have hw := Classical.choose_spec (⟨v, hvC, hv0, rfl⟩ : ∃ x ∈ C, x ≠ 0 ∧ rayOf v = rayOf x)
  exact ((sameRay_iff_inv_norm_smul_eq_of_ne hv0 hw.2.1).mp
    ((rayOf_eq_rayOf_iff hv0 hw.2.1).mp hw.2.2)).symm

/-- Evaluation of the inverse of `coneRaySetEquivSphereSection`. -/
@[simp]
theorem coe_coneRaySetEquivSphereSection_symm_apply {C : Set E} (hC : IsPosCone C)
    (g : coneSphereSection C) :
    ((coneRaySetEquivSphereSection hC).symm g : Set E) = rayOf g.1 := rfl

/-- Any positive cone minus the origin equals the positive scalar cone over its unit sphere
section: `C \ {0} = {γ • g | g ∈ coneSphereSection C, 0 < γ}`. -/
theorem cone_sdiff_zero_eq_smul_sphereSection {C : Set E} (hC : IsPosCone C) :
    C \ {(0 : E)} = {x : E | ∃ g ∈ coneSphereSection C, ∃ γ : ℝ, 0 < γ ∧ x = γ • g} := by
  ext x
  constructor
  · rintro ⟨hxC, hx0⟩
    have hx0' : x ≠ 0 := hx0
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0'
    refine ⟨‖x‖⁻¹ • x, smul_inv_norm_mem_coneSphereSection hC hxC hx0', ‖x‖, hnorm, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  · rintro ⟨g, hg, γ, hγ, rfl⟩
    rw [mem_coneSphereSection_iff] at hg
    refine ⟨hC hg.1 hγ, ?_⟩
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_smul, hg.2, mul_one, norm_zero, Real.norm_of_nonneg hγ.le] at hnorm
    exact hγ.ne' hnorm

end SphereEquiv

end RayEquivalence

/-! ### 2. Two-Zone Homogeneous PWL Systems and Poincaré Half-Maps -/

section TwoZonePWL

section AlgebraicZones

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negative zone `𝒱⁻ = {x | ℓ x < 0}` of a two-zone PWL system with switching functional `ℓ`. -/
@[expose] def pwlNegZone (ℓ : E →ₗ[ℝ] ℝ) : Set E := {x : E | ℓ x < 0}

/-- Positive zone `𝒱⁺ = {x | 0 < ℓ x}` of a two-zone PWL system with switching functional `ℓ`. -/
@[expose] def pwlPosZone (ℓ : E →ₗ[ℝ] ℝ) : Set E := {x : E | 0 < ℓ x}

/-- Definitional equality for `Dynamics.pwlNegZone`. -/
theorem pwlNegZone_def (ℓ : E →ₗ[ℝ] ℝ) : pwlNegZone ℓ = {x : E | ℓ x < 0} := rfl

/-- Definitional equality for `Dynamics.pwlPosZone`. -/
theorem pwlPosZone_def (ℓ : E →ₗ[ℝ] ℝ) : pwlPosZone ℓ = {x : E | 0 < ℓ x} := rfl

/-- Membership characterization for `Dynamics.pwlNegZone`. -/
@[simp, grind =]
theorem mem_pwlNegZone_iff {ℓ : E →ₗ[ℝ] ℝ} {x : E} : x ∈ pwlNegZone ℓ ↔ ℓ x < 0 := Iff.rfl

/-- Membership characterization for `Dynamics.pwlPosZone`. -/
@[simp, grind =]
theorem mem_pwlPosZone_iff {ℓ : E →ₗ[ℝ] ℝ} {x : E} : x ∈ pwlPosZone ℓ ↔ 0 < ℓ x := Iff.rfl

/-- Tripartition of the state space into negative zone, zero-level Poincaré section
`poincareSection ℓ 0`, and positive zone. -/
theorem pwl_stateSpace_partition (ℓ : E →ₗ[ℝ] ℝ) :
    (Set.univ : Set E) = pwlNegZone ℓ ∪ poincareSection ℓ 0 ∪ pwlPosZone ℓ := by
  ext x
  simp only [mem_univ, mem_union, mem_pwlNegZone_iff, mem_poincareSection_iff,
    mem_pwlPosZone_iff, true_iff]
  rcases lt_trichotomy (ℓ x) 0 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- The negative zone `pwlNegZone ℓ` is a positive cone. -/
theorem isPosCone_pwlNegZone (ℓ : E →ₗ[ℝ] ℝ) : IsPosCone (pwlNegZone ℓ) := by
  intro x hx t ht
  rw [mem_pwlNegZone_iff, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg ht hx

/-- The positive zone `pwlPosZone ℓ` is a positive cone. -/
theorem isPosCone_pwlPosZone (ℓ : E →ₗ[ℝ] ℝ) : IsPosCone (pwlPosZone ℓ) := by
  intro x hx t ht
  rw [mem_pwlPosZone_iff, map_smul, smul_eq_mul]
  exact mul_pos ht hx

/-- The zero-level Poincaré hyperplane section `Σ = {x | ℓ x = 0}` is a positive cone. -/
theorem isPosCone_poincareSection_zero (ℓ : E →ₗ[ℝ] ℝ) :
    IsPosCone (poincareSection ℓ 0) := by
  intro x hx t _
  rw [mem_poincareSection_iff, map_smul, smul_eq_mul, hx, mul_zero]

end AlgebraicZones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-zone homogeneous piecewise linear vector field `F(x)` equal to `A⁻ x` on `𝒱⁻`, `A⁺ x` on
`𝒱⁺`, and `0` on `Σ`. -/
@[expose] noncomputable def pwlVectorField (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (x : E) : E :=
  have := Classical.propDecidable (ℓ x < 0)
  have := Classical.propDecidable (0 < ℓ x)
  if ℓ x < 0 then Aneg x else if 0 < ℓ x then Apos x else 0

/-- Definitional equality for `Dynamics.pwlVectorField`. -/
theorem pwlVectorField_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (x : E) :
    pwlVectorField ℓ Aneg Apos x =
      (have := Classical.propDecidable (ℓ x < 0)
      have := Classical.propDecidable (0 < ℓ x)
      if ℓ x < 0 then Aneg x else if 0 < ℓ x then Apos x else 0) :=
  rfl

/-- Evaluation of `pwlVectorField` in the negative zone `ℓ x < 0`. -/
@[simp]
theorem pwlVectorField_of_neg {ℓ : E →ₗ[ℝ] ℝ} (Aneg Apos : E →L[ℝ] E) {x : E} (hx : ℓ x < 0) :
    pwlVectorField ℓ Aneg Apos x = Aneg x := by
  simp [pwlVectorField_def, hx]

/-- Evaluation of `pwlVectorField` in the positive zone `0 < ℓ x`. -/
@[simp]
theorem pwlVectorField_of_pos {ℓ : E →ₗ[ℝ] ℝ} (Aneg Apos : E →L[ℝ] E) {x : E} (hx : 0 < ℓ x) :
    pwlVectorField ℓ Aneg Apos x = Apos x := by
  simp [pwlVectorField_def, not_lt.mpr hx.le, hx]

/-- Evaluation of `pwlVectorField` on the switching hyperplane `ℓ x = 0`. -/
@[simp]
theorem pwlVectorField_of_zero {ℓ : E →ₗ[ℝ] ℝ} (Aneg Apos : E →L[ℝ] E) {x : E} (hx : ℓ x = 0) :
    pwlVectorField ℓ Aneg Apos x = 0 := by
  simp [pwlVectorField_def, hx]

/-- Every two-zone piecewise linear vector field is positively homogeneous of degree `1` on `E`. -/
theorem isPosHomogeneousOn_pwlVectorField (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) :
    IsPosHomogeneousOn 1 (Set.univ : Set E) (pwlVectorField ℓ Aneg Apos) := by
  intro x _ t ht
  rw [Real.rpow_one]
  rcases lt_trichotomy (ℓ x) 0 with h | h | h
  · have htx : ℓ (t • x) < 0 := by rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg ht h
    rw [pwlVectorField_of_neg Aneg Apos htx, pwlVectorField_of_neg Aneg Apos h, map_smul]
  · have htx : ℓ (t • x) = 0 := by rw [map_smul, smul_eq_mul, h, mul_zero]
    rw [pwlVectorField_of_zero Aneg Apos htx, pwlVectorField_of_zero Aneg Apos h, smul_zero]
  · have htx : 0 < ℓ (t • x) := by rw [map_smul, smul_eq_mul]; exact mul_pos ht h
    rw [pwlVectorField_of_pos Aneg Apos htx, pwlVectorField_of_pos Aneg Apos h, map_smul]

/-- Any map constant along lines `ξ + s • e` in a neighborhood of `0` has `fderiv ℝ P ξ e = 0`,
explaining the trivial zero eigenvalue in the direction normal to the switching hyperplane. -/
theorem fderiv_eq_zero_of_const_along {P : E → E} {ξ e : E}
    (hd : DifferentiableAt ℝ P ξ) (hconst : ∀ᶠ s : ℝ in nhds 0, P (ξ + s • e) = P ξ) :
    fderiv ℝ P ξ e = 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ P (ξ + s • e)) (fderiv ℝ P ξ e) 0 := by
    have haff : HasDerivAt (fun s : ℝ ↦ ξ + s • e) e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add ξ
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 haff (by simp)
  have hzero : HasDerivAt (fun _ : ℝ ↦ P ξ) 0 0 := hasDerivAt_const 0 (P ξ)
  exact hline.unique (hzero.congr_of_eventuallyEq hconst)

/-- If a map `P : E → E` takes values in the hyperplane `ker ℓ` on a neighborhood of `ξ` (for a
continuous linear functional `ℓ`), then its Fréchet derivative at `ξ` maps every tangent vector
into `ker ℓ`, making `fderiv ℝ P ξ` rank-deficient whenever `ℓ ≠ 0`. -/
theorem map_fderiv_eq_zero_of_range_subset_ker {ℓ : E →L[ℝ] ℝ} {P : E → E} {ξ : E}
    (hd : DifferentiableAt ℝ P ξ) (hrange : ∀ᶠ x : E in nhds ξ, ℓ (P x) = 0) (v : E) :
    ℓ (fderiv ℝ P ξ v) = 0 := by
  have hcomp : HasFDerivAt (fun x : E ↦ ℓ (P x)) (ℓ.comp (fderiv ℝ P ξ)) ξ :=
    ℓ.hasFDerivAt.comp ξ hd.hasFDerivAt
  have hzero : HasFDerivAt (fun x : E ↦ ℓ (P x)) (0 : E →L[ℝ] ℝ) ξ :=
    (hasFDerivAt_const (0 : ℝ) ξ).congr_of_eventuallyEq hrange
  exact DFunLike.congr_fun (hcomp.unique hzero) v

/-- Switching-hyperplane entry set `Σ⁻`: points `ξ ∈ Σ` whose `A⁻`-trajectory immediately enters
`𝒱⁻` on some open interval `(0, τ)`. -/
@[expose] def pwlEntryNeg (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) : Set E :=
  {ξ ∈ poincareSection ℓ 0 |
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo 0 τ, NormedSpace.exp (t • Aneg) ξ ∈ pwlNegZone ℓ}

/-- Switching-hyperplane entry set `Σ⁺`: points `η ∈ Σ` whose `A⁺`-trajectory immediately enters
`𝒱⁺` on some open interval `(0, τ)`. -/
@[expose] def pwlEntryPos (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) : Set E :=
  {η ∈ poincareSection ℓ 0 |
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo 0 τ, NormedSpace.exp (t • Apos) η ∈ pwlPosZone ℓ}

/-- Definitional equality for `Dynamics.pwlEntryNeg`. -/
theorem pwlEntryNeg_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) :
    pwlEntryNeg ℓ Aneg = {ξ ∈ poincareSection ℓ 0 |
      ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo 0 τ, NormedSpace.exp (t • Aneg) ξ ∈ pwlNegZone ℓ} :=
  rfl

/-- Definitional equality for `Dynamics.pwlEntryPos`. -/
theorem pwlEntryPos_def (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) :
    pwlEntryPos ℓ Apos = {η ∈ poincareSection ℓ 0 |
      ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo 0 τ, NormedSpace.exp (t • Apos) η ∈ pwlPosZone ℓ} :=
  rfl

/-- Membership characterization for `Dynamics.pwlEntryNeg`. -/
@[simp, grind =]
theorem mem_pwlEntryNeg_iff {ℓ : E →ₗ[ℝ] ℝ} {Aneg : E →L[ℝ] E} {ξ : E} :
    ξ ∈ pwlEntryNeg ℓ Aneg ↔ ℓ ξ = 0 ∧
      ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo 0 τ, ℓ (NormedSpace.exp (t • Aneg) ξ) < 0 :=
  Iff.rfl

/-- Membership characterization for `Dynamics.pwlEntryPos`. -/
@[simp, grind =]
theorem mem_pwlEntryPos_iff {ℓ : E →ₗ[ℝ] ℝ} {Apos : E →L[ℝ] E} {η : E} :
    η ∈ pwlEntryPos ℓ Apos ↔ ℓ η = 0 ∧
      ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo 0 τ, 0 < ℓ (NormedSpace.exp (t • Apos) η) :=
  Iff.rfl

/-- The negative entry set `pwlEntryNeg ℓ Aneg` is a positive cone. -/
theorem isPosCone_pwlEntryNeg (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) :
    IsPosCone (pwlEntryNeg ℓ Aneg) := by
  rintro ξ ⟨hξ, τ, hτ, hflow⟩ β hβ
  refine ⟨isPosCone_poincareSection_zero ℓ hξ hβ, τ, hτ, fun t ht ↦ ?_⟩
  rw [mem_pwlNegZone_iff, map_smul, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hβ (hflow t ht)

/-- The positive entry set `pwlEntryPos ℓ Apos` is a positive cone. -/
theorem isPosCone_pwlEntryPos (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) :
    IsPosCone (pwlEntryPos ℓ Apos) := by
  rintro η ⟨hη, τ, hτ, hflow⟩ β hβ
  refine ⟨isPosCone_poincareSection_zero ℓ hη hβ, τ, hτ, fun t ht ↦ ?_⟩
  rw [mem_pwlPosZone_iff, map_smul, map_smul, smul_eq_mul]
  exact mul_pos hβ (hflow t ht)

/-- Predicate asserting that the negative-zone trajectory from `ξ` returns to `Σ` in strictly
positive time. -/
@[expose] def HasPwlFirstReturnNeg (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E) : Prop :=
  {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Aneg) ξ) = 0}.Nonempty

/-- Predicate asserting that the positive-zone trajectory from `η` returns to `Σ` in strictly
positive time. -/
@[expose] def HasPwlFirstReturnPos (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E) : Prop :=
  {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Apos) η) = 0}.Nonempty

/-- Definitional equality for `Dynamics.HasPwlFirstReturnNeg`. -/
theorem hasPwlFirstReturnNeg_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E) :
    HasPwlFirstReturnNeg ℓ Aneg ξ =
      {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Aneg) ξ) = 0}.Nonempty := rfl

/-- Definitional equality for `Dynamics.HasPwlFirstReturnPos`. -/
theorem hasPwlFirstReturnPos_def (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E) :
    HasPwlFirstReturnPos ℓ Apos η =
      {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Apos) η) = 0}.Nonempty := rfl

/-- Equivalence characterizing `Dynamics.HasPwlFirstReturnNeg`. -/
@[simp, grind =]
theorem hasPwlFirstReturnNeg_iff {ℓ : E →ₗ[ℝ] ℝ} {Aneg : E →L[ℝ] E} {ξ : E} :
    HasPwlFirstReturnNeg ℓ Aneg ξ ↔
      ∃ t : ℝ, 0 < t ∧ ℓ (NormedSpace.exp (t • Aneg) ξ) = 0 := Iff.rfl

/-- Equivalence characterizing `Dynamics.HasPwlFirstReturnPos`. -/
@[simp, grind =]
theorem hasPwlFirstReturnPos_iff {ℓ : E →ₗ[ℝ] ℝ} {Apos : E →L[ℝ] E} {η : E} :
    HasPwlFirstReturnPos ℓ Apos η ↔
      ∃ t : ℝ, 0 < t ∧ ℓ (NormedSpace.exp (t • Apos) η) = 0 := Iff.rfl

/-- Negative first-return time `t⁻(ξ) = inf {t > 0 | ℓ(exp(t A⁻) ξ) = 0}` to `Σ`. -/
@[expose] noncomputable def pwlFirstReturnTimeNeg (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E) :
    ℝ :=
  sInf {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Aneg) ξ) = 0}

/-- Positive first-return time `t⁺(η) = inf {t > 0 | ℓ(exp(t A⁺) η) = 0}` to `Σ`. -/
@[expose] noncomputable def pwlFirstReturnTimePos (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E) :
    ℝ :=
  sInf {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Apos) η) = 0}

/-- Definitional equality for `Dynamics.pwlFirstReturnTimeNeg`. -/
theorem pwlFirstReturnTimeNeg_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E) :
    pwlFirstReturnTimeNeg ℓ Aneg ξ =
      sInf {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Aneg) ξ) = 0} := rfl

/-- Definitional equality for `Dynamics.pwlFirstReturnTimePos`. -/
theorem pwlFirstReturnTimePos_def (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E) :
    pwlFirstReturnTimePos ℓ Apos η =
      sInf {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • Apos) η) = 0} := rfl

private theorem pwlReturnSet_smul (ℓ : E →ₗ[ℝ] ℝ) (A : E →L[ℝ] E) (x : E) {β : ℝ} (hβ : 0 < β) :
    {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) (β • x)) = 0} =
      {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0} := by
  ext t
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, mul_eq_zero, hβ.ne', false_or]

private lemma firstReturnTime_pos_of_ne_zero {ℓ : E →ₗ[ℝ] ℝ} {A : E →L[ℝ] E} {x : E} {τ : ℝ}
    (hτ : 0 < τ) (hne : ∀ t ∈ Set.Ioo 0 τ, ℓ (NormedSpace.exp (t • A) x) ≠ 0)
    (hret : {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0}.Nonempty) :
    0 < sInf {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0} := by
  have hlb : ∀ t ∈ {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0}, τ ≤ t := by
    intro t ⟨ht0, htzero⟩
    by_contra! hlt
    exact hne t ⟨ht0, hlt⟩ htzero
  exact lt_of_lt_of_le hτ (le_csInf hret hlb)

private lemma map_exp_sInf_eq_zero [CompleteSpace E] {ℓ : E →ₗ[ℝ] ℝ} (hℓ : Continuous ℓ)
    {A : E →L[ℝ] E} {x : E} {τ : ℝ} (hτ : 0 < τ)
    (hne : ∀ t ∈ Set.Ioo 0 τ, ℓ (NormedSpace.exp (t • A) x) ≠ 0)
    (hret : {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0}.Nonempty) :
    ℓ (NormedSpace.exp (sInf {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0} • A) x) =
      0 := by
  set S : Set ℝ := {t : ℝ | 0 < t ∧ ℓ (NormedSpace.exp (t • A) x) = 0}
  have hS_eq : S = Set.Ici τ ∩ {t : ℝ | ℓ (NormedSpace.exp (t • A) x) = 0} := by
    ext t
    simp only [S, Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht0, htzero⟩
      refine ⟨?_, htzero⟩
      by_contra! hlt
      exact hne t ⟨ht0, hlt⟩ htzero
    · rintro ⟨hτt, htzero⟩
      exact ⟨lt_of_lt_of_le hτ hτt, htzero⟩
  have hcont : Continuous (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • A) x)) := by
    have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).continuousAt
    exact hℓ.comp (hexp.clm_apply continuous_const)
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hcont)
  have hbdd : BddBelow S := ⟨τ, fun t ht ↦ by rw [hS_eq] at ht; exact ht.1⟩
  exact (hclosed.csInf_mem hret hbdd).2

/-- Negative first-return existence is invariant under strictly positive scaling. -/
theorem HasPwlFirstReturnNeg.smul {ℓ : E →ₗ[ℝ] ℝ} {Aneg : E →L[ℝ] E} {ξ : E}
    (h : HasPwlFirstReturnNeg ℓ Aneg ξ) {β : ℝ} (hβ : 0 < β) :
    HasPwlFirstReturnNeg ℓ Aneg (β • ξ) := by
  rwa [hasPwlFirstReturnNeg_def, pwlReturnSet_smul ℓ Aneg ξ hβ]

/-- Positive first-return existence is invariant under strictly positive scaling. -/
theorem HasPwlFirstReturnPos.smul {ℓ : E →ₗ[ℝ] ℝ} {Apos : E →L[ℝ] E} {η : E}
    (h : HasPwlFirstReturnPos ℓ Apos η) {β : ℝ} (hβ : 0 < β) :
    HasPwlFirstReturnPos ℓ Apos (β • η) := by
  rwa [hasPwlFirstReturnPos_def, pwlReturnSet_smul ℓ Apos η hβ]

/-- Any point `ξ ∈ Σ⁻` whose negative trajectory returns to `Σ` has strictly positive first-return
time `0 < t⁻(ξ)`. -/
theorem pwlFirstReturnTimeNeg_pos {ℓ : E →ₗ[ℝ] ℝ} {Aneg : E →L[ℝ] E} {ξ : E}
    (hξ : ξ ∈ pwlEntryNeg ℓ Aneg) (hret : HasPwlFirstReturnNeg ℓ Aneg ξ) :
    0 < pwlFirstReturnTimeNeg ℓ Aneg ξ := by
  obtain ⟨_, τ, hτ, hneg⟩ := hξ
  exact firstReturnTime_pos_of_ne_zero hτ (fun t ht ↦ (hneg t ht).ne) hret

/-- Any point `η ∈ Σ⁺` whose positive trajectory returns to `Σ` has strictly positive first-return
time `0 < t⁺(η)`. -/
theorem pwlFirstReturnTimePos_pos {ℓ : E →ₗ[ℝ] ℝ} {Apos : E →L[ℝ] E} {η : E}
    (hη : η ∈ pwlEntryPos ℓ Apos) (hret : HasPwlFirstReturnPos ℓ Apos η) :
    0 < pwlFirstReturnTimePos ℓ Apos η := by
  obtain ⟨_, τ, hτ, hpos⟩ := hη
  exact firstReturnTime_pos_of_ne_zero hτ (fun t ht ↦ (hpos t ht).ne') hret

/-- The negative first-return time is positively homogeneous of degree `0`. -/
@[simp]
theorem pwlFirstReturnTimeNeg_smul (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E)
    {β : ℝ} (hβ : 0 < β) :
    pwlFirstReturnTimeNeg ℓ Aneg (β • ξ) = pwlFirstReturnTimeNeg ℓ Aneg ξ := by
  rw [pwlFirstReturnTimeNeg_def, pwlFirstReturnTimeNeg_def, pwlReturnSet_smul ℓ Aneg ξ hβ]

/-- The positive first-return time is positively homogeneous of degree `0`. -/
@[simp]
theorem pwlFirstReturnTimePos_smul (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E)
    {β : ℝ} (hβ : 0 < β) :
    pwlFirstReturnTimePos ℓ Apos (β • η) = pwlFirstReturnTimePos ℓ Apos η := by
  rw [pwlFirstReturnTimePos_def, pwlFirstReturnTimePos_def, pwlReturnSet_smul ℓ Apos η hβ]

/-- Negative Poincaré half-map `𝒫⁻(ξ) = exp(t⁻(ξ) A⁻) ξ`. -/
@[expose] noncomputable def pwlHalfMapNeg (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E) : E :=
  NormedSpace.exp (pwlFirstReturnTimeNeg ℓ Aneg ξ • Aneg) ξ

/-- Positive Poincaré half-map `𝒫⁺(η) = exp(t⁺(η) A⁺) η`. -/
@[expose] noncomputable def pwlHalfMapPos (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E) : E :=
  NormedSpace.exp (pwlFirstReturnTimePos ℓ Apos η • Apos) η

/-- Elementary Poincaré return map `𝒫 = 𝒫⁺ ∘ 𝒫⁻`. -/
@[expose] noncomputable def pwlPoincareMap (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (ξ : E) : E :=
  pwlHalfMapPos ℓ Apos (pwlHalfMapNeg ℓ Aneg ξ)

/-- Definitional equality for `Dynamics.pwlHalfMapNeg`. -/
theorem pwlHalfMapNeg_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E) :
    pwlHalfMapNeg ℓ Aneg ξ = NormedSpace.exp (pwlFirstReturnTimeNeg ℓ Aneg ξ • Aneg) ξ := rfl

/-- Definitional equality for `Dynamics.pwlHalfMapPos`. -/
theorem pwlHalfMapPos_def (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E) :
    pwlHalfMapPos ℓ Apos η = NormedSpace.exp (pwlFirstReturnTimePos ℓ Apos η • Apos) η := rfl

/-- Definitional equality for `Dynamics.pwlPoincareMap`. -/
theorem pwlPoincareMap_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (ξ : E) :
    pwlPoincareMap ℓ Aneg Apos ξ = pwlHalfMapPos ℓ Apos (pwlHalfMapNeg ℓ Aneg ξ) := rfl

/-- Attainment of the negative first-return minimum: if `E` is complete, `ℓ` is continuous,
`ξ ∈ Σ⁻`, and the return set is nonempty, then `𝒫⁻(ξ)` lies on the switching hyperplane `Σ`. -/
theorem map_pwlHalfMapNeg_eq_zero [CompleteSpace E] {ℓ : E →ₗ[ℝ] ℝ} (hℓ : Continuous ℓ)
    {Aneg : E →L[ℝ] E} {ξ : E} (hξ : ξ ∈ pwlEntryNeg ℓ Aneg)
    (hret : HasPwlFirstReturnNeg ℓ Aneg ξ) :
    ℓ (pwlHalfMapNeg ℓ Aneg ξ) = 0 := by
  obtain ⟨_, τ, hτ, hneg⟩ := hξ
  exact map_exp_sInf_eq_zero hℓ hτ (fun t ht ↦ (hneg t ht).ne) hret

/-- Attainment of the positive first-return minimum: if `E` is complete, `ℓ` is continuous,
`η ∈ Σ⁺`, and the return set is nonempty, then `𝒫⁺(η)` lies on the switching hyperplane `Σ`. -/
theorem map_pwlHalfMapPos_eq_zero [CompleteSpace E] {ℓ : E →ₗ[ℝ] ℝ} (hℓ : Continuous ℓ)
    {Apos : E →L[ℝ] E} {η : E} (hη : η ∈ pwlEntryPos ℓ Apos)
    (hret : HasPwlFirstReturnPos ℓ Apos η) :
    ℓ (pwlHalfMapPos ℓ Apos η) = 0 := by
  obtain ⟨_, τ, hτ, hpos⟩ := hη
  exact map_exp_sInf_eq_zero hℓ hτ (fun t ht ↦ (hpos t ht).ne') hret

/-- The negative Poincaré half-map is positively homogeneous of degree `1` on `E`. -/
@[simp]
theorem pwlHalfMapNeg_smul (ℓ : E →ₗ[ℝ] ℝ) (Aneg : E →L[ℝ] E) (ξ : E)
    {β : ℝ} (hβ : 0 < β) :
    pwlHalfMapNeg ℓ Aneg (β • ξ) = β • pwlHalfMapNeg ℓ Aneg ξ := by
  simp only [pwlHalfMapNeg_def, pwlFirstReturnTimeNeg_smul ℓ Aneg ξ hβ, map_smul]

/-- The positive Poincaré half-map is positively homogeneous of degree `1` on `E`. -/
@[simp]
theorem pwlHalfMapPos_smul (ℓ : E →ₗ[ℝ] ℝ) (Apos : E →L[ℝ] E) (η : E)
    {β : ℝ} (hβ : 0 < β) :
    pwlHalfMapPos ℓ Apos (β • η) = β • pwlHalfMapPos ℓ Apos η := by
  simp only [pwlHalfMapPos_def, pwlFirstReturnTimePos_smul ℓ Apos η hβ, map_smul]

/-- The elementary Poincaré map `𝒫 = 𝒫⁺ ∘ 𝒫⁻` is positively homogeneous of degree `1` on `E`. -/
@[simp]
theorem pwlPoincareMap_smul (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (ξ : E)
    {β : ℝ} (hβ : 0 < β) :
    pwlPoincareMap ℓ Aneg Apos (β • ξ) = β • pwlPoincareMap ℓ Aneg Apos ξ := by
  rw [pwlPoincareMap_def, pwlHalfMapNeg_smul ℓ Aneg ξ hβ, pwlHalfMapPos_smul ℓ Apos _ hβ,
    ← pwlPoincareMap_def]

/-- The elementary Poincaré map is positively `1`-homogeneous on every set `C`. -/
theorem isPosHomogeneousOn_pwlPoincareMap (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E)
    (C : Set E) :
    IsPosHomogeneousOn 1 C (pwlPoincareMap ℓ Aneg Apos) := fun x _ t ht ↦ by
  rw [Real.rpow_one, pwlPoincareMap_smul ℓ Aneg Apos x ht]

/-- Transversal crossing into `𝒱⁺` guarantees `𝒫⁻(ξ) ∈ Σ⁺`: if `E` is complete, `ℓ` is continuous,
`ξ ∈ Σ⁻`, the negative return set is nonempty (so `t⁻(ξ) > 0` and `ℓ(𝒫⁻(ξ)) = 0`), and
`0 < ℓ(A⁺ (𝒫⁻(ξ)))`, then `t ↦ exp(t A⁺) (𝒫⁻(ξ))` immediately enters `𝒱⁺` for small `t > 0`. -/
theorem pwlHalfMapNeg_mem_pwlEntryPos [CompleteSpace E] {ℓ : E →ₗ[ℝ] ℝ} (hℓ : Continuous ℓ)
    {Aneg Apos : E →L[ℝ] E} {ξ : E}
    (hξ : ξ ∈ pwlEntryNeg ℓ Aneg)
    (hret : HasPwlFirstReturnNeg ℓ Aneg ξ)
    (hpos : 0 < ℓ (Apos (pwlHalfMapNeg ℓ Aneg ξ))) :
    pwlHalfMapNeg ℓ Aneg ξ ∈ pwlEntryPos ℓ Apos := by
  have h_on : ℓ (pwlHalfMapNeg ℓ Aneg ξ) = 0 := map_pwlHalfMapNeg_eq_zero hℓ hξ hret
  set η := pwlHalfMapNeg ℓ Aneg ξ
  let cℓ : E →L[ℝ] ℝ := ⟨ℓ, hℓ⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • Apos) η)) (ℓ (Apos η)) 0 := by
    have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Apos) η) (Apos η) 0 := by
      have h0 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Apos 0).clm_apply (hasDerivAt_const 0 η)
      simpa using h0
    exact cℓ.hasFDerivAt.comp_hasDerivAt 0 hexp
  have htend : Filter.Tendsto (slope (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • Apos) η)) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ℓ (Apos η))) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < slope (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • Apos) η)) 0 t :=
    htend.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨τ, hτ, hball⟩ := hev
  refine ⟨h_on, τ, hτ, fun t ⟨ht0, htτ⟩ ↦ ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) τ := by simpa [abs_of_pos ht0] using htτ
  have hpos_ratio := hball hmem ht0
  rw [slope_def_field, sub_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
    h_on, sub_zero] at hpos_ratio
  exact (div_pos_iff_of_pos_right ht0).mp hpos_ratio

/-- Euler's radial identity for the elementary Poincaré map: whenever `pwlPoincareMap` is
Fréchet differentiable at `ξ`, `fderiv ℝ (pwlPoincareMap ℓ Aneg Apos) ξ ξ = pwlPoincareMap ... ξ`.
In particular, if `𝒫(ξ) = μ • ξ`, then `ξ` is an eigenvector of `D𝒫(ξ)` with eigenvalue `μ`. -/
theorem fderiv_pwlPoincareMap_apply_self (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) {ξ : E}
    (hd : DifferentiableAt ℝ (pwlPoincareMap ℓ Aneg Apos) ξ) :
    fderiv ℝ (pwlPoincareMap ℓ Aneg Apos) ξ ξ = pwlPoincareMap ℓ Aneg Apos ξ := by
  simpa only [Real.rpow_one, one_smul] using
    (isPosHomogeneousOn_pwlPoincareMap ℓ Aneg Apos Set.univ).fderiv_apply_self (Set.mem_univ ξ) hd

end TwoZonePWL

/-! ### 3. Elementary Invariant Cones -/

section ElementaryCones

section AlgebraicCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An **elementary ($1$-crossing) invariant cone** generator `(ξ, μ)` for a map `P : E → E` on
`SigmaMinus : Set E`: `ξ ∈ SigmaMinus`, `ξ ≠ 0`, `0 < μ`, and `P ξ = μ • ξ`. -/
@[expose] def IsElementaryInvariantCone (P : E → E) (SigmaMinus : Set E) (ξ : E) (μ : ℝ) : Prop :=
  ξ ∈ SigmaMinus ∧ ξ ≠ 0 ∧ 0 < μ ∧ P ξ = μ • ξ

/-- Definitional equality for `Dynamics.IsElementaryInvariantCone`. -/
theorem isElementaryInvariantCone_def (P : E → E) (SigmaMinus : Set E) (ξ : E) (μ : ℝ) :
    IsElementaryInvariantCone P SigmaMinus ξ μ =
      (ξ ∈ SigmaMinus ∧ ξ ≠ 0 ∧ 0 < μ ∧ P ξ = μ • ξ) := rfl

/-- Equivalence characterizing `Dynamics.IsElementaryInvariantCone`. -/
@[simp, grind =]
theorem isElementaryInvariantCone_iff {P : E → E} {SigmaMinus : Set E} {ξ : E} {μ : ℝ} :
    IsElementaryInvariantCone P SigmaMinus ξ μ ↔
      ξ ∈ SigmaMinus ∧ ξ ≠ 0 ∧ 0 < μ ∧ P ξ = μ • ξ := Iff.rfl

/-- Iterates of a positively `1`-homogeneous Poincaré map along an elementary invariant cone
generator scale geometrically as `P^[m] ξ = μ ^ m • ξ`. -/
theorem IsElementaryInvariantCone.iterate_eq_pow_smul {P : E → E} {SigmaMinus : Set E}
    (hhom : IsPosHomogeneousOn 1 SigmaMinus P)
    {ξ : E} {μ : ℝ} (h : IsElementaryInvariantCone P SigmaMinus ξ μ) (m : ℕ) :
    P^[m] ξ = μ ^ m • ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 0 < μ ^ m := pow_pos h.2.2.1 m
    rw [Function.iterate_succ_apply', ih, hhom h.1 hpow, Real.rpow_one, h.2.2.2,
      smul_smul, pow_succ]

end AlgebraicCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Guarded **two-zone PWL elementary invariant cone** predicate: `(ξ, μ)` generates an elementary
invariant cone for `pwlPoincareMap ℓ Aneg Apos` on `Σ⁻` with genuine nonempty return sets on both
half-orbits and `𝒫⁻(ξ) ∈ Σ⁺` (ruling out degenerate `sInf ∅ = 0` return times). -/
@[expose] def IsPwlElementaryInvariantCone
    (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (ξ : E) (μ : ℝ) : Prop :=
  IsElementaryInvariantCone (pwlPoincareMap ℓ Aneg Apos) (pwlEntryNeg ℓ Aneg) ξ μ ∧
    HasPwlFirstReturnNeg ℓ Aneg ξ ∧
    pwlHalfMapNeg ℓ Aneg ξ ∈ pwlEntryPos ℓ Apos ∧
    HasPwlFirstReturnPos ℓ Apos (pwlHalfMapNeg ℓ Aneg ξ)

/-- Definitional equality for `Dynamics.IsPwlElementaryInvariantCone`. -/
theorem isPwlElementaryInvariantCone_def (ℓ : E →ₗ[ℝ] ℝ) (Aneg Apos : E →L[ℝ] E) (ξ : E) (μ : ℝ) :
    IsPwlElementaryInvariantCone ℓ Aneg Apos ξ μ =
      (IsElementaryInvariantCone (pwlPoincareMap ℓ Aneg Apos) (pwlEntryNeg ℓ Aneg) ξ μ ∧
        HasPwlFirstReturnNeg ℓ Aneg ξ ∧
        pwlHalfMapNeg ℓ Aneg ξ ∈ pwlEntryPos ℓ Apos ∧
        HasPwlFirstReturnPos ℓ Apos (pwlHalfMapNeg ℓ Aneg ξ)) := rfl

/-- Equivalence characterizing `Dynamics.IsPwlElementaryInvariantCone`. -/
@[simp, grind =]
theorem isPwlElementaryInvariantCone_iff {ℓ : E →ₗ[ℝ] ℝ} {Aneg Apos : E →L[ℝ] E} {ξ : E} {μ : ℝ} :
    IsPwlElementaryInvariantCone ℓ Aneg Apos ξ μ ↔
      IsElementaryInvariantCone (pwlPoincareMap ℓ Aneg Apos) (pwlEntryNeg ℓ Aneg) ξ μ ∧
        HasPwlFirstReturnNeg ℓ Aneg ξ ∧
        pwlHalfMapNeg ℓ Aneg ξ ∈ pwlEntryPos ℓ Apos ∧
        HasPwlFirstReturnPos ℓ Apos (pwlHalfMapNeg ℓ Aneg ξ) := Iff.rfl

/-- Forget the PWL first-return guards to obtain `IsElementaryInvariantCone`. -/
theorem IsPwlElementaryInvariantCone.toElementary {ℓ : E →ₗ[ℝ] ℝ} {Aneg Apos : E →L[ℝ] E}
    {ξ : E} {μ : ℝ} (h : IsPwlElementaryInvariantCone ℓ Aneg Apos ξ μ) :
    IsElementaryInvariantCone (pwlPoincareMap ℓ Aneg Apos) (pwlEntryNeg ℓ Aneg) ξ μ :=
  h.1

/-- The negative half-orbit return time of a PWL elementary invariant cone is strictly positive. -/
theorem IsPwlElementaryInvariantCone.returnTimeNeg_pos {ℓ : E →ₗ[ℝ] ℝ} {Aneg Apos : E →L[ℝ] E}
    {ξ : E} {μ : ℝ} (h : IsPwlElementaryInvariantCone ℓ Aneg Apos ξ μ) :
    0 < pwlFirstReturnTimeNeg ℓ Aneg ξ :=
  pwlFirstReturnTimeNeg_pos h.1.1 h.2.1

/-- The positive half-orbit return time of a PWL elementary invariant cone is strictly positive. -/
theorem IsPwlElementaryInvariantCone.returnTimePos_pos {ℓ : E →ₗ[ℝ] ℝ} {Aneg Apos : E →L[ℝ] E}
    {ξ : E} {μ : ℝ} (h : IsPwlElementaryInvariantCone ℓ Aneg Apos ξ μ) :
    0 < pwlFirstReturnTimePos ℓ Apos (pwlHalfMapNeg ℓ Aneg ξ) :=
  pwlFirstReturnTimePos_pos h.2.2.1 h.2.2.2

/-- The negative half-map image of a PWL elementary invariant cone lies on `ker ℓ`. -/
theorem IsPwlElementaryInvariantCone.halfMapNeg_mem_hyperplane {ℓ : E →ₗ[ℝ] ℝ}
    {Aneg Apos : E →L[ℝ] E} {ξ : E} {μ : ℝ}
    (h : IsPwlElementaryInvariantCone ℓ Aneg Apos ξ μ) :
    ℓ (pwlHalfMapNeg ℓ Aneg ξ) = 0 :=
  h.2.2.1.1

end ElementaryCones

/-! ### 4. Harmonic Oscillator Elementary Invariant Cone Witness -/

section BasicWitness

/-- Planar `π / 2` rotation generator `[[0, -1], [1, 0]]` on `EuclideanSpace ℝ (Fin 2)`, sending
`(0, 1)` initially into the negative zone `{x | x 0 < 0}`. -/
@[expose] noncomputable def harmonicOscillatorRot :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of ![![(0 : ℝ), -1], ![1, 0]])).toContinuousLinearMap

/-- First coordinate of `harmonicOscillatorRot v` is `-v 1`. -/
@[simp]
theorem harmonicOscillatorRot_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscillatorRot v 0 = -v 1 := by
  change (Matrix.toEuclideanLin (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) v) 0 = -v 1
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `harmonicOscillatorRot v` is `v 0`. -/
@[simp]
theorem harmonicOscillatorRot_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscillatorRot v 1 = v 0 := by
  change (Matrix.toEuclideanLin (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) v) 1 = v 0
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma harmonicOscillatorRot_sq :
    harmonicOscillatorRot * harmonicOscillatorRot =
      -(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  ext x i
  fin_cases i
  · change harmonicOscillatorRot (harmonicOscillatorRot x) 0 = -x 0
    rw [harmonicOscillatorRot_apply_zero, harmonicOscillatorRot_apply_one]
  · change harmonicOscillatorRot (harmonicOscillatorRot x) 1 = -x 1
    rw [harmonicOscillatorRot_apply_one, harmonicOscillatorRot_apply_zero]

private lemma exp_harmonicOscillatorRot_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    NormedSpace.exp (t • harmonicOscillatorRot) x =
      Real.cos t • x + Real.sin t • harmonicOscillatorRot x := by
  let J := harmonicOscillatorRot
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ Real.cos u • x + Real.sin u • J x)
      (J (Real.cos s • x + Real.sin s • J x)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.cos u • x + Real.sin u • J x)
        ((-Real.sin s) • x + Real.cos s • J x) s :=
      ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const (J x))
    refine h1.congr_deriv ?_
    have hJJ : J (J x) = -x := by
      have hsq := DFunLike.congr_fun harmonicOscillatorRot_sq x
      simpa using hsq
    rw [map_add, map_smul, map_smul, hJJ, smul_neg, neg_smul, add_comm]
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦
    NormedSpace.exp ((t - u) • J) (Real.cos u • x + Real.sin u • J x)
  have hφ : ∀ u : ℝ, HasDerivAt φ 0 u := by
    intro u
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • J))
        ((-1 : ℝ) • (NormedSpace.exp ((t - u) • J) * J)) u := by
      have hc : HasDerivAt (fun s : ℝ ↦ t - s) (-1 : ℝ) u := by
        simpa using (hasDerivAt_id' u).const_sub t
      have he : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • J))
          (NormedSpace.exp ((t - u) • J) * J) (t - u) :=
        hasDerivAt_exp_smul_const (𝕂 := ℝ) J (t - u)
      exact he.scomp u hc
    have hprod := hexp.clm_apply (hderiv u)
    refine hprod.congr_deriv ?_
    have hcomm : NormedSpace.exp ((t - u) • J) (J (Real.cos u • x + Real.sin u • J x)) =
        (NormedSpace.exp ((t - u) • J) * J) (Real.cos u • x + Real.sin u • J x) := rfl
    rw [hcomm, neg_one_smul, neg_apply, neg_add_cancel]
  have hconst :=
    is_const_of_deriv_eq_zero (fun u ↦ (hφ u).differentiableAt) (fun u ↦ (hφ u).deriv) 0 t
  simpa [φ] using hconst

private lemma sInf_sin_eq_pi {f : ℝ → ℝ} (hf : ∀ t : ℝ, f t = 0 ↔ Real.sin t = 0) :
    sInf {t : ℝ | 0 < t ∧ f t = 0} = Real.pi := by
  have hne : {t : ℝ | 0 < t ∧ f t = 0}.Nonempty :=
    ⟨Real.pi, Real.pi_pos, (hf Real.pi).mpr Real.sin_pi⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne ?_
    (fun b hb ↦ ⟨Real.pi, ⟨Real.pi_pos, (hf Real.pi).mpr Real.sin_pi⟩, hb⟩)
  intro t ⟨ht0, hft⟩
  by_contra! hlt
  exact (Real.sin_pos_of_pos_of_lt_pi ht0 hlt).ne' ((hf t).mp hft)

/-- Concrete $2$-dimensional harmonic oscillator witness: on `EuclideanSpace ℝ (Fin 2)` with
switching functional `x ↦ x 0` and rotation generator `[[0, -1], [1, 0]]`, `ξ₀ = (0, 1)` lies in
`Σ⁻`, has negative return time `π`, half-map `𝒫⁻(ξ₀) = -ξ₀ ∈ Σ⁺`, positive return time `π`,
satisfies `IsPwlElementaryInvariantCone` with `μ = 1`, and `(1, 0) ∉ Σ`. -/
theorem harmonicOscillator_poincare_witness :
    let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    ξ₀ ∈ pwlEntryNeg ℓ harmonicOscillatorRot ∧
      pwlFirstReturnTimeNeg ℓ harmonicOscillatorRot ξ₀ = Real.pi ∧
      pwlHalfMapNeg ℓ harmonicOscillatorRot ξ₀ = -ξ₀ ∧
      (-ξ₀) ∈ pwlEntryPos ℓ harmonicOscillatorRot ∧
      pwlFirstReturnTimePos ℓ harmonicOscillatorRot (-ξ₀) = Real.pi ∧
      IsPwlElementaryInvariantCone ℓ harmonicOscillatorRot harmonicOscillatorRot ξ₀ 1 ∧
      e₀ ∉ poincareSection ℓ 0 := by
  dsimp only
  -- Step 1: Set up the switching functional ℓ, initial vector ξ₀ = (0, 1), and e₀ = (1, 0).
  set ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  set ξ₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  set e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hξ₀_apply : ξ₀ 0 = 0 ∧ ξ₀ 1 = 1 := by simp [ξ₀]
  have he₀_apply : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀]
  have hℓ_ξ₀ : ℓ ξ₀ = 0 := hξ₀_apply.1
  have hℓ_e₀ : ℓ e₀ = 1 := he₀_apply.1
  have hrot_ξ₀ : harmonicOscillatorRot ξ₀ = -e₀ := by
    ext i
    fin_cases i
    · change harmonicOscillatorRot ξ₀ 0 = (-e₀) 0
      rw [harmonicOscillatorRot_apply_zero, hξ₀_apply.2, PiLp.neg_apply, he₀_apply.1]
    · change harmonicOscillatorRot ξ₀ 1 = (-e₀) 1
      rw [harmonicOscillatorRot_apply_one, hξ₀_apply.1, PiLp.neg_apply, he₀_apply.2, neg_zero]
  -- Step 2: Evaluate the switching functional along the negative half-orbit from ξ₀.
  have hflow_ℓ : ∀ t : ℝ, ℓ (NormedSpace.exp (t • harmonicOscillatorRot) ξ₀) = -Real.sin t := by
    intro t
    rw [exp_harmonicOscillatorRot_apply, hrot_ξ₀, map_add, map_smul, map_smul, map_neg,
      smul_eq_mul, smul_eq_mul, hℓ_ξ₀, hℓ_e₀]
    ring
  have hmem_entry : ξ₀ ∈ pwlEntryNeg ℓ harmonicOscillatorRot := by
    refine ⟨hℓ_ξ₀, Real.pi, Real.pi_pos, fun t ht ↦ ?_⟩
    rw [mem_pwlNegZone_iff, hflow_ℓ]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  have hhas_ret_neg : HasPwlFirstReturnNeg ℓ harmonicOscillatorRot ξ₀ :=
    ⟨Real.pi, Real.pi_pos, by rw [hflow_ℓ, Real.sin_pi, neg_zero]⟩
  have hret_neg : pwlFirstReturnTimeNeg ℓ harmonicOscillatorRot ξ₀ = Real.pi := by
    rw [pwlFirstReturnTimeNeg_def]
    exact sInf_sin_eq_pi fun t ↦ by rw [hflow_ℓ, neg_eq_zero]
  have hhalf_neg : pwlHalfMapNeg ℓ harmonicOscillatorRot ξ₀ = -ξ₀ := by
    rw [pwlHalfMapNeg_def, hret_neg, exp_harmonicOscillatorRot_apply, Real.cos_pi, Real.sin_pi,
      zero_smul, add_zero, neg_one_smul]
  -- Step 3: Evaluate the positive half-orbit from -ξ₀ and verify return time π.
  have hflow_neg : ∀ t : ℝ,
      ℓ (NormedSpace.exp (t • harmonicOscillatorRot) (-ξ₀)) = Real.sin t := fun t ↦ by
    rw [map_neg, map_neg, hflow_ℓ, neg_neg]
  have hmem_entry_pos : (-ξ₀) ∈ pwlEntryPos ℓ harmonicOscillatorRot := by
    refine ⟨by rw [mem_poincareSection_iff, map_neg, hℓ_ξ₀, neg_zero],
      Real.pi, Real.pi_pos, fun t ht ↦ ?_⟩
    rw [mem_pwlPosZone_iff, hflow_neg]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hhas_ret_pos : HasPwlFirstReturnPos ℓ harmonicOscillatorRot (-ξ₀) :=
    ⟨Real.pi, Real.pi_pos, by rw [hflow_neg, Real.sin_pi]⟩
  have hret_pos : pwlFirstReturnTimePos ℓ harmonicOscillatorRot (-ξ₀) = Real.pi := by
    rw [pwlFirstReturnTimePos_def]
    exact sInf_sin_eq_pi fun t ↦ by rw [hflow_neg]
  -- Step 4: Assemble the invariant cone witness and off-section check for e₀.
  have hcone : IsPwlElementaryInvariantCone ℓ harmonicOscillatorRot harmonicOscillatorRot ξ₀ 1 := by
    have hξ₀_ne : ξ₀ ≠ 0 := by
      intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
      simp [ξ₀] at this
    refine ⟨⟨hmem_entry, hξ₀_ne, one_pos, ?_⟩, hhas_ret_neg,
      hhalf_neg.symm ▸ hmem_entry_pos, hhalf_neg.symm ▸ hhas_ret_pos⟩
    rw [pwlPoincareMap_def, hhalf_neg, pwlHalfMapPos_def, hret_pos, exp_harmonicOscillatorRot_apply,
      Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul, neg_neg, one_smul]
  refine ⟨hmem_entry, hret_neg, hhalf_neg, hmem_entry_pos, hret_pos, hcone, ?_⟩
  rw [mem_poincareSection_iff, hℓ_e₀]
  exact one_ne_zero

end BasicWitness

end Dynamics
