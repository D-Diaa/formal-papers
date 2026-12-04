module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.RingTheory.LocalRing.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Unitary Eichler Transvections and Integral Hyperbolic Plane Cancellation

This module develops characteristic-free unitary Eichler--Siegel transvections on orthogonal direct
sums with scaled Hermitian hyperbolic planes `H(c)` over commutative star rings `(R, star)`, and
proves Jacobowitz's integral hyperbolic plane cancellation theorem over involutive local integral
domains (R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. **84** (1962),
441--465, Section 9, Theorem 9.3; G. Shimura, *Arithmetic of Quadratic Forms*, Springer, 2010,
Chapter 5). Every algebraic identity avoids division by `2`, holding uniformly across nondyadic,
dyadic ramified, dyadic unramified, and characteristic-`2` rings.

## Main declarations

* `HermitianLattices.EichlerTransvections.scaledHyperbolicForm`,
  `HermitianLattices.EichlerTransvections.rankOneHermitianForm`,
  `HermitianLattices.EichlerTransvections.isSymm_scaledHyperbolicForm`,
  `HermitianLattices.EichlerTransvections.scaledHyperbolicForm_diag_eq_starTrace`,
  `HermitianLattices.EichlerTransvections.isNondegenerate_top_scaledHyperbolicForm`: `c`-scaled
  Hermitian hyperbolic planes `H(c)` on `R × R`, rank-one forms `⟨a⟩` on `R`, Hermitian symmetry
  for arbitrary `c : R`, trace representation of diagonal norms, and nondegeneracy over domains.
* `HermitianLattices.EichlerTransvections.hyperbolicScale`,
  `HermitianLattices.EichlerTransvections.orthHyperbolicScale`,
  `HermitianLattices.EichlerTransvections.hyperbolicSwap`,
  `HermitianLattices.EichlerTransvections.orthHyperbolicSwap`: hyperbolic unit scalings
  `(x₁, x₂) ↦ (u * x₁, star (u⁻¹) * x₂)` and `u_c`-twisted swaps `(x₁, x₂) ↦ (x₂, u_c * x₁)` in
  `unitaryIsometrySubgroup`.
* `HermitianLattices.EichlerTransvections.eichlerTransvection`,
  `HermitianLattices.EichlerTransvections.eichlerTransvectionFirst`,
  `HermitianLattices.EichlerTransvections.eichlerTransvection_mul`,
  `HermitianLattices.EichlerTransvections.eichlerTransvection_inv_eq`,
  `HermitianLattices.EichlerTransvections.eichlerTransvection_mem_unitaryIsometrySubgroup_iff`,
  `HermitianLattices.EichlerTransvections.eichlerTransvectionFirst_mem_unitaryIsometrySubgroup_iff`:
  characteristic-free `e`-fixing and `f`-fixing unitary Eichler--Siegel transvections, Heisenberg
  composition laws, explicit inverses, and exact iff criteria for unitarity.
* `HermitianLattices.EichlerTransvections.exists_unitary_sending_hyperbolic_pair`,
  `HermitianLattices.EichlerTransvections.exists_isometry_fixing_hyperbolic_basis`,
  `HermitianLattices.EichlerTransvections.hyperbolic_plane_cancellation`: transitivity on
  hyperbolic pairs and integral hyperbolic plane cancellation (Jacobowitz, Theorem 9.3).
* `HermitianLattices.EichlerTransvections.hyperbolic_plane_cancellation_of_starTrace_eq_one`,
  `HermitianLattices.EichlerTransvections.hyperbolic_plane_cancellation_of_isUnit_two`,
  `HermitianLattices.EichlerTransvections.witt_hyperbolic_cancellation_field`,
  `HermitianLattices.EichlerTransvections.exists_dyadic_local_cancellation_failure_rank_one`:
  unramified, nondyadic, and vector-space Witt cancellation corollaries and dyadic `ℤ_{(2)}`
  sharpness witnesses.
-/

@[expose] public section

namespace HermitianLattices.EichlerTransvections

/-! ### Scaled Hermitian Hyperbolic Planes and Rank-One Forms -/

section ScaledHyperbolic

/-- The `c`-scaled Hermitian hyperbolic plane form on `R × R`, given by
`((x₁, x₂), (y₁, y₂)) ↦ star x₁ * c * y₂ + star x₂ * star c * y₁`. -/
def scaledHyperbolicForm {R : Type*} [CommRing R] [StarRing R] (c : R) :
    (R × R) →ₗ⋆[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦ star x.1 * c * y.2 + star x.2 * star c * y.1)
    (fun x x' y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, star_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun x y y' ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring)

/-- Explicit definitional formula for `scaledHyperbolicForm`. -/
theorem scaledHyperbolicForm_def {R : Type*} [CommRing R] [StarRing R] (c : R) (x y : R × R) :
    scaledHyperbolicForm c x y = star x.1 * c * y.2 + star x.2 * star c * y.1 := rfl

/-- Evaluation formula for `scaledHyperbolicForm`. -/
@[simp, grind =]
theorem scaledHyperbolicForm_apply {R : Type*} [CommRing R] [StarRing R] (c : R) (x y : R × R) :
    scaledHyperbolicForm c x y = star x.1 * c * y.2 + star x.2 * star c * y.1 := rfl

/-- `scaledHyperbolicForm c` is Hermitian (`IsSymm`) for every `c : R`, without requiring `c` to be
self-adjoint. -/
theorem isSymm_scaledHyperbolicForm {R : Type*} [CommRing R] [StarRing R] (c : R) :
    (scaledHyperbolicForm c).IsSymm where
  eq x y := by
    simp only [scaledHyperbolicForm_apply, starRingEnd_apply, star_add, star_mul, star_star]
    ring

/-- Every diagonal value of `scaledHyperbolicForm c` equals
`StarAlgebra.starTrace (star u.1 * c * u.2)`. -/
theorem scaledHyperbolicForm_diag_eq_starTrace {R : Type*} [CommRing R] [StarRing R] (c : R)
    (u : R × R) :
    scaledHyperbolicForm c u u = StarAlgebra.starTrace (star u.1 * c * u.2) := by
  rw [scaledHyperbolicForm_apply, StarAlgebra.starTrace_apply, star_mul, star_mul, star_star]
  ring

/-- Standard hyperbolic basis pairings on `(1, 0)` and `(0, 1)` for `scaledHyperbolicForm c`. -/
theorem scaledHyperbolicForm_std_basis {R : Type*} [CommRing R] [StarRing R] (c : R) :
    scaledHyperbolicForm c (1, 0) (1, 0) = 0 ∧
      scaledHyperbolicForm c (0, 1) (0, 1) = 0 ∧
      scaledHyperbolicForm c (1, 0) (0, 1) = c ∧
      scaledHyperbolicForm c (0, 1) (1, 0) = star c := by
  simp

/-- The first coordinate axis `range (inl R R R)` is isotropic for `scaledHyperbolicForm c`. -/
theorem isIsotropic_range_inl_scaledHyperbolicForm {R : Type*} [CommRing R] [StarRing R] (c : R) :
    (LinearMap.range (LinearMap.inl R R R)).IsIsotropic (scaledHyperbolicForm c) := by
  rw [Submodule.isIsotropic_iff]
  rintro _ ⟨y, rfl⟩ _ ⟨x, rfl⟩
  simp

/-- The second coordinate axis `range (inr R R R)` is isotropic for `scaledHyperbolicForm c`. -/
theorem isIsotropic_range_inr_scaledHyperbolicForm {R : Type*} [CommRing R] [StarRing R] (c : R) :
    (LinearMap.range (LinearMap.inr R R R)).IsIsotropic (scaledHyperbolicForm c) := by
  rw [Submodule.isIsotropic_iff]
  rintro _ ⟨y, rfl⟩ _ ⟨x, rfl⟩
  simp

/-- Over an integral domain `R`, if `c ≠ 0`, then `(⊤ : Submodule R (R × R)).orthogonalBilin` with
respect to `scaledHyperbolicForm c` is `⊥`. -/
theorem orthogonalBilin_top_scaledHyperbolicForm {R : Type*} [CommRing R] [IsDomain R] [StarRing R]
    {c : R} (hc : c ≠ 0) :
    (⊤ : Submodule R (R × R)).orthogonalBilin (scaledHyperbolicForm c) = ⊥ := by
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  have h₁ : scaledHyperbolicForm c (1, 0) v = 0 := hv (1, 0) Submodule.mem_top
  have h₂ : scaledHyperbolicForm c (0, 1) v = 0 := hv (0, 1) Submodule.mem_top
  simp only [scaledHyperbolicForm_apply, star_one, star_zero, one_mul, zero_mul, add_zero,
    zero_add] at h₁ h₂
  exact (Submodule.mem_bot R).mpr (Prod.ext
    ((mul_eq_zero.mp h₂).resolve_left (star_ne_zero.mpr hc))
    ((mul_eq_zero.mp h₁).resolve_left hc))

/-- Over an integral domain `R`, `(⊤ : Submodule R (R × R))` is nondegenerate for
`scaledHyperbolicForm c` whenever `c ≠ 0`. -/
theorem isNondegenerate_top_scaledHyperbolicForm {R : Type*} [CommRing R] [IsDomain R] [StarRing R]
    {c : R} (hc : c ≠ 0) :
    (⊤ : Submodule R (R × R)).IsNondegenerate (scaledHyperbolicForm c) := by
  rw [Submodule.isNondegenerate_iff, Submodule.orthogonalRadical_def,
    orthogonalBilin_top_scaledHyperbolicForm hc, inf_bot_eq]

/-- The rank-one sesquilinear form `⟨a⟩` on `R`, given by `(x, y) ↦ star x * a * y`. -/
def rankOneHermitianForm {R : Type*} [CommRing R] [StarRing R] (a : R) :
    R →ₗ⋆[R] R →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦ star x * a * y)
    (fun x x' y ↦ by
      simp only [star_add]
      ring)
    (fun r x y ↦ by
      simp only [smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun x y y' ↦ by ring)
    (fun r x y ↦ by
      simp only [smul_eq_mul, RingHom.id_apply]
      ring)

/-- Explicit definitional formula for `rankOneHermitianForm`. -/
theorem rankOneHermitianForm_def {R : Type*} [CommRing R] [StarRing R] (a x y : R) :
    rankOneHermitianForm a x y = star x * a * y := rfl

/-- Evaluation formula for `rankOneHermitianForm`. -/
@[simp, grind =]
theorem rankOneHermitianForm_apply {R : Type*} [CommRing R] [StarRing R] (a x y : R) :
    rankOneHermitianForm a x y = star x * a * y := rfl

/-- `rankOneHermitianForm a` is Hermitian whenever `IsSelfAdjoint a`. -/
theorem isSymm_rankOneHermitianForm {R : Type*} [CommRing R] [StarRing R] {a : R}
    (ha : IsSelfAdjoint a) : (rankOneHermitianForm a).IsSymm where
  eq x y := by
    simp only [rankOneHermitianForm_apply, starRingEnd_apply, star_mul, star_star, ha.star_eq]
    ring

/-- Over an integral domain `R`, `(⊤ : Submodule R R)` is nondegenerate for `rankOneHermitianForm a`
whenever `a ≠ 0`. -/
theorem isNondegenerate_top_rankOneHermitianForm {R : Type*} [CommRing R] [IsDomain R] [StarRing R]
    {a : R} (ha : a ≠ 0) :
    (⊤ : Submodule R R).IsNondegenerate (rankOneHermitianForm a) := by
  rw [Submodule.isNondegenerate_iff, Submodule.orthogonalRadical_def, top_inf_eq]
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  have h₁ : rankOneHermitianForm a 1 v = 0 := hv 1 Submodule.mem_top
  simp only [rankOneHermitianForm_apply, star_one, one_mul] at h₁
  exact (Submodule.mem_bot R).mpr ((mul_eq_zero.mp h₁).resolve_left ha)

end ScaledHyperbolic

/-! ### Hyperbolic Unit Scalings and Unit-Twisted Hyperbolic Swaps -/

section ScaleOnly

variable {R : Type*} [CommRing R] [StarRing R]

/-- Hyperbolic unit scaling `(x₁, x₂) ↦ (u * x₁, star (↑u⁻¹) * x₂)` on `R × R`. -/
def hyperbolicScale (u : Rˣ) : (R × R) ≃ₗ[R] (R × R) where
  toFun x := ((u : R) * x.1, star (↑u⁻¹ : R) * x.2)
  invFun y := ((↑u⁻¹ : R) * y.1, star (u : R) * y.2)
  left_inv x := Prod.ext
    (by
      change (↑u⁻¹ : R) * ((u : R) * x.1) = x.1
      rw [← mul_assoc, u.inv_mul, one_mul])
    (by
      change star (u : R) * (star (↑u⁻¹ : R) * x.2) = x.2
      rw [← mul_assoc, ← star_mul, u.inv_mul, star_one, one_mul])
  right_inv y := Prod.ext
    (by
      change (u : R) * ((↑u⁻¹ : R) * y.1) = y.1
      rw [← mul_assoc, u.mul_inv, one_mul])
    (by
      change star (↑u⁻¹ : R) * (star (u : R) * y.2) = y.2
      rw [← mul_assoc, ← star_mul, u.mul_inv, star_one, one_mul])
  map_add' x y := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' r x := Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm])

/-- Evaluation formula for `hyperbolicScale`. -/
@[simp, grind =]
theorem hyperbolicScale_apply (u : Rˣ) (x : R × R) :
    hyperbolicScale u x = ((u : R) * x.1, star (↑u⁻¹ : R) * x.2) := rfl

/-- Evaluation formula for `(hyperbolicScale u).symm`. -/
@[scoped simp, grind =]
theorem hyperbolicScale_symm_apply (u : Rˣ) (y : R × R) :
    (hyperbolicScale u).symm y = ((↑u⁻¹ : R) * y.1, star (u : R) * y.2) := rfl

/-- `hyperbolicScale 1` is the identity equivalence `1`. -/
@[simp]
theorem hyperbolicScale_one : hyperbolicScale (1 : Rˣ) = 1 := by
  ext x
  · simp
  · simp

/-- Multiplicativity `hyperbolicScale (u * v) = hyperbolicScale u * hyperbolicScale v`. -/
theorem hyperbolicScale_mul (u v : Rˣ) :
    hyperbolicScale (u * v) = hyperbolicScale u * hyperbolicScale v := by
  ext x
  · simp only [hyperbolicScale_apply, Units.val_mul, mul_apply_eq_comp]
    ring
  · simp only [hyperbolicScale_apply, mul_inv_rev, Units.val_mul, star_mul, mul_apply_eq_comp]
    ring

/-- The inverse of `hyperbolicScale u` equals `hyperbolicScale u⁻¹`. -/
@[scoped simp]
theorem hyperbolicScale_symm_eq (u : Rˣ) :
    (hyperbolicScale u).symm = hyperbolicScale u⁻¹ := by
  ext x
  · rfl
  · simp

/-- `hyperbolicScale u` preserves `scaledHyperbolicForm c` for every `c : R` and `u : Rˣ`. -/
theorem hyperbolicScale_mem_unitaryIsometrySubgroup (c : R) (u : Rˣ) :
    hyperbolicScale u ∈ (scaledHyperbolicForm c).unitaryIsometrySubgroup := by
  rw [LinearMap.mem_unitaryIsometrySubgroup_iff]
  intro x y
  simp only [hyperbolicScale_apply, scaledHyperbolicForm_apply, star_mul, star_star]
  have hu₁ : star (u : R) * star (↑u⁻¹ : R) = 1 := by
    rw [← star_mul, u.inv_mul, star_one]
  have hu₂ : (↑u⁻¹ : R) * (u : R) = 1 := u.inv_mul
  calc
    _ = (star (u : R) * star (↑u⁻¹ : R)) * (star x.1 * c * y.2) +
          ((↑u⁻¹ : R) * (u : R)) * (star x.2 * star c * y.1) := by ring
    _ = star x.1 * c * y.2 + star x.2 * star c * y.1 := by rw [hu₁, hu₂, one_mul, one_mul]

/-- Orthogonal extension `hyperbolicScale u ⊕ id_M` on `(R × R) × M`. -/
def orthHyperbolicScale (M : Type*) [AddCommGroup M] [Module R M] (u : Rˣ) :
    ((R × R) × M) ≃ₗ[R] ((R × R) × M) :=
  (hyperbolicScale u).prodCongr (LinearEquiv.refl R M)

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Evaluation formula for `orthHyperbolicScale`. -/
@[simp, grind =]
theorem orthHyperbolicScale_apply (u : Rˣ) (z : (R × R) × M) :
    orthHyperbolicScale M u z = (((u : R) * z.1.1, star (↑u⁻¹ : R) * z.1.2), z.2) := rfl

/-- `orthHyperbolicScale M 1` is the identity equivalence `1`. -/
@[simp]
theorem orthHyperbolicScale_one : orthHyperbolicScale M (1 : Rˣ) = 1 := by
  ext z
  · simp
  · simp
  · rfl

/-- Multiplicativity of `orthHyperbolicScale`. -/
theorem orthHyperbolicScale_mul (u v : Rˣ) :
    orthHyperbolicScale M (u * v) = orthHyperbolicScale M u * orthHyperbolicScale M v := by
  ext z
  · simp only [orthHyperbolicScale_apply, Units.val_mul, mul_apply_eq_comp]
    ring
  · simp only [orthHyperbolicScale_apply, mul_inv_rev, Units.val_mul, star_mul, mul_apply_eq_comp]
    ring
  · rfl

/-- Inverse formula for `orthHyperbolicScale`. -/
@[scoped simp]
theorem orthHyperbolicScale_symm_eq (u : Rˣ) :
    (orthHyperbolicScale M u).symm = orthHyperbolicScale M u⁻¹ := by
  ext z
  · rfl
  · simp [orthHyperbolicScale]
  · rfl

/-- `orthHyperbolicScale M u` belongs to the unitary isometry subgroup of `H(c) ⊥ B_M`. -/
theorem orthHyperbolicScale_mem_unitaryIsometrySubgroup (c : R) (B_M : M →ₗ⋆[R] M →ₗ[R] R)
    (u : Rˣ) :
    orthHyperbolicScale M u ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup :=
  LinearMap.prodCongr_mem_unitaryIsometrySubgroup_orthSumSesq
    (hyperbolicScale_mem_unitaryIsometrySubgroup c u) (Subgroup.one_mem _)

end ScaleOnly

section SwapOnly

variable {R : Type*} [CommRing R]

/-- The `u_c`-twisted hyperbolic swap `(x₁, x₂) ↦ (x₂, u_c * x₁)` on `R × R`. -/
def hyperbolicSwap (u_c : Rˣ) : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.2, (u_c : R) * x.1)
  invFun y := ((↑u_c⁻¹ : R) * y.2, y.1)
  left_inv x := Prod.ext
    (by
      change (↑u_c⁻¹ : R) * ((u_c : R) * x.1) = x.1
      rw [← mul_assoc, u_c.inv_mul, one_mul])
    rfl
  right_inv y := Prod.ext rfl
    (by
      change (u_c : R) * ((↑u_c⁻¹ : R) * y.2) = y.2
      rw [← mul_assoc, u_c.mul_inv, one_mul])
  map_add' _ _ := Prod.ext rfl (by simp [mul_add])
  map_smul' _ _ := Prod.ext rfl (by simp [mul_left_comm])

/-- Evaluation formula for `hyperbolicSwap`. -/
@[simp, grind =]
theorem hyperbolicSwap_apply (u_c : Rˣ) (x : R × R) :
    hyperbolicSwap u_c x = (x.2, (u_c : R) * x.1) := rfl

/-- Evaluation formula for `(hyperbolicSwap u_c).symm`. -/
@[scoped simp, grind =]
theorem hyperbolicSwap_symm_apply (u_c : Rˣ) (y : R × R) :
    (hyperbolicSwap u_c).symm y = ((↑u_c⁻¹ : R) * y.2, y.1) := rfl

/-- The untwisted hyperbolic swap `hyperbolicSwap 1` is involutive. -/
@[scoped simp]
theorem hyperbolicSwap_one_mul_self :
    hyperbolicSwap (1 : Rˣ) * hyperbolicSwap (1 : Rˣ) = 1 := by
  ext x
  · simp [mul_apply_eq_comp]
  · simp [mul_apply_eq_comp]

/-- Squaring `hyperbolicSwap u_c` scales both coordinates by `(u_c : R)`. -/
theorem hyperbolicSwap_mul_self (u_c : Rˣ) (x : R × R) :
    (hyperbolicSwap u_c * hyperbolicSwap u_c) x = ((u_c : R) * x.1, (u_c : R) * x.2) := by
  simp [mul_apply_eq_comp]

/-- Whenever `star c = u_c * c`, `hyperbolicSwap u_c` belongs to
`(scaledHyperbolicForm c).unitaryIsometrySubgroup`. -/
theorem hyperbolicSwap_mem_unitaryIsometrySubgroup [StarRing R] {c : R} {u_c : Rˣ}
    (hc : star c = (u_c : R) * c) :
    hyperbolicSwap u_c ∈ (scaledHyperbolicForm c).unitaryIsometrySubgroup := by
  rw [LinearMap.mem_unitaryIsometrySubgroup_iff]
  intro x y
  have hc' : star (u_c : R) * star c = c := by
    have hst := congrArg star hc
    rw [star_star, star_mul] at hst
    simpa [mul_comm] using hst.symm
  simp only [hyperbolicSwap_apply, scaledHyperbolicForm_apply, star_mul]
  calc
    _ = star x.2 * ((u_c : R) * c) * y.1 + star x.1 * (star (u_c : R) * star c) * y.2 := by ring
    _ = star x.1 * c * y.2 + star x.2 * star c * y.1 := by
      rw [← hc, hc']
      ring

/-- Orthogonal extension `hyperbolicSwap u_c ⊕ id_M` on `(R × R) × M`. -/
def orthHyperbolicSwap (M : Type*) [AddCommGroup M] [Module R M] (u_c : Rˣ) :
    ((R × R) × M) ≃ₗ[R] ((R × R) × M) :=
  (hyperbolicSwap u_c).prodCongr (LinearEquiv.refl R M)

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Evaluation formula for `orthHyperbolicSwap`. -/
@[simp, grind =]
theorem orthHyperbolicSwap_apply (u_c : Rˣ) (z : (R × R) × M) :
    orthHyperbolicSwap M u_c z = ((z.1.2, (u_c : R) * z.1.1), z.2) := rfl

/-- `orthHyperbolicSwap M 1` is involutive. -/
@[scoped simp]
theorem orthHyperbolicSwap_one_mul_self :
    orthHyperbolicSwap M (1 : Rˣ) * orthHyperbolicSwap M (1 : Rˣ) = 1 := by
  ext z
  · simp [mul_apply_eq_comp]
  · simp [mul_apply_eq_comp]
  · rfl

/-- Squaring `orthHyperbolicSwap M u_c` scales the hyperbolic plane factor by `(u_c : R)`. -/
theorem orthHyperbolicSwap_mul_self (u_c : Rˣ) (z : (R × R) × M) :
    (orthHyperbolicSwap M u_c * orthHyperbolicSwap M u_c) z =
      (((u_c : R) * z.1.1, (u_c : R) * z.1.2), z.2) := by
  simp [mul_apply_eq_comp]

/-- Whenever `star c = u_c * c`, `orthHyperbolicSwap M u_c` preserves `H(c) ⊥ B_M`. -/
theorem orthHyperbolicSwap_mem_unitaryIsometrySubgroup [StarRing R] {c : R} {u_c : Rˣ}
    (hc : star c = (u_c : R) * c) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    orthHyperbolicSwap M u_c ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup :=
  LinearMap.prodCongr_mem_unitaryIsometrySubgroup_orthSumSesq
    (hyperbolicSwap_mem_unitaryIsometrySubgroup hc) (Subgroup.one_mem _)

/-- For self-adjoint `c` (`IsSelfAdjoint c`), the untwisted swap `((x₁, x₂), m) ↦ ((x₂, x₁), m)`
preserves `H(c) ⊥ B_M`. -/
theorem orthHyperbolicSwap_one_mem_unitaryIsometrySubgroup [StarRing R] {c : R}
    (hc : IsSelfAdjoint c) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    orthHyperbolicSwap M (1 : Rˣ) ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup :=
  orthHyperbolicSwap_mem_unitaryIsometrySubgroup (by simp [hc.star_eq]) B_M

end SwapOnly

/-! ### Characteristic-Free Unitary Eichler--Siegel Transvections -/

section EichlerRight

variable {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

/-- The `e`-fixing (`f`-moving) unitary Eichler transvection `T_{w, γ, φ}` on `(R × R) × M`,
sending `((x₁, x₂), m) ↦ ((x₁ + x₂ * star γ - φ m, x₂), x₂ • w + m)`, fixing `((1, 0), 0)`,
mapping `((0, 1), 0) ↦ ((star γ, 1), w)`, and mapping `((0, 0), m) ↦ ((-φ m, 0), m)`. -/
def eichlerTransvection (w : M) (γ : R) (φ : M →ₗ[R] R) :
    ((R × R) × M) ≃ₗ[R] ((R × R) × M) where
  toFun u := ((u.1.1 + u.1.2 * star γ - φ u.2, u.1.2), u.1.2 • w + u.2)
  invFun v := ((v.1.1 + v.1.2 * (-star γ - φ w) + φ v.2, v.1.2), v.1.2 • (-w) + v.2)
  left_inv u := by
    dsimp only
    refine Prod.ext (Prod.ext ?_ rfl) (by simp [smul_neg])
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  right_inv v := by
    dsimp only
    refine Prod.ext (Prod.ext ?_ rfl) (by simp [smul_neg])
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    ring
  map_add' u v := Prod.ext (Prod.ext
    (by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring) rfl)
    (by
      change (u.1.2 + v.1.2) • w + (u.2 + v.2) = (u.1.2 • w + u.2) + (v.1.2 • w + v.2)
      rw [add_smul]
      abel)
  map_smul' r u := Prod.ext (Prod.ext
    (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply]
      ring) rfl)
    (by
      change (r * u.1.2) • w + r • u.2 = r • (u.1.2 • w + u.2)
      rw [smul_add, mul_smul])

/-- Evaluation formula for `eichlerTransvection`. -/
@[simp, grind =]
theorem eichlerTransvection_apply (w : M) (γ : R) (φ : M →ₗ[R] R) (u : (R × R) × M) :
    eichlerTransvection w γ φ u =
      ((u.1.1 + u.1.2 * star γ - φ u.2, u.1.2), u.1.2 • w + u.2) := rfl

/-- Evaluation formula for `(eichlerTransvection w γ φ).symm`. -/
@[scoped simp, grind =]
theorem eichlerTransvection_symm_apply (w : M) (γ : R) (φ : M →ₗ[R] R) (v : (R × R) × M) :
    (eichlerTransvection w γ φ).symm v =
      ((v.1.1 + v.1.2 * (-star γ - φ w) + φ v.2, v.1.2), v.1.2 • (-w) + v.2) := rfl

/-- `eichlerTransvection` fixes `e = ((1, 0), 0)`. -/
theorem eichlerTransvection_apply_e (w : M) (γ : R) (φ : M →ₗ[R] R) :
    eichlerTransvection w γ φ ((1, 0), 0) = ((1, 0), 0) := by simp

/-- `eichlerTransvection` maps `f = ((0, 1), 0)` to `((star γ, 1), w)`. -/
theorem eichlerTransvection_apply_f (w : M) (γ : R) (φ : M →ₗ[R] R) :
    eichlerTransvection w γ φ ((0, 1), 0) = ((star γ, 1), w) := by simp

/-- `eichlerTransvection` maps `((0, 0), m)` to `((-φ m, 0), m)`. -/
theorem eichlerTransvection_apply_inr (w : M) (γ : R) (φ : M →ₗ[R] R) (m : M) :
    eichlerTransvection w γ φ ((0, 0), m) = ((-φ m, 0), m) := by simp

/-- At `(0, 0, 0)`, `eichlerTransvection` is the identity `1`. -/
@[simp]
theorem eichlerTransvection_zero :
    eichlerTransvection (0 : M) (0 : R) (0 : M →ₗ[R] R) = 1 := by
  ext u
  · simp
  · rfl
  · simp

/-- Non-abelian Heisenberg composition law for `eichlerTransvection`. -/
theorem eichlerTransvection_mul (w₁ w₂ : M) (γ₁ γ₂ : R) (φ₁ φ₂ : M →ₗ[R] R) :
    eichlerTransvection w₁ γ₁ φ₁ * eichlerTransvection w₂ γ₂ φ₂ =
      eichlerTransvection (w₁ + w₂) (γ₁ + γ₂ - star (φ₁ w₂)) (φ₁ + φ₂) := by
  ext u
  · simp only [mul_apply_eq_comp, eichlerTransvection_apply, map_add, map_smul, smul_eq_mul,
      LinearMap.add_apply, star_sub, star_add, star_star]
    ring
  · rfl
  · simp only [mul_apply_eq_comp, eichlerTransvection_apply, smul_add]
    abel

/-- Explicit group inverse formula for `eichlerTransvection`. -/
@[scoped simp]
theorem eichlerTransvection_inv_eq (w : M) (γ : R) (φ : M →ₗ[R] R) :
    (eichlerTransvection w γ φ)⁻¹ = eichlerTransvection (-w) (-γ - star (φ w)) (-φ) := by
  ext v
  · change ((eichlerTransvection w γ φ).symm v).1.1 =
      (eichlerTransvection (-w) (-γ - star (φ w)) (-φ) v).1.1
    simp only [eichlerTransvection_symm_apply, eichlerTransvection_apply, star_sub, star_neg,
      star_star, LinearMap.neg_apply]
    ring
  · rfl
  · rfl

/-- Characteristic-free unitarity of `eichlerTransvection`: if `B_M` is Hermitian,
`∀ m, B_M w m = star c * φ m`, and `B_M w w + StarAlgebra.starTrace (γ * c) = 0`, then
`eichlerTransvection w γ φ` preserves `H(c) ⊥ B_M` (with zero division by `2`). -/
theorem eichlerTransvection_mem_unitaryIsometrySubgroup {c : R} {B_M : M →ₗ⋆[R] M →ₗ[R] R}
    (hBM : B_M.IsSymm) {w : M} {γ : R} {φ : M →ₗ[R] R}
    (hφ : ∀ m : M, B_M w m = star c * φ m)
    (hγ : B_M w w + StarAlgebra.starTrace (γ * c) = 0) :
    eichlerTransvection w γ φ ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup := by
  rw [LinearMap.mem_unitaryIsometrySubgroup_iff]
  intro u v
  have hm₁ : B_M u.2 w = c * star (φ u.2) := by
    rw [← hBM.eq w u.2, starRingEnd_apply, hφ u.2, star_mul, star_star, mul_comm]
  have htr : γ * c + star c * star γ + B_M w w = 0 := by
    have h₁ : StarAlgebra.starTrace (γ * c) = γ * c + star c * star γ := by
      rw [StarAlgebra.starTrace_apply, star_mul]
    linear_combination hγ - h₁
  simp only [eichlerTransvection_apply, LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply,
    map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply,
    smul_eq_mul, starRingEnd_apply, star_sub, star_add, star_mul, star_star, hφ v.2, hm₁]
  linear_combination (star u.1.2 * v.1.2) * htr

/-- Exact iff characterization of unitary `eichlerTransvection`s for Hermitian `B_M`. -/
theorem eichlerTransvection_mem_unitaryIsometrySubgroup_iff {c : R} {B_M : M →ₗ⋆[R] M →ₗ[R] R}
    (hBM : B_M.IsSymm) {w : M} {γ : R} {φ : M →ₗ[R] R} :
    eichlerTransvection w γ φ ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup ↔
      (∀ m : M, B_M w m = star c * φ m) ∧ B_M w w + StarAlgebra.starTrace (γ * c) = 0 := by
  refine ⟨fun hg ↦ ⟨fun m ↦ ?_, ?_⟩,
    fun ⟨hφ, hγ⟩ ↦ eichlerTransvection_mem_unitaryIsometrySubgroup hBM hφ hγ⟩
  · have h₁ := LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg ((0, 1), 0) ((0, 0), m)
    simp only [eichlerTransvection_apply_f, eichlerTransvection_apply_inr,
      LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, star_zero, star_one, star_star,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, map_zero, LinearMap.zero_apply] at h₁
    linear_combination h₁
  · have h₂ := LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg ((0, 1), 0) ((0, 1), 0)
    simp only [eichlerTransvection_apply_f, LinearMap.orthSumSesq_apply,
      scaledHyperbolicForm_apply, star_zero, star_one, star_star, mul_zero, zero_mul, mul_one,
      one_mul, add_zero, map_zero] at h₂
    rw [StarAlgebra.starTrace_apply, star_mul]
    linear_combination h₂

end EichlerRight

section EichlerFirst

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The symmetric `f`-fixing (`e`-moving) unitary Eichler transvection `T'_{w, β, ψ}` on
`(R × R) × M`, sending `((x₁, x₂), m) ↦ ((x₁, x₂ + x₁ * β - ψ m), x₁ • w + m)`, fixing
`((0, 1), 0)`, mapping `((1, 0), 0) ↦ ((1, β), w)`, and mapping `((0, 0), m) ↦ ((0, -ψ m), m)`. -/
def eichlerTransvectionFirst (w : M) (β : R) (ψ : M →ₗ[R] R) :
    ((R × R) × M) ≃ₗ[R] ((R × R) × M) where
  toFun u := ((u.1.1, u.1.2 + u.1.1 * β - ψ u.2), u.1.1 • w + u.2)
  invFun v := ((v.1.1, v.1.2 + v.1.1 * (-β - ψ w) + ψ v.2), v.1.1 • (-w) + v.2)
  left_inv u := by
    dsimp only
    refine Prod.ext (Prod.ext rfl ?_) (by simp [smul_neg])
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  right_inv v := by
    dsimp only
    refine Prod.ext (Prod.ext rfl ?_) (by simp [smul_neg])
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    ring
  map_add' u v := Prod.ext (Prod.ext rfl
    (by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring))
    (by
      change (u.1.1 + v.1.1) • w + (u.2 + v.2) = (u.1.1 • w + u.2) + (v.1.1 • w + v.2)
      rw [add_smul]
      abel)
  map_smul' r u := Prod.ext (Prod.ext rfl
    (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply]
      ring))
    (by
      change (r * u.1.1) • w + r • u.2 = r • (u.1.1 • w + u.2)
      rw [smul_add, mul_smul])

/-- Evaluation formula for `eichlerTransvectionFirst`. -/
@[simp, grind =]
theorem eichlerTransvectionFirst_apply (w : M) (β : R) (ψ : M →ₗ[R] R) (u : (R × R) × M) :
    eichlerTransvectionFirst w β ψ u =
      ((u.1.1, u.1.2 + u.1.1 * β - ψ u.2), u.1.1 • w + u.2) := rfl

/-- Evaluation formula for `(eichlerTransvectionFirst w β ψ).symm`. -/
@[scoped simp, grind =]
theorem eichlerTransvectionFirst_symm_apply (w : M) (β : R) (ψ : M →ₗ[R] R) (v : (R × R) × M) :
    (eichlerTransvectionFirst w β ψ).symm v =
      ((v.1.1, v.1.2 + v.1.1 * (-β - ψ w) + ψ v.2), v.1.1 • (-w) + v.2) := rfl

/-- `eichlerTransvectionFirst` maps `e = ((1, 0), 0)` to `((1, β), w)`. -/
theorem eichlerTransvectionFirst_apply_e (w : M) (β : R) (ψ : M →ₗ[R] R) :
    eichlerTransvectionFirst w β ψ ((1, 0), 0) = ((1, β), w) := by simp

/-- `eichlerTransvectionFirst` fixes `f = ((0, 1), 0)`. -/
theorem eichlerTransvectionFirst_apply_f (w : M) (β : R) (ψ : M →ₗ[R] R) :
    eichlerTransvectionFirst w β ψ ((0, 1), 0) = ((0, 1), 0) := by simp

/-- `eichlerTransvectionFirst` maps `((0, 0), m)` to `((0, -ψ m), m)`. -/
theorem eichlerTransvectionFirst_apply_inr (w : M) (β : R) (ψ : M →ₗ[R] R) (m : M) :
    eichlerTransvectionFirst w β ψ ((0, 0), m) = ((0, -ψ m), m) := by simp

/-- At `(0, 0, 0)`, `eichlerTransvectionFirst` is the identity `1`. -/
@[simp]
theorem eichlerTransvectionFirst_zero :
    eichlerTransvectionFirst (0 : M) (0 : R) (0 : M →ₗ[R] R) = 1 := by
  ext u
  · rfl
  · simp
  · simp

/-- Non-abelian Heisenberg composition law for `eichlerTransvectionFirst`. -/
theorem eichlerTransvectionFirst_mul (w₁ w₂ : M) (β₁ β₂ : R) (ψ₁ ψ₂ : M →ₗ[R] R) :
    eichlerTransvectionFirst w₁ β₁ ψ₁ * eichlerTransvectionFirst w₂ β₂ ψ₂ =
      eichlerTransvectionFirst (w₁ + w₂) (β₁ + β₂ - ψ₁ w₂) (ψ₁ + ψ₂) := by
  ext u
  · rfl
  · simp only [mul_apply_eq_comp, eichlerTransvectionFirst_apply, map_add, map_smul, smul_eq_mul,
      LinearMap.add_apply]
    ring
  · simp only [mul_apply_eq_comp, eichlerTransvectionFirst_apply, smul_add]
    abel

/-- Explicit group inverse formula for `eichlerTransvectionFirst`. -/
@[scoped simp]
theorem eichlerTransvectionFirst_inv_eq (w : M) (β : R) (ψ : M →ₗ[R] R) :
    (eichlerTransvectionFirst w β ψ)⁻¹ = eichlerTransvectionFirst (-w) (-β - ψ w) (-ψ) := by
  ext v
  · rfl
  · change ((eichlerTransvectionFirst w β ψ).symm v).1.2 =
      (eichlerTransvectionFirst (-w) (-β - ψ w) (-ψ) v).1.2
    simp only [eichlerTransvectionFirst_symm_apply, eichlerTransvectionFirst_apply,
      LinearMap.neg_apply]
    ring
  · rfl

/-- Characteristic-free unitarity of `eichlerTransvectionFirst`: if `B_M` is Hermitian,
`∀ m, B_M w m = c * ψ m`, and `B_M w w + StarAlgebra.starTrace (β * c) = 0`, then
`eichlerTransvectionFirst w β ψ` preserves `H(c) ⊥ B_M`. -/
theorem eichlerTransvectionFirst_mem_unitaryIsometrySubgroup [StarRing R] {c : R}
    {B_M : M →ₗ⋆[R] M →ₗ[R] R} (hBM : B_M.IsSymm) {w : M} {β : R} {ψ : M →ₗ[R] R}
    (hψ : ∀ m : M, B_M w m = c * ψ m)
    (hβ : B_M w w + StarAlgebra.starTrace (β * c) = 0) :
    eichlerTransvectionFirst w β ψ ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup := by
  rw [LinearMap.mem_unitaryIsometrySubgroup_iff]
  intro u v
  have hm₁ : B_M u.2 w = star c * star (ψ u.2) := by
    rw [← hBM.eq w u.2, starRingEnd_apply, hψ u.2, star_mul, mul_comm]
  have htr : c * β + star β * star c + B_M w w = 0 := by
    have h₁ : StarAlgebra.starTrace (β * c) = c * β + star β * star c := by
      rw [StarAlgebra.starTrace_apply, star_mul]
      ring
    linear_combination hβ - h₁
  simp only [eichlerTransvectionFirst_apply, LinearMap.orthSumSesq_apply,
    scaledHyperbolicForm_apply, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, map_smul,
    LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_sub, star_add, star_mul, hψ v.2, hm₁]
  linear_combination (star u.1.1 * v.1.1) * htr

/-- Exact iff characterization of unitary `eichlerTransvectionFirst`s for Hermitian `B_M`. -/
theorem eichlerTransvectionFirst_mem_unitaryIsometrySubgroup_iff [StarRing R] {c : R}
    {B_M : M →ₗ⋆[R] M →ₗ[R] R} (hBM : B_M.IsSymm) {w : M} {β : R} {ψ : M →ₗ[R] R} :
    eichlerTransvectionFirst w β ψ ∈
      (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M).unitaryIsometrySubgroup ↔
      (∀ m : M, B_M w m = c * ψ m) ∧ B_M w w + StarAlgebra.starTrace (β * c) = 0 := by
  refine ⟨fun hg ↦ ⟨fun m ↦ ?_, ?_⟩,
    fun ⟨hψ, hβ⟩ ↦ eichlerTransvectionFirst_mem_unitaryIsometrySubgroup hBM hψ hβ⟩
  · have h₁ := LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg ((1, 0), 0) ((0, 0), m)
    simp only [eichlerTransvectionFirst_apply_e, eichlerTransvectionFirst_apply_inr,
      LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, star_zero, star_one, mul_zero,
      zero_mul, one_mul, add_zero, map_zero, LinearMap.zero_apply] at h₁
    linear_combination h₁
  · have h₂ := LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg ((1, 0), 0) ((1, 0), 0)
    simp only [eichlerTransvectionFirst_apply_e, LinearMap.orthSumSesq_apply,
      scaledHyperbolicForm_apply, star_zero, star_one, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, map_zero] at h₂
    rw [StarAlgebra.starTrace_apply, star_mul]
    linear_combination h₂

end EichlerFirst

/-! ### Transitivity on Hyperbolic Pairs and Integral Hyperbolic Plane Cancellation -/

section HyperbolicCancellation

/-- Over an integral domain `R`, if `d ≠ 0` divides `B w y` for every `y : N`, then the unique
quotient `y ↦ B w y / d` is an `R`-linear functional `φ : N →ₗ[R] R`. -/
theorem exists_linearMap_mul_eq_of_dvd {R N : Type*} [CommRing R] [IsDomain R] [StarRing R]
    [AddCommGroup N] [Module R N] (B : N →ₗ⋆[R] N →ₗ[R] R) (w : N) {d : R} (hd : d ≠ 0)
    (hdvd : ∀ y : N, d ∣ B w y) :
    ∃ φ : N →ₗ[R] R, ∀ y : N, B w y = d * φ y := by
  classical
  let f : N → R := fun y ↦ (hdvd y).choose
  have hf : ∀ y : N, B w y = d * f y := fun y ↦ (hdvd y).choose_spec
  refine ⟨{
    toFun := f
    map_add' := fun y₁ y₂ ↦ mul_left_cancel₀ hd ?_
    map_smul' := fun r y ↦ mul_left_cancel₀ hd ?_
  }, hf⟩
  · rw [← hf (y₁ + y₂), map_add, hf y₁, hf y₂, mul_add]
  · rw [RingHom.id_apply, smul_eq_mul, ← hf (r • y), map_smul, smul_eq_mul, hf y]
    ring

section LocalDomainPairTransitivity

variable {R N : Type*} [CommRing R] [IsDomain R] [StarRing R] [AddCommGroup N] [Module R N]

/-- Case 1 of hyperbolic-pair transitivity: any isotropic vector `v = ((α, β), w)` in `H(c) ⊥ N`
whose first coordinate `α` is a unit can be mapped to `((1, 0), 0)` by a unitary automorphism. -/
theorem exists_unitary_fixing_first_of_isUnit_fst {c : R} (hc₀ : c ≠ 0)
    {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm) (hscale : ∀ x y : N, c ∣ B_N x y)
    {v : (R × R) × N} (hv : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v v = 0)
    (hα : IsUnit v.1.1) :
    ∃ g : ((R × R) × N) ≃ₗ[R] ((R × R) × N),
      g ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup ∧
        g v = ((1, 0), 0) := by
  let u : Rˣ := hα.unit
  have hu_val : (u : R) = v.1.1 := IsUnit.unit_spec hα
  let d_inv := orthHyperbolicScale N u⁻¹
  have hd_mem :
      d_inv ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup :=
    orthHyperbolicScale_mem_unitaryIsometrySubgroup c B_N u⁻¹
  let v' := d_inv v
  have hv'_fst : v'.1.1 = 1 := by
    change (↑u⁻¹ : R) * v.1.1 = 1
    rw [← hu_val, u.inv_mul]
  have hv'_iso : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v' v' = 0 := by
    rw [LinearMap.mem_unitaryIsometrySubgroup_iff.mp hd_mem v v, hv]
  obtain ⟨ψ, hψ⟩ := exists_linearMap_mul_eq_of_dvd B_N v.2 hc₀ (fun y ↦ hscale v.2 y)
  have hβ : B_N v.2 v.2 + StarAlgebra.starTrace (v'.1.2 * c) = 0 := by
    have hexp := hv'_iso
    rw [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_diag_eq_starTrace, hv'_fst, star_one,
      one_mul] at hexp
    have hv'₂ : v'.2 = v.2 := rfl
    rw [hv'₂, mul_comm c v'.1.2] at hexp
    linear_combination hexp
  let T := eichlerTransvectionFirst v.2 v'.1.2 ψ
  have hT_mem :
      T ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup :=
    eichlerTransvectionFirst_mem_unitaryIsometrySubgroup hBN hψ hβ
  refine ⟨T⁻¹ * d_inv, Subgroup.mul_mem _ (Subgroup.inv_mem _ hT_mem) hd_mem, ?_⟩
  have hTe : T ((1, 0), 0) = v' :=
    Prod.ext (Prod.ext hv'_fst.symm (by simp [T])) (by simp [T, v', d_inv])
  change T.symm v' = ((1, 0), 0)
  rw [← hTe, LinearEquiv.symm_apply_apply]

/-- Case 2 of hyperbolic-pair transitivity: any isotropic vector `v = ((α, β), w)` in `H(c) ⊥ N`
whose second coordinate `β` is a unit can be mapped to `((1, 0), 0)` by a unitary automorphism. -/
theorem exists_unitary_fixing_first_of_isUnit_snd {c : R} (hc₀ : c ≠ 0) {u_c : Rˣ}
    (huc : star c = (u_c : R) * c) {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale : ∀ x y : N, c ∣ B_N x y) {v : (R × R) × N}
    (hv : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v v = 0) (hβ : IsUnit v.1.2) :
    ∃ g : ((R × R) × N) ≃ₗ[R] ((R × R) × N),
      g ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup ∧
        g v = ((1, 0), 0) := by
  let S := orthHyperbolicSwap N u_c
  have hS_mem :
      S ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup :=
    orthHyperbolicSwap_mem_unitaryIsometrySubgroup huc B_N
  have hSv_iso : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (S v) (S v) = 0 := by
    rw [LinearMap.mem_unitaryIsometrySubgroup_iff.mp hS_mem v v, hv]
  have hSv_fst : IsUnit (S v).1.1 := by simpa [S] using hβ
  obtain ⟨g₁, hg₁_mem, hg₁_eq⟩ :=
    exists_unitary_fixing_first_of_isUnit_fst hc₀ hBN hscale hSv_iso hSv_fst
  refine ⟨g₁ * S, Subgroup.mul_mem _ hg₁_mem hS_mem, ?_⟩
  rw [mul_apply_eq_comp, hg₁_eq]

/-- Transitivity of `U(H(c) ⊥ B_N)` on hyperbolic pairs `(v₁, v₂)` of scale `c` over an involutive
local integral domain `R` under the scale and trace-norm bounds. -/
theorem exists_unitary_sending_hyperbolic_pair [IsLocalRing R] {c : R} (hc₀ : c ≠ 0)
    (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c) {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale : ∀ x y : N, c ∣ B_N x y)
    (htrace : ∀ z : N, ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c))
    {v₁ v₂ : (R × R) × N}
    (hv₁ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v₁ v₁ = 0)
    (hv₂ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v₂ v₂ = 0)
    (hv₁₂ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v₁ v₂ = c) :
    ∃ g : ((R × R) × N) ≃ₗ[R] ((R × R) × N),
      g ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup ∧
        g v₁ = ((1, 0), 0) ∧ g v₂ = ((0, 1), 0) := by
  obtain ⟨u_c, huc_eq⟩ := huc
  have hc_star₀ : star c ≠ 0 := star_ne_zero.mpr hc₀
  have hscale_star : ∀ x y : N, star c ∣ B_N x y := fun x y ↦ by
    obtain ⟨q, hq⟩ := hscale x y
    refine ⟨(↑u_c⁻¹ : R) * q, ?_⟩
    rw [hq, huc_eq]
    calc
      c * q = ((u_c : R) * (↑u_c⁻¹ : R)) * (c * q) := by rw [u_c.mul_inv, one_mul]
      _ = (u_c : R) * c * ((↑u_c⁻¹ : R) * q) := by ring
  have h_step₁ : ∃ g₁ : ((R × R) × N) ≃ₗ[R] ((R × R) × N),
      g₁ ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup ∧
        g₁ v₁ = ((1, 0), 0) := by
    by_cases hα : IsUnit v₁.1.1
    · exact exists_unitary_fixing_first_of_isUnit_fst hc₀ hBN hscale hv₁ hα
    · by_cases hβ : IsUnit v₁.1.2
      · exact exists_unitary_fixing_first_of_isUnit_snd hc₀ huc_eq hBN hscale hv₁ hβ
      · obtain ⟨q, hq_eq⟩ := hscale v₁.2 v₂.2
        have hsum_one : (star v₁.1.1 * v₂.1.2 + star v₁.1.2 * (u_c : R) * v₂.1.1) + q = 1 := by
          apply mul_left_cancel₀ hc₀
          have hpair := hv₁₂
          rw [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, huc_eq, hq_eq] at hpair
          linear_combination hpair
        have hnot_t₁ : ¬ IsUnit (star v₁.1.1 * v₂.1.2) := fun hu ↦
          hα (isUnit_star.mp (isUnit_of_mul_isUnit_left hu))
        have hnot_t₂ : ¬ IsUnit (star v₁.1.2 * (u_c : R) * v₂.1.1) := fun hu ↦
          hβ (isUnit_star.mp (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)))
        have hnot_lhs : ¬ IsUnit (star v₁.1.1 * v₂.1.2 + star v₁.1.2 * (u_c : R) * v₂.1.1) :=
          fun hu ↦ (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).elim hnot_t₁ hnot_t₂
        have hq_unit : IsUnit q :=
          (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum_one.symm ▸ isUnit_one)).resolve_left
            hnot_lhs
        obtain ⟨φ₂, hφ₂⟩ := exists_linearMap_mul_eq_of_dvd B_N v₂.2 hc_star₀
          (fun y ↦ hscale_star v₂.2 y)
        have hφ₂_w₁ : φ₂ v₁.2 = star q := by
          apply mul_left_cancel₀ hc_star₀
          rw [← hφ₂ v₁.2, ← hBN.eq v₁.2 v₂.2, starRingEnd_apply, hq_eq, star_mul, mul_comm]
        obtain ⟨γ₀, hγ₀⟩ := htrace v₂.2
        have hγ₂ : B_N v₂.2 v₂.2 + StarAlgebra.starTrace ((-γ₀) * c) = 0 := by
          rw [hγ₀, neg_mul, map_neg, add_neg_cancel]
        let T₂ := eichlerTransvection v₂.2 (-γ₀) φ₂
        have hT₂_mem :
            T₂ ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup :=
          eichlerTransvection_mem_unitaryIsometrySubgroup hBN hφ₂ hγ₂
        have hT₂_iso :
            LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (T₂ v₁) (T₂ v₁) = 0 := by
          rw [LinearMap.mem_unitaryIsometrySubgroup_iff.mp hT₂_mem v₁ v₁, hv₁]
        have hT₂_fst : IsUnit (T₂ v₁).1.1 := by
          change IsUnit (v₁.1.1 + v₁.1.2 * star (-γ₀) - φ₂ v₁.2)
          rw [hφ₂_w₁]
          have h_neg_q : IsUnit (-star q) := (isUnit_star.mpr hq_unit).neg
          have hdecomp :
              -(v₁.1.1 + v₁.1.2 * star (-γ₀)) + (v₁.1.1 + v₁.1.2 * star (-γ₀) - star q) =
                -star q := by ring
          refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
            (hdecomp.symm ▸ h_neg_q)).resolve_left fun hu_neg ↦ ?_
          have hu_pos : IsUnit (v₁.1.1 + v₁.1.2 * star (-γ₀)) := by
            simpa only [neg_neg] using hu_neg.neg
          rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu_pos with hu₁ | hu₂
          · exact hα hu₁
          · exact hβ (isUnit_of_mul_isUnit_left hu₂)
        obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ :=
          exists_unitary_fixing_first_of_isUnit_fst hc₀ hBN hscale hT₂_iso hT₂_fst
        refine ⟨g₀ * T₂, Subgroup.mul_mem _ hg₀_mem hT₂_mem, ?_⟩
        rw [mul_apply_eq_comp, hg₀_eq]
  obtain ⟨g₁, hg₁_mem, hg₁_v₁⟩ := h_step₁
  let v₂' := g₁ v₂
  have hv₂'_pair : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N ((1, 0), 0) v₂' = c := by
    rw [← hg₁_v₁, LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg₁_mem v₁ v₂, hv₁₂]
  have hv₂'_snd : v₂'.1.2 = 1 := by
    apply mul_left_cancel₀ hc₀
    have hp := hv₂'_pair
    simp only [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, star_one, star_zero,
      one_mul, zero_mul, add_zero, map_zero, LinearMap.zero_apply] at hp
    exact hp.trans (mul_one c).symm
  have hv₂'_iso : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N v₂' v₂' = 0 := by
    rw [LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg₁_mem v₂ v₂, hv₂]
  obtain ⟨φ', hφ'⟩ := exists_linearMap_mul_eq_of_dvd B_N v₂'.2 hc_star₀
    (fun y ↦ hscale_star v₂'.2 y)
  have hγ' : B_N v₂'.2 v₂'.2 + StarAlgebra.starTrace (star v₂'.1.1 * c) = 0 := by
    have hexp := hv₂'_iso
    rw [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_diag_eq_starTrace, hv₂'_snd,
      mul_one] at hexp
    linear_combination hexp
  let Tf := eichlerTransvection v₂'.2 (star v₂'.1.1) φ'
  have hTf_mem :
      Tf ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N).unitaryIsometrySubgroup :=
    eichlerTransvection_mem_unitaryIsometrySubgroup hBN hφ' hγ'
  refine ⟨Tf⁻¹ * g₁, Subgroup.mul_mem _ (Subgroup.inv_mem _ hTf_mem) hg₁_mem, ?_, ?_⟩
  · rw [mul_apply_eq_comp, hg₁_v₁]
    have hTfe : Tf ((1, 0), 0) = ((1, 0), 0) := eichlerTransvection_apply_e _ _ _
    change Tf.symm ((1, 0), 0) = ((1, 0), 0)
    nth_rw 1 [← hTfe]
    exact LinearEquiv.symm_apply_apply Tf ((1, 0), 0)
  · have hTff : Tf ((0, 1), 0) = v₂' :=
      Prod.ext (Prod.ext (by simp [Tf]) hv₂'_snd.symm) (by simp [Tf])
    change Tf.symm v₂' = ((0, 1), 0)
    rw [← hTff, LinearEquiv.symm_apply_apply]

end LocalDomainPairTransitivity

section CancellationTheorems

/-- Composing any sesquilinear isometry `Φ : H(c) ⊥ B_M ≃ H(c) ⊥ B_N` with a unitary automorphism
of `H(c) ⊥ B_N` produces an isometry `Ψ` fixing both hyperbolic basis vectors `((1, 0), 0)` and
`((0, 1), 0)` and mapping `{0} × M` onto `{0} × N`. -/
theorem exists_isometry_fixing_hyperbolic_basis {R M N : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [StarRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (hc₀ : c ≠ 0) (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c)
    {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale : ∀ x y : N, c ∣ B_N x y)
    (htrace : ∀ z : N, ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c))
    (Φ : ((R × R) × M) ≃ₗ[R] ((R × R) × N))
    (hΦ : ∀ u v : (R × R) × M,
      LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ u) (Φ v) =
        LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M u v) :
    ∃ Ψ : ((R × R) × M) ≃ₗ[R] ((R × R) × N),
      (∀ u v : (R × R) × M,
        LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Ψ u) (Ψ v) =
          LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M u v) ∧
      Ψ ((1, 0), 0) = ((1, 0), 0) ∧
      Ψ ((0, 1), 0) = ((0, 1), 0) ∧
      (∀ m : M, (Ψ ((0, 0), m)).1 = (0, 0)) ∧
      (∀ n : N, (Ψ.symm ((0, 0), n)).1 = (0, 0)) := by
  have hv₁ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ ((1, 0), 0)) (Φ ((1, 0), 0)) =
      0 := by simp [hΦ]
  have hv₂ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ ((0, 1), 0)) (Φ ((0, 1), 0)) =
      0 := by simp [hΦ]
  have hv₁₂ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ ((1, 0), 0)) (Φ ((0, 1), 0)) =
      c := by simp [hΦ]
  obtain ⟨g, hg_mem, hg_e, hg_f⟩ :=
    exists_unitary_sending_hyperbolic_pair hc₀ huc hBN hscale htrace hv₁ hv₂ hv₁₂
  let Ψ := Φ.trans g
  have hΨ_iso : ∀ u v : (R × R) × M,
      LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Ψ u) (Ψ v) =
        LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M u v := fun u v ↦ by
    simp only [Ψ, LinearEquiv.trans_apply]
    rw [LinearMap.mem_unitaryIsometrySubgroup_iff.mp hg_mem (Φ u) (Φ v), hΦ u v]
  have hΨ_e : Ψ ((1, 0), 0) = ((1, 0), 0) := hg_e
  have hΨ_f : Ψ ((0, 1), 0) = ((0, 1), 0) := hg_f
  have hc_star₀ : star c ≠ 0 := star_ne_zero.mpr hc₀
  have hΨ_orth_m : ∀ m : M, (Ψ ((0, 0), m)).1 = (0, 0) := fun m ↦ by
    have hp₁ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N ((1, 0), 0) (Ψ ((0, 0), m)) =
        0 := by simp [← hΨ_e, hΨ_iso]
    have hp₂ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N ((0, 1), 0) (Ψ ((0, 0), m)) =
        0 := by simp [← hΨ_f, hΨ_iso]
    simp only [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, star_one, star_zero,
      one_mul, zero_mul, add_zero, zero_add, map_zero, LinearMap.zero_apply] at hp₁ hp₂
    exact Prod.ext ((mul_eq_zero.mp hp₂).resolve_left hc_star₀)
      ((mul_eq_zero.mp hp₁).resolve_left hc₀)
  have hΨ_orth_n : ∀ n : N, (Ψ.symm ((0, 0), n)).1 = (0, 0) := fun n ↦ by
    have hp₁ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M ((1, 0), 0)
        (Ψ.symm ((0, 0), n)) = 0 := by simp [← hΨ_iso, hΨ_e]
    have hp₂ : LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M ((0, 1), 0)
        (Ψ.symm ((0, 0), n)) = 0 := by simp [← hΨ_iso, hΨ_f]
    simp only [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, star_one, star_zero,
      one_mul, zero_mul, add_zero, zero_add, map_zero, LinearMap.zero_apply] at hp₁ hp₂
    exact Prod.ext ((mul_eq_zero.mp hp₂).resolve_left hc_star₀)
      ((mul_eq_zero.mp hp₁).resolve_left hc₀)
  exact ⟨Ψ, hΨ_iso, hΨ_e, hΨ_f, hΨ_orth_m, hΨ_orth_n⟩

/-- **Integral Hyperbolic Plane Cancellation Theorem** (Jacobowitz 1962, Theorem 9.3): over an
involutive local integral domain `R`, if `c ≠ 0` satisfies `star c = u_c * c` for a unit
`u_c : Rˣ`, `(N, B_N)` is Hermitian with scale bound `∀ x y, c ∣ B_N x y` and trace-norm bound
`∀ z, ∃ γ, B_N z z = StarAlgebra.starTrace (γ * c)`, and `H(c) ⊥ B_M ≃ H(c) ⊥ B_N` via an
`R`-linear sesquilinear isometry `Φ`, then `(M, B_M)` and `(N, B_N)` are isometric via an
`R`-linear isomorphism `θ : M ≃ₗ[R] N`. -/
theorem hyperbolic_plane_cancellation {R M N : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [StarRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (hc₀ : c ≠ 0) (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c)
    {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale : ∀ x y : N, c ∣ B_N x y)
    (htrace : ∀ z : N, ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c))
    (Φ : ((R × R) × M) ≃ₗ[R] ((R × R) × N))
    (hΦ : ∀ u v : (R × R) × M,
      LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ u) (Φ v) =
        LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M u v) :
    ∃ θ : M ≃ₗ[R] N, ∀ x y : M, B_N (θ x) (θ y) = B_M x y := by
  obtain ⟨Ψ, hΨ_iso, -, -, hΨ_m, hΨ_n⟩ :=
    exists_isometry_fixing_hyperbolic_basis hc₀ huc hBN hscale htrace Φ hΦ
  have hΨ_eta_m : ∀ m : M, Ψ ((0, 0), m) = ((0, 0), (Ψ ((0, 0), m)).2) := fun m ↦
    Prod.ext (hΨ_m m) rfl
  have hΨ_eta_n : ∀ n : N, Ψ.symm ((0, 0), n) = ((0, 0), (Ψ.symm ((0, 0), n)).2) := fun n ↦
    Prod.ext (hΨ_n n) rfl
  refine ⟨{
    toLinearMap := (LinearMap.snd R (R × R) N).comp (Ψ.toLinearMap.comp (LinearMap.inr R (R × R) M))
    invFun := fun n ↦ (Ψ.symm ((0, 0), n)).2
    left_inv := fun m ↦ by
      change (Ψ.symm ((0, 0), (Ψ ((0, 0), m)).2)).2 = m
      rw [← hΨ_eta_m m, LinearEquiv.symm_apply_apply]
    right_inv := fun n ↦ by
      change (Ψ ((0, 0), (Ψ.symm ((0, 0), n)).2)).2 = n
      rw [← hΨ_eta_n n, LinearEquiv.apply_symm_apply]
  }, fun x y ↦ ?_⟩
  change B_N (Ψ ((0, 0), x)).2 (Ψ ((0, 0), y)).2 = B_M x y
  have hiso := hΨ_iso ((0, 0), x) ((0, 0), y)
  rw [hΨ_eta_m x, hΨ_eta_m y] at hiso
  simpa using hiso

/-- `H(c) ⊥ B_N` inherits the `c`-scale bound whenever `star c = u_c * c` and `B_N` satisfies the
`c`-scale bound, enabling iterated hyperbolic plane cancellation. -/
theorem orthSumSesq_scaledHyperbolicForm_dvd {R N : Type*} [CommRing R] [StarRing R]
    [AddCommGroup N] [Module R N] {c : R} (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c)
    {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hscale : ∀ x y : N, c ∣ B_N x y) (x y : (R × R) × N) :
    c ∣ LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N x y := by
  obtain ⟨u_c, huc_eq⟩ := huc
  rw [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_apply, huc_eq]
  exact dvd_add ⟨star x.1.1 * y.1.2 + star x.1.2 * (u_c : R) * y.1.1, by ring⟩ (hscale x.2 y.2)

/-- `H(c) ⊥ B_N` inherits the `Tr(R * c)` trace-norm bound whenever `B_N` satisfies it. -/
theorem orthSumSesq_scaledHyperbolicForm_exists_starTrace {R N : Type*} [CommRing R] [StarRing R]
    [AddCommGroup N] [Module R N] {c : R} {B_N : N →ₗ⋆[R] N →ₗ[R] R}
    (htrace : ∀ z : N, ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c)) (z : (R × R) × N) :
    ∃ γ : R, LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N z z =
      StarAlgebra.starTrace (γ * c) := by
  obtain ⟨γ_N, hγ_N⟩ := htrace z.2
  refine ⟨star z.1.1 * z.1.2 + γ_N, ?_⟩
  rw [LinearMap.orthSumSesq_apply, scaledHyperbolicForm_diag_eq_starTrace, hγ_N, add_mul, map_add]
  congr 1
  ring_nf

end CancellationTheorems

end HyperbolicCancellation

/-! ### Trace-Surjectivity Specializations and Vector-Space Witt Cancellation -/

section WittCorollaries

/-- Self-adjoint scalars pull out of `StarAlgebra.starTrace`: if `IsSelfAdjoint s`, then
`StarAlgebra.starTrace (s * u) = s * StarAlgebra.starTrace u`. -/
theorem starTrace_mul_of_isSelfAdjoint {R : Type*} [CommRing R] [StarRing R] {s : R}
    (hs : IsSelfAdjoint s) (u : R) :
    StarAlgebra.starTrace (s * u) = s * StarAlgebra.starTrace u := by
  rw [StarAlgebra.starTrace_apply, StarAlgebra.starTrace_apply, star_mul, hs.star_eq]
  ring

/-- Whenever `∃ u : R, StarAlgebra.starTrace u = 1`, every Hermitian `R`-module `(N, B_N)` with
`∀ z, c ∣ B_N z z` automatically satisfies the trace-norm bound `B_N z z ∈ Tr(R * c)`. -/
theorem exists_starTrace_mul_eq_of_starTrace_eq_one {R N : Type*} [CommRing R] [StarRing R]
    [AddCommGroup N] [Module R N] {c : R} {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale_diag : ∀ z : N, c ∣ B_N z z) (htr₁ : ∃ u : R, StarAlgebra.starTrace u = 1) (z : N) :
    ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c) := by
  obtain ⟨u, hu⟩ := htr₁
  obtain ⟨q, hq⟩ := hscale_diag z
  have hsa : IsSelfAdjoint (B_N z z) := by
    rw [isSelfAdjoint_iff]
    simpa [starRingEnd_apply] using hBN.eq z z
  refine ⟨q * u, ?_⟩
  have hmul : (q * u) * c = B_N z z * u := by
    rw [hq]
    ring
  rw [hmul, starTrace_mul_of_isSelfAdjoint hsa u, hu, mul_one]

/-- Ramified sub-trace criterion: if `m = StarAlgebra.starTrace u ≠ 0` in an integral domain `R`
and `m * c ∣ B_N z z` for a Hermitian form `B_N`, then `B_N z z ∈ Tr(R * c)`. -/
theorem exists_starTrace_mul_eq_of_dvd_mul_trace {R N : Type*} [CommRing R] [IsDomain R]
    [StarRing R] [AddCommGroup N] [Module R N] {c u : R} (hm₀ : StarAlgebra.starTrace u ≠ 0)
    {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hdvd : ∀ z : N, StarAlgebra.starTrace u * c ∣ B_N z z) (z : N) :
    ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c) := by
  let m := StarAlgebra.starTrace u
  obtain ⟨q, hq⟩ := hdvd z
  have hm_sa : IsSelfAdjoint m := StarAlgebra.isSelfAdjoint_starTrace u
  have hcq_sa : IsSelfAdjoint (c * q) := by
    rw [isSelfAdjoint_iff]
    apply mul_left_cancel₀ hm₀
    have hz_sa : star (B_N z z) = B_N z z := by simpa [starRingEnd_apply] using hBN.eq z z
    have hmc : B_N z z = m * (c * q) := by
      change B_N z z = StarAlgebra.starTrace u * c * q at hq
      change B_N z z = StarAlgebra.starTrace u * (c * q)
      linear_combination hq
    rw [hmc, star_mul, hm_sa.star_eq, mul_comm (star (c * q)) m] at hz_sa
    exact hz_sa
  refine ⟨q * u, ?_⟩
  have hmul : (q * u) * c = (c * q) * u := by ring
  rw [hmul, starTrace_mul_of_isSelfAdjoint hcq_sa u, hq]
  ring

/-- Unramified hyperbolic plane cancellation over a local integral domain `R` admitting an element
of trace `1`. -/
theorem hyperbolic_plane_cancellation_of_starTrace_eq_one {R M N : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [StarRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (hc₀ : c ≠ 0) (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c)
    (htr₁ : ∃ u : R, StarAlgebra.starTrace u = 1) {B_M : M →ₗ⋆[R] M →ₗ[R] R}
    {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm) (hscale : ∀ x y : N, c ∣ B_N x y)
    (Φ : ((R × R) × M) ≃ₗ[R] ((R × R) × N))
    (hΦ : ∀ u v : (R × R) × M,
      LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ u) (Φ v) =
        LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M u v) :
    ∃ θ : M ≃ₗ[R] N, ∀ x y : M, B_N (θ x) (θ y) = B_M x y :=
  hyperbolic_plane_cancellation hc₀ huc hBN hscale
    (exists_starTrace_mul_eq_of_starTrace_eq_one hBN (fun z ↦ hscale z z) htr₁) Φ hΦ

/-- Nondyadic hyperbolic plane cancellation over a local integral domain `R` in which `2` is a
unit (`IsUnit (2 : R)`). -/
theorem hyperbolic_plane_cancellation_of_isUnit_two {R M N : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [StarRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h2 : IsUnit (2 : R)) {c : R} (hc₀ : c ≠ 0) (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c)
    {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale : ∀ x y : N, c ∣ B_N x y) (Φ : ((R × R) × M) ≃ₗ[R] ((R × R) × N))
    (hΦ : ∀ u v : (R × R) × M,
      LinearMap.orthSumSesq (scaledHyperbolicForm c) B_N (Φ u) (Φ v) =
        LinearMap.orthSumSesq (scaledHyperbolicForm c) B_M u v) :
    ∃ θ : M ≃ₗ[R] N, ∀ x y : M, B_N (θ x) (θ y) = B_M x y := by
  let u₂ : Rˣ := h2.unit
  have hu₂_val : (u₂ : R) = 2 := IsUnit.unit_spec h2
  have htr₁ : ∃ u : R, StarAlgebra.starTrace u = 1 := by
    refine ⟨(↑u₂⁻¹ : R), ?_⟩
    have h2_inv_sa : star (↑u₂⁻¹ : R) = (↑u₂⁻¹ : R) := by
      apply mul_left_cancel₀ h2.ne_zero
      have hmul : (2 : R) * (↑u₂⁻¹ : R) = 1 := by rw [← hu₂_val, u₂.mul_inv]
      have hst := congrArg star hmul
      rw [star_mul, star_ofNat, star_one, mul_comm] at hst
      exact hst.trans hmul.symm
    rw [StarAlgebra.starTrace_apply, h2_inv_sa, ← two_mul, ← hu₂_val, u₂.mul_inv]
  exact hyperbolic_plane_cancellation_of_starTrace_eq_one hc₀ huc htr₁ hBN hscale Φ hΦ

/-- Vector-space Witt hyperbolic plane cancellation over any field `E` with involution satisfying
`(2 : E) ≠ 0 ∨ ∃ x : E, star x ≠ x`. -/
theorem witt_hyperbolic_cancellation_field {E M N : Type*} [Field E] [StarRing E]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    (hE : (2 : E) ≠ 0 ∨ ∃ x : E, star x ≠ x) {B_M : M →ₗ⋆[E] M →ₗ[E] E}
    {B_N : N →ₗ⋆[E] N →ₗ[E] E} (hBN : B_N.IsSymm)
    (Φ : ((E × E) × M) ≃ₗ[E] ((E × E) × N))
    (hΦ : ∀ u v : (E × E) × M,
      LinearMap.orthSumSesq (scaledHyperbolicForm (1 : E)) B_N (Φ u) (Φ v) =
        LinearMap.orthSumSesq (scaledHyperbolicForm (1 : E)) B_M u v) :
    ∃ θ : M ≃ₗ[E] N, ∀ x y : M, B_N (θ x) (θ y) = B_M x y := by
  have hex_ne : ∃ x₀ : E, StarAlgebra.starTrace x₀ ≠ 0 := by
    rcases hE with h2 | ⟨x, hx⟩
    · refine ⟨1, ?_⟩
      rw [StarAlgebra.starTrace_apply, star_one, one_add_one_eq_two]
      exact h2
    · by_cases h2 : (2 : E) = 0
      · refine ⟨x, fun h0 ↦ hx ?_⟩
        rw [StarAlgebra.starTrace_apply] at h0
        have hsum : x + x = 0 := by rw [← two_mul, h2, zero_mul]
        linear_combination h0 - hsum
      · refine ⟨1, ?_⟩
        rw [StarAlgebra.starTrace_apply, star_one, one_add_one_eq_two]
        exact h2
  obtain ⟨x₀, hx₀⟩ := hex_ne
  let t := StarAlgebra.starTrace x₀
  have ht_inv_sa : IsSelfAdjoint t⁻¹ := by
    rw [isSelfAdjoint_iff, star_inv₀, (StarAlgebra.isSelfAdjoint_starTrace x₀).star_eq]
  have htr₁ : ∃ u : E, StarAlgebra.starTrace u = 1 := by
    refine ⟨t⁻¹ * x₀, ?_⟩
    rw [starTrace_mul_of_isSelfAdjoint ht_inv_sa x₀]
    exact inv_mul_cancel₀ hx₀
  exact hyperbolic_plane_cancellation_of_starTrace_eq_one one_ne_zero ⟨1, by simp⟩ htr₁ hBN
    (fun _ _ ↦ one_dvd _) Φ hΦ

end WittCorollaries

/-! ### Concrete Integral Witnesses and Dyadic Sharpness -/

section WitnessesAndSharpness

/-- Over every commutative star ring `R`, `⟨1⟩ ⊥ H(1)` is isometric to `⟨1⟩ ⊥ (⟨1⟩ ⊥ ⟨-1⟩)` via
`(a, (x, y)) ↦ (a + x, (a - y, a + x - y))`. -/
theorem exists_isometry_orth_rankOne_scaledHyperbolic (R : Type*) [CommRing R] [StarRing R] :
    ∃ F : (R × (R × R)) ≃ₗ[R] (R × (R × R)),
      ∀ p₁ p₂ : R × (R × R),
        LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
          (LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
            (rankOneHermitianForm (-1 : R))) (F p₁) (F p₂) =
          LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
            (scaledHyperbolicForm (1 : R)) p₁ p₂ := by
  refine ⟨{
    toFun := fun p ↦ (p.1 + p.2.1, (p.1 - p.2.2, p.1 + p.2.1 - p.2.2))
    invFun := fun q ↦ (q.1 + q.2.1 - q.2.2, (q.2.2 - q.2.1, q.1 - q.2.2))
    left_inv := fun p ↦ Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    right_inv := fun q ↦ Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    map_add' := fun p₁ p₂ ↦ Prod.ext
      (by
        simp only [Prod.fst_add, Prod.snd_add]
        ring)
      (Prod.ext
        (by
          simp only [Prod.fst_add, Prod.snd_add]
          ring)
        (by
          simp only [Prod.fst_add, Prod.snd_add]
          ring))
    map_smul' := fun r p ↦ Prod.ext
      (by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring)
      (Prod.ext
        (by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring)
        (by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring))
  }, fun p₁ p₂ ↦ ?_⟩
  change LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
      (LinearMap.orthSumSesq (rankOneHermitianForm (1 : R)) (rankOneHermitianForm (-1 : R)))
      (p₁.1 + p₁.2.1, (p₁.1 - p₁.2.2, p₁.1 + p₁.2.1 - p₁.2.2))
      (p₂.1 + p₂.2.1, (p₂.1 - p₂.2.2, p₂.1 + p₂.2.1 - p₂.2.2)) =
    LinearMap.orthSumSesq (rankOneHermitianForm (1 : R)) (scaledHyperbolicForm (1 : R)) p₁ p₂
  simp only [LinearMap.orthSumSesq_apply, rankOneHermitianForm_apply, scaledHyperbolicForm_apply,
    star_add, star_sub, star_one]
  ring

/-- Whenever `1 ∉ Set.range StarAlgebra.starTrace`, the even hyperbolic plane `H(1)` and the odd
indefinite plane `⟨1⟩ ⊥ ⟨-1⟩` are not isometric over `R` (so `⟨1⟩` fails orthogonal cancellation).
-/
theorem not_exists_isometry_scaledHyperbolic_oddPlane {R : Type*} [CommRing R] [StarRing R]
    (h1 : (1 : R) ∉ Set.range (StarAlgebra.starTrace (E := R))) :
    ¬ ∃ θ : (R × R) ≃ₗ[R] (R × R),
      ∀ x y : R × R,
        LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
          (rankOneHermitianForm (-1 : R)) (θ x) (θ y) =
          scaledHyperbolicForm (1 : R) x y := by
  rintro ⟨θ, hθ⟩
  apply h1
  let u := θ.symm (1, 0)
  refine ⟨star u.1 * 1 * u.2, ?_⟩
  have hdiag := hθ u u
  rw [LinearEquiv.apply_symm_apply, scaledHyperbolicForm_diag_eq_starTrace] at hdiag
  simpa using hdiag.symm

private lemma dyadic_witness_pack {R : Type} [CommRing R] [StarRing R] (hnot2 : ¬ IsUnit (2 : R))
    (htriv : ∀ x : R, star x = x) :
    ¬ IsUnit (2 : R) ∧
      (∃ F : (R × (R × R)) ≃ₗ[R] (R × (R × R)),
        ∀ p₁ p₂ : R × (R × R),
          LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
            (LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
              (rankOneHermitianForm (-1 : R))) (F p₁) (F p₂) =
            LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
              (scaledHyperbolicForm (1 : R)) p₁ p₂) ∧
      ¬ ∃ θ : (R × R) ≃ₗ[R] (R × R),
        ∀ x y : R × R,
          LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
            (rankOneHermitianForm (-1 : R)) (θ x) (θ y) =
            scaledHyperbolicForm (1 : R) x y := by
  refine ⟨hnot2, exists_isometry_orth_rankOne_scaledHyperbolic R,
    not_exists_isometry_scaledHyperbolic_oddPlane fun ⟨x, hx⟩ ↦ hnot2 ?_⟩
  rw [StarAlgebra.starTrace_apply, htriv x, ← two_mul] at hx
  exact ⟨⟨2, x, hx, by rw [mul_comm, hx]⟩, rfl⟩

/-- Dyadic local-ring witness over `ℤ_{(2)} = Localization.AtPrime (Ideal.span {(2 : ℤ)})`: there
exists a local integral domain `(R, star)` with `¬ IsUnit (2 : R)` in which `⟨1⟩ ⊥ H(1) ≃ ⟨1⟩ ⊥
(⟨1⟩ ⊥ ⟨-1⟩)` holds, while `H(1) ≄ ⟨1⟩ ⊥ ⟨-1⟩`. -/
theorem exists_dyadic_local_cancellation_failure_rank_one :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : StarRing R),
      ¬ IsUnit (2 : R) ∧
      (∃ F : (R × (R × R)) ≃ₗ[R] (R × (R × R)),
        ∀ p₁ p₂ : R × (R × R),
          LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
            (LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
              (rankOneHermitianForm (-1 : R))) (F p₁) (F p₂) =
            LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
              (scaledHyperbolicForm (1 : R)) p₁ p₂) ∧
      ¬ ∃ θ : (R × R) ≃ₗ[R] (R × R),
        ∀ x y : R × R,
          LinearMap.orthSumSesq (rankOneHermitianForm (1 : R))
            (rankOneHermitianForm (-1 : R)) (θ x) (θ y) =
            scaledHyperbolicForm (1 : R) x y := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have _ : P.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  let R := Localization.AtPrime P
  have hnot2 : ¬ IsUnit (2 : R) := by
    have hmap : (algebraMap ℤ R) 2 = (2 : R) := map_ofNat (algebraMap ℤ R) 2
    rw [← hmap, IsLocalization.AtPrime.isUnit_to_map_iff R P 2]
    exact fun hmem ↦ hmem (Ideal.mem_span_singleton_self (2 : ℤ))
  exact ⟨R, inferInstance, inferInstance, inferInstance, starRingOfComm,
    @dyadic_witness_pack R inferInstance starRingOfComm hnot2 (fun _ ↦ rfl)⟩

/-- Over any nontrivial commutative star ring `R`, `eichlerTransvection` on `H(1) ⊥ ⟨2⟩` with
`w = 1`, `γ = -1`, `φ = 2 • id` gives a non-identity unitary automorphism. -/
theorem exists_eichlerTransvection_ne_one (R : Type*) [CommRing R] [StarRing R] [Nontrivial R] :
    ∃ g : ((R × R) × R) ≃ₗ[R] ((R × R) × R),
      g ≠ 1 ∧
      g ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm (1 : R))
        (rankOneHermitianForm (2 : R))).unitaryIsometrySubgroup := by
  let φ : R →ₗ[R] R := (2 : R) • LinearMap.id
  let g := eichlerTransvection (1 : R) (-1 : R) φ
  refine ⟨g, fun h1 ↦ ?_, ?_⟩
  · have hf : (1 : R) = 0 := by
      simpa [g] using congrArg Prod.snd (DFunLike.congr_fun h1 ((0, 1), 0))
    exact one_ne_zero hf
  · refine eichlerTransvection_mem_unitaryIsometrySubgroup
      (isSymm_rankOneHermitianForm (IsSelfAdjoint.natCast 2)) (fun m ↦ ?_) ?_
    · simp only [rankOneHermitianForm_apply, star_one, one_mul, φ, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul]
    · simp only [rankOneHermitianForm_apply, star_one, one_mul, mul_one,
        StarAlgebra.starTrace_apply, star_neg]
      ring

/-- Over any nontrivial commutative star ring `R`, `eichlerTransvectionFirst` on `H(1) ⊥ ⟨2⟩` with
`w = 1`, `β = -1`, `ψ = 2 • id` gives a non-identity unitary automorphism. -/
theorem exists_eichlerTransvectionFirst_ne_one (R : Type*) [CommRing R] [StarRing R]
    [Nontrivial R] :
    ∃ g : ((R × R) × R) ≃ₗ[R] ((R × R) × R),
      g ≠ 1 ∧
      g ∈ (LinearMap.orthSumSesq (scaledHyperbolicForm (1 : R))
        (rankOneHermitianForm (2 : R))).unitaryIsometrySubgroup := by
  let ψ : R →ₗ[R] R := (2 : R) • LinearMap.id
  let g := eichlerTransvectionFirst (1 : R) (-1 : R) ψ
  refine ⟨g, fun h1 ↦ ?_, ?_⟩
  · have he : (1 : R) = 0 := by
      simpa [g] using congrArg Prod.snd (DFunLike.congr_fun h1 ((1, 0), 0))
    exact one_ne_zero he
  · refine eichlerTransvectionFirst_mem_unitaryIsometrySubgroup
      (isSymm_rankOneHermitianForm (IsSelfAdjoint.natCast 2)) (fun m ↦ ?_) ?_
    · simp only [rankOneHermitianForm_apply, star_one, one_mul, ψ, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul]
    · simp only [rankOneHermitianForm_apply, star_one, one_mul, mul_one,
        StarAlgebra.starTrace_apply, star_neg]
      ring

/-- Over `ℤ`, along the odd-norm vector `w = 1` of `⟨1⟩`, no choice of `γ : ℤ` and `φ : ℤ →ₗ[ℤ] ℤ`
makes `eichlerTransvection 1 γ φ` unitary for `H(1) ⊥ ⟨1⟩`. -/
theorem exists_not_eichlerTransvection_unitary_of_odd_norm :
    ∀ (γ : ℤ) (φ : ℤ →ₗ[ℤ] ℤ),
      eichlerTransvection (1 : ℤ) γ φ ∉
        (LinearMap.orthSumSesq (scaledHyperbolicForm (1 : ℤ))
          (rankOneHermitianForm (1 : ℤ))).unitaryIsometrySubgroup := by
  intro γ φ hg
  have hiff := (eichlerTransvection_mem_unitaryIsometrySubgroup_iff
    (isSymm_rankOneHermitianForm (IsSelfAdjoint.one ℤ))).mp hg
  have htr := hiff.2
  simp only [rankOneHermitianForm_apply, mul_one, StarAlgebra.starTrace_apply, star_trivial] at htr
  omega

/-- Over `ℤ`, `hyperbolicScale (-1)` is a non-identity unitary automorphism of `H(c)`. -/
theorem exists_hyperbolicScale_ne_one (c : ℤ) :
    ∃ g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ),
      g ≠ 1 ∧ g ∈ (scaledHyperbolicForm c).unitaryIsometrySubgroup := by
  refine ⟨hyperbolicScale (-1 : ℤˣ), fun h ↦ ?_,
    hyperbolicScale_mem_unitaryIsometrySubgroup c (-1 : ℤˣ)⟩
  have h10 : (hyperbolicScale (-1 : ℤˣ) (1, 0)).1 = ((1 : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) (1, 0)).1 :=
    congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simp at h10

/-- Over any nontrivial commutative star ring `R` and self-adjoint `c : R`, `hyperbolicSwap 1` is a
non-identity unitary automorphism of `H(c)`. -/
theorem exists_hyperbolicSwap_ne_one (R : Type*) [CommRing R] [StarRing R] [Nontrivial R] {c : R}
    (hc : IsSelfAdjoint c) :
    ∃ g : (R × R) ≃ₗ[R] (R × R),
      g ≠ 1 ∧ g ∈ (scaledHyperbolicForm c).unitaryIsometrySubgroup := by
  refine ⟨hyperbolicSwap (1 : Rˣ), fun h ↦ ?_,
    hyperbolicSwap_mem_unitaryIsometrySubgroup (by simp [hc.star_eq])⟩
  have h10 : (1 : R) = 0 := by
    simpa using congrArg Prod.snd (DFunLike.congr_fun h ((1 : R), (0 : R)))
  exact one_ne_zero h10

end WitnessesAndSharpness

end HermitianLattices.EichlerTransvections

end
