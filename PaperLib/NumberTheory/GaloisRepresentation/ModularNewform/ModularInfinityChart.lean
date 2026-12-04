module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularJLine

import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Japanese
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.Smooth.Regular

/-!
# The Infinity Chart of the Modular Curve `X₁(L)`

For an integer level `L ≥ 4` and a domain `R` with fraction field `K` in which `(L : R)` is
invertible, this module constructs the affine coordinate ring `Y1InfRing R K L` of the chart at
infinity on `X₁(L)_R` as the integral closure of `R[1/j]` inside the function field
`Y1FunctionField K L`.

## Main Declarations

* `Y1InfRing`: the coordinate ring of the chart at infinity on `X₁(L)_R`.
* `y1InfPolyHom`, `y1InfT`: the structure map `R[X] →ₐ[R] Y1InfRing R K L` sending `X ↦ 1/j`.
* `y1InfAwayEquiv`: the gluing `R`-algebra isomorphism
  `Localization.Away (y1InfT R K L) ≃ₐ[R] Localization.Away (y1JInvariant R L)`.
* `finite_y1InfRing`: finiteness of `Y1InfRing R K L` over `R[X]` when `R` is a Noetherian
  integrally closed domain of characteristic zero.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), V.1–V.2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), Ch. 8 & 10.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart

universe u

/-! ### 1. The Infinity Chart `Y1InfRing`, Integrality, Gluing, and Finiteness -/

section InfinityChart

/-- The `j`-invariant inside the function field `Y1FunctionField K L`. -/
noncomputable def y1JFunc (K : Type u) [Field K] (L : ℕ) [NeZero L] :
    ModularCurveReduction.Y1FunctionField K L :=
  algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L) (y1JInvariant K L)

/-- The reciprocal `t = 1 / j` inside the function field `Y1FunctionField K L`. -/
noncomputable def y1InvJFunc (K : Type u) [Field K] (L : ℕ) [NeZero L]
    [IsDomain (Y1CoordRing K L)] : ModularCurveReduction.Y1FunctionField K L :=
  (y1JFunc K L)⁻¹

theorem y1JFunc_ne_zero (K : Type u) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLK : IsUnit (L : K)) :
    y1JFunc K L ≠ 0 := by
  intro h0
  have htr := transcendental_y1JInvariant K L h4 hLK
  have h0' : (algebraMap (Y1CoordRing K L)
      (ModularCurveReduction.Y1FunctionField K L) (y1JInvariant K L)) = 0 := h0
  exact htr.ne_zero h0'

theorem y1InvJFunc_ne_zero (K : Type u) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    y1InvJFunc K L ≠ 0 :=
  inv_ne_zero (y1JFunc_ne_zero K L h4 hLK)

theorem y1InvJFunc_mul_y1JFunc (K : Type u) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    y1InvJFunc K L * y1JFunc K L = 1 :=
  inv_mul_cancel₀ (y1JFunc_ne_zero K L h4 hLK)

/-- The subring `R[1/j]` inside `Y1FunctionField K L`. -/
noncomputable def y1InvJSubring (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    Subring (ModularCurveReduction.Y1FunctionField K L) :=
  (Polynomial.eval₂RingHom
    ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
    (y1InvJFunc K L)).range

/-- The coordinate ring of the chart at infinity on `X₁(L)_R`, defined as the integral closure of
`R[1/j]` inside the function field `Y1FunctionField K L`. -/
structure Y1InfRing (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] where
  /-- Underlying element of `integralClosure (y1InvJSubring R K L) (Y1FunctionField K L)`. -/
  val : integralClosure (y1InvJSubring R K L) (ModularCurveReduction.Y1FunctionField K L)

/-- Equivalence between `Y1InfRing R K L` and the underlying integral closure subalgebra. -/
def y1InfRingEquivSubalgebra (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    Y1InfRing R K L ≃
      integralClosure (y1InvJSubring R K L) (ModularCurveReduction.Y1FunctionField K L) where
  toFun := Y1InfRing.val
  invFun := Y1InfRing.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instCommRingY1InfRing (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] : CommRing (Y1InfRing R K L) :=
  (y1InfRingEquivSubalgebra R K L).commRing

/-- Canonical ring isomorphism from `Y1InfRing R K L` to the integral closure subalgebra. -/
noncomputable def y1InfRingEquiv (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    Y1InfRing R K L ≃+*
      integralClosure (y1InvJSubring R K L) (ModularCurveReduction.Y1FunctionField K L) :=
  (y1InfRingEquivSubalgebra R K L).ringEquiv

noncomputable instance instIsDomainY1InfRing (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] : IsDomain (Y1InfRing R K L) :=
  (y1InfRingEquiv R K L).injective.isDomain (y1InfRingEquiv R K L).toRingHom

/-- Canonical embedding `Y1InfRing R K L →+* Y1FunctionField K L`. -/
noncomputable def y1InfToFuncField (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    Y1InfRing R K L →+* ModularCurveReduction.Y1FunctionField K L :=
  (integralClosure (y1InvJSubring R K L)
    (ModularCurveReduction.Y1FunctionField K L)).val.toRingHom.comp
      (y1InfRingEquiv R K L).toRingHom

theorem y1InfToFuncField_injective (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    Function.Injective (y1InfToFuncField R K L) :=
  Subtype.val_injective.comp (y1InfRingEquiv R K L).injective

theorem y1InfToFuncField_apply (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] (b : Y1InfRing R K L) :
    y1InfToFuncField R K L b = (y1InfRingEquiv R K L b).1 := by
  rfl

/-- Ring homomorphism `R[X] →+* Y1InfRing R K L` sending `X ↦ 1/j`. -/
noncomputable def y1InfPolyRingHom (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] : R[X] →+* Y1InfRing R K L :=
  (y1InfRingEquiv R K L).symm.toRingHom.comp
    ((algebraMap (y1InvJSubring R K L)
      (integralClosure (y1InvJSubring R K L)
        (ModularCurveReduction.Y1FunctionField K L))).comp
      (Polynomial.eval₂RingHom
        ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
        (y1InvJFunc K L)).rangeRestrict)

/-- Canonical `R`-algebra structure on `Y1InfRing R K L`. -/
noncomputable instance instAlgebraRY1InfRing (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] : Algebra R (Y1InfRing R K L) :=
  ((y1InfPolyRingHom R K L).comp Polynomial.C).toAlgebra

/-- Canonical `R`-algebra homomorphism `R[X] →ₐ[R] Y1InfRing R K L` sending `X ↦ 1/j`. -/
noncomputable def y1InfPolyHom (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] : R[X] →ₐ[R] Y1InfRing R K L where
  toRingHom := y1InfPolyRingHom R K L
  commutes' _ := rfl

/-- The uniformizer coordinate `t = 1/j` in `Y1InfRing R K L`. -/
noncomputable def y1InfT (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] : Y1InfRing R K L :=
  y1InfPolyHom R K L Polynomial.X

theorem y1InfPolyHom_X (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    y1InfPolyHom R K L Polynomial.X = y1InfT R K L := by
  rfl

theorem y1InfToFuncField_y1InfPolyHom (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] (p : R[X]) :
    y1InfToFuncField R K L (y1InfPolyHom R K L p) =
      Polynomial.eval₂
        ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
        (y1InvJFunc K L) p := by
  change ((y1InfRingEquiv R K L ((y1InfRingEquiv R K L).symm _)).1 :
    ModularCurveReduction.Y1FunctionField K L) = _
  rw [(y1InfRingEquiv R K L).apply_symm_apply]
  rfl

theorem y1InfToFuncField_algebraMap (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] (r : R) :
    y1InfToFuncField R K L (algebraMap R (Y1InfRing R K L) r) =
      algebraMap K (ModularCurveReduction.Y1FunctionField K L) (algebraMap R K r) := by
  change y1InfToFuncField R K L (y1InfPolyHom R K L (Polynomial.C r)) = _
  rw [y1InfToFuncField_y1InfPolyHom, Polynomial.eval₂_C]
  rfl

theorem y1InfToFuncField_y1InfT (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)] :
    y1InfToFuncField R K L (y1InfT R K L) = y1InvJFunc K L := by
  rw [y1InfT, y1InfToFuncField_y1InfPolyHom, Polynomial.eval₂_X]

theorem y1InfT_ne_zero (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    y1InfT R K L ≠ 0 := by
  intro h0
  have h1 := congrArg (y1InfToFuncField R K L) h0
  rw [y1InfToFuncField_y1InfT, map_zero] at h1
  exact y1InvJFunc_ne_zero K L h4 hLK h1

/-- `y1InvJFunc K L` is transcendental over `K` whenever `4 ≤ L` and `IsUnit (L : K)`. -/
theorem transcendental_y1InvJFunc (K : Type u) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    Transcendental K (y1InvJFunc K L) := by
  have htr : Transcendental K (y1JFunc K L) := transcendental_y1JInvariant K L h4 hLK
  rw [transcendental_iff_injective] at htr ⊢
  intro p q hpq
  have hpq0 : Polynomial.aeval (y1InvJFunc K L) (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  suffices hsub : p - q = 0 from sub_eq_zero.mp hsub
  set r := p - q
  by_contra hr0
  set d := r.natDegree
  let rev : K[X] := ∑ i ∈ Finset.range (d + 1), Polynomial.C (r.coeff i) * X ^ (d - i)
  have hrev_eval : Polynomial.aeval (y1JFunc K L) rev = 0 := by
    have hmul : y1JFunc K L ^ d * Polynomial.aeval (y1InvJFunc K L) r =
        Polynomial.aeval (y1JFunc K L) rev := by
      rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (Nat.lt_succ_self d),
        Finset.mul_sum]
      simp only [rev, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : y1JFunc K L ^ d * y1InvJFunc K L ^ i = y1JFunc K L ^ (d - i) := by
        conv_lhs => rw [show d = (d - i) + i by omega]
        rw [pow_add, mul_assoc, ← mul_pow, mul_comm (y1JFunc K L),
          y1InvJFunc_mul_y1JFunc K L h4 hLK, one_pow, mul_one]
      rw [Algebra.smul_def, ← mul_assoc, mul_comm (y1JFunc K L ^ d), mul_assoc, hpow]
    rw [← hmul, hpq0, mul_zero]
  have hrev0 : rev = 0 := htr (by rw [hrev_eval, map_zero])
  have hc0 : rev.coeff 0 = 0 := by rw [hrev0, Polynomial.coeff_zero]
  have hc0' : rev.coeff 0 = r.coeff d := by
    simp only [rev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hid
      have hilt : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
      have hne : (0 : ℕ) ≠ d - i := by omega
      simp [hne]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rw [hc0'] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hc0

/-- The ring homomorphism `R[X] →+* y1InvJSubring R K L` is an isomorphism whenever `R ↪ K`. -/
noncomputable def polyEquivY1InvJSubring (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)]
    (hRK : Function.Injective (algebraMap R K)) :
    R[X] ≃+* y1InvJSubring R K L := by
  let g := Polynomial.eval₂RingHom
    ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
    (y1InvJFunc K L)
  refine RingEquiv.ofBijective g.rangeRestrict ⟨?_, g.rangeRestrict_surjective⟩
  intro p q hpq
  have h1 := congrArg Subtype.val hpq
  change Polynomial.eval₂
      ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
      (y1InvJFunc K L) p =
    Polynomial.eval₂
      ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
      (y1InvJFunc K L) q at h1
  rw [← Polynomial.eval₂_map, ← Polynomial.eval₂_map] at h1
  have htr := (transcendental_iff_injective.mp (transcendental_y1InvJFunc K L h4 hLK))
  have hmap : p.map (algebraMap R K) = q.map (algebraMap R K) := htr h1
  exact Polynomial.map_injective (algebraMap R K) hRK hmap

theorem polyEquivY1InvJSubring_apply (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)]
    (hRK : Function.Injective (algebraMap R K)) (p : R[X]) :
    ((polyEquivY1InvJSubring R K L h4 hLK hRK p : y1InvJSubring R K L) :
      ModularCurveReduction.Y1FunctionField K L) =
      Polynomial.eval₂
        ((algebraMap K (ModularCurveReduction.Y1FunctionField K L)).comp (algebraMap R K))
        (y1InvJFunc K L) p := by
  rfl

/-- When `K = Frac(R)` and `IsUnit (L : R)`, `y1CoordRingMap (algebraMap R K)` is injective. -/
theorem y1CoordRingMap_fractionRing_injective {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {L : ℕ} [NeZero L] [IsFractionRing R K]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Function.Injective (y1CoordRingMap (algebraMap R K) L h4) := by
  have : Module.Flat R (Y1CoordRing R L) := flat_y1CoordRing_of_isUnit R L h4 hLR
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hinc : Function.Injective
      (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := Y1CoordRing R L)) := by
    have hlin : Function.Injective
        (LinearMap.rTensor (Y1CoordRing R L) (Algebra.linearMap R K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ hRK
    intro x y hxy
    have h1 : LinearMap.rTensor (Y1CoordRing R L) (Algebra.linearMap R K) ((1 : R) ⊗ₜ[R] x) =
        LinearMap.rTensor (Y1CoordRing R L) (Algebra.linearMap R K) ((1 : R) ⊗ₜ[R] y) := by
      simpa [LinearMap.rTensor_tmul] using hxy
    have h2 := hlin h1
    have h3 := congrArg (TensorProduct.lid R (Y1CoordRing R L)) h2
    simpa using h3
  have hcomp : y1CoordRingMap (algebraMap R K) L h4 =
      (y1CoordRingBaseChangeEquiv R K L h4 hLR).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := K)
          (B := Y1CoordRing R L)).toRingHom := by
    ext x
    simp [y1CoordRingBaseChangeEquiv_tmul]
  rw [hcomp]
  exact (y1CoordRingBaseChangeEquiv R K L h4 hLR).injective.comp hinc

/-- If `K = Frac(R)`, `IsUnit (L : R)`, and `Y1CoordRing K L` is a domain, then `Y1CoordRing R L`
is also an integral domain. -/
theorem isDomain_y1CoordRing_of_fractionRing {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {L : ℕ} [NeZero L] [IsDomain (Y1CoordRing K L)] [IsFractionRing R K]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) : IsDomain (Y1CoordRing R L) :=
  (y1CoordRingMap_fractionRing_injective (R := R) (K := K) h4 hLR).isDomain
    (y1CoordRingMap (algebraMap R K) L h4)

/-- Over any regular ring `R` with `IsUnit (L : R)`, `Y1CoordRing R L` is integrally closed. -/
theorem isIntegrallyClosed_y1CoordRing {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    [IsRegularRing R] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    IsIntegrallyClosed (Y1CoordRing R L) := by
  have : Algebra.Smooth R (Y1CoordRing R L) := smooth_y1CoordRing_of_isUnit R L h4 hLR
  have : IsRegularRing (Y1CoordRing R L) := TauCeti.IsRegularRing.of_smooth (R := R)
  exact TauCeti.IsRegularRing.isIntegrallyClosed (Y1CoordRing R L)

/-- Canonical embedding `Y1CoordRing R L →+* Y1FunctionField K L`. -/
noncomputable def y1ToFuncField (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1CoordRing R L →+* ModularCurveReduction.Y1FunctionField K L :=
  (algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L)).comp
    (y1CoordRingMap (algebraMap R K) L h4)

theorem y1ToFuncField_injective {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {L : ℕ} [NeZero L] [IsFractionRing R K]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Function.Injective (y1ToFuncField R K L h4) :=
  (IsFractionRing.injective (Y1CoordRing K L)
    (ModularCurveReduction.Y1FunctionField K L)).comp
      (y1CoordRingMap_fractionRing_injective (R := R) (K := K) h4 hLR)

@[simp]
theorem y1ToFuncField_y1JInvariant (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1ToFuncField R K L h4 (y1JInvariant R L) = y1JFunc K L := by
  rw [y1ToFuncField, RingHom.comp_apply, y1CoordRingMap_y1JInvariant]
  rfl

@[simp]
theorem y1ToFuncField_algebraMap (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (r : R) :
    y1ToFuncField R K L h4 (algebraMap R (Y1CoordRing R L) r) =
      algebraMap K (ModularCurveReduction.Y1FunctionField K L) (algebraMap R K r) := by
  rw [y1ToFuncField, RingHom.comp_apply, y1CoordRingMap_algebraMap]
  rfl

/-- `Y1FunctionField K L` is a field of fractions of `Y1CoordRing R L` whenever `K = Frac(R)`. -/
theorem isFractionRing_y1ToFuncField {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {L : ℕ} [NeZero L] [IsDomain (Y1CoordRing K L)] [IsDomain R] [IsFractionRing R K]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    [Algebra (Y1CoordRing R L) (ModularCurveReduction.Y1FunctionField K L)]
    (hAlg : algebraMap (Y1CoordRing R L) (ModularCurveReduction.Y1FunctionField K L) =
      y1ToFuncField R K L h4) :
    IsFractionRing (Y1CoordRing R L) (ModularCurveReduction.Y1FunctionField K L) := by
  have : IsDomain (Y1CoordRing R L) :=
    isDomain_y1CoordRing_of_fractionRing (R := R) (K := K) h4 hLR
  have hinj : Function.Injective
      (algebraMap (Y1CoordRing R L) (ModularCurveReduction.Y1FunctionField K L)) := by
    rw [hAlg]; exact y1ToFuncField_injective (R := R) (K := K) h4 hLR
  have hsurj : ∀ y : Y1CoordRing K L, ∃ (a : Y1CoordRing R L) (r : nonZeroDivisors R),
      y1CoordRingMap (algebraMap R K) L h4 a = algebraMap R K r.1 • y := by
    intro y
    obtain ⟨t, ht⟩ := (y1CoordRingBaseChangeEquiv R K L h4 hLR).surjective y
    induction t using TensorProduct.inductionOn generalizing y with
    | tmul k x =>
      obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) k
      refine ⟨r • x, s, ?_⟩
      rw [← ht, y1CoordRingBaseChangeEquiv_tmul, Algebra.smul_def, map_mul,
        y1CoordRingMap_algebraMap, Algebra.smul_def, ← mul_assoc]
      have hs' : algebraMap K (Y1CoordRing K L) (algebraMap R K s.1) *
          algebraMap K (Y1CoordRing K L) k =
          algebraMap K (Y1CoordRing K L) (algebraMap R K r) := by
        rw [← map_mul, mul_comm, hs]
      rw [hs']
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a₁, r₁, ha₁⟩ := h₁ (y1CoordRingBaseChangeEquiv R K L h4 hLR t₁) rfl
      obtain ⟨a₂, r₂, ha₂⟩ := h₂ (y1CoordRingBaseChangeEquiv R K L h4 hLR t₂) rfl
      refine ⟨r₂.1 • a₁ + r₁.1 • a₂, r₁ * r₂, ?_⟩
      rw [← ht, map_add, map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ha₁, ha₂,
        y1CoordRingMap_algebraMap, y1CoordRingMap_algebraMap, smul_add]
      have hmul (c d : R) (z : Y1CoordRing K L) :
          algebraMap K (Y1CoordRing K L) (algebraMap R K c) * (algebraMap R K d • z) =
            algebraMap R K (c * d) • z := by
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, ← map_mul]
      rw [hmul, hmul, mul_comm r₂.1 r₁.1]
      rfl
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨a, ha⟩
    rw [isUnit_iff_ne_zero]
    intro h0
    exact nonZeroDivisors.ne_zero ha (hinj (h0.trans (map_zero _).symm))
  · intro z
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := Y1CoordRing K L) z
    obtain ⟨a₁, r₁, ha₁⟩ := hsurj num
    obtain ⟨a₂, r₂, ha₂⟩ := hsurj den
    have hden_ne : (algebraMap (Y1CoordRing K L)
        (ModularCurveReduction.Y1FunctionField K L) den) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden
    have hr₁_ne : algebraMap R K r₁.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r₁.2
    have hr₂_ne : algebraMap R K r₂.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r₂.2
    have hb_ne : r₁.1 • a₂ ≠ 0 := by
      intro h0
      have h1 := congrArg (y1CoordRingMap (algebraMap R K) L h4) h0
      rw [map_zero, Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ha₂,
        Algebra.smul_def, ← mul_assoc, ← map_mul] at h1
      have hne : algebraMap K (Y1CoordRing K L)
          (algebraMap R K r₁.1 * algebraMap R K r₂.1) ≠ 0 := by
        simp [hr₁_ne, hr₂_ne]
      exact nonZeroDivisors.ne_zero hden ((mul_eq_zero.mp h1).resolve_left hne)
    refine ⟨⟨r₂.1 • a₁, ⟨r₁.1 • a₂, mem_nonZeroDivisors_of_ne_zero hb_ne⟩⟩, ?_⟩
    simp only [hAlg, y1ToFuncField, RingHom.comp_apply, Algebra.smul_def, map_mul,
      y1CoordRingMap_algebraMap, ha₁, ha₂]
    field_simp [hden_ne]
  · intro x y hxy
    exact ⟨1, by simp [hinj hxy]⟩

/-- Symmetric reciprocal-integrality lemma: if `u * v = 1` in a commutative ring `F` and `x ∈ F`
is integral over the subring `R[u]` (image of `eval₂ φ u`), then `v ^ M * x` is integral over
`R[v]` (image of `eval₂ φ v`) for some `M : ℕ`. -/
private theorem exists_pow_mul_isIntegral_inv {R F : Type*} [CommRing R] [CommRing F]
    (φ : R →+* F) {u v : F} (huv : u * v = 1) {x : F}
    (hx : IsIntegral (Polynomial.eval₂RingHom φ u).range x) :
    ∃ M : ℕ, IsIntegral (Polynomial.eval₂RingHom φ v).range (v ^ M * x) := by
  classical
  obtain ⟨P, hPmonic, hPeval⟩ := hx
  set d := P.natDegree
  have hcoeff : ∀ i : ℕ, ∃ q : R[X], Polynomial.eval₂ φ u q = (P.coeff i).1 := fun i ↦
    (P.coeff i).2
  choose q hq using hcoeff
  set M : ℕ := (Finset.range d).sup (fun i ↦ (q i).natDegree)
  let mkV : R[X] → (Polynomial.eval₂RingHom φ v).range :=
    (Polynomial.eval₂RingHom φ v).rangeRestrict
  let recPoly : ℕ → R[X] := fun i ↦
    ∑ k ∈ Finset.range (M * (d - i) + 1),
      Polynomial.C ((q i).coeff k) * Polynomial.X ^ (M * (d - i) - k)
  have hrec_eval : ∀ i < d,
      (mkV (recPoly i) : F) = v ^ (M * (d - i)) * (P.coeff i).1 := by
    intro i hi
    have hdeg_le : (q i).natDegree ≤ M * (d - i) := by
      have h1 : (q i).natDegree ≤ M := Finset.le_sup (f := fun j ↦ (q j).natDegree)
        (Finset.mem_range.mpr hi)
      have h2 : 1 ≤ d - i := by omega
      exact h1.trans (Nat.le_mul_of_pos_right M (by omega))
    change Polynomial.eval₂ φ v (recPoly i) = v ^ (M * (d - i)) * (P.coeff i).1
    rw [← hq i, Polynomial.eval₂_eq_sum_range' φ (n := M * (d - i) + 1) (Nat.lt_succ_of_le hdeg_le),
      Finset.mul_sum]
    have hrec_eq : Polynomial.eval₂ φ v (recPoly i) =
        ∑ k ∈ Finset.range (M * (d - i) + 1),
          φ ((q i).coeff k) * v ^ (M * (d - i) - k) := by
      rw [← Polynomial.coe_eval₂RingHom]
      simp only [recPoly, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hrec_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ M * (d - i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : v ^ (M * (d - i)) * u ^ k = v ^ (M * (d - i) - k) := by
      conv_lhs => rw [show M * (d - i) = (M * (d - i) - k) + k by omega]
      rw [pow_add, mul_assoc, ← mul_pow, mul_comm v u, huv, one_pow, mul_one]
    rw [← mul_assoc, mul_comm (v ^ (M * (d - i))), mul_assoc, hpow]
  let Q : (Polynomial.eval₂RingHom φ v).range[X] :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (mkV (recPoly i)) * Polynomial.X ^ i
  refine ⟨M, Q, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (by exact_mod_cast Finset.mem_range.mp hi)
  · have heval0 : v ^ (M * d) * Polynomial.eval₂
        (algebraMap (Polynomial.eval₂RingHom φ u).range F) x P = 0 := by
      rw [hPeval, mul_zero]
    rw [← heval0]
    have hQ_eq : Polynomial.eval₂
        (algebraMap (Polynomial.eval₂RingHom φ v).range F) (v ^ M * x) Q =
        (v ^ M * x) ^ d + ∑ i ∈ Finset.range d, (mkV (recPoly i) : F) * (v ^ M * x) ^ i := by
      rw [← Polynomial.coe_eval₂RingHom]
      simp only [Q, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      rfl
    rw [hQ_eq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add,
      hPmonic.coeff_natDegree, map_one, one_mul, add_comm _ (v ^ (M * d) * x ^ P.natDegree),
      Finset.mul_sum]
    congr 1
    · rw [mul_pow, ← pow_mul]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.mp hi
      change (mkV (recPoly i) : F) * (v ^ M * x) ^ i = v ^ (M * d) * ((P.coeff i).1 * x ^ i)
      rw [hrec_eval i hid, mul_pow, ← pow_mul]
      have hexp : M * (d - i) + M * i = M * d := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hid.le]
      calc v ^ (M * (d - i)) * (P.coeff i).1 * (v ^ (M * i) * x ^ i)
          = (v ^ (M * (d - i)) * v ^ (M * i)) * ((P.coeff i).1 * x ^ i) := by ring
        _ = v ^ (M * (d - i) + M * i) * ((P.coeff i).1 * x ^ i) := by rw [← pow_add]
        _ = v ^ (M * d) * ((P.coeff i).1 * x ^ i) := by rw [hexp]

/-- Auxiliary map from `Localization.Away (y1InfT R K L)` into `Y1FunctionField K L`. -/
noncomputable def y1InfAwayToFuncField (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    Localization.Away (y1InfT R K L) →+* ModularCurveReduction.Y1FunctionField K L :=
  IsLocalization.Away.lift (y1InfT R K L) (g := y1InfToFuncField R K L) (by
    rw [y1InfToFuncField_y1InfT]
    exact isUnit_iff_ne_zero.mpr (y1InvJFunc_ne_zero K L h4 hLK))

/-- Auxiliary map from `Localization.Away (y1JInvariant R L)` into `Y1FunctionField K L`. -/
noncomputable def y1CoordAwayToFuncField (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    Localization.Away (y1JInvariant R L) →+* ModularCurveReduction.Y1FunctionField K L :=
  IsLocalization.Away.lift (y1JInvariant R L) (g := y1ToFuncField R K L h4) (by
    rw [y1ToFuncField_y1JInvariant]
    exact isUnit_iff_ne_zero.mpr (y1JFunc_ne_zero K L h4 hLK))

theorem y1InfAwayToFuncField_injective (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    Function.Injective (y1InfAwayToFuncField R K L h4 hLK) := by
  refine (IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_
  constructor
  · intro h
    simpa [y1InfAwayToFuncField] using congrArg (y1InfAwayToFuncField R K L h4 hLK) h
  · intro h
    exact congrArg (algebraMap (Y1InfRing R K L) (Localization.Away (y1InfT R K L)))
      (y1InfToFuncField_injective R K L h)

theorem y1CoordAwayToFuncField_injective {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {L : ℕ} [NeZero L] [IsDomain (Y1CoordRing K L)] [IsFractionRing R K]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    let hLK : IsUnit (L : K) := by simpa [map_natCast] using hLR.map (algebraMap R K)
    Function.Injective (y1CoordAwayToFuncField R K L h4 hLK) := by
  intro hLK
  refine (IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_
  constructor
  · intro h
    simpa [y1CoordAwayToFuncField] using congrArg (y1CoordAwayToFuncField R K L h4 hLK) h
  · intro h
    exact congrArg (algebraMap (Y1CoordRing R L) (Localization.Away (y1JInvariant R L)))
      (y1ToFuncField_injective (R := R) (K := K) h4 hLR h)

/-- Existence of the gluing isomorphism `Localization.Away (y1InfT R K L) ≃ₐ[R]
Localization.Away (y1JInvariant R L)` compatible with embeddings into `Y1FunctionField K L`. -/
private theorem exists_y1InfAwayEquiv (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsRegularRing R] [IsFractionRing R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    [IsDomain (Y1CoordRing K L)] :
    let hLK : IsUnit (L : K) := by simpa [map_natCast] using hLR.map (algebraMap R K)
    ∃ e : Localization.Away (y1InfT R K L) ≃ₐ[R] Localization.Away (y1JInvariant R L),
      ∀ w, y1CoordAwayToFuncField R K L h4 hLK (e w) =
        y1InfAwayToFuncField R K L h4 hLK w := by
  classical
  intro hLK
  have : IsDomain (Y1CoordRing R L) :=
    isDomain_y1CoordRing_of_fractionRing (R := R) (K := K) h4 hLR
  have : IsIntegrallyClosed (Y1CoordRing R L) :=
    isIntegrallyClosed_y1CoordRing (R := R) h4 hLR
  let F := ModularCurveReduction.Y1FunctionField K L
  let fB := y1InfAwayToFuncField R K L h4 hLK
  let fA := y1CoordAwayToFuncField R K L h4 hLK
  have hfB_inj : Function.Injective fB := y1InfAwayToFuncField_injective R K L h4 hLK
  have hfA_inj : Function.Injective fA := y1CoordAwayToFuncField_injective (R := R) (K := K) h4 hLR
  let φ : R →+* F := (algebraMap K F).comp (algebraMap R K)
  have hsubJ : ∀ p : R[X],
      y1ToFuncField R K L h4 (y1JAlgHom R L h4 p) = Polynomial.eval₂ φ (y1JFunc K L) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, y1JAlgHom_C, y1JAlgHom_X,
        map_mul, map_pow, y1ToFuncField_y1JInvariant, y1ToFuncField_algebraMap,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      rfl
  have hB_in_A : ∀ b : Y1InfRing R K L,
      ∃ z : Localization.Away (y1JInvariant R L), fA z = y1InfToFuncField R K L b := by
    intro b
    have hb_int : IsIntegral (Polynomial.eval₂RingHom φ (y1InvJFunc K L)).range
        (y1InfToFuncField R K L b) := (y1InfRingEquiv R K L b).2
    obtain ⟨M, hM⟩ := exists_pow_mul_isIntegral_inv φ
      (y1InvJFunc_mul_y1JFunc K L h4 hLK) hb_int
    let : Algebra (Y1CoordRing R L) F := (y1ToFuncField R K L h4).toAlgebra
    have : IsFractionRing (Y1CoordRing R L) F :=
      isFractionRing_y1ToFuncField (R := R) (K := K) h4 hLR rfl
    have hsub : (Polynomial.eval₂RingHom φ (y1JFunc K L)).range ≤
        (y1ToFuncField R K L h4).range := by
      rintro _ ⟨p, rfl⟩
      exact ⟨y1JAlgHom R L h4 p, hsubJ p⟩
    let eRange : Y1CoordRing R L ≃+* (y1ToFuncField R K L h4).range :=
      RingEquiv.ofBijective (y1ToFuncField R K L h4).rangeRestrict
        ⟨fun x y hxy ↦ y1ToFuncField_injective (R := R) (K := K) h4 hLR (congrArg Subtype.val hxy),
          (y1ToFuncField R K L h4).rangeRestrict_surjective⟩
    let incl : (Polynomial.eval₂RingHom φ (y1JFunc K L)).range →+* Y1CoordRing R L :=
      eRange.symm.toRingHom.comp (Subring.inclusion hsub)
    have hincl_comp : (y1ToFuncField R K L h4).comp incl =
        Subring.subtype (Polynomial.eval₂RingHom φ (y1JFunc K L)).range := by
      ext ⟨x, hx⟩
      change (eRange (eRange.symm ⟨x, hsub hx⟩)).1 = x
      rw [eRange.apply_symm_apply]
    have hM_A : IsIntegral (Y1CoordRing R L) (y1JFunc K L ^ M * y1InfToFuncField R K L b) := by
      obtain ⟨P, hPmonic, hPeval⟩ := hM
      refine ⟨P.map incl, hPmonic.map incl, ?_⟩
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ ((y1ToFuncField R K L h4).comp incl) _ P = 0
      rw [hincl_comp]
      exact hPeval
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff F).mp inferInstance hM_A
    let sM : Submonoid.powers (y1JInvariant R L) := ⟨y1JInvariant R L ^ M, ⟨M, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization.Away (y1JInvariant R L)) a sM, ?_⟩
    refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
    change y1ToFuncField R K L h4 a =
      y1ToFuncField R K L h4 (y1JInvariant R L ^ M) * y1InfToFuncField R K L b
    rw [map_pow, y1ToFuncField_y1JInvariant]
    exact ha
  have hA_in_B : ∀ a : Y1CoordRing R L,
      ∃ w : Localization.Away (y1InfT R K L), fB w = y1ToFuncField R K L h4 a := by
    intro a
    let : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L h4).toRingHom.toAlgebra
    have : Module.Finite R[X] (Y1CoordRing R L) :=
      RingHom.finite_algebraMap.mp (finite_y1JAlgHom R L h4 hLR)
    obtain ⟨P, hPmonic, hPeval⟩ := Algebra.IsIntegral.isIntegral (R := R[X]) a
    have ha_int : IsIntegral (Polynomial.eval₂RingHom φ (y1JFunc K L)).range
        (y1ToFuncField R K L h4 a) := by
      let toSub : R[X] →+* (Polynomial.eval₂RingHom φ (y1JFunc K L)).range :=
        (Polynomial.eval₂RingHom φ (y1JFunc K L)).rangeRestrict
      refine ⟨P.map toSub, hPmonic.map toSub, ?_⟩
      rw [Polynomial.eval₂_map]
      have h1 := congrArg (y1ToFuncField R K L h4) hPeval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      have hcomp : (Subring.subtype (Polynomial.eval₂RingHom φ (y1JFunc K L)).range).comp toSub =
          (y1ToFuncField R K L h4).comp (y1JAlgHom R L h4).toRingHom :=
        RingHom.ext fun p ↦ (hsubJ p).symm
      change Polynomial.eval₂
          ((Subring.subtype (Polynomial.eval₂RingHom φ (y1JFunc K L)).range).comp toSub) _ P = 0
      rw [hcomp]
      exact h1
    obtain ⟨M, hM⟩ := exists_pow_mul_isIntegral_inv φ
      (by rw [mul_comm, y1InvJFunc_mul_y1JFunc K L h4 hLK]) ha_int
    let b : Y1InfRing R K L := (y1InfRingEquiv R K L).symm
      ⟨y1InvJFunc K L ^ M * y1ToFuncField R K L h4 a, hM⟩
    have hb : y1InfToFuncField R K L b = y1InvJFunc K L ^ M * y1ToFuncField R K L h4 a := by
      change ((y1InfRingEquiv R K L ((y1InfRingEquiv R K L).symm _)).1 : F) = _
      rw [(y1InfRingEquiv R K L).apply_symm_apply]
    let tM : Submonoid.powers (y1InfT R K L) := ⟨y1InfT R K L ^ M, ⟨M, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization.Away (y1InfT R K L)) b tM, ?_⟩
    refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
    rw [hb, map_pow, y1InfToFuncField_y1InfT]
  have hrange_le : fB.range ≤ fA.range := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hw⟩ :=
      IsLocalization.surj (Submonoid.powers (y1InfT R K L)) w
    dsimp only at hw
    obtain ⟨z, hz⟩ := hB_in_A b
    refine ⟨z * algebraMap (Y1CoordRing R L) (Localization.Away (y1JInvariant R L))
      (y1JInvariant R L) ^ n, ?_⟩
    have h1 := congrArg fB hw
    rw [map_mul, map_pow, map_pow] at h1
    have ht : fB (algebraMap (Y1InfRing R K L) _ (y1InfT R K L)) = y1InvJFunc K L := by
      simpa [fB, y1InfAwayToFuncField] using y1InfToFuncField_y1InfT R K L
    have hb' : fB (algebraMap (Y1InfRing R K L) _ b) = y1InfToFuncField R K L b :=
      IsLocalization.Away.lift_eq _ _ b
    rw [ht, hb'] at h1
    rw [map_mul, map_pow, hz]
    have hj : fA (algebraMap (Y1CoordRing R L) _ (y1JInvariant R L)) = y1JFunc K L := by
      simp [fA, y1CoordAwayToFuncField]
    rw [hj, ← h1, mul_assoc, ← mul_pow, y1InvJFunc_mul_y1JFunc K L h4 hLK, one_pow, mul_one]
  have hrange_ge : fA.range ≤ fB.range := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Submonoid.powers (y1JInvariant R L)) z
    dsimp only at hz
    obtain ⟨w, hw⟩ := hA_in_B a
    refine ⟨w * algebraMap (Y1InfRing R K L) (Localization.Away (y1InfT R K L))
      (y1InfT R K L) ^ n, ?_⟩
    have h1 := congrArg fA hz
    rw [map_mul, map_pow, map_pow] at h1
    have hj : fA (algebraMap (Y1CoordRing R L) _ (y1JInvariant R L)) = y1JFunc K L := by
      simp [fA, y1CoordAwayToFuncField]
    have ha' : fA (algebraMap (Y1CoordRing R L) _ a) = y1ToFuncField R K L h4 a :=
      IsLocalization.Away.lift_eq _ _ a
    rw [hj, ha'] at h1
    rw [map_mul, map_pow, hw]
    have ht : fB (algebraMap (Y1InfRing R K L) _ (y1InfT R K L)) = y1InvJFunc K L := by
      simpa [fB, y1InfAwayToFuncField] using y1InfToFuncField_y1InfT R K L
    rw [ht, ← h1, mul_assoc, ← mul_pow, mul_comm (y1JFunc K L),
      y1InvJFunc_mul_y1JFunc K L h4 hLK, one_pow, mul_one]
  have hrange_eq : fB.range = fA.range := le_antisymm hrange_le hrange_ge
  let eB : Localization.Away (y1InfT R K L) ≃+* fB.range :=
    RingEquiv.ofBijective fB.rangeRestrict
      ⟨fun x y hxy ↦ hfB_inj (congrArg Subtype.val hxy), fB.rangeRestrict_surjective⟩
  let eA : Localization.Away (y1JInvariant R L) ≃+* fA.range :=
    RingEquiv.ofBijective fA.rangeRestrict
      ⟨fun x y hxy ↦ hfA_inj (congrArg Subtype.val hxy), fA.rangeRestrict_surjective⟩
  let eRing : Localization.Away (y1InfT R K L) ≃+* Localization.Away (y1JInvariant R L) :=
    (eB.trans (RingEquiv.subringCongr hrange_eq)).trans eA.symm
  have heRing : ∀ w, fA (eRing w) = fB w := fun w ↦ by
    change (eA (eA.symm ⟨fB w, hrange_le ⟨w, rfl⟩⟩)).1 = fB w
    rw [eA.apply_symm_apply]
  refine ⟨AlgEquiv.ofRingEquiv (f := eRing) fun r ↦ ?_, heRing⟩
  apply hfA_inj
  rw [heRing]
  change y1InfAwayToFuncField R K L h4 hLK
      (algebraMap (Y1InfRing R K L) _ (algebraMap R (Y1InfRing R K L) r)) =
    y1CoordAwayToFuncField R K L h4 hLK
      (algebraMap (Y1CoordRing R L) _ (algebraMap R (Y1CoordRing R L) r))
  rw [y1InfAwayToFuncField, y1CoordAwayToFuncField, IsLocalization.Away.lift_eq,
    IsLocalization.Away.lift_eq, y1InfToFuncField_algebraMap, y1ToFuncField_algebraMap]

/-- Gluing isomorphism `Localization.Away (y1InfT R K L) ≃ₐ[R] Localization.Away (y1JInvariant R L)`
identifying the charts `Spec (Y1InfRing R K L)` and `Spec (Y1CoordRing R L)` along `D(1/j) = D(j)`
over any regular domain `R` with fraction field `K` and `IsUnit (L : R)`. -/
noncomputable def y1InfAwayEquiv (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsRegularRing R] [IsFractionRing R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    [IsDomain (Y1CoordRing K L)] :
    Localization.Away (y1InfT R K L) ≃ₐ[R] Localization.Away (y1JInvariant R L) :=
  (exists_y1InfAwayEquiv R K L h4 hLR).choose

theorem y1CoordAwayToFuncField_y1InfAwayEquiv (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsRegularRing R] [IsFractionRing R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) [IsDomain (Y1CoordRing K L)]
    (w : Localization.Away (y1InfT R K L)) :
    let hLK : IsUnit (L : K) := by simpa [map_natCast] using hLR.map (algebraMap R K)
    y1CoordAwayToFuncField R K L h4 hLK (y1InfAwayEquiv R K L h4 hLR w) =
      y1InfAwayToFuncField R K L h4 hLK w :=
  (exists_y1InfAwayEquiv R K L h4 hLR).choose_spec w

theorem y1InfAwayEquiv_t_mul_j (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsRegularRing R] [IsFractionRing R K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) [IsDomain (Y1CoordRing K L)] :
    y1InfAwayEquiv R K L h4 hLR (algebraMap (Y1InfRing R K L) _ (y1InfT R K L)) *
      algebraMap (Y1CoordRing R L) _ (y1JInvariant R L) = 1 := by
  have hLK : IsUnit (L : K) := by simpa [map_natCast] using hLR.map (algebraMap R K)
  apply y1CoordAwayToFuncField_injective (R := R) (K := K) h4 hLR
  rw [map_mul, map_one, y1CoordAwayToFuncField_y1InfAwayEquiv]
  change y1InfAwayToFuncField R K L h4 hLK (algebraMap _ _ (y1InfT R K L)) *
      y1CoordAwayToFuncField R K L h4 hLK (algebraMap _ _ (y1JInvariant R L)) = 1
  rw [y1InfAwayToFuncField, y1CoordAwayToFuncField, IsLocalization.Away.lift_eq,
    IsLocalization.Away.lift_eq, y1InfToFuncField_y1InfT, y1ToFuncField_y1JInvariant]
  exact y1InvJFunc_mul_y1JFunc K L h4 hLK

/-- The subfield `K(1/j) ⊆ Y1FunctionField K L` is a field of fractions of `y1InvJSubring R K L`
whenever `K = Frac(R)`. -/
theorem isFractionRing_y1InvJSubring (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K] (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing K L)]
    [Algebra (y1InvJSubring R K L)
      (IntermediateField.adjoin K
        ({y1InvJFunc K L} : Set (ModularCurveReduction.Y1FunctionField K L)))]
    (hAlg : ∀ s : y1InvJSubring R K L,
      ((algebraMap (y1InvJSubring R K L)
        (IntermediateField.adjoin K
          ({y1InvJFunc K L} : Set (ModularCurveReduction.Y1FunctionField K L))) s :
        ModularCurveReduction.Y1FunctionField K L)) =
        (s : ModularCurveReduction.Y1FunctionField K L)) :
    IsFractionRing (y1InvJSubring R K L)
      (IntermediateField.adjoin K
        ({y1InvJFunc K L} : Set (ModularCurveReduction.Y1FunctionField K L))) := by
  let S := y1InvJSubring R K L
  let F := ModularCurveReduction.Y1FunctionField K L
  let E : IntermediateField K F := IntermediateField.adjoin K {y1InvJFunc K L}
  have hinj : Function.Injective (algebraMap S E) := fun x y hxy ↦
    Subtype.ext (by rw [← hAlg x, ← hAlg y, hxy])
  let Lsub : IntermediateField K F :=
    { carrier := {x : F | ∃ (a b : S), (b : F) ≠ 0 ∧ x * (b : F) = (a : F)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (x + y) * ((b₁ : F) * (b₂ : F)) = (a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F)
        rw [add_mul, ← mul_assoc, h₁, mul_comm (b₁ : F) (b₂ : F), ← mul_assoc, h₂]
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (x * y) * ((b₁ : F) * (b₂ : F)) = (a₁ : F) * (a₂ : F)
        calc (x * y) * ((b₁ : F) * (b₂ : F))
            = (x * (b₁ : F)) * (y * (b₂ : F)) := by ring
          _ = (a₁ : F) * (a₂ : F) := by rw [h₁, h₂]
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : (a : F) ≠ 0 := by
            rw [← h]; exact mul_ne_zero hx hb
          exact ⟨b, a, ha, by rw [← h, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]⟩
      algebraMap_mem' := fun k ↦ by
        obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) k
        have hr_mem : algebraMap K F (algebraMap R K r) ∈ S :=
          ⟨Polynomial.C r, Polynomial.eval₂_C _ _⟩
        have hs_mem : algebraMap K F (algebraMap R K s.1) ∈ S :=
          ⟨Polynomial.C s.1, Polynomial.eval₂_C _ _⟩
        have hs_ne : algebraMap K F (algebraMap R K s.1) ≠ 0 := by
          have hs0 : algebraMap R K s.1 ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
          simp [hs0]
        refine ⟨⟨_, hr_mem⟩, ⟨_, hs_mem⟩, hs_ne, ?_⟩
        change algebraMap K F k * algebraMap K F (algebraMap R K s.1) =
          algebraMap K F (algebraMap R K r)
        rw [← map_mul, hs] }
  have hE_le : E ≤ Lsub :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ rfl
      refine ⟨⟨y1InvJFunc K L, ⟨Polynomial.X, by simp⟩⟩, 1, one_ne_zero, by simp⟩)
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨a, ha⟩
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero ha
      (hinj (h0.trans (map_zero _).symm))
  · intro z
    obtain ⟨a, b, hb0, hab⟩ := hE_le z.2
    have hb_nzd : b ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      hb0 (by rw [h0]; rfl)
    refine ⟨⟨a, ⟨b, hb_nzd⟩⟩, Subtype.ext ?_⟩
    change (z : F) * ((algebraMap S E b : E) : F) = ((algebraMap S E a : E) : F)
    rw [hAlg b, hAlg a]
    exact hab
  · intro x y hxy
    exact ⟨1, by simp [hinj hxy]⟩

private theorem module_finite_of_ringEquiv {A B M N : Type*} [CommRing A] [CommRing B]
    [CommRing M] [CommRing N] [Algebra A M] [Algebra B N] (eR : A ≃+* B) (eM : M ≃+* N)
    (hcompat : ∀ (a : A) (m : M), eM (a • m) = eR a • eM m) [Module.Finite B N] :
    Module.Finite A M := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := B) (M := N)
  refine Module.Finite.of_fg_top ⟨T.image eM.symm, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : eM x ∈ Submodule.span B (T : Set N) := by rw [hT]; trivial
  have hmem : ∀ y ∈ Submodule.span B (T : Set N),
      eM.symm y ∈ Submodule.span A ((T.image eM.symm : Finset M) : Set M) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro t ht
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro b u _ hu
      have hsmul : eM.symm (b • u) = eR.symm b • eM.symm u := by
        apply eM.injective
        rw [eM.apply_symm_apply, hcompat, eR.apply_symm_apply, eM.apply_symm_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hu
  simpa using hmem _ hx

private theorem essFiniteType_y1FunctionField (K : Type u) [Field K] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) :
    Algebra.EssFiniteType K (ModularCurveReduction.Y1FunctionField K L) := by
  have : Algebra.FiniteType K (Y1CoordRing K L) := by
    let : Algebra K[X] (Y1CoordRing K L) := (y1JAlgHom K L h4).toRingHom.toAlgebra
    have : IsScalarTower K K[X] (Y1CoordRing K L) :=
      IsScalarTower.of_algebraMap_eq' (y1JAlgHom K L h4).comp_algebraMap.symm
    have : Module.Finite K[X] (Y1CoordRing K L) :=
      RingHom.finite_algebraMap.mp (finite_y1JAlgHom K L h4 hLK)
    exact Algebra.FiniteType.trans (R := K) (S := K[X]) (A := Y1CoordRing K L)
      inferInstance inferInstance
  exact Algebra.EssFiniteType.comp (R := K) (S := Y1CoordRing K L)
    (T := ModularCurveReduction.Y1FunctionField K L)

private theorem isJapanese_y1InvJSubring (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R K] [CharZero K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    TauCeti.Ring.IsJapanese (y1InvJSubring R K L) := by
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero R :=
    ⟨fun m n h ↦ Nat.cast_injective (R := K) (by simpa using congrArg (algebraMap R K) h)⟩
  have : CharZero R[X] := inferInstance
  have : CharZero (FractionRing R[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R[X] (FractionRing R[X]))
  have : PerfectField (FractionRing R[X]) := PerfectField.ofCharZero
  have : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  have : IsIntegrallyClosed R[X] := inferInstance
  have : TauCeti.Ring.IsJapanese R[X] := TauCeti.Ring.IsJapanese.of_isIntegrallyClosed
  exact (polyEquivY1InvJSubring R K L h4 hLK hRK).isJapanese

/-- Over a Noetherian integrally closed domain `R` with characteristic-zero fraction field `K`,
`Y1InfRing R K L` is a finite `R[X]`-module (via `y1InfPolyHom R K L`). -/
theorem finite_y1InfRing (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R K] [CharZero K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) [IsDomain (Y1CoordRing K L)]
    [Algebra R[X] (Y1InfRing R K L)]
    (hAlg : algebraMap R[X] (Y1InfRing R K L) = (y1InfPolyHom R K L).toRingHom) :
    Module.Finite R[X] (Y1InfRing R K L) := by
  have hLK : IsUnit (L : K) := by simpa [map_natCast] using hLR.map (algebraMap R K)
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let S := y1InvJSubring R K L
  let eS : R[X] ≃+* S := polyEquivY1InvJSubring R K L h4 hLK hRK
  have : TauCeti.Ring.IsJapanese S := isJapanese_y1InvJSubring R K L h4 hLK
  let F := ModularCurveReduction.Y1FunctionField K L
  let E : IntermediateField K F := IntermediateField.adjoin K {y1InvJFunc K L}
  have hS_le_E : ∀ s : S, (s : F) ∈ E := by
    rintro ⟨_, p, rfl⟩
    change Polynomial.eval₂ ((algebraMap K F).comp (algebraMap R K)) (y1InvJFunc K L) p ∈ E
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [Polynomial.eval₂_add]; exact E.add_mem h₁ h₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      exact E.mul_mem (E.algebraMap_mem (algebraMap R K c))
        (E.pow_mem (IntermediateField.mem_adjoin_simple_self K (y1InvJFunc K L)) n)
  let embSE : S →+* E :=
    (Subring.subtype S).codRestrict E.toSubring fun x ↦ hS_le_E ⟨x, x.2⟩
  let : Algebra S E := embSE.toAlgebra
  have : IsScalarTower S E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing S E := isFractionRing_y1InvJSubring R K L fun _ ↦ rfl
  have : Algebra.EssFiniteType K F := essFiniteType_y1FunctionField K L h4 hLK
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  have : Module.Finite S (integralClosure S F) :=
    TauCeti.Ring.IsJapanese.finite_integralClosure (R := S) E F
  refine module_finite_of_ringEquiv eS (y1InfRingEquiv R K L) (fun p x ↦ ?_)
  apply Subtype.ext
  have h1 : ((y1InfRingEquiv R K L (p • x) : integralClosure S F) : F) =
      y1InfToFuncField R K L (p • x) := rfl
  have h2 : (((eS p) • (y1InfRingEquiv R K L x) : integralClosure S F) : F) =
      (eS p : F) * y1InfToFuncField R K L x := rfl
  rw [h1, h2, Algebra.smul_def (R := R[X]) (A := Y1InfRing R K L),
    (y1InfToFuncField R K L).map_mul, hAlg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    y1InfToFuncField_y1InfPolyHom]
  rfl

end InfinityChart


end PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart
