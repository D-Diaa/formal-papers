module

public import TauCeti.GroupTheory.Coxeter.Hecke.Operator

/-!
# Iwahori--Hecke Quadratic Generators and Spectral Projectors

This module develops Iwahori--Hecke quadratic generators, Kazhdan--Lusztig shifted generators,
orthogonal idempotent spectral projectors, and bridges to `TauCeti` regular Hecke operators:

1. **Iwahori--Hecke quadratic generators (`IsHeckeQuadraticGen`, `klPosGen`, `klNegGen`,
   `heckeInvGen`, `IsHeckeQuadraticGen.heckeUnit`)**: Kazhdan--Lusztig quadratic relation
   `H * H = ((v : R) - ↑v⁻¹) • H + 1`, shifted generators `C_s = H + v⁻¹` and `C'_s = H - v`,
   factored quadratic identities, explicit unit inverses, and quasi-idempotent eigen-identities.
2. **Spectral projectors (`heckePosProj`, `heckeNegProj`, `hecke_spectral_resolution`)**:
   orthogonal idempotent spectral resolution when `(qSum : R) = (v : R) + ↑v⁻¹` is a unit.
3. **Regular Hecke operator bridges and witnesses (`CoxeterSystem.isHeckeQuadraticGen_heckeLeftMul`,
   `CoxeterSystem.isHeckeQuadraticGen_heckeRightMul`)**: direct bridges to `TauCeti` regular Hecke
   operators and scalar/non-tautology witnesses.

## Main declarations

* `IsHeckeQuadraticGen`, `klPosGen`, `klNegGen`, `heckeInvGen`, `IsHeckeQuadraticGen.heckeUnit`:
  Iwahori--Hecke quadratic relation, Kazhdan--Lusztig shifted generators, and explicit unit inverse.
* `isHeckeQuadraticGen_iff_klNegGen_mul_klPosGen_eq_zero`,
  `isHeckeQuadraticGen_iff_klPosGen_mul_klNegGen_eq_zero`,
  `IsHeckeQuadraticGen.klPosGen_mul_self`, `IsHeckeQuadraticGen.klNegGen_mul_self`: factored
  quadratic relations and quasi-idempotent identities.
* `heckePosProj`, `heckeNegProj`, `IsHeckeQuadraticGen.isIdempotentElem_heckePosProj`,
  `IsHeckeQuadraticGen.isIdempotentElem_heckeNegProj`, `heckePosProj_add_heckeNegProj`,
  `hecke_spectral_resolution`: spectral projectors and resolution.
* `CoxeterSystem.isHeckeQuadraticGen_heckeLeftMul`,
  `CoxeterSystem.isHeckeQuadraticGen_heckeRightMul`: direct bridges to `TauCeti` regular Hecke
  operators.
-/

@[expose] public section

section HeckeQuadraticGenerators

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An element `H` of an `R`-algebra `A` is an Iwahori--Hecke quadratic generator with unit
parameter `v : Rˣ` if it satisfies the Kazhdan--Lusztig quadratic relation
`H * H = ((v : R) - ↑v⁻¹) • H + 1`. -/
def IsHeckeQuadraticGen (v : Rˣ) (H : A) : Prop := H * H = ((v : R) - ↑v⁻¹) • H + 1

/-- Definitional characterization of `IsHeckeQuadraticGen v H`. -/
@[simp, grind =]
theorem isHeckeQuadraticGen_iff (v : Rˣ) (H : A) :
    IsHeckeQuadraticGen v H ↔ H * H = ((v : R) - ↑v⁻¹) • H + 1 := Iff.rfl

/-- The positive Kazhdan--Lusztig shifted generator `C_s = H + v⁻¹ • 1` associated to `H : A` and
`v : Rˣ`. -/
def klPosGen (v : Rˣ) (H : A) : A := H + (↑v⁻¹ : R) • 1

/-- Definitional expansion of `klPosGen v H`. -/
theorem klPosGen_def (v : Rˣ) (H : A) : klPosGen v H = H + (↑v⁻¹ : R) • 1 := rfl

/-- The negative Kazhdan--Lusztig shifted generator `C'_s = H - v • 1` associated to `H : A` and
`v : Rˣ`. -/
def klNegGen (v : Rˣ) (H : A) : A := H - (v : R) • 1

/-- Definitional expansion of `klNegGen v H`. -/
theorem klNegGen_def (v : Rˣ) (H : A) : klNegGen v H = H - (v : R) • 1 := rfl

/-- The candidate unit inverse `H - (v - v⁻¹) • 1` of an Iwahori--Hecke quadratic generator `H`. -/
def heckeInvGen (v : Rˣ) (H : A) : A := H - ((v : R) - ↑v⁻¹) • 1

/-- Definitional expansion of `heckeInvGen v H`. -/
theorem heckeInvGen_def (v : Rˣ) (H : A) : heckeInvGen v H = H - ((v : R) - ↑v⁻¹) • 1 := rfl

/-- The difference `klPosGen v H - klNegGen v H` is the scalar multiple `(v + v⁻¹) • 1`. -/
theorem klPosGen_sub_klNegGen (v : Rˣ) (H : A) :
    klPosGen v H - klNegGen v H = ((v : R) + ↑v⁻¹) • 1 := by
  rw [klPosGen_def, klNegGen_def, add_sub_sub_cancel, add_smul, add_comm]

/-- The sum `klPosGen v H + klNegGen v H` equals `2 • H - (v - v⁻¹) • 1`. -/
theorem klPosGen_add_klNegGen (v : Rˣ) (H : A) :
    klPosGen v H + klNegGen v H = (2 : R) • H - ((v : R) - ↑v⁻¹) • 1 := by
  rw [klPosGen_def, klNegGen_def, sub_smul, two_smul]
  abel

/-- An `R`-algebra homomorphism preserves `klPosGen`. -/
@[simp]
theorem map_klPosGen {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B) (v : Rˣ) (H : A) :
    φ (klPosGen v H) = klPosGen v (φ H) := by simp [klPosGen_def]

/-- An `R`-algebra homomorphism preserves `klNegGen`. -/
@[simp]
theorem map_klNegGen {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B) (v : Rˣ) (H : A) :
    φ (klNegGen v H) = klNegGen v (φ H) := by simp [klNegGen_def]

/-- An `R`-algebra homomorphism preserves `heckeInvGen`. -/
@[simp]
theorem map_heckeInvGen {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B) (v : Rˣ) (H : A) :
    φ (heckeInvGen v H) = heckeInvGen v (φ H) := by simp [heckeInvGen_def]

/-- An `R`-algebra homomorphism preserves `IsHeckeQuadraticGen`. -/
theorem IsHeckeQuadraticGen.map {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B)
    {v : Rˣ} {H : A} (hH : IsHeckeQuadraticGen v H) :
    IsHeckeQuadraticGen v (φ H) := by
  rw [isHeckeQuadraticGen_iff] at hH ⊢
  calc
    φ H * φ H = φ (H * H) := (map_mul φ H H).symm
    _ = φ (((v : R) - ↑v⁻¹) • H + 1) := by rw [hH]
    _ = ((v : R) - ↑v⁻¹) • φ H + 1 := by simp

/-- An `R`-algebra equivalence preserves `IsHeckeQuadraticGen` in both directions. -/
theorem isHeckeQuadraticGen_map_iff {B : Type*} [Ring B] [Algebra R B] (e : A ≃ₐ[R] B)
    (v : Rˣ) (H : A) :
    IsHeckeQuadraticGen v (e H) ↔ IsHeckeQuadraticGen v H :=
  ⟨fun h ↦ by simpa using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

/-- Universal polynomial identity relating `klNegGen v H * klPosGen v H` to the quadratic defect
`H * H - (((v : R) - ↑v⁻¹) • H + 1)`. -/
theorem klNegGen_mul_klPosGen_eq_sub (v : Rˣ) (H : A) :
    klNegGen v H * klPosGen v H = H * H - (((v : R) - ↑v⁻¹) • H + 1) := by
  rw [klNegGen_def, klPosGen_def, sub_mul, mul_add, mul_add, smul_mul_smul_comm, Units.mul_inv,
    one_smul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, mul_one, sub_smul]
  abel

/-- Universal polynomial identity relating `klPosGen v H * klNegGen v H` to the quadratic defect
`H * H - (((v : R) - ↑v⁻¹) • H + 1)`. -/
theorem klPosGen_mul_klNegGen_eq_sub (v : Rˣ) (H : A) :
    klPosGen v H * klNegGen v H = H * H - (((v : R) - ↑v⁻¹) • H + 1) := by
  rw [klPosGen_def, klNegGen_def, add_mul, mul_sub, mul_sub, smul_mul_smul_comm, Units.inv_mul,
    one_smul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, mul_one, sub_smul]
  abel

/-- The shifted generators `klPosGen v H` and `klNegGen v H` always commute. -/
theorem klPosGen_mul_klNegGen_eq_klNegGen_mul_klPosGen (v : Rˣ) (H : A) :
    klPosGen v H * klNegGen v H = klNegGen v H * klPosGen v H := by
  rw [klPosGen_mul_klNegGen_eq_sub, klNegGen_mul_klPosGen_eq_sub]

/-- Factored form of the Iwahori--Hecke quadratic relation:
`IsHeckeQuadraticGen v H ↔ klNegGen v H * klPosGen v H = 0`. -/
theorem isHeckeQuadraticGen_iff_klNegGen_mul_klPosGen_eq_zero (v : Rˣ) (H : A) :
    IsHeckeQuadraticGen v H ↔ klNegGen v H * klPosGen v H = 0 := by
  rw [isHeckeQuadraticGen_iff, klNegGen_mul_klPosGen_eq_sub, sub_eq_zero]

/-- Commuted factored form of the Iwahori--Hecke quadratic relation:
`IsHeckeQuadraticGen v H ↔ klPosGen v H * klNegGen v H = 0`. -/
theorem isHeckeQuadraticGen_iff_klPosGen_mul_klNegGen_eq_zero (v : Rˣ) (H : A) :
    IsHeckeQuadraticGen v H ↔ klPosGen v H * klNegGen v H = 0 := by
  rw [isHeckeQuadraticGen_iff, klPosGen_mul_klNegGen_eq_sub, sub_eq_zero]

namespace IsHeckeQuadraticGen

variable {v : Rˣ} {H : A}

/-- For an Iwahori--Hecke quadratic generator `H`, `klNegGen v H * klPosGen v H = 0`. -/
theorem klNegGen_mul_klPosGen_eq_zero (hH : IsHeckeQuadraticGen v H) :
    klNegGen v H * klPosGen v H = 0 :=
  (isHeckeQuadraticGen_iff_klNegGen_mul_klPosGen_eq_zero v H).mp hH

/-- For an Iwahori--Hecke quadratic generator `H`, `klPosGen v H * klNegGen v H = 0`. -/
theorem klPosGen_mul_klNegGen_eq_zero (hH : IsHeckeQuadraticGen v H) :
    klPosGen v H * klNegGen v H = 0 :=
  (isHeckeQuadraticGen_iff_klPosGen_mul_klNegGen_eq_zero v H).mp hH

/-- Right inverse identity `H * (H - (v - v⁻¹) • 1) = 1` for an Iwahori--Hecke quadratic
generator. -/
theorem mul_heckeInvGen (hH : IsHeckeQuadraticGen v H) :
    H * heckeInvGen v H = 1 := by
  rw [heckeInvGen_def, mul_sub, mul_smul_comm, mul_one, hH, add_sub_cancel_left]

/-- Left inverse identity `(H - (v - v⁻¹) • 1) * H = 1` for an Iwahori--Hecke quadratic
generator. -/
theorem heckeInvGen_mul (hH : IsHeckeQuadraticGen v H) :
    heckeInvGen v H * H = 1 := by
  rw [heckeInvGen_def, sub_mul, smul_mul_assoc, one_mul, hH, add_sub_cancel_left]

/-- Bundled unit attached to an Iwahori--Hecke quadratic generator `H`, with inverse
`heckeInvGen v H = H - (v - v⁻¹) • 1`. -/
def heckeUnit (hH : IsHeckeQuadraticGen v H) : Aˣ where
  val := H
  inv := heckeInvGen v H
  val_inv := hH.mul_heckeInvGen
  inv_val := hH.heckeInvGen_mul

/-- The underlying element of `hH.heckeUnit` is `H`. -/
@[simp, grind =]
theorem val_heckeUnit (hH : IsHeckeQuadraticGen v H) : (hH.heckeUnit : A) = H := rfl

/-- The inverse of `hH.heckeUnit` is `heckeInvGen v H`. -/
@[simp, grind =]
theorem val_inv_heckeUnit (hH : IsHeckeQuadraticGen v H) :
    (↑hH.heckeUnit⁻¹ : A) = heckeInvGen v H := rfl

/-- Every Iwahori--Hecke quadratic generator is a unit in `A`. -/
theorem isUnit (hH : IsHeckeQuadraticGen v H) : IsUnit H := hH.heckeUnit.isUnit

/-- Right eigen-identity `H * klPosGen v H = (v : R) • klPosGen v H`. -/
theorem mul_klPosGen (hH : IsHeckeQuadraticGen v H) :
    H * klPosGen v H = (v : R) • klPosGen v H := by
  have h0 := hH.klNegGen_mul_klPosGen_eq_zero
  rw [klNegGen_def, sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h0
  exact h0

/-- Left eigen-identity `klPosGen v H * H = (v : R) • klPosGen v H`. -/
theorem klPosGen_mul (hH : IsHeckeQuadraticGen v H) :
    klPosGen v H * H = (v : R) • klPosGen v H := by
  have h0 := hH.klPosGen_mul_klNegGen_eq_zero
  rw [klNegGen_def, mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h0
  exact h0

/-- Right eigen-identity `H * klNegGen v H = -(↑v⁻¹ : R) • klNegGen v H`. -/
theorem mul_klNegGen (hH : IsHeckeQuadraticGen v H) :
    H * klNegGen v H = -(↑v⁻¹ : R) • klNegGen v H := by
  have h0 := hH.klPosGen_mul_klNegGen_eq_zero
  rw [klPosGen_def, add_mul, smul_mul_assoc, one_mul, add_eq_zero_iff_eq_neg, ← neg_smul] at h0
  exact h0

/-- Left eigen-identity `klNegGen v H * H = -(↑v⁻¹ : R) • klNegGen v H`. -/
theorem klNegGen_mul (hH : IsHeckeQuadraticGen v H) :
    klNegGen v H * H = -(↑v⁻¹ : R) • klNegGen v H := by
  have h0 := hH.klNegGen_mul_klPosGen_eq_zero
  rw [klPosGen_def, mul_add, mul_smul_comm, mul_one, add_eq_zero_iff_eq_neg, ← neg_smul] at h0
  exact h0

/-- Quasi-idempotent identity `klPosGen v H * klPosGen v H = (v + v⁻¹) • klPosGen v H`. -/
theorem klPosGen_mul_self (hH : IsHeckeQuadraticGen v H) :
    klPosGen v H * klPosGen v H = ((v : R) + ↑v⁻¹) • klPosGen v H := by
  calc
    klPosGen v H * klPosGen v H = (H + (↑v⁻¹ : R) • 1) * klPosGen v H := rfl
    _ = H * klPosGen v H + (↑v⁻¹ : R) • klPosGen v H := by
      rw [add_mul, smul_mul_assoc, one_mul]
    _ = (v : R) • klPosGen v H + (↑v⁻¹ : R) • klPosGen v H := by rw [hH.mul_klPosGen]
    _ = ((v : R) + ↑v⁻¹) • klPosGen v H := (add_smul (v : R) (↑v⁻¹ : R) (klPosGen v H)).symm

/-- Quasi-idempotent identity `klNegGen v H * klNegGen v H = -(v + v⁻¹) • klNegGen v H`. -/
theorem klNegGen_mul_self (hH : IsHeckeQuadraticGen v H) :
    klNegGen v H * klNegGen v H = -((v : R) + ↑v⁻¹) • klNegGen v H := by
  calc
    klNegGen v H * klNegGen v H = (H - (v : R) • 1) * klNegGen v H := rfl
    _ = H * klNegGen v H - (v : R) • klNegGen v H := by
      rw [sub_mul, smul_mul_assoc, one_mul]
    _ = -(↑v⁻¹ : R) • klNegGen v H - (v : R) • klNegGen v H := by rw [hH.mul_klNegGen]
    _ = -((v : R) + ↑v⁻¹) • klNegGen v H := by
      rw [neg_add_rev, add_smul, neg_smul, neg_smul, sub_eq_add_neg]

end IsHeckeQuadraticGen

/-! ### Spectral Projectors -/

/-- The positive spectral projector `p⁺ = qSum⁻¹ • (H + v⁻¹ • 1)` associated to `H : A` and a unit
`qSum : Rˣ` representing `v + v⁻¹`. -/
def heckePosProj (v qSum : Rˣ) (H : A) : A := (↑qSum⁻¹ : R) • klPosGen v H

/-- Definitional expansion of `heckePosProj v qSum H`. -/
theorem heckePosProj_def (v qSum : Rˣ) (H : A) :
    heckePosProj v qSum H = (↑qSum⁻¹ : R) • klPosGen v H := rfl

/-- The negative spectral projector `p⁻ = -qSum⁻¹ • (H - v • 1)` associated to `H : A` and a unit
`qSum : Rˣ` representing `v + v⁻¹`. -/
def heckeNegProj (v qSum : Rˣ) (H : A) : A := -(↑qSum⁻¹ : R) • klNegGen v H

/-- Definitional expansion of `heckeNegProj v qSum H`. -/
theorem heckeNegProj_def (v qSum : Rˣ) (H : A) :
    heckeNegProj v qSum H = -(↑qSum⁻¹ : R) • klNegGen v H := rfl

/-- Completeness of the spectral projectors: `heckePosProj v qSum H + heckeNegProj v qSum H = 1`
whenever `(qSum : R) = (v : R) + ↑v⁻¹`. -/
theorem heckePosProj_add_heckeNegProj {v qSum : Rˣ} (hq : (qSum : R) = (v : R) + ↑v⁻¹) (H : A) :
    heckePosProj v qSum H + heckeNegProj v qSum H = 1 := by
  rw [heckePosProj_def, heckeNegProj_def, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    klPosGen_sub_klNegGen, ← hq, smul_smul, Units.inv_mul, one_smul]

/-- Spectral resolution of `H` in terms of `heckePosProj` and `heckeNegProj`:
`H = (v : R) • heckePosProj v qSum H - (↑v⁻¹ : R) • heckeNegProj v qSum H`. -/
theorem hecke_spectral_resolution {v qSum : Rˣ} (hq : (qSum : R) = (v : R) + ↑v⁻¹) (H : A) :
    (v : R) • heckePosProj v qSum H - (↑v⁻¹ : R) • heckeNegProj v qSum H = H := by
  have hpos : (v : R) • heckePosProj v qSum H = (↑qSum⁻¹ : R) • ((v : R) • klPosGen v H) := by
    rw [heckePosProj_def, smul_smul, smul_smul, mul_comm]
  have hneg :
      (↑v⁻¹ : R) • heckeNegProj v qSum H = -(↑qSum⁻¹ : R) • ((↑v⁻¹ : R) • klNegGen v H) := by
    rw [heckeNegProj_def, neg_smul, smul_neg, neg_smul, smul_smul, smul_smul, mul_comm]
  have hinner :
      (v : R) • klPosGen v H + (↑v⁻¹ : R) • klNegGen v H = ((v : R) + ↑v⁻¹) • H := by
    rw [klPosGen_def, klNegGen_def, smul_add, smul_sub, smul_smul, smul_smul,
      mul_comm (v : R) (↑v⁻¹ : R), add_smul]
    abel
  rw [hpos, hneg, neg_smul, sub_neg_eq_add, ← smul_add, hinner, ← hq, smul_smul, Units.inv_mul,
    one_smul]

namespace IsHeckeQuadraticGen

variable {v qSum : Rˣ} {H : A}

/-- When `(qSum : R) = (v : R) + ↑v⁻¹`, `heckePosProj v qSum H` is idempotent. -/
theorem isIdempotentElem_heckePosProj (hH : IsHeckeQuadraticGen v H)
    (hq : (qSum : R) = (v : R) + ↑v⁻¹) :
    IsIdempotentElem (heckePosProj v qSum H) := by
  rw [IsIdempotentElem, heckePosProj_def, smul_mul_smul_comm, hH.klPosGen_mul_self, ← hq,
    smul_smul, mul_assoc, Units.inv_mul, mul_one]

/-- When `(qSum : R) = (v : R) + ↑v⁻¹`, `heckeNegProj v qSum H` is idempotent. -/
theorem isIdempotentElem_heckeNegProj (hH : IsHeckeQuadraticGen v H)
    (hq : (qSum : R) = (v : R) + ↑v⁻¹) :
    IsIdempotentElem (heckeNegProj v qSum H) := by
  rw [IsIdempotentElem, heckeNegProj_def, smul_mul_smul_comm, neg_mul_neg, hH.klNegGen_mul_self,
    ← hq, smul_smul, mul_neg, mul_assoc, Units.inv_mul, mul_one]

/-- Orthogonality `heckePosProj v qSum H * heckeNegProj v qSum H = 0`. -/
theorem heckePosProj_mul_heckeNegProj (hH : IsHeckeQuadraticGen v H) (qSum : Rˣ) :
    heckePosProj v qSum H * heckeNegProj v qSum H = 0 := by
  rw [heckePosProj_def, heckeNegProj_def, smul_mul_smul_comm,
    hH.klPosGen_mul_klNegGen_eq_zero, smul_zero]

/-- Orthogonality `heckeNegProj v qSum H * heckePosProj v qSum H = 0`. -/
theorem heckeNegProj_mul_heckePosProj (hH : IsHeckeQuadraticGen v H) (qSum : Rˣ) :
    heckeNegProj v qSum H * heckePosProj v qSum H = 0 := by
  rw [heckePosProj_def, heckeNegProj_def, smul_mul_smul_comm,
    hH.klNegGen_mul_klPosGen_eq_zero, smul_zero]

end IsHeckeQuadraticGen

/-! ### Bridge to `TauCeti` Regular Hecke Operators and Non-Vacuity Witnesses -/

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The left regular Hecke operator `cs.heckeLeftMul ((v : R) - ↑v⁻¹) i` satisfies
`IsHeckeQuadraticGen v`. -/
theorem isHeckeQuadraticGen_heckeLeftMul (v : Rˣ) (i : B) :
    IsHeckeQuadraticGen v (cs.heckeLeftMul ((v : R) - ↑v⁻¹) i) := by
  rw [isHeckeQuadraticGen_iff]
  exact cs.heckeLeftMul_mul_self ((v : R) - ↑v⁻¹) i

/-- The right regular Hecke operator `cs.heckeRightMul ((v : R) - ↑v⁻¹) i` satisfies
`IsHeckeQuadraticGen v`. -/
theorem isHeckeQuadraticGen_heckeRightMul (v : Rˣ) (i : B) :
    IsHeckeQuadraticGen v (cs.heckeRightMul ((v : R) - ↑v⁻¹) i) := by
  rw [isHeckeQuadraticGen_iff]
  exact cs.heckeRightMul_mul_self ((v : R) - ↑v⁻¹) i

end CoxeterSystem

/-- Scalar positive witness: `(v : R) • 1` satisfies `IsHeckeQuadraticGen v` in any `R`-algebra. -/
theorem isHeckeQuadraticGen_smul_one (v : Rˣ) :
    IsHeckeQuadraticGen v ((v : R) • (1 : A)) := by
  rw [isHeckeQuadraticGen_iff_klNegGen_mul_klPosGen_eq_zero, klNegGen_def, sub_self, zero_mul]

/-- Scalar negative-eigenvalue witness: `-(↑v⁻¹ : R) • 1` satisfies `IsHeckeQuadraticGen v` in any
`R`-algebra. -/
theorem isHeckeQuadraticGen_neg_inv_smul_one (v : Rˣ) :
    IsHeckeQuadraticGen v (-(↑v⁻¹ : R) • (1 : A)) := by
  rw [isHeckeQuadraticGen_iff_klPosGen_mul_klNegGen_eq_zero, klPosGen_def, neg_smul,
    neg_add_cancel, zero_mul]

/-- Non-tautology witness: in any nontrivial `R`-algebra `A`, `0 : A` does not satisfy
`IsHeckeQuadraticGen v`. -/
theorem not_isHeckeQuadraticGen_zero [Nontrivial A] (v : Rˣ) :
    ¬ IsHeckeQuadraticGen v (0 : A) := by
  rw [isHeckeQuadraticGen_iff, mul_zero, smul_zero, zero_add]
  exact zero_ne_one

end HeckeQuadraticGenerators
