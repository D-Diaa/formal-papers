/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.NBodyConservation.OrbitalElements
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Optimization.Control.ClohessyWiltshire

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# LVLH Rotating Frame, ECI–Hill Transformations, and Hill–Clohessy–Wiltshire Dynamics

Coordinate-exact theory of the Local-Vertical Local-Horizontal (LVLH, or Hill) rotating frame on
$\mathbb{R}^3$ (`Fin 3 → ℝ`, bridged to `EuclideanSpace ℝ (Fin 3)` via
`PaperLib.Dynamics.vecNorm_eq_euclideanSpace_norm`) attached to a circular equatorial reference
orbit of radius `r₀` and mean motion `n`, together with ECI ↔ Hill state transformations,
moving-frame transport identities, exact nonlinear Hill equations of motion, and a quantitative
quadratic linearization error bound relative to the linearized Clohessy–Wiltshire system. All
results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Dynamics.lvlhRadialUnit`, `Dynamics.lvlhAlongTrackUnit`, `Dynamics.lvlhCrossTrackUnit`:
  orthonormal triad vectors of the planar LVLH frame.
* `Dynamics.lvlhFrame`, `Dynamics.lvlhAngularVel`: attitude matrix $R_{\mathrm{LVLH}}(n, t) \in
  \mathrm{SO}(3)$ and constant angular velocity vector $\Omega_{\mathrm{LVLH}}(n) = (0, 0, n)^\top$.
* `Dynamics.eciPosOfHill`, `Dynamics.eciVelOfHill`, `Dynamics.hillPosOfEci`,
  `Dynamics.hillVelOfEci`, `Dynamics.hillToEciEquiv`: coordinate transformations and phase-space
  equivalence between Hill relative coordinates and inertial ECI coordinates.
* `Dynamics.exactHillDrift`, `Dynamics.linearHillDrift`: exact nonlinear Hill relative-motion drift
  and linearized Clohessy–Wiltshire drift vector fields.

## Main results

* `Dynamics.circularEquatorialPos_eq_smul_lvlhRadialUnit`,
  `Dynamics.circularEquatorialVel_eq_smul_lvlhAlongTrackUnit`: reference orbit triad alignment.
* `Dynamics.lvlhFrame_zero`, `Dynamics.lvlhFrame_add`, `Dynamics.lvlhFrame_transpose_eq_neg`,
  `Dynamics.lvlhFrame_mem_specialOrthogonalGroup`, `Dynamics.hasDerivAt_lvlhFrame`,
  `Dynamics.bodyAngularVel_lvlhFrame`, `Dynamics.spatialAngularVel_lvlhFrame`: $\mathrm{SO}(3)$
  group structure, entrywise derivative, and angular velocity of `Dynamics.lvlhFrame`.
* `Dynamics.hillPosOfEci_eciPosOfHill`, `Dynamics.eciPosOfHill_hillPosOfEci`,
  `Dynamics.hillVelOfEci_eciOfHill`, `Dynamics.eciVelOfHill_hillOfEci`,
  `Dynamics.vecNorm_eciPosOfHill`: mutual invertibility and time-independent orbital radius formula.
* `Dynamics.hasDerivAt_eciPosOfHill`, `Dynamics.hasDerivAt_eciVelOfHill`: first- and second-order
  moving-frame transport formulas along LVLH curves.
* `Dynamics.hasDerivAt_eci_twoBody_thrust_iff_exactHill`,
  `Dynamics.isTwoBodySolOn_circularEquatorial_of_zero_hill`: exact ECI–Hill trajectory equivalence
  and equilibrium property of the zero relative state.
* `Dynamics.cwGenerator_mulVec_eq`, `Dynamics.exactHillDrift_zero_eq_linearHillDrift`,
  `Dynamics.vecNorm_exactHillDrift_sub_linearHillDrift_le`: bridge to `Dynamics.cwGenerator`,
  reference-orbit exactness, and quadratic linearization remainder bound.
* `Dynamics.exactHillDrift_zero_witness`, `Dynamics.exactHillDrift_ne_linearHillDrift_at_r0`,
  `Dynamics.exactHillDrift_sub_linearHillDrift_half_witness`: concrete evaluation and sharpness
  checks.

## References

* G. W. Hill, *Researches in the Lunar Theory*, Amer. J. Math. **1** (1878), 5–26,
  doi:10.2307/2369430.
* W. H. Clohessy and R. S. Wiltshire, *Terminal Guidance System for Satellite Rendezvous*,
  J. Aerosp. Sci. **27** (1960), 653–658, doi:10.2514/8.8704.
* J. A. Starek, E. Schmerling, G. D. Maher, B. W. Barbee, and M. Pavone, *Fast, Safe,
  Propellant-Efficient Spacecraft Motion Planning Under Clohessy–Wiltshire–Hill Dynamics*,
  J. Guid. Control Dyn. **40** (2017), 418–438, doi:10.2514/1.g001913.
* C. L. Siegel and J. K. Moser, *Lectures on Celestial Mechanics*, Springer, Berlin–Heidelberg,
  1971, doi:10.1007/978-3-642-87284-6.
* V. I. Arnold, V. V. Kozlov, and A. I. Neishtadt, *Mathematical Aspects of Classical and Celestial
  Mechanics*, Springer, Berlin–Heidelberg, 2006, doi:10.1007/978-3-540-48926-9.

## Tags

LVLH frame, Hill equations, Clohessy-Wiltshire, relative orbital motion, SO(3)
-/

public section

namespace Dynamics

open Matrix
open scoped Matrix
open PaperLib.Dynamics

/-! ### 1. Planar rotating LVLH / Hill frame on `SO(3)` -/

section LvlhFrame

/-- Radial unit vector `ê_r(n, t) = ![cos (n * t), sin (n * t), 0]` of the LVLH frame. -/
@[expose] noncomputable def lvlhRadialUnit (n t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos (n * t), Real.sin (n * t), 0]

theorem lvlhRadialUnit_def (n t : ℝ) :
    lvlhRadialUnit n t = ![Real.cos (n * t), Real.sin (n * t), 0] := rfl

@[simp, grind =]
theorem lvlhRadialUnit_apply (n t : ℝ) (i : Fin 3) :
    lvlhRadialUnit n t i = (![Real.cos (n * t), Real.sin (n * t), 0] : Fin 3 → ℝ) i := rfl

/-- Along-track unit vector `ê_θ(n, t) = ![-sin (n * t), cos (n * t), 0]` of the LVLH frame. -/
@[expose] noncomputable def lvlhAlongTrackUnit (n t : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin (n * t), Real.cos (n * t), 0]

theorem lvlhAlongTrackUnit_def (n t : ℝ) :
    lvlhAlongTrackUnit n t = ![-Real.sin (n * t), Real.cos (n * t), 0] := rfl

@[simp, grind =]
theorem lvlhAlongTrackUnit_apply (n t : ℝ) (i : Fin 3) :
    lvlhAlongTrackUnit n t i =
      (![-Real.sin (n * t), Real.cos (n * t), 0] : Fin 3 → ℝ) i := rfl

/-- Cross-track unit vector `ê_h = ![0, 0, 1]` of the LVLH frame. -/
@[expose] def lvlhCrossTrackUnit : Fin 3 → ℝ := ![0, 0, 1]

theorem lvlhCrossTrackUnit_def : lvlhCrossTrackUnit = ![0, 0, 1] := rfl

@[simp, grind =]
theorem lvlhCrossTrackUnit_apply (i : Fin 3) :
    lvlhCrossTrackUnit i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl

/-- The circular equatorial reference position is `r₀ • lvlhRadialUnit n t`. -/
theorem circularEquatorialPos_eq_smul_lvlhRadialUnit (r₀ n t : ℝ) :
    circularEquatorialPos r₀ n t = r₀ • lvlhRadialUnit n t := by
  ext i
  fin_cases i <;> simp [circularEquatorialPos_apply]

/-- The circular equatorial reference velocity is `(r₀ * n) • lvlhAlongTrackUnit n t`. -/
theorem circularEquatorialVel_eq_smul_lvlhAlongTrackUnit (r₀ n t : ℝ) :
    circularEquatorialVel r₀ n t = (r₀ * n) • lvlhAlongTrackUnit n t := by
  ext i
  fin_cases i <;> simp [circularEquatorialVel_apply, mul_assoc]

/-- Attitude matrix `R_LVLH(n, t) ∈ SO(3)` of the planar LVLH (Hill) rotating frame with columns
`lvlhRadialUnit n t`, `lvlhAlongTrackUnit n t`, and `lvlhCrossTrackUnit`. -/
@[expose] noncomputable def lvlhFrame (n t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then Real.cos (n * t)
    else if i.1 = 0 ∧ j.1 = 1 then -Real.sin (n * t)
    else if i.1 = 1 ∧ j.1 = 0 then Real.sin (n * t)
    else if i.1 = 1 ∧ j.1 = 1 then Real.cos (n * t)
    else if i.1 = 2 ∧ j.1 = 2 then 1
    else 0

theorem lvlhFrame_def (n t : ℝ) :
    lvlhFrame n t = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then Real.cos (n * t)
      else if i.1 = 0 ∧ j.1 = 1 then -Real.sin (n * t)
      else if i.1 = 1 ∧ j.1 = 0 then Real.sin (n * t)
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos (n * t)
      else if i.1 = 2 ∧ j.1 = 2 then 1
      else 0 := rfl

@[simp, grind =]
theorem lvlhFrame_apply (n t : ℝ) (i j : Fin 3) :
    lvlhFrame n t i j =
      if i.1 = 0 ∧ j.1 = 0 then Real.cos (n * t)
      else if i.1 = 0 ∧ j.1 = 1 then -Real.sin (n * t)
      else if i.1 = 1 ∧ j.1 = 0 then Real.sin (n * t)
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos (n * t)
      else if i.1 = 2 ∧ j.1 = 2 then 1
      else 0 := rfl

/-- Column `0` of `lvlhFrame n t` is `lvlhRadialUnit n t`. -/
@[simp]
theorem lvlhFrame_col_zero (n t : ℝ) : (lvlhFrame n t).col 0 = lvlhRadialUnit n t := by
  ext i
  fin_cases i <;> simp

/-- Column `1` of `lvlhFrame n t` is `lvlhAlongTrackUnit n t`. -/
@[simp]
theorem lvlhFrame_col_one (n t : ℝ) : (lvlhFrame n t).col 1 = lvlhAlongTrackUnit n t := by
  ext i
  fin_cases i <;> simp

/-- Column `2` of `lvlhFrame n t` is `lvlhCrossTrackUnit`. -/
@[simp]
theorem lvlhFrame_col_two (n t : ℝ) : (lvlhFrame n t).col 2 = lvlhCrossTrackUnit := by
  ext i
  fin_cases i <;> simp

/-- At time `t = 0`, `lvlhFrame n 0` is the identity matrix. -/
@[simp]
theorem lvlhFrame_zero (n : ℝ) : lvlhFrame n 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Time-addition law `lvlhFrame n (t₁ + t₂) = lvlhFrame n t₁ * lvlhFrame n t₂`. -/
theorem lvlhFrame_add (n t₁ t₂ : ℝ) :
    lvlhFrame n (t₁ + t₂) = lvlhFrame n t₁ * lvlhFrame n t₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lvlhFrame_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_add, Real.cos_add,
      Real.sin_add] <;>
    ring

/-- The transpose of `lvlhFrame n t` equals `lvlhFrame n (-t)`. -/
@[simp]
theorem lvlhFrame_transpose_eq_neg (n t : ℝ) : (lvlhFrame n t)ᵀ = lvlhFrame n (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Right orthogonality `lvlhFrame n t * (lvlhFrame n t)ᵀ = 1`. -/
theorem lvlhFrame_mul_transpose (n t : ℝ) : lvlhFrame n t * (lvlhFrame n t)ᵀ = 1 := by
  rw [lvlhFrame_transpose_eq_neg, ← lvlhFrame_add, add_neg_cancel, lvlhFrame_zero]

/-- Left orthogonality `(lvlhFrame n t)ᵀ * lvlhFrame n t = 1`. -/
theorem transpose_mul_lvlhFrame (n t : ℝ) : (lvlhFrame n t)ᵀ * lvlhFrame n t = 1 := by
  rw [lvlhFrame_transpose_eq_neg, ← lvlhFrame_add, neg_add_cancel, lvlhFrame_zero]

/-- Determinant of `lvlhFrame n t` equals `1`. -/
theorem det_lvlhFrame (n t : ℝ) : (lvlhFrame n t).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [lvlhFrame_apply]
  linear_combination Real.cos_sq_add_sin_sq (n * t)

/-- Every LVLH frame matrix `lvlhFrame n t` lies in `SO(3)`. -/
theorem lvlhFrame_mem_specialOrthogonalGroup (n t : ℝ) :
    lvlhFrame n t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (lvlhFrame_mul_transpose n t), det_lvlhFrame n t⟩

/-- Constant LVLH angular velocity vector `Ω_LVLH(n) = ![0, 0, n]` in body and spatial
coordinates. -/
@[expose] def lvlhAngularVel (n : ℝ) : Fin 3 → ℝ := ![0, 0, n]

theorem lvlhAngularVel_def (n : ℝ) : lvlhAngularVel n = ![0, 0, n] := rfl

@[simp, grind =]
theorem lvlhAngularVel_apply (n : ℝ) (i : Fin 3) :
    lvlhAngularVel n i = (![0, 0, n] : Fin 3 → ℝ) i := rfl

/-- Entrywise derivative of `lvlhFrame`:
`(d/dt) lvlhFrame n t = lvlhFrame n t * (lvlhAngularVel n)^`. -/
theorem hasDerivAt_lvlhFrame (n t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ lvlhFrame n s i j)
      ((lvlhFrame n t * TauCeti.crossProductMatrix ℝ (lvlhAngularVel n)) i j) t := by
  have hnt : HasDerivAt (fun s : ℝ ↦ n * s) n t := by
    simpa using (hasDerivAt_id t).const_mul n
  have hc : HasDerivAt (fun s ↦ Real.cos (n * s)) (-n * Real.sin (n * t)) t :=
    ((Real.hasDerivAt_cos (n * t)).comp t hnt).congr_deriv (by ring)
  have hs : HasDerivAt (fun s ↦ Real.sin (n * s)) (n * Real.cos (n * t)) t :=
    ((Real.hasDerivAt_sin (n * t)).comp t hnt).congr_deriv (by ring)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      lvlhFrame_apply, lvlhAngularVel_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
      Nat.mod_succ, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, and_self, and_true, and_false, ↓reduceIte,
      zero_mul, add_zero, zero_add] <;>
    first
    | exact (hasDerivAt_const t _).congr_deriv (by ring)
    | exact hc.congr_deriv (by ring)
    | exact hs.congr_deriv (by ring)
    | exact hs.fun_neg.congr_deriv (by ring)

/-- Entrywise derivative of `(lvlhFrame n s)ᵀ`:
`(d/dt) (lvlhFrame n t)ᵀ = -(lvlhAngularVel n)^ * (lvlhFrame n t)ᵀ`. -/
theorem hasDerivAt_transpose_lvlhFrame (n t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ (lvlhFrame n s)ᵀ i j)
      ((-(TauCeti.crossProductMatrix ℝ (lvlhAngularVel n) * (lvlhFrame n t)ᵀ)) i j) t := by
  refine (hasDerivAt_lvlhFrame n t j i).congr_deriv ?_
  have hneg : -(TauCeti.crossProductMatrix ℝ (lvlhAngularVel n) * (lvlhFrame n t)ᵀ) =
      (lvlhFrame n t * TauCeti.crossProductMatrix ℝ (lvlhAngularVel n))ᵀ := by
    rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul]
  rw [hneg, Matrix.transpose_apply]

/-- The `matrixEntryDeriv` of `lvlhFrame n` at `t` equals `lvlhFrame n t * (lvlhAngularVel n)^`. -/
theorem matrixEntryDeriv_lvlhFrame (n t : ℝ) :
    matrixEntryDeriv (lvlhFrame n) t =
      lvlhFrame n t * TauCeti.crossProductMatrix ℝ (lvlhAngularVel n) :=
  matrixEntryDeriv_eq (hasDerivAt_lvlhFrame n t)

/-- The body angular velocity of `lvlhFrame n` is identically `lvlhAngularVel n`. -/
theorem bodyAngularVel_lvlhFrame (n t : ℝ) :
    bodyAngularVel (lvlhFrame n t) (matrixEntryDeriv (lvlhFrame n) t) = lvlhAngularVel n := by
  rw [matrixEntryDeriv_lvlhFrame]
  exact bodyAngularVel_of_eq_mul_crossProductMatrix
    (lvlhFrame_mem_specialOrthogonalGroup n t).1 rfl

/-- The spatial angular velocity of `lvlhFrame n` is identically `lvlhAngularVel n`. -/
theorem spatialAngularVel_lvlhFrame (n t : ℝ) :
    spatialAngularVel (lvlhFrame n t) (matrixEntryDeriv (lvlhFrame n) t) = lvlhAngularVel n := by
  rw [matrixEntryDeriv_lvlhFrame]
  refine spatialAngularVel_of_eq_crossProductMatrix_mul
    (lvlhFrame_mem_specialOrthogonalGroup n t).1 ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply] <;>
    ring

end LvlhFrame

/-! ### 2. ECI ↔ Hill state maps, equivalence, and moving-frame transport -/

section EciHillMaps

/-- ECI position vector corresponding to Hill-frame relative position `ρ` around the circular
equatorial reference orbit `(r₀, n)` at time `t`. -/
@[expose] noncomputable def eciPosOfHill (r₀ n t : ℝ) (ρ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  circularEquatorialPos r₀ n t + lvlhFrame n t *ᵥ ρ

theorem eciPosOfHill_def (r₀ n t : ℝ) (ρ : Fin 3 → ℝ) :
    eciPosOfHill r₀ n t ρ = circularEquatorialPos r₀ n t + lvlhFrame n t *ᵥ ρ := rfl

@[simp, grind =]
theorem eciPosOfHill_apply (r₀ n t : ℝ) (ρ : Fin 3 → ℝ) (i : Fin 3) :
    eciPosOfHill r₀ n t ρ i = circularEquatorialPos r₀ n t i + (lvlhFrame n t *ᵥ ρ) i := rfl

/-- ECI velocity vector corresponding to Hill-frame relative position `ρ` and relative velocity `ν`
around the circular equatorial reference orbit `(r₀, n)` at time `t`. -/
@[expose] noncomputable def eciVelOfHill (r₀ n t : ℝ) (ρ ν : Fin 3 → ℝ) : Fin 3 → ℝ :=
  circularEquatorialVel r₀ n t + lvlhFrame n t *ᵥ (ν + lvlhAngularVel n ⨯₃ ρ)

theorem eciVelOfHill_def (r₀ n t : ℝ) (ρ ν : Fin 3 → ℝ) :
    eciVelOfHill r₀ n t ρ ν =
      circularEquatorialVel r₀ n t + lvlhFrame n t *ᵥ (ν + lvlhAngularVel n ⨯₃ ρ) := rfl

@[simp, grind =]
theorem eciVelOfHill_apply (r₀ n t : ℝ) (ρ ν : Fin 3 → ℝ) (i : Fin 3) :
    eciVelOfHill r₀ n t ρ ν i =
      circularEquatorialVel r₀ n t i + (lvlhFrame n t *ᵥ (ν + lvlhAngularVel n ⨯₃ ρ)) i := rfl

/-- Hill-frame relative position extracted from an ECI position vector `r`. -/
@[expose] noncomputable def hillPosOfEci (r₀ n t : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (lvlhFrame n t)ᵀ *ᵥ (r - circularEquatorialPos r₀ n t)

theorem hillPosOfEci_def (r₀ n t : ℝ) (r : Fin 3 → ℝ) :
    hillPosOfEci r₀ n t r = (lvlhFrame n t)ᵀ *ᵥ (r - circularEquatorialPos r₀ n t) := rfl

@[simp, grind =]
theorem hillPosOfEci_apply (r₀ n t : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    hillPosOfEci r₀ n t r i = ((lvlhFrame n t)ᵀ *ᵥ (r - circularEquatorialPos r₀ n t)) i := rfl

/-- Hill-frame relative velocity extracted from an ECI state `(r, v)`. -/
@[expose] noncomputable def hillVelOfEci (r₀ n t : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (lvlhFrame n t)ᵀ *ᵥ (v - circularEquatorialVel r₀ n t) -
    lvlhAngularVel n ⨯₃ hillPosOfEci r₀ n t r

theorem hillVelOfEci_def (r₀ n t : ℝ) (r v : Fin 3 → ℝ) :
    hillVelOfEci r₀ n t r v =
      (lvlhFrame n t)ᵀ *ᵥ (v - circularEquatorialVel r₀ n t) -
        lvlhAngularVel n ⨯₃ hillPosOfEci r₀ n t r := rfl

@[simp, grind =]
theorem hillVelOfEci_apply (r₀ n t : ℝ) (r v : Fin 3 → ℝ) (i : Fin 3) :
    hillVelOfEci r₀ n t r v i =
      ((lvlhFrame n t)ᵀ *ᵥ (v - circularEquatorialVel r₀ n t) -
        lvlhAngularVel n ⨯₃ hillPosOfEci r₀ n t r) i := rfl

/-- Left-inverse position identity: `hillPosOfEci r₀ n t (eciPosOfHill r₀ n t ρ) = ρ`. -/
@[simp]
theorem hillPosOfEci_eciPosOfHill (r₀ n t : ℝ) (ρ : Fin 3 → ℝ) :
    hillPosOfEci r₀ n t (eciPosOfHill r₀ n t ρ) = ρ := by
  rw [hillPosOfEci_def, eciPosOfHill_def, add_sub_cancel_left, Matrix.mulVec_mulVec,
    transpose_mul_lvlhFrame, Matrix.one_mulVec]

/-- Right-inverse position identity: `eciPosOfHill r₀ n t (hillPosOfEci r₀ n t r) = r`. -/
@[simp]
theorem eciPosOfHill_hillPosOfEci (r₀ n t : ℝ) (r : Fin 3 → ℝ) :
    eciPosOfHill r₀ n t (hillPosOfEci r₀ n t r) = r := by
  rw [eciPosOfHill_def, hillPosOfEci_def, Matrix.mulVec_mulVec, lvlhFrame_mul_transpose,
    Matrix.one_mulVec, add_sub_cancel]

/-- Left-inverse velocity identity:
`hillVelOfEci r₀ n t (eciPosOfHill r₀ n t ρ) (eciVelOfHill r₀ n t ρ ν) = ν`. -/
@[simp]
theorem hillVelOfEci_eciOfHill (r₀ n t : ℝ) (ρ ν : Fin 3 → ℝ) :
    hillVelOfEci r₀ n t (eciPosOfHill r₀ n t ρ) (eciVelOfHill r₀ n t ρ ν) = ν := by
  rw [hillVelOfEci_def, eciVelOfHill_def, hillPosOfEci_eciPosOfHill, add_sub_cancel_left,
    Matrix.mulVec_mulVec, transpose_mul_lvlhFrame, Matrix.one_mulVec, add_sub_cancel_right]

/-- Right-inverse velocity identity:
`eciVelOfHill r₀ n t (hillPosOfEci r₀ n t r) (hillVelOfEci r₀ n t r v) = v`. -/
@[simp]
theorem eciVelOfHill_hillOfEci (r₀ n t : ℝ) (r v : Fin 3 → ℝ) :
    eciVelOfHill r₀ n t (hillPosOfEci r₀ n t r) (hillVelOfEci r₀ n t r v) = v := by
  rw [eciVelOfHill_def, hillVelOfEci_def, sub_add_cancel, Matrix.mulVec_mulVec,
    lvlhFrame_mul_transpose, Matrix.one_mulVec, add_sub_cancel]

/-- Bundled phase-space equivalence between Hill relative coordinates `(ρ, ν)` and inertial ECI
coordinates `(r, v)` at time `t`. -/
@[expose] noncomputable def hillToEciEquiv (r₀ n t : ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun p := (eciPosOfHill r₀ n t p.1, eciVelOfHill r₀ n t p.1 p.2)
  invFun q := (hillPosOfEci r₀ n t q.1, hillVelOfEci r₀ n t q.1 q.2)
  left_inv p := Prod.ext (hillPosOfEci_eciPosOfHill r₀ n t p.1)
    (hillVelOfEci_eciOfHill r₀ n t p.1 p.2)
  right_inv q := Prod.ext (eciPosOfHill_hillPosOfEci r₀ n t q.1)
    (eciVelOfHill_hillOfEci r₀ n t q.1 q.2)

@[simp]
theorem hillToEciEquiv_apply (r₀ n t : ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    hillToEciEquiv r₀ n t p = (eciPosOfHill r₀ n t p.1, eciVelOfHill r₀ n t p.1 p.2) := rfl

@[simp]
theorem hillToEciEquiv_symm_apply (r₀ n t : ℝ) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (hillToEciEquiv r₀ n t).symm q = (hillPosOfEci r₀ n t q.1, hillVelOfEci r₀ n t q.1 q.2) :=
  rfl

/-- At zero relative position `ρ = 0`, `eciPosOfHill` reduces to `circularEquatorialPos`. -/
@[simp]
theorem eciPosOfHill_zero (r₀ n t : ℝ) :
    eciPosOfHill r₀ n t 0 = circularEquatorialPos r₀ n t := by
  rw [eciPosOfHill_def, Matrix.mulVec_zero, add_zero]

/-- At zero relative state `ρ = 0, ν = 0`, `eciVelOfHill` reduces to `circularEquatorialVel`. -/
@[simp]
theorem eciVelOfHill_zero (r₀ n t : ℝ) :
    eciVelOfHill r₀ n t 0 0 = circularEquatorialVel r₀ n t := by
  rw [eciVelOfHill_def, map_zero, add_zero, Matrix.mulVec_zero, add_zero]

/-- Factoring `eciPosOfHill` through the LVLH attitude matrix:
`eciPosOfHill r₀ n t ρ = lvlhFrame n t *ᵥ ![r₀ + ρ 0, ρ 1, ρ 2]`. -/
theorem eciPosOfHill_eq_lvlhFrame_mulVec (r₀ n t : ℝ) (ρ : Fin 3 → ℝ) :
    eciPosOfHill r₀ n t ρ = lvlhFrame n t *ᵥ ![r₀ + ρ 0, ρ 1, ρ 2] := by
  have h0 : circularEquatorialPos r₀ n t = lvlhFrame n t *ᵥ ![r₀, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [circularEquatorialPos_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [eciPosOfHill_def, h0, ← Matrix.mulVec_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Any orthogonal `3 × 3` matrix preserves `vecNorm`. -/
theorem vecNorm_mulVec_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    vecNorm (R *ᵥ v) = vecNorm v := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  rw [vecNorm_def, vecNorm_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]

/-- Time-independent orbital radius formula in Hill coordinates:
`vecNorm (eciPosOfHill r₀ n t ρ) = vecNorm ![r₀ + ρ 0, ρ 1, ρ 2]`. -/
theorem vecNorm_eciPosOfHill (r₀ n t : ℝ) (ρ : Fin 3 → ℝ) :
    vecNorm (eciPosOfHill r₀ n t ρ) = vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] := by
  rw [eciPosOfHill_eq_lvlhFrame_mulVec]
  exact vecNorm_mulVec_of_mem_orthogonalGroup (lvlhFrame_mem_specialOrthogonalGroup n t).1 _

private lemma hasDerivAt_circularEquatorialPos (r₀ n t : ℝ) :
    HasDerivAt (circularEquatorialPos r₀ n) (circularEquatorialVel r₀ n t) t := by
  have hnt : HasDerivAt (fun s : ℝ ↦ n * s) n t := by
    simpa using (hasDerivAt_id t).const_mul n
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (((Real.hasDerivAt_cos (n * t)).comp t hnt).const_mul r₀).congr_deriv ?_
    change r₀ * (-Real.sin (n * t) * n) = circularEquatorialVel r₀ n t 0
    rw [circularEquatorialVel_apply]; simp only [Matrix.cons_val_zero]; ring
  · refine (((Real.hasDerivAt_sin (n * t)).comp t hnt).const_mul r₀).congr_deriv ?_
    change r₀ * (Real.cos (n * t) * n) = circularEquatorialVel r₀ n t 1
    rw [circularEquatorialVel_apply]; dsimp [Matrix.cons_val_one]; ring
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv rfl

private lemma hasDerivAt_circularEquatorialVel (r₀ n t : ℝ) :
    HasDerivAt (circularEquatorialVel r₀ n) (-(r₀ * n ^ 2) • lvlhRadialUnit n t) t := by
  have hnt : HasDerivAt (fun s : ℝ ↦ n * s) n t := by
    simpa using (hasDerivAt_id t).const_mul n
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (((Real.hasDerivAt_sin (n * t)).comp t hnt).const_mul (r₀ * n)).fun_neg.congr_deriv ?_
    change -(r₀ * n * (Real.cos (n * t) * n)) = (-(r₀ * n ^ 2) • lvlhRadialUnit n t) 0
    simp only [Pi.smul_apply, smul_eq_mul, lvlhRadialUnit_apply, Matrix.cons_val_zero]; ring
  · refine (((Real.hasDerivAt_cos (n * t)).comp t hnt).const_mul (r₀ * n)).congr_deriv ?_
    change r₀ * n * (-Real.sin (n * t) * n) = (-(r₀ * n ^ 2) • lvlhRadialUnit n t) 1
    simp only [Pi.smul_apply, smul_eq_mul, lvlhRadialUnit_apply]; dsimp; ring
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)

private lemma transpose_lvlhFrame_mul_self_mul_crossProductMatrix (n t : ℝ) :
    (lvlhFrame n t)ᵀ * (lvlhFrame n t * TauCeti.crossProductMatrix ℝ (lvlhAngularVel n)) =
      TauCeti.crossProductMatrix ℝ (lvlhAngularVel n) := by
  rw [← Matrix.mul_assoc, transpose_mul_lvlhFrame, Matrix.one_mul]

/-- **First-order moving-frame transport in LVLH**: along a curve `ρ` with `HasDerivAt ρ (ν t) t`,
the inertial ECI position `s ↦ eciPosOfHill r₀ n s (ρ s)` has derivative
`eciVelOfHill r₀ n t (ρ t) (ν t)` at `t`. -/
theorem hasDerivAt_eciPosOfHill {r₀ n t : ℝ} {ρ ν : ℝ → Fin 3 → ℝ}
    (hρ : HasDerivAt ρ (ν t) t) :
    HasDerivAt (fun s ↦ eciPosOfHill r₀ n s (ρ s)) (eciVelOfHill r₀ n t (ρ t) (ν t)) t := by
  have hframe := hasDerivAt_mulVec_of_bodySkewMat_eq (lvlhFrame_mul_transpose n t)
    (transpose_lvlhFrame_mul_self_mul_crossProductMatrix n t) (hasDerivAt_lvlhFrame n t) hρ
  exact ((hasDerivAt_circularEquatorialPos r₀ n t).fun_add hframe).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (eciPosOfHill_def _ _ _ _).symm)

/-- **Second-order moving-frame transport in LVLH**: along curves `ρ, ν` with
`HasDerivAt ρ (ν t) t` and `HasDerivAt ν ν' t`, the inertial ECI velocity
`s ↦ eciVelOfHill r₀ n s (ρ s) (ν s)` has derivative
`-(r₀ * n ^ 2) • lvlhRadialUnit n t + lvlhFrame n t *ᵥ (ν' + 2 • (lvlhAngularVel n ⨯₃ ν t) +
lvlhAngularVel n ⨯₃ (lvlhAngularVel n ⨯₃ ρ t))` at `t`. -/
theorem hasDerivAt_eciVelOfHill {r₀ n t : ℝ} {ρ ν : ℝ → Fin 3 → ℝ} {ν' : Fin 3 → ℝ}
    (hρ : HasDerivAt ρ (ν t) t) (hν : HasDerivAt ν ν' t) :
    HasDerivAt (fun s ↦ eciVelOfHill r₀ n s (ρ s) (ν s))
      (-(r₀ * n ^ 2) • lvlhRadialUnit n t +
        lvlhFrame n t *ᵥ
          (ν' + (2 : ℝ) • (lvlhAngularVel n ⨯₃ ν t) +
            lvlhAngularVel n ⨯₃ (lvlhAngularVel n ⨯₃ ρ t))) t := by
  have h2 := hasDerivAt_second_mulVec_of_bodyAngularVel (lvlhFrame_mul_transpose n t)
    (transpose_lvlhFrame_mul_self_mul_crossProductMatrix n t) (hasDerivAt_lvlhFrame n t) hρ hν
    (hasDerivAt_const t (lvlhAngularVel n))
  have h2' : HasDerivAt (fun s ↦ lvlhFrame n s *ᵥ (ν s + lvlhAngularVel n ⨯₃ ρ s))
      (lvlhFrame n t *ᵥ (ν' + (2 : ℝ) • (lvlhAngularVel n ⨯₃ ν t) +
        lvlhAngularVel n ⨯₃ (lvlhAngularVel n ⨯₃ ρ t))) t := by
    refine h2.congr_deriv ?_
    rw [show ((0 : Fin 3 → ℝ) ⨯₃ ρ t) = 0 from by simp, add_zero]
  exact ((hasDerivAt_circularEquatorialVel r₀ n t).fun_add h2').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (eciVelOfHill_def _ _ _ _ _).symm)

end EciHillMaps

/-! ### 3. Exact nonlinear Hill ODE, Clohessy–Wiltshire linearization, and remainder bound -/

section HillAndLinearization

/-- Exact nonlinear Hill (LVLH) relative-motion drift vector field for gravitational parameter `μ`,
circular reference radius `r₀`, and mean motion `n`. -/
@[expose] noncomputable def exactHillDrift (μ r₀ n : ℝ) (ρ ν : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * n * ν 1 + n ^ 2 * (r₀ + ρ 0) - μ * (r₀ + ρ 0) / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3,
    -2 * n * ν 0 + n ^ 2 * ρ 1 - μ * ρ 1 / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3,
    -μ * ρ 2 / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3]

theorem exactHillDrift_def (μ r₀ n : ℝ) (ρ ν : Fin 3 → ℝ) :
    exactHillDrift μ r₀ n ρ ν =
      ![2 * n * ν 1 + n ^ 2 * (r₀ + ρ 0) - μ * (r₀ + ρ 0) / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3,
        -2 * n * ν 0 + n ^ 2 * ρ 1 - μ * ρ 1 / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3,
        -μ * ρ 2 / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3] := rfl

@[simp, grind =]
theorem exactHillDrift_apply (μ r₀ n : ℝ) (ρ ν : Fin 3 → ℝ) (i : Fin 3) :
    exactHillDrift μ r₀ n ρ ν i =
      (![2 * n * ν 1 + n ^ 2 * (r₀ + ρ 0) - μ * (r₀ + ρ 0) / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3,
        -2 * n * ν 0 + n ^ 2 * ρ 1 - μ * ρ 1 / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3,
        -μ * ρ 2 / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3] : Fin 3 → ℝ) i := rfl

private lemma vecNorm_fst_zero_zero (c : ℝ) : vecNorm ![c, (0 : ℝ), 0] = |c| := by
  rw [vecNorm_def, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero]
  rw [← sq, Real.sqrt_sq_eq_abs]

private lemma vecNorm_fst_zero_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    vecNorm ![c, (0 : ℝ), 0] = c := by
  rw [vecNorm_fst_zero_zero, abs_of_nonneg hc]

private lemma transport_exactHillDrift_eq (μ r₀ n t : ℝ) (ρ ν a : Fin 3 → ℝ) :
    -(r₀ * n ^ 2) • lvlhRadialUnit n t +
      lvlhFrame n t *ᵥ
        (exactHillDrift μ r₀ n ρ ν + a + (2 : ℝ) • (lvlhAngularVel n ⨯₃ ν) +
          lvlhAngularVel n ⨯₃ (lvlhAngularVel n ⨯₃ ρ)) =
      twoBodyAccel μ (eciPosOfHill r₀ n t ρ) + lvlhFrame n t *ᵥ a := by
  have hrad : -(r₀ * n ^ 2) • lvlhRadialUnit n t = lvlhFrame n t *ᵥ ![-(r₀ * n ^ 2), 0, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hgrav : twoBodyAccel μ (eciPosOfHill r₀ n t ρ) =
      lvlhFrame n t *ᵥ ((-(μ / vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] ^ 3)) • ![r₀ + ρ 0, ρ 1, ρ 2]) := by
    rw [twoBodyAccel_def, vecNorm_eciPosOfHill, eciPosOfHill_eq_lvlhFrame_mulVec,
      Matrix.mulVec_smul]
  rw [hrad, hgrav, ← Matrix.mulVec_add, ← Matrix.mulVec_add]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, exactHillDrift_apply, lvlhAngularVel_apply,
      cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

private lemma hasDerivAt_transpose_lvlhFrame_mulVec {n t : ℝ} {w : ℝ → Fin 3 → ℝ}
    {w' : Fin 3 → ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ (lvlhFrame n s)ᵀ *ᵥ w s)
      ((lvlhFrame n t)ᵀ *ᵥ w' - lvlhAngularVel n ⨯₃ ((lvlhFrame n t)ᵀ *ᵥ w t)) t := by
  refine (hasDerivAt_mulVec_frame (hasDerivAt_transpose_lvlhFrame n t) hw).congr_deriv ?_
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    sub_eq_add_neg]

/-- **Exact ECI–Hill equivalence**: for arbitrary curves `ρ, ν : ℝ → Fin 3 → ℝ` and Hill-frame
thrust acceleration `aHill : ℝ → Fin 3 → ℝ`, with `r s := eciPosOfHill r₀ n s (ρ s)` and
`v s := eciVelOfHill r₀ n s (ρ s) (ν s)`, `(ρ, ν)` satisfies the exact nonlinear Hill ODE at `t` if
and only if `(r, v)` satisfies the ECI two-body ODE with rotated thrust `lvlhFrame n t *ᵥ aHill t`
at `t`. -/
theorem hasDerivAt_eci_twoBody_thrust_iff_exactHill {μ r₀ n t : ℝ}
    {ρ ν aHill : ℝ → Fin 3 → ℝ} :
    (HasDerivAt ρ (ν t) t ∧ HasDerivAt ν (exactHillDrift μ r₀ n (ρ t) (ν t) + aHill t) t) ↔
      (HasDerivAt (fun s ↦ eciPosOfHill r₀ n s (ρ s)) (eciVelOfHill r₀ n t (ρ t) (ν t)) t ∧
        HasDerivAt (fun s ↦ eciVelOfHill r₀ n s (ρ s) (ν s))
          (twoBodyAccel μ (eciPosOfHill r₀ n t (ρ t)) + lvlhFrame n t *ᵥ aHill t) t) := by
  constructor
  · -- Step 1: Differentiate the forward ECI maps via moving-frame transport.
    rintro ⟨hρ, hν⟩
    refine ⟨hasDerivAt_eciPosOfHill hρ, ?_⟩
    exact (hasDerivAt_eciVelOfHill hρ hν).congr_deriv
      (transport_exactHillDrift_eq μ r₀ n t (ρ t) (ν t) (aHill t))
  · -- Step 2: Recover `HasDerivAt ρ (ν t) t` by differentiating `hillPosOfEci`.
    rintro ⟨hr, hv⟩
    let r : ℝ → Fin 3 → ℝ := fun s ↦ eciPosOfHill r₀ n s (ρ s)
    let v : ℝ → Fin 3 → ℝ := fun s ↦ eciVelOfHill r₀ n s (ρ s) (ν s)
    have hρ_eq : ρ = fun s ↦ hillPosOfEci r₀ n s (r s) :=
      funext fun s ↦ (hillPosOfEci_eciPosOfHill r₀ n s (ρ s)).symm
    have hρ_diff : HasDerivAt ρ (ν t) t := by
      have hw := hasDerivAt_transpose_lvlhFrame_mulVec (n := n)
        (hr.sub (hasDerivAt_circularEquatorialPos r₀ n t))
      have hw' : HasDerivAt (fun s ↦ hillPosOfEci r₀ n s (r s)) (ν t) t := by
        refine hw.congr_deriv ?_
        calc (lvlhFrame n t)ᵀ *ᵥ (v t - circularEquatorialVel r₀ n t) -
              lvlhAngularVel n ⨯₃ ((lvlhFrame n t)ᵀ *ᵥ (r t - circularEquatorialPos r₀ n t))
            = hillVelOfEci r₀ n t (r t) (v t) := rfl
          _ = ν t := hillVelOfEci_eciOfHill r₀ n t (ρ t) (ν t)
      rwa [← hρ_eq] at hw'
    -- Step 3: Differentiate `hillVelOfEci` and pull back the ECI acceleration via `R_LVLHᵀ`.
    have hν_diff : HasDerivAt ν (exactHillDrift μ r₀ n (ρ t) (ν t) + aHill t) t := by
      have hw := hasDerivAt_transpose_lvlhFrame_mulVec (n := n)
        (hv.sub (hasDerivAt_circularEquatorialVel r₀ n t))
      have hcor := hasDerivAt_cross (hasDerivAt_const t (lvlhAngularVel n)) hρ_diff
      have hwsub := (hw.sub hcor).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          change hillVelOfEci r₀ n s (r s) (v s) =
            (lvlhFrame n s)ᵀ *ᵥ (v s - circularEquatorialVel r₀ n s) -
              lvlhAngularVel n ⨯₃ ρ s
          rw [hillVelOfEci_def, show hillPosOfEci r₀ n s (r s) = ρ s from
            hillPosOfEci_eciPosOfHill r₀ n s (ρ s)])
      refine (hwsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
        (hillVelOfEci_eciOfHill r₀ n s (ρ s) (ν s)).symm)).congr_deriv ?_
      have htrans := transport_exactHillDrift_eq μ r₀ n t (ρ t) (ν t) (aHill t)
      have hmul : (lvlhFrame n t)ᵀ *ᵥ
          (twoBodyAccel μ (r t) + lvlhFrame n t *ᵥ aHill t - -(r₀ * n ^ 2) • lvlhRadialUnit n t) =
          exactHillDrift μ r₀ n (ρ t) (ν t) + aHill t + (2 : ℝ) • (lvlhAngularVel n ⨯₃ ν t) +
            lvlhAngularVel n ⨯₃ (lvlhAngularVel n ⨯₃ ρ t) := by
        have hstep : twoBodyAccel μ (r t) + lvlhFrame n t *ᵥ aHill t -
            -(r₀ * n ^ 2) • lvlhRadialUnit n t =
            lvlhFrame n t *ᵥ
              (exactHillDrift μ r₀ n (ρ t) (ν t) + aHill t + (2 : ℝ) • (lvlhAngularVel n ⨯₃ ν t) +
                lvlhAngularVel n ⨯₃ (lvlhAngularVel n ⨯₃ ρ t)) := by
          rw [← htrans]; abel
        rw [hstep, Matrix.mulVec_mulVec, transpose_mul_lvlhFrame, Matrix.one_mulVec]
      have hv_rel : (lvlhFrame n t)ᵀ *ᵥ
          (((fun s ↦ eciVelOfHill r₀ n s (ρ s) (ν s)) - circularEquatorialVel r₀ n) t) =
          ν t + lvlhAngularVel n ⨯₃ ρ t := by
        change (lvlhFrame n t)ᵀ *ᵥ (eciVelOfHill r₀ n t (ρ t) (ν t) -
            circularEquatorialVel r₀ n t) = _
        rw [eciVelOfHill_def, add_sub_cancel_left, Matrix.mulVec_mulVec,
          transpose_mul_lvlhFrame, Matrix.one_mulVec]
      rw [hmul, hv_rel, show ((0 : Fin 3 → ℝ) ⨯₃ ρ t) = 0 from by simp,
        zero_add, map_add, two_smul]
      abel
    exact ⟨hρ_diff, hν_diff⟩

/-- Corollary: when `0 < r₀` and `n ^ 2 * r₀ ^ 3 = μ`, the zero relative state `ρ = 0, ν = 0`
solves the unforced exact Hill ODE and recovers `IsTwoBodySolOn Set.univ`. -/
theorem isTwoBodySolOn_circularEquatorial_of_zero_hill {μ r₀ n : ℝ} (hr₀ : 0 < r₀)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) :
    exactHillDrift μ r₀ n 0 0 = 0 ∧
      IsTwoBodySolOn Set.univ μ (circularEquatorialPos r₀ n) (circularEquatorialVel r₀ n) := by
  have hnorm : vecNorm ![r₀, (0 : ℝ), 0] = r₀ := vecNorm_fst_zero_zero_of_nonneg hr₀.le
  have hzero : exactHillDrift μ r₀ n 0 0 = 0 := by
    ext i
    fin_cases i
    · change 2 * n * 0 + n ^ 2 * (r₀ + 0) - μ * (r₀ + 0) / vecNorm ![r₀ + 0, 0, 0] ^ 3 = 0
      rw [add_zero, hnorm, ← hkepler]
      field_simp [hr₀.ne']
      ring
    · change -2 * n * 0 + n ^ 2 * 0 - μ * 0 / vecNorm ![r₀ + 0, 0, 0] ^ 3 = 0
      ring
    · change -μ * 0 / vecNorm ![r₀ + 0, 0, 0] ^ 3 = 0
      ring
  refine ⟨hzero, fun t _ ↦ ?_⟩
  have hiff := (hasDerivAt_eci_twoBody_thrust_iff_exactHill (μ := μ) (r₀ := r₀) (n := n) (t := t)
    (ρ := fun _ ↦ 0) (ν := fun _ ↦ 0) (aHill := fun _ ↦ 0)).mp
    ⟨hasDerivAt_const t (0 : Fin 3 → ℝ), by
      simpa only [hzero, add_zero] using hasDerivAt_const t (0 : Fin 3 → ℝ)⟩
  have hpos_ne : circularEquatorialPos r₀ n t ≠ 0 := by
    intro h0
    have hnorm0 := vecNorm_eciPosOfHill r₀ n t 0
    simp only [eciPosOfHill_zero, h0, Pi.zero_apply, add_zero] at hnorm0
    have h0' : vecNorm (0 : Fin 3 → ℝ) = 0 := by simp
    rw [h0', hnorm] at hnorm0
    linarith
  refine ⟨hpos_ne, ?_, ?_⟩
  · simpa only [eciPosOfHill_zero, eciVelOfHill_zero] using hiff.1
  · simpa only [eciPosOfHill_zero, eciVelOfHill_zero, Matrix.mulVec_zero, add_zero] using hiff.2

/-- Linearized Clohessy–Wiltshire (Hill) drift vector field for mean motion `n`. -/
@[expose] def linearHillDrift (n : ℝ) (ρ ν : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![3 * n ^ 2 * ρ 0 + 2 * n * ν 1, -2 * n * ν 0, -(n ^ 2) * ρ 2]

theorem linearHillDrift_def (n : ℝ) (ρ ν : Fin 3 → ℝ) :
    linearHillDrift n ρ ν =
      ![3 * n ^ 2 * ρ 0 + 2 * n * ν 1, -2 * n * ν 0, -(n ^ 2) * ρ 2] := rfl

@[simp, grind =]
theorem linearHillDrift_apply (n : ℝ) (ρ ν : Fin 3 → ℝ) (i : Fin 3) :
    linearHillDrift n ρ ν i =
      (![3 * n ^ 2 * ρ 0 + 2 * n * ν 1, -2 * n * ν 0, -(n ^ 2) * ρ 2] : Fin 3 → ℝ) i := rfl

/-- Bridge to `Dynamics.cwGenerator` from `ClohessyWiltshire.lean`: multiplying `cwGenerator n`
by the stacked 6-state `(ρ, ν)` produces `(ν, linearHillDrift n ρ ν)`. -/
theorem cwGenerator_mulVec_eq (n : ℝ) (ρ ν : Fin 3 → ℝ) :
    cwGenerator n *ᵥ ![ρ 0, ρ 1, ρ 2, ν 0, ν 1, ν 2] =
      ![ν 0, ν 1, ν 2,
        linearHillDrift n ρ ν 0, linearHillDrift n ρ ν 1, linearHillDrift n ρ ν 2] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cwGenerator_apply, linearHillDrift_apply]

/-- At the reference orbit `ρ = 0`, when `0 < r₀` and `n ^ 2 * r₀ ^ 3 = μ`, the exact nonlinear
Hill drift agrees identically with the linearized Clohessy–Wiltshire drift for every velocity
`ν`. -/
theorem exactHillDrift_zero_eq_linearHillDrift {μ r₀ n : ℝ} (hr₀ : 0 < r₀)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) (ν : Fin 3 → ℝ) :
    exactHillDrift μ r₀ n 0 ν = linearHillDrift n 0 ν := by
  have hnorm : vecNorm ![r₀, (0 : ℝ), 0] = r₀ := vecNorm_fst_zero_zero_of_nonneg hr₀.le
  ext i
  fin_cases i
  · change 2 * n * ν 1 + n ^ 2 * (r₀ + 0) - μ * (r₀ + 0) / vecNorm ![r₀ + 0, 0, 0] ^ 3 =
      3 * n ^ 2 * 0 + 2 * n * ν 1
    rw [add_zero, hnorm, ← hkepler]
    field_simp [hr₀.ne']
    ring
  · change -2 * n * ν 0 + n ^ 2 * 0 - μ * 0 / vecNorm ![r₀ + 0, 0, 0] ^ 3 = -2 * n * ν 0
    ring
  · change -μ * 0 / vecNorm ![r₀ + 0, 0, 0] ^ 3 = -(n ^ 2) * 0
    ring

private lemma vecNorm_add_le (u v : Fin 3 → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq, add_dotProduct, dotProduct_add, dotProduct_add, ← vecNorm_sq u,
      ← vecNorm_sq v, dotProduct_comm v u]
    have hcs := (abs_le.mp (abs_dotProduct_le_vecNorm_mul u v)).2
    nlinarith
  nlinarith [vecNorm_nonneg (u + v), vecNorm_nonneg u, vecNorm_nonneg v]

private lemma abs_vecNorm_sub_le (u v : Fin 3 → ℝ) : |vecNorm u - vecNorm v| ≤ vecNorm (u - v) := by
  rw [abs_le]
  have h1 : vecNorm u ≤ vecNorm v + vecNorm (u - v) := by
    simpa only [add_sub_cancel] using vecNorm_add_le v (u - v)
  have h2 : vecNorm v ≤ vecNorm u + vecNorm (u - v) := by
    have hneg : vecNorm (v - u) = vecNorm (u - v) := by
      rw [show v - u = (-1 : ℝ) • (u - v) by ext i; simp, vecNorm_smul]
      norm_num
    simpa only [add_sub_cancel, hneg] using vecNorm_add_le u (v - u)
  exact ⟨by linarith, by linarith⟩

private lemma abs_coord_le_vecNorm (ρ : Fin 3 → ℝ) (i : Fin 3) : |ρ i| ≤ vecNorm ρ := by
  have hsq : |ρ i| ^ 2 ≤ vecNorm ρ ^ 2 := by
    rw [sq_abs, vecNorm_sq, dotProduct, Fin.sum_univ_three]
    fin_cases i
    · dsimp; nlinarith [sq_nonneg (ρ 1), sq_nonneg (ρ 2)]
    · dsimp; nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 2)]
    · dsimp; nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 1)]
  nlinarith [abs_nonneg (ρ i), vecNorm_nonneg ρ]

private lemma abs_one_sub_ratio_cubed_le {r₀ d nr : ℝ} (hr₀ : 0 < r₀) (hnr : 0 ≤ nr)
    (hdiff : |d - r₀| ≤ nr) (hd_lo : r₀ / 2 ≤ d) :
    let s := r₀ / d
    1 + s + s ^ 2 ≤ 7 ∧ |1 - s| ≤ 2 * nr / r₀ ∧ |1 - s ^ 3| ≤ 14 * nr / r₀ := by
  intro s
  have hd_pos : 0 < d := by linarith
  have hs_pos : 0 < s := div_pos hr₀ hd_pos
  have hs_hi : s ≤ 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
  have hs_poly1 : 1 + s + s ^ 2 ≤ 7 := by nlinarith
  have h1s : |1 - s| ≤ 2 * nr / r₀ := by
    have h1s_eq : 1 - s = (d - r₀) / d := by dsimp [s]; field_simp [hd_pos.ne']
    rw [h1s_eq, abs_div, abs_of_pos hd_pos]
    calc |d - r₀| / d ≤ nr / d := div_le_div_of_nonneg_right hdiff hd_pos.le
      _ ≤ nr / (r₀ / 2) := div_le_div_of_nonneg_left hnr (by linarith) hd_lo
      _ = 2 * nr / r₀ := by ring
  have h1s3 : |1 - s ^ 3| ≤ 14 * nr / r₀ := by
    have hp_nonneg : 0 ≤ 1 + s + s ^ 2 := by positivity
    rw [show 1 - s ^ 3 = (1 - s) * (1 + s + s ^ 2) by ring, abs_mul, abs_of_nonneg hp_nonneg]
    calc |1 - s| * (1 + s + s ^ 2) ≤ (2 * nr / r₀) * 7 :=
          mul_le_mul h1s hs_poly1 hp_nonneg (by positivity)
      _ = 14 * nr / r₀ := by ring
  exact ⟨hs_poly1, h1s, h1s3⟩

private lemma hill_remainder_radial_identity {r₀ d x nr : ℝ} (hr₀ : 0 < r₀) (hd : 0 < d)
    (hd_sq : d ^ 2 - r₀ ^ 2 = 2 * r₀ * x + nr ^ 2) :
    let s := r₀ / d
    r₀ * (1 - s ^ 3) - 3 * x =
      r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)) +
        x * ((s - 1) / (1 + s) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3)) := by
  intro s
  have hdr_pos : 0 < d + r₀ := add_pos hd hr₀
  have h1s_pos : 0 < 1 + s := by dsimp [s]; positivity
  have hr_eq : r₀ = s * d := by dsimp [s]; field_simp [hd.ne']
  have h1s_diff : 1 - s = (2 * r₀ * x + nr ^ 2) / (d * (d + r₀)) := by
    calc 1 - s = (d - r₀) * (d + r₀) / (d * (d + r₀)) := by
          dsimp [s]; field_simp [hd.ne', hdr_pos.ne']
      _ = (d ^ 2 - r₀ ^ 2) / (d * (d + r₀)) := by ring
      _ = (2 * r₀ * x + nr ^ 2) / (d * (d + r₀)) := by rw [hd_sq]
  have h_lin_coeff : 2 * r₀ ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)) - 3 =
      (s - 1) / (1 + s) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3) := by
    rw [hr_eq]
    have hdr_s : d + s * d = d * (1 + s) := by ring
    rw [hdr_s]
    field_simp [hd.ne', h1s_pos.ne']
    ring
  calc r₀ * (1 - s ^ 3) - 3 * x
      = r₀ * ((1 - s) * (1 + s + s ^ 2)) - 3 * x := by ring
    _ = r₀ * ((2 * r₀ * x + nr ^ 2) / (d * (d + r₀)) * (1 + s + s ^ 2)) - 3 * x := by
        rw [h1s_diff]
    _ = r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)) +
          x * (2 * r₀ ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)) - 3) := by ring
    _ = r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)) +
          x * ((s - 1) / (1 + s) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3)) := by
        rw [h_lin_coeff]

private lemma hill_remainder_radial_bound {r₀ d x nr : ℝ} (hr₀ : 0 < r₀) (hnr : 0 ≤ nr)
    (hdiff : |d - r₀| ≤ nr) (hnr_le : nr ≤ r₀ / 2) (hx : |x| ≤ nr)
    (hd_sq : d ^ 2 - r₀ ^ 2 = 2 * r₀ * x + nr ^ 2) :
    let s := r₀ / d
    |r₀ * (1 - s ^ 3) - 3 * x + x * (1 - s ^ 3)| ≤ 164 / 3 * (nr ^ 2 / r₀) := by
  intro s
  have hd_lo : r₀ / 2 ≤ d := by linarith [(abs_le.mp hdiff).1]
  have hd_pos : 0 < d := by linarith
  have hdr_pos : 0 < d + r₀ := add_pos hd_pos hr₀
  have hdr_lo : 3 / 2 * r₀ ≤ d + r₀ := by linarith
  have hs_pos : 0 < s := div_pos hr₀ hd_pos
  have hs_hi : s ≤ 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
  obtain ⟨hs_poly1, _, h1s3⟩ := abs_one_sub_ratio_cubed_le hr₀ hnr hdiff hd_lo
  have hs_poly2 : 2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3 ≤ 47 := by
    have hs2 : s ^ 2 ≤ 4 := by nlinarith
    have hs3 : s ^ 3 ≤ 8 := by nlinarith
    linarith
  have h_s_ratio : |(s - 1) / (1 + s)| ≤ 2 * nr / (3 * r₀) := by
    have h_eq : (s - 1) / (1 + s) = (r₀ - d) / (d + r₀) := by
      dsimp [s]; field_simp [hd_pos.ne', hdr_pos.ne']
    have hdiff_symm : |r₀ - d| ≤ nr := by rwa [abs_sub_comm]
    rw [h_eq, abs_div, abs_of_pos hdr_pos]
    calc |r₀ - d| / (d + r₀) ≤ nr / (d + r₀) := div_le_div_of_nonneg_right hdiff_symm hdr_pos.le
      _ ≤ nr / (3 / 2 * r₀) := div_le_div_of_nonneg_left hnr (by positivity) hdr_lo
      _ = 2 * nr / (3 * r₀) := by ring
  have ht1 : |r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀))| ≤ 28 / 3 * (nr ^ 2 / r₀) := by
    have hden_lo : 3 / 4 * r₀ ^ 2 ≤ d * (d + r₀) := by nlinarith
    have hnum_le : r₀ * nr ^ 2 * (1 + s + s ^ 2) ≤ r₀ * nr ^ 2 * 7 :=
      mul_le_mul_of_nonneg_left hs_poly1 (by positivity)
    rw [abs_of_nonneg (by positivity)]
    calc r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀))
        ≤ (r₀ * nr ^ 2 * 7) / (3 / 4 * r₀ ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo
      _ = 28 / 3 * (nr ^ 2 / r₀) := by field_simp [hr₀.ne']; ring
  have ht2 : |x * ((s - 1) / (1 + s) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3))| ≤
      94 / 3 * (nr ^ 2 / r₀) := by
    have hpoly_nonneg : 0 ≤ 2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3 := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpoly_nonneg]
    calc |x| * (|(s - 1) / (1 + s)| * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3))
        ≤ nr * ((2 * nr / (3 * r₀)) * 47) :=
          mul_le_mul hx (mul_le_mul h_s_ratio hs_poly2 hpoly_nonneg (by positivity))
            (by positivity) hnr
      _ = 94 / 3 * (nr ^ 2 / r₀) := by ring
  have ht3 : |x * (1 - s ^ 3)| ≤ 14 * (nr ^ 2 / r₀) := by
    rw [abs_mul]
    calc |x| * |1 - s ^ 3| ≤ nr * (14 * nr / r₀) :=
          mul_le_mul hx h1s3 (abs_nonneg _) hnr
      _ = 14 * (nr ^ 2 / r₀) := by ring
  rw [hill_remainder_radial_identity hr₀ hd_pos hd_sq]
  have htri := abs_add_le
    (r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)) +
      x * ((s - 1) / (1 + s) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3)))
    (x * (1 - s ^ 3))
  have htri2 := abs_add_le
    (r₀ * nr ^ 2 * (1 + s + s ^ 2) / (d * (d + r₀)))
    (x * ((s - 1) / (1 + s) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3)))
  linarith

/-- **Quantitative quadratic linearization remainder bound**: when `0 < r₀`, `n ^ 2 * r₀ ^ 3 = μ`,
and `vecNorm ρ ≤ r₀ / 2`, the nonlinear remainder between `exactHillDrift` and `linearHillDrift`
satisfies
`vecNorm (exactHillDrift μ r₀ n ρ ν - linearHillDrift n ρ ν) ≤ 64 * (n ^ 2 / r₀) * vecNorm ρ ^ 2`.
-/
theorem vecNorm_exactHillDrift_sub_linearHillDrift_le {μ r₀ n : ℝ} (hr₀ : 0 < r₀)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) {ρ : Fin 3 → ℝ} (hρ : vecNorm ρ ≤ r₀ / 2) (ν : Fin 3 → ℝ) :
    vecNorm (exactHillDrift μ r₀ n ρ ν - linearHillDrift n ρ ν) ≤
      64 * (n ^ 2 / r₀) * vecNorm ρ ^ 2 := by
  -- Step 1: Bound `|d - r₀|`, `r₀ / 2 ≤ d`, and `|1 - (r₀ / d)^3|` from `vecNorm ρ ≤ r₀ / 2`.
  let q : Fin 3 → ℝ := ![r₀ + ρ 0, ρ 1, ρ 2]
  let e₀ : Fin 3 → ℝ := ![r₀, 0, 0]
  let d : ℝ := vecNorm q
  have hq_eq : q = e₀ + ρ := by
    ext i
    fin_cases i <;> simp [q, e₀]
  have he₀_norm : vecNorm e₀ = r₀ := vecNorm_fst_zero_zero_of_nonneg hr₀.le
  have hdiff_d : |d - r₀| ≤ vecNorm ρ := by
    have h := abs_vecNorm_sub_le q e₀
    have hsub : q - e₀ = ρ := by rw [hq_eq, add_sub_cancel_left]
    rwa [he₀_norm, hsub] at h
  have hd_lo : r₀ / 2 ≤ d := by linarith [(abs_le.mp hdiff_d).1]
  have hd_pos : 0 < d := by linarith
  let s : ℝ := r₀ / d
  obtain ⟨_, _, h1s3⟩ := abs_one_sub_ratio_cubed_le hr₀ (vecNorm_nonneg ρ) hdiff_d hd_lo
  have hd_sq : d ^ 2 - r₀ ^ 2 = 2 * r₀ * ρ 0 + vecNorm ρ ^ 2 := by
    have hq_sq : d ^ 2 = q ⬝ᵥ q := vecNorm_sq q
    have hρ_sq : vecNorm ρ ^ 2 = ρ ⬝ᵥ ρ := vecNorm_sq ρ
    rw [hq_sq, hρ_sq, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  -- Step 2: Express the three components of `Δ` via `s = r₀ / d`.
  let Δ := exactHillDrift μ r₀ n ρ ν - linearHillDrift n ρ ν
  have hΔ0_eq : Δ 0 = n ^ 2 * (r₀ * (1 - s ^ 3) - 3 * ρ 0 + ρ 0 * (1 - s ^ 3)) := by
    change exactHillDrift μ r₀ n ρ ν 0 - linearHillDrift n ρ ν 0 = _
    simp only [exactHillDrift_apply, linearHillDrift_apply, Matrix.cons_val_zero]
    rw [show vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] = d from rfl, ← hkepler]
    dsimp [s]; field_simp [hd_pos.ne']; ring
  have hΔ1_eq : Δ 1 = n ^ 2 * ρ 1 * (1 - s ^ 3) := by
    change exactHillDrift μ r₀ n ρ ν 1 - linearHillDrift n ρ ν 1 = _
    simp only [exactHillDrift_apply, linearHillDrift_apply, Matrix.cons_val_one]
    rw [show vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] = d from rfl, ← hkepler]
    dsimp [s]; field_simp [hd_pos.ne']; ring
  have hΔ2_eq : Δ 2 = n ^ 2 * ρ 2 * (1 - s ^ 3) := by
    change exactHillDrift μ r₀ n ρ ν 2 - linearHillDrift n ρ ν 2 = _
    simp only [exactHillDrift_apply, linearHillDrift_apply, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [show vecNorm ![r₀ + ρ 0, ρ 1, ρ 2] = d from rfl, ← hkepler]
    dsimp [s]; field_simp [hd_pos.ne']; ring
  -- Step 3: Bound each coordinate by its scalar multiple of `B = (n ^ 2 / r₀) * vecNorm ρ ^ 2`.
  let B : ℝ := n ^ 2 / r₀ * vecNorm ρ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hΔ0_bound : |Δ 0| ≤ 164 / 3 * B := by
    rw [hΔ0_eq, abs_mul, abs_of_nonneg (sq_nonneg n)]
    have hrad := hill_remainder_radial_bound hr₀ (vecNorm_nonneg ρ) hdiff_d hρ
      (abs_coord_le_vecNorm ρ 0) hd_sq
    calc n ^ 2 * |r₀ * (1 - s ^ 3) - 3 * ρ 0 + ρ 0 * (1 - s ^ 3)|
        ≤ n ^ 2 * (164 / 3 * (vecNorm ρ ^ 2 / r₀)) :=
          mul_le_mul_of_nonneg_left hrad (sq_nonneg n)
      _ = 164 / 3 * B := by dsimp [B]; ring
  have hΔk_bound : ∀ {k : Fin 3}, Δ k = n ^ 2 * ρ k * (1 - s ^ 3) → |Δ k| ≤ 14 * B := by
    intro k hk
    rw [hk, mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg n), abs_mul]
    calc n ^ 2 * (|ρ k| * |1 - s ^ 3|)
        ≤ n ^ 2 * (vecNorm ρ * (14 * vecNorm ρ / r₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (abs_coord_le_vecNorm ρ k) h1s3 (abs_nonneg _) (vecNorm_nonneg ρ))
            (sq_nonneg n)
      _ = 14 * B := by dsimp [B]; ring
  -- Step 4: Combine componentwise bounds into the Euclidean norm bound.
  have hsq_of_abs : ∀ {x c : ℝ}, |x| ≤ c → x ^ 2 ≤ c ^ 2 := fun {x _} h ↦ by
    rw [← sq_abs x]
    exact sq_le_sq' (by linarith [abs_nonneg x]) h
  have hnorm_sq : vecNorm Δ ^ 2 ≤ (64 * B) ^ 2 := by
    have hsq_eq : vecNorm Δ ^ 2 = Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 := by
      rw [vecNorm_sq, dotProduct, Fin.sum_univ_three]; ring
    have hsum_sq : Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 ≤
        ((164 / 3 : ℝ) ^ 2 + 14 ^ 2 + 14 ^ 2) * B ^ 2 := by
      calc Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2
          ≤ (164 / 3 * B) ^ 2 + (14 * B) ^ 2 + (14 * B) ^ 2 :=
            add_le_add (add_le_add (hsq_of_abs hΔ0_bound) (hsq_of_abs (hΔk_bound hΔ1_eq)))
              (hsq_of_abs (hΔk_bound hΔ2_eq))
        _ = ((164 / 3 : ℝ) ^ 2 + 14 ^ 2 + 14 ^ 2) * B ^ 2 := by ring
    have hc : (164 / 3 : ℝ) ^ 2 + 14 ^ 2 + 14 ^ 2 ≤ 64 ^ 2 := by norm_num
    have hnum : ((164 / 3 : ℝ) ^ 2 + 14 ^ 2 + 14 ^ 2) * B ^ 2 ≤ (64 * B) ^ 2 := by
      calc ((164 / 3 : ℝ) ^ 2 + 14 ^ 2 + 14 ^ 2) * B ^ 2 ≤ 64 ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_right hc (sq_nonneg B)
        _ = (64 * B) ^ 2 := by ring
    exact hsq_eq ▸ hsum_sq.trans hnum
  have hbound : vecNorm Δ ≤ 64 * B := by
    nlinarith [vecNorm_nonneg Δ]
  simpa only [Δ, B, mul_assoc] using hbound

end HillAndLinearization

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- **Positive exactness witness at zero displacement**: at `μ = 1, r₀ = 1, n = 1, ρ = 0`,
and `ν = ![1, -2, 3]`, `exactHillDrift` coincides with `linearHillDrift` and evaluates to
`![-4, -2, 0]`. -/
theorem exactHillDrift_zero_witness :
    exactHillDrift 1 1 1 0 ![1, -2, 3] = linearHillDrift 1 0 ![1, -2, 3] ∧
      exactHillDrift 1 1 1 0 ![1, -2, 3] = ![-4, -2, 0] := by
  have heq := exactHillDrift_zero_eq_linearHillDrift (μ := 1) (r₀ := 1) (n := 1) one_pos
    (by norm_num) ![1, -2, 3]
  refine ⟨heq, ?_⟩
  rw [heq]
  ext i
  fin_cases i <;> norm_num [linearHillDrift_apply]

/-- **Sharpness witness off the reference orbit**: whenever `0 < r₀`, `n ≠ 0`, and
`n ^ 2 * r₀ ^ 3 = μ`, the exact Hill drift and linearized Clohessy–Wiltshire drift strictly
differ at `ρ = ![r₀, 0, 0]`, `ν = 0` (`7 / 4 * n ^ 2 * r₀ ≠ 3 * n ^ 2 * r₀`). -/
theorem exactHillDrift_ne_linearHillDrift_at_r0 {μ r₀ n : ℝ} (hr₀ : 0 < r₀) (hn : n ≠ 0)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) :
    exactHillDrift μ r₀ n ![r₀, 0, 0] 0 ≠ linearHillDrift n ![r₀, 0, 0] 0 := by
  intro heq
  have h0 := congrFun heq 0
  have hnorm : vecNorm ![r₀ + r₀, (0 : ℝ), 0] = 2 * r₀ := by
    rw [vecNorm_fst_zero_zero_of_nonneg (by positivity)]
    ring
  simp only [exactHillDrift_apply, linearHillDrift_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
    zero_add, hnorm] at h0
  rw [← hkepler] at h0
  have hdiff : 7 / 4 * (n ^ 2 * r₀) = 3 * (n ^ 2 * r₀) := by
    have hcalc : n ^ 2 * (r₀ + r₀) - n ^ 2 * r₀ ^ 3 * (r₀ + r₀) / (2 * r₀) ^ 3 =
        7 / 4 * (n ^ 2 * r₀) := by
      field_simp [hr₀.ne']
      ring
    linarith
  have hpos : 0 < n ^ 2 * r₀ := mul_pos (sq_pos_of_ne_zero hn) hr₀
  linarith

/-- **Quadratic remainder strict positivity witness**: at `μ = 1, r₀ = 1, n = 1`,
`ρ = ![1 / 2, 0, 0]`, and `ν = 0`, we have `vecNorm ρ = 1 / 2` and the exact remainder norm is
`4 / 9 > 0` (strictly positive inside `vecNorm ρ ≤ r₀ / 2`, bounded by `16`). -/
theorem exactHillDrift_sub_linearHillDrift_half_witness :
    vecNorm (![1 / 2, 0, 0] : Fin 3 → ℝ) = 1 / 2 ∧
      vecNorm (exactHillDrift 1 1 1 ![1 / 2, 0, 0] 0 - linearHillDrift 1 ![1 / 2, 0, 0] 0) =
        4 / 9 := by
  have hρ : vecNorm (![1 / 2, 0, 0] : Fin 3 → ℝ) = 1 / 2 :=
    vecNorm_fst_zero_zero_of_nonneg (by norm_num)
  have hq : vecNorm (![1 + 1 / 2, (0 : ℝ), 0] : Fin 3 → ℝ) = 3 / 2 := by
    rw [vecNorm_fst_zero_zero_of_nonneg (by norm_num)]
    norm_num
  have hvec : exactHillDrift 1 1 1 ![1 / 2, 0, 0] 0 - linearHillDrift 1 ![1 / 2, 0, 0] 0 =
      ![-4 / 9, 0, 0] := by
    ext i
    fin_cases i
    · simp only [Pi.sub_apply, exactHillDrift_apply, linearHillDrift_apply, Pi.zero_apply,
        Matrix.cons_val_zero]
      rw [show (![1 / 2, 0, 0] : Fin 3 → ℝ) 1 = 0 by norm_num,
        show (![1 / 2, 0, 0] : Fin 3 → ℝ) 2 = 0 by norm_num, hq]
      norm_num
    · simp [exactHillDrift_apply, linearHillDrift_apply]
    · simp [exactHillDrift_apply, linearHillDrift_apply]
  refine ⟨hρ, ?_⟩
  rw [hvec, vecNorm_fst_zero_zero]
  norm_num

end Witnesses

end Dynamics
