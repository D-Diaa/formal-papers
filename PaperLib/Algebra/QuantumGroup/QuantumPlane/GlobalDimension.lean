/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import PaperLib.Algebra.OreExtension.GlobalDimension
import PaperLib.Algebra.OreExtension.Opposite
import TauCeti.RingTheory.Morita.GlobalDimension

/-!
# Global Dimension Bound for the Quantum Plane

This module establishes the left global dimension upper bound `globalDimension (QuantumPlane q) ≤ 2`
over any field `F` with `q ≠ 0`, proved unconditionally under standard Lean axioms by viewing
`QuantumPlane q` as the Ore extension `F[Y][X; twist q, 0]` and applying the
Kaplansky–McConnell–Robson inequality (`PaperLib.OreExtension.globalDimension_le_add_one`).

## Main results

* `PaperLib.QuantumPlane.bijective_twist_of_isUnit`: for any unit `q : A`, the `q`-scaling
  endomorphism `QuantumPlane.twist q : A[X] →ₐ[A] A[X]` is bijective.
* `PaperLib.QuantumPlane.globalDimension_le_two`: over any field `F` and `q ≠ 0`,
  `TauCeti.globalDimension.{v} (QuantumPlane q) ≤ 2`.

## References

* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, Providence, RI, 2001, Ch. 7 (§7.5),
  doi:10.1090/gsm/030.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New York,
  1995, doi:10.1007/978-1-4612-0783-2.
* K. A. Brown and K. R. Goodearl, *Lectures on Algebraic Quantum Groups*, Advanced Courses in
  Mathematics. CRM Barcelona, Birkhäuser, Basel, 2002, doi:10.1007/978-3-0348-8205-7.

## Tags

quantum plane, global dimension, Ore extension, skew polynomial ring
-/

public section
noncomputable section

namespace PaperLib.QuantumPlane

open TauCeti (QuantumPlane)
open TauCeti.OreExtension
open PaperLib.OreExtension

universe u v

/-- Over any commutative semiring `A` and unit `q : A`, `QuantumPlane.twist q` is bijective. -/
theorem bijective_twist_of_isUnit {A : Type*} [CommSemiring A] {q : A}
    (hq : IsUnit q) : Function.Bijective (QuantumPlane.twist q) := by
  rcases hq with ⟨u, rfl⟩
  have hcomp (a b : A) (hab : a * b = 1) :
      (QuantumPlane.twist b).comp (QuantumPlane.twist a) = AlgHom.id A (Polynomial A) :=
    Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, QuantumPlane.twist_X, map_smul, QuantumPlane.twist_X, smul_smul, hab,
        one_smul, AlgHom.id_apply]
  exact Function.bijective_iff_has_inverse.mpr ⟨QuantumPlane.twist (↑u⁻¹ : A),
    fun p ↦ DFunLike.congr_fun (hcomp (u : A) (↑u⁻¹ : A) u.mul_inv) p,
    fun p ↦ DFunLike.congr_fun (hcomp (↑u⁻¹ : A) (u : A) u.inv_mul) p⟩

/-- Over any field `F` and `q ≠ 0`, `QuantumPlane q` has left global dimension at most `2`. -/
theorem globalDimension_le_two {F : Type u} [Field F] {q : F} (hq : q ≠ 0)
    [Small.{v} F] : TauCeti.globalDimension.{v} (QuantumPlane q) ≤ 2 := by
  have : Small.{v} (Polynomial F) := small_map (polynomialAlgEquiv (k := F) (R := F)).symm.toEquiv
  have hpoly : TauCeti.globalDimension.{v} (Polynomial F) = 1 :=
    (polynomialAlgEquiv (k := F) (R := F)).toRingEquiv.globalDimension_eq.symm.trans
      (globalDimension_eq_one_of_divisionRing Function.bijective_id 0)
  exact (globalDimension_le_add_one.{u, v} (bijective_twist_of_isUnit hq.isUnit)
    0).trans_eq (by rw [hpoly]; rfl)

-- Non-vacuity witness: `QuantumPlane (-1 : ℚ)` has left global dimension `≤ 2`.
example : TauCeti.globalDimension.{0} (QuantumPlane (-1 : ℚ)) ≤ 2 :=
  globalDimension_le_two (by norm_num)

end PaperLib.QuantumPlane
