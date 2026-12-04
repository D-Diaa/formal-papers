/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.BrauerAlgebra.Basic
public import TauCeti.KnotTheory.TemperleyLieb

import PaperLib.Algebra.Algebra.BrauerAlgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BrauerAlgebra.Generation
import TauCeti.Algebra.BrauerAlgebra.TwoStrands
import TauCeti.Combinatorics.Brauer.Relations
import TauCeti.Combinatorics.Brauer.TwoStrands

/-!
# Birman–Murakami–Wenzl Algebras, Skein Calculus, and Specializations

This module constructs the Birman–Murakami–Wenzl (BMW) algebra `BMWAlgebra R r z δ n` over an
arbitrary commutative ring `R`, establishes its Kauffman skein and delooping calculus, constructs
its braid group representation and two-strand three-eigenvalue representation, and builds the
classical Brauer limit (`r = 1, z = 0`) and the Temperley–Lieb specialization
(`r = -A ^ 3, z = A - A⁻¹, δ = -(A ^ 2 + A⁻²)`).

All constructions and proofs are carried out unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BMWTangleJonesRoots.BMWAlgebra`: BMW algebra via `RingQuot` on the free
  `R`-algebra.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.BMWAlgebra.braidHom`: braid group representation
  `BraidGroup n →* (BMWAlgebra R r z δ n)ˣ`.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.BMWAlgebra.threeEigenvalueRep`: three-eigenvalue
  two-strand representation.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.toBrauerAlgebra`: classical Brauer limit
  (`r = 1, z = 0`).
* `PaperLib.KnotTheory.BMWTangleJonesRoots.bmwToBrauerAlgEquivOfLeTwo`: Brauer equivalence for
  `n ≤ 2`.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.toTemperleyLieb`: Temperley–Lieb quotient.

## Main results

* `PaperLib.KnotTheory.BMWTangleJonesRoots.bmwAlgebra_kauffmanSkein_deloopingLaw`: skein,
  delooping, and tangle identities together with the cubic eigenvalue factorization.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.bmwAlgebra_toBrauerAlgebra_classicalLimit`:
  surjectivity of the Brauer specialization for all `n` and bijectivity (algebra isomorphism) for
  `n ≤ 2`.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.toTemperleyLieb_surjective`: surjectivity of the
  Temperley–Lieb specialization for all `n`.

## References

* J. S. Birman and H. Wenzl, *Braids, link polynomials and a new algebra*, Trans. Amer. Math. Soc.
  **313** (1989), no. 1, 249–273. doi:10.1090/s0002-9947-1989-0992598-x
* J. Murakami, *The Kauffman polynomial of links and representation theory*, Osaka J. Math. **24**
  (1987), no. 4, 745–758. doi:10.18910/4549
* L. H. Kauffman, *An invariant of regular isotopy*, Trans. Amer. Math. Soc. **318** (1990), no. 2,
  417–471. doi:10.1090/s0002-9947-1990-0958895-7
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995. ISBN 0-387-94370-6. doi:10.1007/978-1-4612-0783-2
-/

public section

namespace PaperLib.KnotTheory.BMWTangleJonesRoots

open TauCeti

section BMWConstruction

variable (R : Type*) [CommRing R] (r : Rˣ) (z δ : R) (n : ℕ)

namespace BMWAlgebra

/-- Free-algebra braid generator `g i` on `Fin (n - 1) ⊕ Fin (n - 1)`. -/
@[expose] def gTerm (i : Fin (n - 1)) : FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1)) :=
  FreeAlgebra.ι R (Sum.inl i)

/-- Free-algebra Temperley–Lieb generator `e i` on `Fin (n - 1) ⊕ Fin (n - 1)`. -/
@[expose] def eTerm (i : Fin (n - 1)) : FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1)) :=
  FreeAlgebra.ι R (Sum.inr i)

/-- Free-algebra inverse braid term `g i - z • (1 - e i)`. -/
@[expose] def gInvTerm (i : Fin (n - 1)) : FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1)) :=
  gTerm R n i - z • (1 - eTerm R n i)

/-- Defining relations of the Birman–Murakami–Wenzl algebra on `n` strands. -/
inductive Rel :
    FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1)) →
      FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1)) → Prop
  | g_mul_gInv (i : Fin (n - 1)) : Rel (gTerm R n i * gInvTerm R z n i) 1
  | gInv_mul_g (i : Fin (n - 1)) : Rel (gInvTerm R z n i * gTerm R n i) 1
  | g_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel (gTerm R n i * gTerm R n j * gTerm R n i) (gTerm R n j * gTerm R n i * gTerm R n j)
  | g_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel (gTerm R n i * gTerm R n j) (gTerm R n j * gTerm R n i)
  | e_mul_e (i : Fin (n - 1)) : Rel (eTerm R n i * eTerm R n i) (δ • eTerm R n i)
  | e_mul_g (i : Fin (n - 1)) : Rel (eTerm R n i * gTerm R n i) (((r⁻¹ : Rˣ) : R) • eTerm R n i)
  | g_mul_e (i : Fin (n - 1)) : Rel (gTerm R n i * eTerm R n i) (((r⁻¹ : Rˣ) : R) • eTerm R n i)
  | e_mul_e_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel (eTerm R n i * eTerm R n j * eTerm R n i) (eTerm R n i)
  | e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel (eTerm R n i * eTerm R n j) (eTerm R n j * eTerm R n i)
  | g_e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel (gTerm R n i * eTerm R n j) (eTerm R n j * gTerm R n i)
  | g_mul_g_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel (gTerm R n i * gTerm R n j * eTerm R n i) (eTerm R n j * eTerm R n i)
  | e_mul_g_mul_g {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel (eTerm R n i * gTerm R n j * gTerm R n i) (eTerm R n i * eTerm R n j)

end BMWAlgebra

/-- The Birman–Murakami–Wenzl algebra `BMW_n(r, z, δ)` over a commutative ring `R`. -/
@[expose] def BMWAlgebra : Type _ := RingQuot (BMWAlgebra.Rel R r z δ n)

namespace BMWAlgebra

instance : Ring (BMWAlgebra R r z δ n) :=
  inferInstanceAs (Ring (RingQuot (BMWAlgebra.Rel R r z δ n)))

instance : Algebra R (BMWAlgebra R r z δ n) :=
  inferInstanceAs (Algebra R (RingQuot (BMWAlgebra.Rel R r z δ n)))

/-- Quotient algebra map from the free algebra to `BMWAlgebra`. -/
def mkAlgHom : FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1)) →ₐ[R] BMWAlgebra R r z δ n :=
  RingQuot.mkAlgHom R (Rel R r z δ n)

variable {R r z δ n}

/-- Elementary braid generator `g i` in `BMWAlgebra`. -/
def g (i : Fin (n - 1)) : BMWAlgebra R r z δ n := mkAlgHom R r z δ n (gTerm R n i)

/-- Elementary Temperley–Lieb tangle generator `e i` in `BMWAlgebra`. -/
def e (i : Fin (n - 1)) : BMWAlgebra R r z δ n := mkAlgHom R r z δ n (eTerm R n i)

/-- Inverse braid generator `g⁻¹ i = g i - z • (1 - e i)` in `BMWAlgebra`. -/
def gInv (i : Fin (n - 1)) : BMWAlgebra R r z δ n := g i - z • (1 - e i)

theorem g_def (i : Fin (n - 1)) :
    (g i : BMWAlgebra R r z δ n) = mkAlgHom R r z δ n (gTerm R n i) := (rfl)

theorem e_def (i : Fin (n - 1)) :
    (e i : BMWAlgebra R r z δ n) = mkAlgHom R r z δ n (eTerm R n i) := (rfl)

theorem gInv_def (i : Fin (n - 1)) :
    (gInv i : BMWAlgebra R r z δ n) = g i - z • (1 - e i) := (rfl)

@[simp]
theorem mkAlgHom_gTerm (i : Fin (n - 1)) : mkAlgHom R r z δ n (gTerm R n i) = g i := (rfl)

@[simp]
theorem mkAlgHom_eTerm (i : Fin (n - 1)) : mkAlgHom R r z δ n (eTerm R n i) = e i := (rfl)

@[simp]
theorem mkAlgHom_gInvTerm (i : Fin (n - 1)) :
    mkAlgHom R r z δ n (gInvTerm R z n i) = gInv i := by
  simp only [gInvTerm, map_sub, map_smul, map_one, mkAlgHom_gTerm, mkAlgHom_eTerm]; rfl

theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R r z δ n) :=
  RingQuot.mkAlgHom_surjective _ _

private theorem mkAlgHom_rel {x y : FreeAlgebra R (Fin (n - 1) ⊕ Fin (n - 1))}
    (h : Rel R r z δ n x y) : mkAlgHom R r z δ n x = mkAlgHom R r z δ n y :=
  RingQuot.mkAlgHom_rel R h

@[simp]
theorem g_mul_gInv (i : Fin (n - 1)) : (g i : BMWAlgebra R r z δ n) * gInv i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_gTerm, mkAlgHom_gInvTerm] using
    mkAlgHom_rel (Rel.g_mul_gInv (R := R) (r := r) (z := z) (δ := δ) i)

@[simp]
theorem gInv_mul_g (i : Fin (n - 1)) : (gInv i : BMWAlgebra R r z δ n) * g i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_gTerm, mkAlgHom_gInvTerm] using
    mkAlgHom_rel (Rel.gInv_mul_g (R := R) (r := r) (z := z) (δ := δ) i)

/-- Invertible braid generator `gUnit i` in `(BMWAlgebra R r z δ n)ˣ`. -/
def gUnit (i : Fin (n - 1)) : (BMWAlgebra R r z δ n)ˣ where
  val := g i; inv := gInv i; val_inv := g_mul_gInv i; inv_val := gInv_mul_g i

@[simp]
theorem gUnit_val (i : Fin (n - 1)) :
    ((gUnit i : (BMWAlgebra R r z δ n)ˣ) : BMWAlgebra R r z δ n) = g i := (rfl)

@[simp]
theorem gUnit_inv_val (i : Fin (n - 1)) :
    (((gUnit i : (BMWAlgebra R r z δ n)ˣ)⁻¹ : (BMWAlgebra R r z δ n)ˣ) :
      BMWAlgebra R r z δ n) = gInv i := (rfl)

theorem g_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (g i : BMWAlgebra R r z δ n) * g j * g i = g j * g i * g j := by
  simpa only [map_mul, mkAlgHom_gTerm] using
    mkAlgHom_rel (Rel.g_braid (R := R) (r := r) (z := z) (δ := δ) h)

theorem g_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (g i : BMWAlgebra R r z δ n) * g j = g j * g i := by
  simpa only [map_mul, mkAlgHom_gTerm] using
    mkAlgHom_rel (Rel.g_comm (R := R) (r := r) (z := z) (δ := δ) h)

@[simp]
theorem e_mul_e (i : Fin (n - 1)) : (e i : BMWAlgebra R r z δ n) * e i = δ • e i := by
  simpa only [map_mul, map_smul, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.e_mul_e (R := R) (r := r) (z := z) (δ := δ) i)

@[simp]
theorem e_mul_g (i : Fin (n - 1)) :
    (e i : BMWAlgebra R r z δ n) * g i = ((r⁻¹ : Rˣ) : R) • e i := by
  simpa only [map_mul, map_smul, mkAlgHom_gTerm, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.e_mul_g (R := R) (r := r) (z := z) (δ := δ) i)

@[simp]
theorem g_mul_e (i : Fin (n - 1)) :
    (g i : BMWAlgebra R r z δ n) * e i = ((r⁻¹ : Rˣ) : R) • e i := by
  simpa only [map_mul, map_smul, mkAlgHom_gTerm, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.g_mul_e (R := R) (r := r) (z := z) (δ := δ) i)

theorem e_mul_e_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (e i : BMWAlgebra R r z δ n) * e j * e i = e i := by
  simpa only [map_mul, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.e_mul_e_mul_e (R := R) (r := r) (z := z) (δ := δ) h)

theorem e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (e i : BMWAlgebra R r z δ n) * e j = e j * e i := by
  simpa only [map_mul, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.e_comm (R := R) (r := r) (z := z) (δ := δ) h)

theorem g_e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (g i : BMWAlgebra R r z δ n) * e j = e j * g i := by
  simpa only [map_mul, mkAlgHom_gTerm, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.g_e_comm (R := R) (r := r) (z := z) (δ := δ) h)

theorem g_mul_g_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (g i : BMWAlgebra R r z δ n) * g j * e i = e j * e i := by
  simpa only [map_mul, mkAlgHom_gTerm, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.g_mul_g_mul_e (R := R) (r := r) (z := z) (δ := δ) h)

theorem e_mul_g_mul_g {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (e i : BMWAlgebra R r z δ n) * g j * g i = e i * e j := by
  simpa only [map_mul, mkAlgHom_gTerm, mkAlgHom_eTerm] using
    mkAlgHom_rel (Rel.e_mul_g_mul_g (R := R) (r := r) (z := z) (δ := δ) h)

section Lift

variable {A : Type*} [Ring A] [Algebra R A]

/-- Universal property of `BMWAlgebra R r z δ n` for maps into an `R`-algebra `A`. -/
def lift (fg fe : Fin (n - 1) → A)
    (hgInvR : ∀ i, fg i * (fg i - z • (1 - fe i)) = 1)
    (hgInvL : ∀ i, (fg i - z • (1 - fe i)) * fg i = 1)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fg i * fg j * fg i = fg j * fg i * fg j)
    (hgcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fg i * fg j = fg j * fg i)
    (hesq : ∀ i, fe i * fe i = δ • fe i)
    (hegr : ∀ i, fe i * fg i = ((r⁻¹ : Rˣ) : R) • fe i)
    (hgel : ∀ i, fg i * fe i = ((r⁻¹ : Rˣ) : R) • fe i)
    (heee : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fe i * fe j * fe i = fe i)
    (hecomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fe i * fe j = fe j * fe i)
    (hgecomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fg i * fe j = fe j * fg i)
    (hgge : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fg i * fg j * fe i = fe j * fe i)
    (hegg : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fe i * fg j * fg i = fe i * fe j) :
    BMWAlgebra R r z δ n →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim fg fe), by
      rintro x y (i | i | @⟨i, j, h⟩ | @⟨i, j, h⟩ | i | i | i | @⟨i, j, h⟩ |
        @⟨i, j, h⟩ | @⟨i, j, h⟩ | @⟨i, j, h⟩ | @⟨i, j, h⟩) <;>
        simp only [gTerm, gInvTerm, eTerm, map_mul, map_sub, map_smul, map_one,
          FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      exacts [hgInvR i, hgInvL i, hbraid h, hgcomm h, hesq i, hegr i, hgel i, heee h,
        hecomm h, hgecomm h, hgge h, hegg h]⟩

@[simp]
theorem lift_g (fg fe : Fin (n - 1) → A)
    (hgInvR) (hgInvL) (hbraid) (hgcomm) (hesq) (hegr) (hgel) (heee) (hecomm) (hgecomm)
    (hgge) (hegg) (i : Fin (n - 1)) :
    lift (r := r) (z := z) (δ := δ) fg fe hgInvR hgInvL hbraid hgcomm hesq hegr hgel heee
      hecomm hgecomm hgge hegg (g i) = fg i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_e (fg fe : Fin (n - 1) → A)
    (hgInvR) (hgInvL) (hbraid) (hgcomm) (hesq) (hegr) (hgel) (heee) (hecomm) (hgecomm)
    (hgge) (hegg) (i : Fin (n - 1)) :
    lift (r := r) (z := z) (δ := δ) fg fe hgInvR hgInvL hbraid hgcomm hesq hegr hgel heee
      hecomm hgecomm hgge hegg (e i) = fe i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[ext high]
theorem hom_ext {F G : BMWAlgebra R r z δ n →ₐ[R] A}
    (hg : ∀ i, F (g i) = G (g i)) (he : ∀ i, F (e i) = G (e i)) : F = G := by
  refine RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext ?_
  ext x; rcases x with i | i <;> [exact hg i; exact he i]

end Lift

/-- The braid and Temperley–Lieb generators generate `BMWAlgebra R r z δ n`. -/
theorem adjoin_range_g_e :
    Algebra.adjoin R (Set.range (g (R := R) (r := r) (z := z) (δ := δ) (n := n)) ∪
      Set.range (e (R := R) (r := r) (z := z) (δ := δ) (n := n))) = ⊤ := by
  have hrange : Set.range (g (R := R) (r := r) (z := z) (δ := δ) (n := n)) ∪
      Set.range (e (R := R) (r := r) (z := z) (δ := δ) (n := n)) =
      mkAlgHom R r z δ n '' Set.range (FreeAlgebra.ι R) := by
    ext y; simp only [Set.mem_union, Set.mem_range, Set.mem_image, Sum.exists]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩ <;> [exact Or.inl ⟨i, rfl⟩; exact Or.inr ⟨i, rfl⟩]
  rw [hrange, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 mkAlgHom_surjective

/-- Algebra induction on `BMWAlgebra` over `g`, `e`, scalars, addition, and multiplication. -/
theorem induction {P : BMWAlgebra R r z δ n → Prop}
    (hg : ∀ i, P (g i)) (he : ∀ i, P (e i))
    (halg : ∀ a, P (algebraMap R (BMWAlgebra R r z δ n) a))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) (x : BMWAlgebra R r z δ n) : P x := by
  have hx : x ∈ Algebra.adjoin R
      (Set.range (g (R := R) (r := r) (z := z) (δ := δ) (n := n)) ∪
        Set.range (e (R := R) (r := r) (z := z) (δ := δ) (n := n))) := by
    rw [adjoin_range_g_e]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> [exact hg i; exact he i]
  | algebraMap a => exact halg a
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

/-- Adding a straight rightmost strand:
`BMWAlgebra R r z δ n →ₐ[R] BMWAlgebra R r z δ (n + 1)`. -/
def strandIncl : BMWAlgebra R r z δ n →ₐ[R] BMWAlgebra R r z δ (n + 1) :=
  lift (fun i ↦ g ⟨i.val, by omega⟩) (fun i ↦ e ⟨i.val, by omega⟩)
    (fun i ↦ g_mul_gInv ⟨i.val, by omega⟩) (fun i ↦ gInv_mul_g ⟨i.val, by omega⟩)
    (fun h ↦ g_braid (by simpa using h)) (fun h ↦ g_comm (by simpa using h))
    (fun i ↦ e_mul_e _) (fun i ↦ e_mul_g _) (fun i ↦ g_mul_e _)
    (fun h ↦ e_mul_e_mul_e (by simpa using h)) (fun h ↦ e_comm (by simpa using h))
    (fun h ↦ g_e_comm (by simpa using h)) (fun h ↦ g_mul_g_mul_e (by simpa using h))
    (fun h ↦ e_mul_g_mul_g (by simpa using h))

@[simp]
theorem strandIncl_g (i : Fin (n - 1)) :
    strandIncl (g i : BMWAlgebra R r z δ n) = g ⟨i.val, by omega⟩ :=
  lift_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem strandIncl_e (i : Fin (n - 1)) :
    strandIncl (e i : BMWAlgebra R r z δ n) = e ⟨i.val, by omega⟩ :=
  lift_e _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem strandIncl_gInv (i : Fin (n - 1)) :
    strandIncl (gInv i : BMWAlgebra R r z δ n) = gInv ⟨i.val, by omega⟩ := by
  simp only [gInv_def, map_sub, map_smul, map_one, strandIncl_g, strandIncl_e]

theorem strandIncl_g_castSucc {m : ℕ} (i : Fin m) :
    strandIncl (g i : BMWAlgebra R r z δ (m + 1)) = g i.castSucc := strandIncl_g (n := m + 1) i

theorem strandIncl_e_castSucc {m : ℕ} (i : Fin m) :
    strandIncl (e i : BMWAlgebra R r z δ (m + 1)) = e i.castSucc := strandIncl_e (n := m + 1) i

theorem strandIncl_gInv_castSucc {m : ℕ} (i : Fin m) :
    strandIncl (gInv i : BMWAlgebra R r z δ (m + 1)) = gInv i.castSucc :=
  strandIncl_gInv (n := m + 1) i

theorem commute_g_last_strandIncl_strandIncl {m : ℕ} (x : BMWAlgebra R r z δ (m + 1)) :
    Commute (g (Fin.last (m + 1))) (strandIncl (strandIncl x)) := by
  have hx : strandIncl (strandIncl x) ∈
      (strandIncl.comp (strandIncl (R := R) (r := r) (z := z) (δ := δ))).range := ⟨x, rfl⟩
  rw [← Algebra.map_top, ← adjoin_range_g_e, AlgHom.map_adjoin, Set.image_union,
    ← Set.range_comp, ← Set.range_comp] at hx
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have hi := i.isLt; simp only [Function.comp_apply, AlgHom.comp_apply, strandIncl_g]
    exact g_comm (Or.inr (by simp only [Fin.val_last]; omega))
  · have hi := i.isLt; simp only [Function.comp_apply, AlgHom.comp_apply, strandIncl_e]
    exact g_e_comm (Or.inr (by simp only [Fin.val_last]; omega))

theorem commute_e_last_strandIncl_strandIncl {m : ℕ} (x : BMWAlgebra R r z δ (m + 1)) :
    Commute (e (Fin.last (m + 1))) (strandIncl (strandIncl x)) := by
  have hx : strandIncl (strandIncl x) ∈
      (strandIncl.comp (strandIncl (R := R) (r := r) (z := z) (δ := δ))).range := ⟨x, rfl⟩
  rw [← Algebra.map_top, ← adjoin_range_g_e, AlgHom.map_adjoin, Set.image_union,
    ← Set.range_comp, ← Set.range_comp] at hx
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have hi := i.isLt; simp only [Function.comp_apply, AlgHom.comp_apply, strandIncl_g]
    exact (g_e_comm (Or.inl (by simp only [Fin.val_last]; omega))).symm
  · have hi := i.isLt; simp only [Function.comp_apply, AlgHom.comp_apply, strandIncl_e]
    exact e_comm (Or.inr (by simp only [Fin.val_last]; omega))

/-- On at most one strand there are no generators, so `BMWAlgebra R r z δ n` is `R`. -/
def algEquivOfLeOne (hn : n ≤ 1) : BMWAlgebra R r z δ n ≃ₐ[R] R :=
  have : IsEmpty (Fin (n - 1)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  AlgEquiv.ofAlgHom
    (lift isEmptyElim isEmptyElim isEmptyElim isEmptyElim
      (fun {i} ↦ isEmptyElim i) (fun {i} ↦ isEmptyElim i) isEmptyElim isEmptyElim isEmptyElim
      (fun {i} ↦ isEmptyElim i) (fun {i} ↦ isEmptyElim i) (fun {i} ↦ isEmptyElim i)
      (fun {i} ↦ isEmptyElim i) (fun {i} ↦ isEmptyElim i))
    (Algebra.ofId R _) (AlgHom.ext fun _ ↦ by simp)
    (hom_ext (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i))

@[simp]
theorem algEquivOfLeOne_symm_apply (hn : n ≤ 1) (a : R) :
    (algEquivOfLeOne (r := r) (z := z) (δ := δ) hn).symm a =
      algebraMap R (BMWAlgebra R r z δ n) a := by
  simp only [algEquivOfLeOne, AlgEquiv.ofAlgHom_symm_apply, Algebra.ofId_apply]

theorem eq_algebraMap_algEquivOfLeOne (hn : n ≤ 1) (x : BMWAlgebra R r z δ n) :
    x = algebraMap R (BMWAlgebra R r z δ n) (algEquivOfLeOne hn x) := by
  conv_lhs => rw [← (algEquivOfLeOne hn).symm_apply_apply x]
  exact algEquivOfLeOne_symm_apply hn _

variable (n) in
/-- Braid group representation `BraidGroup n →* (BMWAlgebra R r z δ n)ˣ`. -/
def braidHom : BraidGroup n →* (BMWAlgebra R r z δ n)ˣ :=
  BraidGroup.lift gUnit
    (fun h ↦ Units.ext <| by simp only [Units.val_mul, gUnit_val]; exact g_comm h)
    (fun h ↦ Units.ext <| by simp only [Units.val_mul, gUnit_val]; exact g_braid h)

@[simp]
theorem braidHom_sigma (i : Fin (n - 1)) :
    braidHom n (BraidGroup.sigma i) = (gUnit i : (BMWAlgebra R r z δ n)ˣ) :=
  BraidGroup.lift_sigma _ _ _ i

@[simp]
theorem braidHom_strandIncl {m : ℕ} (b : BraidGroup (m + 1)) :
    (braidHom (R := R) (r := r) (z := z) (δ := δ) (m + 2) (BraidGroup.strandIncl b) :
        BMWAlgebra R r z δ (m + 2)) =
      strandIncl (braidHom (R := R) (r := r) (z := z) (δ := δ) (m + 1) b :
        BMWAlgebra R r z δ (m + 1)) := by
  have h : (braidHom (R := R) (r := r) (z := z) (δ := δ) (m + 2)).comp
        BraidGroup.strandIncl =
      (Units.map (strandIncl : BMWAlgebra R r z δ (m + 1) →ₐ[R] _).toMonoidHom).comp
        (braidHom (m + 1)) :=
    BraidGroup.hom_ext fun i ↦ Units.ext <| by
      simp only [MonoidHom.comp_apply, BraidGroup.strandIncl_sigma, braidHom_sigma, gUnit_val,
        Units.coe_map]; exact (strandIncl_g_castSucc i).symm
  exact congrArg Units.val (DFunLike.congr_fun h b)

/-- Base-change ring homomorphism on `BMWAlgebra` induced by `φ : R →+* S`. -/
def mapRingHom {S : Type*} [CommRing S] (φ : R →+* S) :
    BMWAlgebra R r z δ n →+* BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n :=
  let _ : Algebra R (BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n) := Algebra.compHom _ φ
  have hrinv : φ ((r⁻¹ : Rˣ) : R) = (((Units.map (φ : R →* S) r)⁻¹ : Sˣ) : S) := by simp
  (lift (r := r) (z := z) (δ := δ) (n := n) (fun i ↦ g i) (fun i ↦ e i)
    (fun i ↦ by rw [Algebra.compHom_smul_def]; exact g_mul_gInv i)
    (fun i ↦ by rw [Algebra.compHom_smul_def]; exact gInv_mul_g i) g_braid g_comm
    (fun i ↦ by rw [Algebra.compHom_smul_def]; exact e_mul_e i)
    (fun i ↦ by rw [Algebra.compHom_smul_def, hrinv]; exact e_mul_g i)
    (fun i ↦ by rw [Algebra.compHom_smul_def, hrinv]; exact g_mul_e i)
    e_mul_e_mul_e e_comm g_e_comm g_mul_g_mul_e e_mul_g_mul_g).toRingHom

@[simp]
theorem mapRingHom_g {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin (n - 1)) :
    mapRingHom (r := r) (z := z) (δ := δ) (n := n) φ (g i) = g i := by
  let _ : Algebra R (BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n) := Algebra.compHom _ φ
  simp only [mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_g]

@[simp]
theorem mapRingHom_e {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin (n - 1)) :
    mapRingHom (r := r) (z := z) (δ := δ) (n := n) φ (e i) = e i := by
  let _ : Algebra R (BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n) := Algebra.compHom _ φ
  simp only [mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_e]

@[simp]
theorem mapRingHom_algebraMap {S : Type*} [CommRing S] (φ : R →+* S) (a : R) :
    mapRingHom (r := r) (z := z) (δ := δ) (n := n) φ
      (algebraMap R (BMWAlgebra R r z δ n) a) =
      algebraMap S (BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n) (φ a) := by
  let _ : Algebra R (BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n) := Algebra.compHom _ φ
  simp only [mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact Algebra.compHom_algebraMap_apply (BMWAlgebra S (Units.map φ r) (φ z) (φ δ) n) φ a

@[simp]
theorem mapRingHom_gInv {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin (n - 1)) :
    mapRingHom (r := r) (z := z) (δ := δ) (n := n) φ (gInv i) = gInv i := by
  simp only [gInv_def, Algebra.smul_def, map_sub, map_mul, map_one,
    mapRingHom_g, mapRingHom_e, mapRingHom_algebraMap]

/-- Congruence equivalence on `BMWAlgebra` when parameters are provably equal. -/
def congrParams {r' : Rˣ} {z' δ' : R} (hr : r = r') (hz : z = z') (hδ : δ = δ') :
    BMWAlgebra R r z δ n ≃ₐ[R] BMWAlgebra R r' z' δ' n :=
  AlgEquiv.ofAlgHom
    (lift g e (fun i ↦ by rw [← hz]; exact g_mul_gInv i)
      (fun i ↦ by rw [← hz]; exact gInv_mul_g i) g_braid g_comm
      (fun i ↦ by rw [← hδ]; exact e_mul_e i) (fun i ↦ by rw [← hr]; exact e_mul_g i)
      (fun i ↦ by rw [← hr]; exact g_mul_e i)
      e_mul_e_mul_e e_comm g_e_comm g_mul_g_mul_e e_mul_g_mul_g)
    (lift g e (fun i ↦ by rw [hz]; exact g_mul_gInv i)
      (fun i ↦ by rw [hz]; exact gInv_mul_g i) g_braid g_comm
      (fun i ↦ by rw [hδ]; exact e_mul_e i) (fun i ↦ by rw [hr]; exact e_mul_g i)
      (fun i ↦ by rw [hr]; exact g_mul_e i)
      e_mul_e_mul_e e_comm g_e_comm g_mul_g_mul_e e_mul_g_mul_g)
    (hom_ext (fun i ↦ by simp) (fun i ↦ by simp))
    (hom_ext (fun i ↦ by simp) (fun i ↦ by simp))

@[simp]
theorem congrParams_g {r' : Rˣ} {z' δ' : R} (hr : r = r') (hz : z = z') (hδ : δ = δ')
    (i : Fin (n - 1)) : congrParams hr hz hδ (g i : BMWAlgebra R r z δ n) = g i := by
  simp only [congrParams, AlgEquiv.ofAlgHom_apply, lift_g]

@[simp]
theorem congrParams_e {r' : Rˣ} {z' δ' : R} (hr : r = r') (hz : z = z') (hδ : δ = δ')
    (i : Fin (n - 1)) : congrParams hr hz hδ (e i : BMWAlgebra R r z δ n) = e i := by
  simp only [congrParams, AlgEquiv.ofAlgHom_apply, lift_e]

end BMWAlgebra

end BMWConstruction

section SkeinAndDelooping

open BMWAlgebra

variable {R : Type*} [CommRing R] {r : Rˣ} {z δ : R} {n : ℕ}

namespace BMWAlgebra

theorem g_sub_gInv (i : Fin (n - 1)) :
    (g i : BMWAlgebra R r z δ n) - gInv i = z • (1 - e i) := by rw [gInv_def]; abel

theorem e_sq (i : Fin (n - 1)) : (e i : BMWAlgebra R r z δ n) ^ 2 = δ • e i := by rw [sq, e_mul_e]

theorem e_mul_gInv (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (i : Fin (n - 1)) :
    (e i : BMWAlgebra R r z δ n) * gInv i = (r : R) • e i := by
  have hc : ((r⁻¹ : Rˣ) : R) - (z - z * δ) = (r : R) := by linear_combination hδ
  rw [gInv_def, mul_sub, mul_smul_comm, mul_sub, mul_one, e_mul_g, e_mul_e, smul_sub, smul_smul,
    ← sub_smul, ← sub_smul, hc]

theorem gInv_mul_e (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (i : Fin (n - 1)) :
    (gInv i : BMWAlgebra R r z δ n) * e i = (r : R) • e i := by
  have hc : ((r⁻¹ : Rˣ) : R) - (z - z * δ) = (r : R) := by linear_combination hδ
  rw [gInv_def, sub_mul, smul_mul_assoc, sub_mul, one_mul, g_mul_e, e_mul_e, smul_sub, smul_smul,
    ← sub_smul, ← sub_smul, hc]

theorem e_mul_g_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (e i : BMWAlgebra R r z δ n) * g j * e i = (r : R) • e i := by
  have h1 : (e i : BMWAlgebra R r z δ n) * g j * (g i * e i) = e i := by
    rw [← mul_assoc, e_mul_g_mul_g h, e_mul_e_mul_e h]
  rw [g_mul_e, mul_smul_comm] at h1
  calc (e i : BMWAlgebra R r z δ n) * g j * e i
      = ((r : R) * ((r⁻¹ : Rˣ) : R)) • (e i * g j * e i) := by rw [r.mul_inv, one_smul]
    _ = (r : R) • (((r⁻¹ : Rˣ) : R) • (e i * g j * e i)) := by rw [smul_smul]
    _ = (r : R) • e i := by rw [h1]

theorem g_mul_e_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (g i : BMWAlgebra R r z δ n) * e j * e i = gInv j * e i := by
  have h1 : (gInv i : BMWAlgebra R r z δ n) * (g i * g j * e i) = g j * e i := by
    rw [← mul_assoc, ← mul_assoc, gInv_mul_g, one_mul]
  rw [g_mul_g_mul_e h, gInv_def, sub_mul, smul_mul_assoc, sub_mul, one_mul,
    ← mul_assoc (e i), e_mul_e_mul_e h] at h1
  rw [gInv_def, sub_mul, smul_mul_assoc, sub_mul, one_mul, mul_assoc (g i)]
  linear_combination (norm := module) h1

theorem e_mul_e_mul_g {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (e i : BMWAlgebra R r z δ n) * e j * g i = e i * gInv j := by
  have h1 : (e i : BMWAlgebra R r z δ n) * g j * g i * gInv i = e i * g j := by
    rw [mul_assoc (e i * g j), g_mul_gInv, mul_one]
  rw [e_mul_g_mul_g h, gInv_def, mul_sub, mul_smul_comm, mul_sub, mul_one, mul_assoc (e i),
    e_mul_e_mul_e h, ← mul_assoc] at h1
  rw [gInv_def, mul_sub, mul_smul_comm, mul_sub, mul_one]
  linear_combination (norm := module) h1

theorem gInv_mul_gInv_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (gInv i : BMWAlgebra R r z δ n) * gInv j * e i = e j * e i := by
  have h1 : (g i : BMWAlgebra R r z δ n) * (gInv i * gInv j * e i) = g i * (e j * e i) := by
    rw [← mul_assoc, ← mul_assoc, g_mul_gInv, one_mul, ← mul_assoc, g_mul_e_mul_e h]
  calc (gInv i : BMWAlgebra R r z δ n) * gInv j * e i
      = gInv i * (g i * (gInv i * gInv j * e i)) := by
        rw [← mul_assoc, ← mul_assoc, gInv_mul_g, one_mul]
    _ = gInv i * (g i * (e j * e i)) := by rw [h1]
    _ = e j * e i := by rw [← mul_assoc, gInv_mul_g, one_mul]

theorem e_mul_gInv_mul_gInv {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (e i : BMWAlgebra R r z δ n) * gInv j * gInv i = e i * e j := by
  have h1 : (e i : BMWAlgebra R r z δ n) * gInv j * gInv i * g i = (e i * e j) * g i := by
    rw [mul_assoc, mul_assoc, gInv_mul_g, mul_one, e_mul_e_mul_g h]
  calc (e i : BMWAlgebra R r z δ n) * gInv j * gInv i
      = (e i * gInv j * gInv i * g i) * gInv i := by
        rw [mul_assoc (e i * gInv j * gInv i), g_mul_gInv, mul_one]
    _ = (e i * e j * g i) * gInv i := by rw [h1]
    _ = e i * e j := by rw [mul_assoc, g_mul_gInv, mul_one]

theorem g_mul_e_mul_g {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (g i : BMWAlgebra R r z δ n) * e j * g i = gInv j * e i * gInv j := by
  have h1 : (g j : BMWAlgebra R r z δ n) * (g i * e j * g i) * g j = e i := by
    calc (g j : BMWAlgebra R r z δ n) * (g i * e j * g i) * g j
        = (g j * g i * e j) * g i * g j := by simp only [mul_assoc]
      _ = (e i * e j) * g i * g j := by rw [g_mul_g_mul_e h.symm]
      _ = e i * (e j * g i * g j) := by simp only [mul_assoc]
      _ = e i * (e j * e i) := by rw [e_mul_g_mul_g h.symm]
      _ = e i := by rw [← mul_assoc, e_mul_e_mul_e h]
  calc (g i : BMWAlgebra R r z δ n) * e j * g i
      = (gInv j * g j) * (g i * e j * g i) * (g j * gInv j) := by
        rw [gInv_mul_g, g_mul_gInv, one_mul, mul_one]
    _ = gInv j * (g j * (g i * e j * g i) * g j) * gInv j := by simp only [mul_assoc]
    _ = gInv j * e i * gInv j := by rw [h1]

end BMWAlgebra

/-- **Kauffman skein and delooping laws** of the BMW algebra under `z * (δ - 1) = r - r⁻¹`. -/
theorem bmwAlgebra_kauffmanSkein_deloopingLaw (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R))
    (i : Fin (n - 1)) {j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (g i : BMWAlgebra R r z δ n) - gInv i = z • (1 - e i) ∧
      (e i : BMWAlgebra R r z δ n) ^ 2 = δ • e i ∧
      (e i : BMWAlgebra R r z δ n) * g i = ((r⁻¹ : Rˣ) : R) • e i ∧
      (g i : BMWAlgebra R r z δ n) * e i = ((r⁻¹ : Rˣ) : R) • e i ∧
      (e i : BMWAlgebra R r z δ n) * gInv i = (r : R) • e i ∧
      (gInv i : BMWAlgebra R r z δ n) * e i = (r : R) • e i ∧
      (e i : BMWAlgebra R r z δ n) * g j * e i = (r : R) • e i ∧
      (g i : BMWAlgebra R r z δ n) * e j * e i = gInv j * e i ∧
      (gInv i : BMWAlgebra R r z δ n) * gInv j * e i = e j * e i ∧
      (g i : BMWAlgebra R r z δ n) * e j * g i = gInv j * e i * gInv j :=
  ⟨g_sub_gInv i, e_sq i, e_mul_g i, g_mul_e i, e_mul_gInv hδ i, gInv_mul_e hδ i,
    e_mul_g_mul_e h, g_mul_e_mul_e h, gInv_mul_gInv_mul_e h, g_mul_e_mul_g h⟩

namespace BMWAlgebra

theorem g_mul_self (i : Fin (n - 1)) :
    (g i : BMWAlgebra R r z δ n) * g i = 1 + z • g i - (z * ((r⁻¹ : Rˣ) : R)) • e i := by
  have h1 : (g i : BMWAlgebra R r z δ n) * (g i - z • (1 - e i)) = 1 := g_mul_gInv i
  rw [mul_sub, mul_smul_comm, mul_sub, mul_one, g_mul_e] at h1
  rw [← h1, smul_sub, smul_smul]; abel

theorem gInv_mul_self (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (i : Fin (n - 1)) :
    (gInv i : BMWAlgebra R r z δ n) * gInv i = 1 - z • gInv i + (z * (r : R)) • e i := by
  have h1 : (gInv i : BMWAlgebra R r z δ n) * g i = 1 := gInv_mul_g i
  have hg : (g i : BMWAlgebra R r z δ n) = gInv i + z • (1 - e i) := by rw [gInv_def]; abel
  rw [hg, mul_add, mul_smul_comm, mul_sub, mul_one, gInv_mul_e hδ, smul_sub, smul_smul] at h1
  rw [eq_sub_of_add_eq h1]; abel

/-- Quadratic factorization `(g i - q)(g i + q⁻¹) = (-z r⁻¹) e i` when `z = q - q⁻¹`. -/
theorem g_sub_smul_mul_g_add_inv_smul (q : Rˣ) (hz : z = (q : R) - ((q⁻¹ : Rˣ) : R))
    (i : Fin (n - 1)) :
    ((g i : BMWAlgebra R r z δ n) - (q : R) • 1) * (g i + ((q⁻¹ : Rˣ) : R) • 1) =
      (-z * ((r⁻¹ : Rˣ) : R)) • e i := by
  calc ((g i : BMWAlgebra R r z δ n) - (q : R) • 1) * (g i + ((q⁻¹ : Rˣ) : R) • 1)
      = g i * g i - ((q : R) - ((q⁻¹ : Rˣ) : R)) • g i - ((q : R) * ((q⁻¹ : Rˣ) : R)) • 1 := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    _ = (1 + z • g i - (z * ((r⁻¹ : Rˣ) : R)) • e i) - z • g i - 1 := by
        rw [g_mul_self, ← hz, q.mul_inv, one_smul]
    _ = (-z * ((r⁻¹ : Rˣ) : R)) • e i := by rw [neg_mul, neg_smul]; abel

/-- Cubic eigenvalue relation `(g i - r⁻¹)(g i - q)(g i + q⁻¹) = 0` when `z = q - q⁻¹`. -/
theorem g_cubic_eq_zero (q : Rˣ) (hz : z = (q : R) - ((q⁻¹ : Rˣ) : R)) (i : Fin (n - 1)) :
    ((g i : BMWAlgebra R r z δ n) - ((r⁻¹ : Rˣ) : R) • 1) *
        (g i - (q : R) • 1) * (g i + ((q⁻¹ : Rˣ) : R) • 1) = 0 := by
  rw [mul_assoc, g_sub_smul_mul_g_add_inv_smul q hz i, mul_smul_comm, sub_mul,
    smul_mul_assoc, one_mul, g_mul_e, sub_self, smul_zero]

/-- Explicit three-eigenvalue representation `BMW_2(r, q - q⁻¹, δ) →ₐ[R] R × R × R`. -/
def threeEigenvalueRep (q : Rˣ)
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) :
    BMWAlgebra R r ((q : R) - ((q⁻¹ : Rˣ) : R)) δ 2 →ₐ[R] R × R × R :=
  lift (fun _ ↦ (((r⁻¹ : Rˣ) : R), (q : R), -((q⁻¹ : Rˣ) : R))) (fun _ ↦ (δ, 0, 0))
    (fun _ ↦ by
      have h1 : ((r⁻¹ : Rˣ) : R) - ((q : R) - ((q⁻¹ : Rˣ) : R)) * (1 - δ) = (r : R) := by
        linear_combination hδ
      ext
      · simp only [Prod.fst_mul, Prod.fst_sub, Prod.smul_fst, Prod.fst_one, smul_eq_mul,
          h1, r.inv_mul]
      · simp only [Prod.snd_mul, Prod.fst_mul, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd,
          Prod.smul_fst, Prod.snd_one, Prod.fst_one, smul_eq_mul, sub_zero, mul_one]
        linear_combination q.mul_inv
      · simp only [Prod.snd_mul, Prod.snd_sub, Prod.smul_snd, Prod.snd_one, smul_eq_mul,
          sub_zero, mul_one]; linear_combination q.inv_mul)
    (fun _ ↦ by
      have h1 : ((r⁻¹ : Rˣ) : R) - ((q : R) - ((q⁻¹ : Rˣ) : R)) * (1 - δ) = (r : R) := by
        linear_combination hδ
      ext
      · simp only [Prod.fst_mul, Prod.fst_sub, Prod.smul_fst, Prod.fst_one, smul_eq_mul,
          h1, r.mul_inv]
      · simp only [Prod.snd_mul, Prod.fst_mul, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd,
          Prod.smul_fst, Prod.snd_one, Prod.fst_one, smul_eq_mul, sub_zero, mul_one]
        linear_combination q.inv_mul
      · simp only [Prod.snd_mul, Prod.snd_sub, Prod.smul_snd, Prod.snd_one, smul_eq_mul,
          sub_zero, mul_one]; linear_combination q.mul_inv)
    (fun h ↦ by omega) (fun h ↦ by omega) (fun _ ↦ by ext <;> simp)
    (fun _ ↦ by ext <;> simp [mul_comm]) (fun _ ↦ by ext <;> simp)
    (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)
    (fun h ↦ by omega)

@[simp]
theorem threeEigenvalueRep_g (q : Rˣ)
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R))
    (i : Fin (2 - 1)) :
    threeEigenvalueRep (r := r) (δ := δ) q hδ (g i) =
      (((r⁻¹ : Rˣ) : R), (q : R), -((q⁻¹ : Rˣ) : R)) := lift_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem threeEigenvalueRep_e (q : Rˣ)
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R))
    (i : Fin (2 - 1)) :
    threeEigenvalueRep (r := r) (δ := δ) q hδ (e i) = (δ, 0, 0) :=
  lift_e _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

theorem e_ne_zero_two (q : Rˣ)
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R))
    (hδ0 : δ ≠ 0) (i : Fin (2 - 1)) :
    (e i : BMWAlgebra R r ((q : R) - ((q⁻¹ : Rˣ) : R)) δ 2) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x ↦ (threeEigenvalueRep (r := r) (δ := δ) q hδ x).1) h0
  simp only [threeEigenvalueRep_e, map_zero, Prod.fst_zero] at h1; exact hδ0 h1

theorem g_ne_one_two (q : Rˣ)
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R))
    (hq : (q : R) ≠ 1) (i : Fin (2 - 1)) :
    (g i : BMWAlgebra R r ((q : R) - ((q⁻¹ : Rˣ) : R)) δ 2) ≠ 1 := by
  intro h1
  have h2 := congrArg (fun x ↦ (threeEigenvalueRep (r := r) (δ := δ) q hδ x).2.1) h1
  simp only [threeEigenvalueRep_g, map_one, Prod.snd_one, Prod.fst_one] at h2; exact hq h2

/-- Surjectivity of `threeEigenvalueRep` when `δ` and `q + q⁻¹` are units. -/
theorem threeEigenvalueRep_surjective (q : Rˣ)
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R))
    (huδ : IsUnit δ) (huq : IsUnit ((q : R) + ((q⁻¹ : Rˣ) : R))) :
    Function.Surjective (threeEigenvalueRep (r := r) (δ := δ) q hδ) := by
  rintro ⟨a, b, c⟩; rcases huq with ⟨uq, huq⟩; rcases huδ with ⟨uδ, huδ⟩
  obtain ⟨β, hq⟩ : ∃ β : R, β * ((q : R) + ((q⁻¹ : Rˣ) : R)) = b - c :=
    ⟨((uq⁻¹ : Rˣ) : R) * (b - c), by rw [← huq, mul_comm _ (b - c), mul_assoc, uq.inv_mul, mul_one]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : R, γ * δ = a - (b - β * (q : R)) - β * ((r⁻¹ : Rˣ) : R) :=
    ⟨((uδ⁻¹ : Rˣ) : R) * (a - (b - β * (q : R)) - β * ((r⁻¹ : Rˣ) : R)), by
      rw [← huδ, mul_comm _ (_ - _), mul_assoc, uδ.inv_mul, mul_one]⟩
  refine ⟨(b - β * (q : R)) • 1 + β • g (0 : Fin (2 - 1)) + γ • e (0 : Fin (2 - 1)), ?_⟩
  ext
  · simp only [map_add, map_smul, map_one, threeEigenvalueRep_g, threeEigenvalueRep_e,
      Prod.fst_add, Prod.smul_fst, Prod.fst_one, smul_eq_mul, mul_one]; linear_combination hγ
  · simp only [map_add, map_smul, map_one, threeEigenvalueRep_g, threeEigenvalueRep_e,
      Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_one, Prod.fst_one,
      smul_eq_mul, mul_one, mul_zero, add_zero]; ring
  · simp only [map_add, map_smul, map_one, threeEigenvalueRep_g, threeEigenvalueRep_e,
      Prod.snd_add, Prod.smul_snd, Prod.snd_one, smul_eq_mul, mul_one, mul_zero, add_zero]
    linear_combination -hq

/-- Concrete non-degenerate rational two-strand BMW algebra with three distinct eigenvalues. -/
theorem exists_nontrivial_two_rat :
    ∃ (r q : ℚˣ) (δ : ℚ)
      (hδ : ((q : ℚ) - ((q⁻¹ : ℚˣ) : ℚ)) * (δ - 1) = (r : ℚ) - ((r⁻¹ : ℚˣ) : ℚ)),
      (e (0 : Fin (2 - 1)) : BMWAlgebra ℚ r ((q : ℚ) - ((q⁻¹ : ℚˣ) : ℚ)) δ 2) ≠ 0 ∧
      (g (0 : Fin (2 - 1)) : BMWAlgebra ℚ r ((q : ℚ) - ((q⁻¹ : ℚˣ) : ℚ)) δ 2) ≠ 1 ∧
      Function.Surjective (threeEigenvalueRep (r := r) (δ := δ) q hδ) := by
  let r : ℚˣ := Units.mk0 8 (by norm_num)
  let q : ℚˣ := Units.mk0 2 (by norm_num)
  let δ : ℚ := 25 / 4
  have hδ : ((q : ℚ) - ((q⁻¹ : ℚˣ) : ℚ)) * (δ - 1) = (r : ℚ) - ((r⁻¹ : ℚˣ) : ℚ) := by
    norm_num [r, q, δ]
  refine ⟨r, q, δ, hδ, e_ne_zero_two q hδ (by norm_num [δ]) 0,
    g_ne_one_two q hδ (by norm_num [q]) 0,
    threeEigenvalueRep_surjective q hδ (by norm_num [δ]) (by norm_num [q])⟩

end BMWAlgebra

end SkeinAndDelooping

section ClassicalAndTL

open BMWAlgebra

variable {R : Type*} [CommRing R]

private theorem brauer_adj_triple_aux {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (BraidGroup.transposition i = Equiv.swap a b ∧
        capCup (BraidGroup.strand i) (BraidGroup.strandSucc i) = capCup a b) ∧
      (BraidGroup.transposition j = Equiv.swap b c ∧
        capCup (BraidGroup.strand j) (BraidGroup.strandSucc j) = capCup b c) := by
  rcases h with h | h
  · refine ⟨BraidGroup.strand i, BraidGroup.strandSucc i, BraidGroup.strandSucc j,
      BraidGroup.strand_ne_strandSucc i, ?_, BraidGroup.strand_ne_strandSucc_of_succ h,
      ⟨BraidGroup.transposition_eq_swap i, rfl⟩, ?_⟩
    · rw [← BraidGroup.strand_eq_strandSucc_of_succ h]; exact BraidGroup.strand_ne_strandSucc j
    · rw [← BraidGroup.strand_eq_strandSucc_of_succ h]
      exact ⟨BraidGroup.transposition_eq_swap j, rfl⟩
  · refine ⟨BraidGroup.strandSucc i, BraidGroup.strand i, BraidGroup.strand j,
      (BraidGroup.strand_ne_strandSucc i).symm, ?_, ?_,
      ⟨by rw [BraidGroup.transposition_eq_swap, Equiv.swap_comm], capCup_comm _ _⟩, ⟨?_, ?_⟩⟩
    · rw [BraidGroup.strand_eq_strandSucc_of_succ h]; exact (BraidGroup.strand_ne_strandSucc j).symm
    · simpa [BraidGroup.strand_eq_strandSucc_of_succ h] using
        (BraidGroup.strand_ne_strandSucc_of_succ h).symm
    · rw [BraidGroup.transposition_eq_swap, BraidGroup.strand_eq_strandSucc_of_succ h,
        Equiv.swap_comm]
    · rw [BraidGroup.strand_eq_strandSucc_of_succ h, capCup_comm]

private theorem brauer_of_mul0 {δ : R} {n : ℕ} {D₁ D₂ : BrauerDiagram n}
    (h : middleLoopCount D₁ D₂ = 0) :
    (TauCeti.BrauerAlgebra.of D₁ * TauCeti.BrauerAlgebra.of D₂ : TauCeti.BrauerAlgebra R δ n) =
      TauCeti.BrauerAlgebra.of (composeDiagram D₁ D₂) :=
  TauCeti.BrauerAlgebra.of_mul_of_of_middleLoopCount_eq_zero h

variable (R) in
/-- Canonical homomorphism `BMWAlgebra R 1 0 δ n →ₐ[R] TauCeti.BrauerAlgebra R δ n`. -/
noncomputable def toBrauerAlgebra (δ : R) (n : ℕ) :
    BMWAlgebra R 1 0 δ n →ₐ[R] TauCeti.BrauerAlgebra R δ n :=
  lift (fun i ↦ TauCeti.BrauerAlgebra.of (permToBrauer (BraidGroup.transposition i)))
    (fun i ↦ TauCeti.BrauerAlgebra.of (capCup (BraidGroup.strand i) (BraidGroup.strandSucc i)))
    (fun i ↦ by simp [BraidGroup.transposition_mul_self, TauCeti.BrauerAlgebra.one_def])
    (fun i ↦ by simp [BraidGroup.transposition_mul_self, TauCeti.BrauerAlgebra.one_def])
    (fun {i j} h ↦ by
      simp only [TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer,
        BraidGroup.transposition_braid h])
    (fun {i j} h ↦ by
      simp only [TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer,
        BraidGroup.transposition_mul_transposition_comm h])
    (fun i ↦ TauCeti.BrauerAlgebra.of_capCup_mul_of_capCup (BraidGroup.strand_ne_strandSucc i))
    (fun i ↦ by
      simp only [inv_one, Units.val_one, one_smul, BraidGroup.transposition_eq_swap]
      exact TauCeti.BrauerAlgebra.of_capCup_mul_of_permToBrauer_swap _ _)
    (fun i ↦ by
      simp only [inv_one, Units.val_one, one_smul, BraidGroup.transposition_eq_swap]
      exact TauCeti.BrauerAlgebra.of_permToBrauer_swap_mul_of_capCup _ _)
    (fun {i j} h ↦ by
      obtain ⟨a, b, c, hab, hbc, hac, ⟨_, hei⟩, ⟨_, hej⟩⟩ := brauer_adj_triple_aux h
      rw [hei, hej, mul_assoc, brauer_of_mul0 (middleLoopCount_capCup_capCup_left_of_ne hac b),
        brauer_of_mul0 (middleLoopCount_capCup_composeDiagram_capCup_capCup hbc.symm hac.symm),
        composeDiagram_capCup_capCup_capCup hab c])
    (fun {i j} h ↦ by
      have hnd := BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
        not_or, not_false_eq_true, ← ne_eq] at hnd
      rw [brauer_of_mul0
          (middleLoopCount_capCup_capCup_of_disjoint hnd.1.2.1 hnd.1.2.2 hnd.2.1.1 hnd.2.1.2),
        brauer_of_mul0
          (middleLoopCount_capCup_capCup_of_disjoint hnd.1.2.1.symm hnd.2.1.1.symm
            hnd.1.2.2.symm hnd.2.1.2.symm),
        composeDiagram_capCup_capCup_comm hnd.1.2.1 hnd.1.2.2 hnd.2.1.1 hnd.2.1.2])
    (fun {i j} h ↦ by
      have hnd := BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
        not_or, not_false_eq_true, ← ne_eq] at hnd
      rw [brauer_of_mul0 (middleLoopCount_permToBrauer_left _ _),
        brauer_of_mul0 (middleLoopCount_permToBrauer_right _ _)]
      refine congrArg TauCeti.BrauerAlgebra.of <| composeDiagram_permToBrauer_capCup_comm _ _ ?_
      rw [BraidGroup.transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne hnd.1.2.1.symm hnd.2.1.1.symm,
        Equiv.swap_apply_of_ne_of_ne hnd.1.2.2.symm hnd.2.1.2.symm])
    (fun {i j} h ↦ by
      obtain ⟨a, b, c, hab, _, hac, ⟨hsi, hei⟩, ⟨hsj, hej⟩⟩ := brauer_adj_triple_aux h
      rw [hsi, hsj, hei, hej]
      have hrel : (TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap a b)) :
            TauCeti.BrauerAlgebra R δ n) *
          (TauCeti.BrauerAlgebra.of (capCup b c) * TauCeti.BrauerAlgebra.of (capCup a b)) =
          TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap b c)) *
            TauCeti.BrauerAlgebra.of (capCup a b) := by
        rw [brauer_of_mul0 (middleLoopCount_capCup_capCup_left_of_ne hac b),
          brauer_of_mul0 (middleLoopCount_permToBrauer_left _ _),
          brauer_of_mul0 (middleLoopCount_permToBrauer_left _ _),
          composeDiagram_permToBrauer_swap_capCup_capCup hab c]
      simpa only [← mul_assoc, TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer,
        Equiv.swap_mul_self, ← TauCeti.BrauerAlgebra.one_def, one_mul] using
        (congrArg (TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap a b)) * ·) hrel).symm)
    (fun {i j} h ↦ by
      obtain ⟨a, b, c, hab, _, hac, ⟨hsi, hei⟩, ⟨hsj, hej⟩⟩ := brauer_adj_triple_aux h
      rw [hsi, hsj, hei, hej]
      have hrel : (TauCeti.BrauerAlgebra.of (capCup a b) : TauCeti.BrauerAlgebra R δ n) *
          TauCeti.BrauerAlgebra.of (capCup b c) *
          TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap a b)) =
          TauCeti.BrauerAlgebra.of (capCup a b) *
            TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap b c)) := by
        rw [brauer_of_mul0 (middleLoopCount_capCup_capCup_right_of_ne hac b),
          brauer_of_mul0 (middleLoopCount_permToBrauer_right _ _),
          brauer_of_mul0 (middleLoopCount_permToBrauer_right _ _),
          composeDiagram_capCup_capCup_permToBrauer_swap hab c]
      simpa only [mul_assoc, TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer,
        Equiv.swap_mul_self, ← TauCeti.BrauerAlgebra.one_def, mul_one] using
        (congrArg (· * TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap a b))) hrel).symm)

@[simp]
theorem toBrauerAlgebra_g (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    toBrauerAlgebra R δ n (g i) =
      TauCeti.BrauerAlgebra.of (permToBrauer (BraidGroup.transposition i)) :=
  lift_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem toBrauerAlgebra_e (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    toBrauerAlgebra R δ n (e i) =
      TauCeti.BrauerAlgebra.of (capCup (BraidGroup.strand i) (BraidGroup.strandSucc i)) :=
  lift_e _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

/-- General specialization to the Brauer algebra along `φ : R →+* S` with
`φ r = 1`, `φ z = 0`. -/
noncomputable def specToBrauerAlgebra {S : Type*} [CommRing S] (φ : R →+* S) {r : Rˣ} {z δ : R}
    (hr : φ (r : R) = 1) (hz : φ z = 0) (n : ℕ) :
    BMWAlgebra R r z δ n →+* TauCeti.BrauerAlgebra S (φ δ) n :=
  (toBrauerAlgebra S (φ δ) n).toRingHom.comp
    ((congrParams (Units.ext (by simpa using hr)) hz rfl).toRingHom.comp (mapRingHom φ))

@[simp]
theorem specToBrauerAlgebra_g {S : Type*} [CommRing S] (φ : R →+* S) {r : Rˣ} {z δ : R}
    (hr : φ (r : R) = 1) (hz : φ z = 0) (n : ℕ) (i : Fin (n - 1)) :
    specToBrauerAlgebra (δ := δ) φ hr hz n (g i) =
      TauCeti.BrauerAlgebra.of (permToBrauer (BraidGroup.transposition i)) := by
  simp [specToBrauerAlgebra]

@[simp]
theorem specToBrauerAlgebra_e {S : Type*} [CommRing S] (φ : R →+* S) {r : Rˣ} {z δ : R}
    (hr : φ (r : R) = 1) (hz : φ z = 0) (n : ℕ) (i : Fin (n - 1)) :
    specToBrauerAlgebra (δ := δ) φ hr hz n (e i) =
      TauCeti.BrauerAlgebra.of (capCup (BraidGroup.strand i) (BraidGroup.strandSucc i)) := by
  simp [specToBrauerAlgebra]

variable (R) in
theorem toBrauerAlgebra_surjective (δ : R) (n : ℕ) :
    Function.Surjective (toBrauerAlgebra R δ n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rintro x -; have hn1 : n ≤ 1 := by omega
    rw [← (PaperLib.BrauerAlgebra.algEquivOfLeOne R δ hn1).apply_symm_apply x,
      PaperLib.BrauerAlgebra.algEquivOfLeOne_apply]
    exact Subalgebra.algebraMap_mem _ _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [← TauCeti.BrauerAlgebra.adjoin_insert_of_capCup_range_of_permToBrauer R δ
      (a := (0 : Fin (m + 2))) (b := (1 : Fin (m + 2))) (Fin.ne_of_val_ne (by simp)),
      Algebra.adjoin_le_iff]
    rintro _ (rfl | ⟨σ, rfl⟩)
    · refine ⟨e (⟨0, by omega⟩ : Fin (m + 2 - 1)), ?_⟩
      change toBrauerAlgebra R δ (m + 2) (e ⟨0, by omega⟩) = _
      rw [toBrauerAlgebra_e]; congr 2 <;> exact Fin.ext (by simp)
    · have hmem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin (m + 1) ↦ Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hmem using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx; refine ⟨g i, ?_⟩
        change toBrauerAlgebra R δ (m + 2) (g i) = _
        rw [toBrauerAlgebra_g, BraidGroup.transposition_eq_swap_castSucc_succ]
      | one => exact ⟨1, by simp [TauCeti.BrauerAlgebra.one_def]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨ux, hux⟩ := hx; obtain ⟨uy, huy⟩ := hy
        exact ⟨ux * uy, by
          rw [map_mul, hux, huy, TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer]⟩

private noncomputable def bmwToBrauerOfLeOne (δ : R) {n : ℕ} (hn : n ≤ 1) :
    BMWAlgebra R 1 0 δ n ≃ₐ[R] TauCeti.BrauerAlgebra R δ n :=
  have : IsEmpty (Fin (n - 1)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  AlgEquiv.ofAlgHom (toBrauerAlgebra R δ n)
    ((algEquivOfLeOne (r := 1) (z := 0) (δ := δ) hn).symm.toAlgHom.comp
      (PaperLib.BrauerAlgebra.algEquivOfLeOne R δ hn).symm.toAlgHom)
    (TauCeti.BrauerAlgebra.algHom_ext fun D ↦ by
      rw [TauCeti.BrauerDiagram.eq_permToBrauer_one_of_le_one D hn,
        ← TauCeti.BrauerAlgebra.one_def, map_one, map_one])
    (hom_ext (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i))

private noncomputable def bmwToBrauerTwo (δ : R) :
    BMWAlgebra R 1 0 δ 2 ≃ₐ[R] TauCeti.BrauerAlgebra R δ 2 :=
  have htr : BraidGroup.transposition (n := 2) (0 : Fin (2 - 1)) = Equiv.swap 0 1 := by
    rw [BraidGroup.transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)
  have hcc : capCup (BraidGroup.strand (n := 2) (0 : Fin (2 - 1)))
      (BraidGroup.strandSucc (n := 2) (0 : Fin (2 - 1))) = capCup 0 1 := by
    congr 1 <;> exact Fin.ext (by simp)
  AlgEquiv.ofAlgHom (toBrauerAlgebra R δ 2)
    (TauCeti.BrauerAlgebra.liftTwo (g (0 : Fin (2 - 1))) (e (0 : Fin (2 - 1)))
      (by simpa [gInv_def] using g_mul_gInv (R := R) (r := 1) (z := 0) (δ := δ) (n := 2) 0)
      (e_mul_e 0) (by simp) (by simp))
    (TauCeti.BrauerAlgebra.algHom_ext_two
      (by simp [toBrauerAlgebra_g, htr]) (by simp [toBrauerAlgebra_e, hcc]))
    (hom_ext
      (fun i ↦ by
        fin_cases i
        change (TauCeti.BrauerAlgebra.liftTwo (g (0 : Fin (2 - 1)))
            (e (0 : Fin (2 - 1))) _ _ _ _)
            (toBrauerAlgebra R δ 2 (g (0 : Fin (2 - 1)))) = g (0 : Fin (2 - 1))
        rw [toBrauerAlgebra_g, htr, TauCeti.BrauerAlgebra.liftTwo_of_permToBrauer_swap])
      (fun i ↦ by
        fin_cases i
        change (TauCeti.BrauerAlgebra.liftTwo (g (0 : Fin (2 - 1)))
            (e (0 : Fin (2 - 1))) _ _ _ _)
            (toBrauerAlgebra R δ 2 (e (0 : Fin (2 - 1)))) = e (0 : Fin (2 - 1))
        rw [toBrauerAlgebra_e, hcc, TauCeti.BrauerAlgebra.liftTwo_of_capCup]))

variable (R) in
/-- Algebra isomorphism
`BMWAlgebra R 1 0 δ n ≃ₐ[R] TauCeti.BrauerAlgebra R δ n` for `n ≤ 2`. -/
noncomputable def bmwToBrauerAlgEquivOfLeTwo (δ : R) {n : ℕ} (hn : n ≤ 2) :
    BMWAlgebra R 1 0 δ n ≃ₐ[R] TauCeti.BrauerAlgebra R δ n :=
  if h2 : n = 2 then h2 ▸ bmwToBrauerTwo δ else bmwToBrauerOfLeOne δ (by omega)

@[simp]
theorem bmwToBrauerAlgEquivOfLeTwo_apply (δ : R) {n : ℕ} (hn : n ≤ 2)
    (x : BMWAlgebra R 1 0 δ n) :
    bmwToBrauerAlgEquivOfLeTwo R δ hn x = toBrauerAlgebra R δ n x := by
  rw [bmwToBrauerAlgEquivOfLeTwo]
  split_ifs with h2
  · subst h2; rfl
  · rfl

@[simp]
theorem bmwToBrauerAlgEquivOfLeTwo_symm_of_permToBrauer_swap (δ : R) :
    (bmwToBrauerAlgEquivOfLeTwo R δ (le_refl 2)).symm
      (TauCeti.BrauerAlgebra.of (permToBrauer (Equiv.swap (0 : Fin 2) 1))) =
      g (0 : Fin (2 - 1)) := by
  rw [bmwToBrauerAlgEquivOfLeTwo]
  split_ifs with h2
  · simp only [bmwToBrauerTwo, AlgEquiv.ofAlgHom_symm_apply,
      TauCeti.BrauerAlgebra.liftTwo_of_permToBrauer_swap]
  · exact absurd rfl h2

@[simp]
theorem bmwToBrauerAlgEquivOfLeTwo_symm_of_capCup (δ : R) :
    (bmwToBrauerAlgEquivOfLeTwo R δ (le_refl 2)).symm
      (TauCeti.BrauerAlgebra.of (capCup (0 : Fin 2) 1)) =
      e (0 : Fin (2 - 1)) := by
  rw [bmwToBrauerAlgEquivOfLeTwo]
  split_ifs with h2
  · simp only [bmwToBrauerTwo, AlgEquiv.ofAlgHom_symm_apply,
      TauCeti.BrauerAlgebra.liftTwo_of_capCup]
  · exact absurd rfl h2

/-- **Classical limit theorem**: `toBrauerAlgebra` is surjective for all `n` and bijective
(hence an `R`-algebra isomorphism via `bmwToBrauerAlgEquivOfLeTwo`) for `n ≤ 2`. -/
theorem bmwAlgebra_toBrauerAlgebra_classicalLimit (δ : R) :
    (∀ n : ℕ, Function.Surjective (toBrauerAlgebra R δ n)) ∧
      (∀ n ≤ 2, Function.Bijective (toBrauerAlgebra R δ n)) :=
  ⟨fun n ↦ toBrauerAlgebra_surjective R δ n, fun n hn ↦ by
    have hto : toBrauerAlgebra R δ n = (bmwToBrauerAlgEquivOfLeTwo R δ hn).toAlgHom :=
      AlgHom.ext fun x ↦ (bmwToBrauerAlgEquivOfLeTwo_apply δ hn x).symm
    rw [hto]
    exact (bmwToBrauerAlgEquivOfLeTwo R δ hn).bijective⟩

/-- Concrete non-degenerate rational `3`-strand witness for `bmwAlgebra_kauffmanSkein_deloopingLaw`
in `BMWAlgebra ℚ 1 0 5 3` via `toBrauerAlgebra ℚ 5 3`. -/
private theorem bmwAlgebra_three_delooping_rat_witness :
    let i : Fin (3 - 1) := 0
    let j : Fin (3 - 1) := 1
    (e i : BMWAlgebra ℚ 1 0 5 3) ≠ 0 ∧
      (g i : BMWAlgebra ℚ 1 0 5 3) ≠ g j ∧
      (e i : BMWAlgebra ℚ 1 0 5 3) ^ 2 = (5 : ℚ) • e i ∧
      (e i : BMWAlgebra ℚ 1 0 5 3) * g j * e i = e i ∧
      (g i : BMWAlgebra ℚ 1 0 5 3) * e j * e i = gInv j * e i ∧
      (gInv i : BMWAlgebra ℚ 1 0 5 3) * gInv j * e i = e j * e i ∧
      (g i : BMWAlgebra ℚ 1 0 5 3) * e j * g i = gInv j * e i * gInv j := by
  let i : Fin (3 - 1) := 0
  let j : Fin (3 - 1) := 1
  have hδ : (0 : ℚ) * ((5 : ℚ) - 1) = ((1 : ℚˣ) : ℚ) - (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) := by norm_num
  have hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := Or.inl rfl
  obtain ⟨_, he2, _, _, _, _, hege, hgee, hgginv, hgeg⟩ :=
    bmwAlgebra_kauffmanSkein_deloopingLaw (R := ℚ) (r := 1) (z := 0) (δ := 5) (n := 3) hδ i hadj
  have he0 : (e i : BMWAlgebra ℚ 1 0 5 3) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun x ↦
      (toBrauerAlgebra ℚ 5 3 x).coeff
        (capCup (BraidGroup.strand i) (BraidGroup.strandSucc i))) h0
    simp only [toBrauerAlgebra_e, map_zero, TauCeti.BrauerAlgebra.coeff_of,
      TauCeti.BrauerAlgebra.coeff_zero, Finsupp.single_eq_same, Finsupp.coe_zero,
      Pi.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  have hgg : (g i : BMWAlgebra ℚ 1 0 5 3) ≠ g j := by
    intro hEq
    have hcoeff := congrArg (fun x ↦
      (toBrauerAlgebra ℚ 5 3 x).coeff (permToBrauer (BraidGroup.transposition i))) hEq
    have hne : permToBrauer (BraidGroup.transposition j) ≠
        permToBrauer (BraidGroup.transposition i) := fun hperm ↦
      absurd (BraidGroup.transposition_injective (permToBrauer_injective 3 hperm)) (by decide)
    rw [toBrauerAlgebra_g, toBrauerAlgebra_g, TauCeti.BrauerAlgebra.coeff_of,
      TauCeti.BrauerAlgebra.coeff_of, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne.symm] at hcoeff
    exact one_ne_zero hcoeff
  exact ⟨he0, hgg, he2, by simpa using hege, hgee, hgginv, hgeg⟩

/-- Canonical surjective homomorphism from the BMW algebra at `r = -A^3`, `z = A - A⁻¹`,
`δ = -(A^2 + A⁻²)` to `TauCeti.TemperleyLieb`. -/
def toTemperleyLieb (A : Rˣ) (n : ℕ) :
    BMWAlgebra R (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R))
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n →ₐ[R]
      TauCeti.TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n :=
  lift
    (fun i ↦ TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
      (A : R) ((A⁻¹ : Rˣ) : R) i)
    (fun i ↦ TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i)
    (fun i ↦ by
      let d : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)
      have hsub : TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i -
          ((A : R) - ((A⁻¹ : Rˣ) : R)) • (1 - TemperleyLieb.e d i) =
          TemperleyLieb.crossing d ((A⁻¹ : Rˣ) : R) (A : R) i := by
        simp only [TemperleyLieb.crossing_def]; module
      change TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i *
          (TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i -
            ((A : R) - ((A⁻¹ : Rˣ) : R)) • (1 - TemperleyLieb.e d i)) = 1
      rw [hsub]; exact TemperleyLieb.crossing_mul_crossing_swap_eq_one A.mul_inv rfl i)
    (fun i ↦ by
      let d : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)
      have hsub : TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i -
          ((A : R) - ((A⁻¹ : Rˣ) : R)) • (1 - TemperleyLieb.e d i) =
          TemperleyLieb.crossing d ((A⁻¹ : Rˣ) : R) (A : R) i := by
        simp only [TemperleyLieb.crossing_def]; module
      change (TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i -
            ((A : R) - ((A⁻¹ : Rˣ) : R)) • (1 - TemperleyLieb.e d i)) *
          TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i = 1
      rw [hsub]; exact TemperleyLieb.crossing_mul_crossing_swap_eq_one A.inv_mul (by ring) i)
    (fun {i j} h ↦ by
      refine TemperleyLieb.crossing_braid ?_ h
      have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
      linear_combination (-((A⁻¹ : Rˣ) : R) * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * h1)
    (fun {i j} h ↦ TemperleyLieb.crossing_mul_crossing_comm _ _ _ _ h)
    (fun i ↦ TemperleyLieb.e_mul_self i)
    (fun i ↦ by
      rw [TemperleyLieb.crossing_def, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
        TemperleyLieb.e_mul_self, smul_smul, ← add_smul]
      have hval := TemperleyLieb.inv_mul_jonesDelta_add A
      rw [TemperleyLieb.jonesDelta_def] at hval; rw [← hval]; congr 1; ring)
    (fun i ↦ by
      rw [TemperleyLieb.crossing_def, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        TemperleyLieb.e_mul_self, smul_smul, ← add_smul]
      have hval := TemperleyLieb.inv_mul_jonesDelta_add A
      rw [TemperleyLieb.jonesDelta_def] at hval; rw [← hval]; congr 1; ring)
    (fun {i j} h ↦ TemperleyLieb.e_mul_e_mul_e h)
    (fun {i j} h ↦ (TemperleyLieb.commute_e h).eq)
    (fun {i j} h ↦ by
      rw [TemperleyLieb.crossing_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, smul_mul_assoc, mul_smul_comm, (TemperleyLieb.commute_e h).eq])
    (fun {i j} h ↦ by
      let d : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)
      change TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i *
          TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) j *
          TemperleyLieb.e d i = TemperleyLieb.e d j * TemperleyLieb.e d i
      rw [TemperleyLieb.crossing_mul_crossing, add_mul, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc,
        TemperleyLieb.e_mul_self, ← mul_assoc (TemperleyLieb.e _ i),
        TemperleyLieb.e_mul_e_mul_e h, smul_smul]
      have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
      have h0 : ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * (A : R) * d +
          ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) = 0 := by linear_combination d * h1
      linear_combination (norm := module)
        h0 • TemperleyLieb.e d i + h1 • (TemperleyLieb.e d j * TemperleyLieb.e d i))
    (fun {i j} h ↦ by
      let d : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)
      change TemperleyLieb.e d i * TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) j *
          TemperleyLieb.crossing d (A : R) ((A⁻¹ : Rˣ) : R) i =
          TemperleyLieb.e d i * TemperleyLieb.e d j
      rw [mul_assoc (TemperleyLieb.e _ i), TemperleyLieb.crossing_mul_crossing,
        mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_one, ← mul_assoc, TemperleyLieb.e_mul_e_mul_e h, TemperleyLieb.e_mul_self, smul_smul]
      have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
      have h0 : ((A : R) * (A : R) + (A : R) * ((A⁻¹ : Rˣ) : R) * d +
          ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) = 0 := by linear_combination d * h1
      linear_combination (norm := module)
        h0 • TemperleyLieb.e d i + h1 • (TemperleyLieb.e d i * TemperleyLieb.e d j))

@[simp]
theorem toTemperleyLieb_g (A : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    toTemperleyLieb A n (g i) =
      TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (A : R) ((A⁻¹ : Rˣ) : R) i :=
  lift_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem toTemperleyLieb_e (A : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    toTemperleyLieb A n (e i) = TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i :=
  lift_e _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem toTemperleyLieb_gInv (A : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    toTemperleyLieb A n (gInv i) =
      TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
        ((A⁻¹ : Rˣ) : R) (A : R) i := by
  rw [gInv_def, map_sub, map_smul, map_sub, map_one, toTemperleyLieb_g, toTemperleyLieb_e,
    TemperleyLieb.crossing_def, TemperleyLieb.crossing_def]
  module

@[simp]
theorem toTemperleyLieb_strandIncl (A : Rˣ) (m : ℕ)
    (x : BMWAlgebra R (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R))
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (m + 1)) :
    toTemperleyLieb A (m + 2) (strandIncl x) =
      TemperleyLieb.strandIncl (toTemperleyLieb A (m + 1) x) := by
  have h : (toTemperleyLieb A (m + 2)).comp strandIncl =
      (TemperleyLieb.strandIncl (R := R)
        (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (n := m)).comp (toTemperleyLieb A (m + 1)) :=
    BMWAlgebra.hom_ext
      (fun i ↦ by
        simp only [AlgHom.comp_apply, strandIncl_g_castSucc, toTemperleyLieb_g,
          TemperleyLieb.crossing_def, map_add, map_smul, map_one, TemperleyLieb.strandIncl_e])
      (fun i ↦ by
        simp only [AlgHom.comp_apply, strandIncl_e_castSucc, toTemperleyLieb_e,
          TemperleyLieb.strandIncl_e])
  exact DFunLike.congr_fun h x

theorem toTemperleyLieb_surjective (A : Rˣ) (n : ℕ) :
    Function.Surjective (toTemperleyLieb A n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← TemperleyLieb.adjoin_range_e, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩; exact ⟨e i, toTemperleyLieb_e A n i⟩

end ClassicalAndTL

end PaperLib.KnotTheory.BMWTangleJonesRoots
