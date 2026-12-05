/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.SmithAlgebra.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.Sl2.Basic

import PaperLib.Algebra.Algebra.SmithAlgebra.PBW

/-!
# Smith Algebras: $\mathfrak{sl}_2$ and Solvable Lie Algebra Specializations

Over an arbitrary commutative ring `R`, this module establishes the Lie algebra specializations of
Smith algebras under standard Lean axioms:
1. At `g = Polynomial.X`, it constructs the canonical specialization homomorphism
   `PaperLib.Algebra.SmithAlgebra.sl2UeaHom R` from
   `UniversalEnvelopingAlgebra R (LieAlgebra.SpecialLinear.sl (Fin 2) R)` to
   `SmithAlgebra R Polynomial.X` sending `(e, f, H)` to `(y, 2x, 2h)`, and proves it is an
   isomorphism `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv R h2` whenever `IsUnit (2 : R)`.
2. At `g = 0`, it constructs the 3-dimensional solvable non-abelian `R`-Lie algebra
   `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra R` with `[hGen, yGen] = yGen`,
   `[hGen, xGen] = -xGen`, `[yGen, xGen] = 0`, proves
   `LieAlgebra.IsSolvable (ZeroLieAlgebra R)` and non-abelianness over `[Nontrivial R]`, and
   constructs the canonical isomorphism
   `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv R` between
   `UniversalEnvelopingAlgebra R (ZeroLieAlgebra R)` and `SmithAlgebra R 0`.

All results are proved unconditionally under standard Lean axioms. See
`PaperLib.Algebra.Algebra.SmithAlgebra.Center` for backward difference potentials, Smith's Casimir
center theorem in characteristic zero, and characteristic-2 sharpness.

## Main definitions

* `PaperLib.Algebra.SmithAlgebra.sl2UeaHom`, `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv`:
  canonical specialization homomorphism and isomorphism from
  `UniversalEnvelopingAlgebra R (sl (Fin 2) R)` to `SmithAlgebra R Polynomial.X`.
* `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.xGen`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.yGen`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.hGen`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.toFunLinearEquiv`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.basis`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.instIsSolvableZeroLieAlgebra`: 3-dimensional
  solvable non-abelian `R`-Lie algebra with standard generators and basis.
* `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv`: canonical `R`-algebra isomorphism
  `UniversalEnvelopingAlgebra R (ZeroLieAlgebra R) ≃ₐ[R] SmithAlgebra R 0`.

## Main results

* `PaperLib.Algebra.SmithAlgebra.lie_two_smul_h_y`,
  `PaperLib.Algebra.SmithAlgebra.lie_two_smul_h_two_smul_x`,
  `PaperLib.Algebra.SmithAlgebra.lie_y_two_smul_x`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaHom_ι`, `PaperLib.Algebra.SmithAlgebra.sl2UeaHom_ι'`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaHom_ι_zero`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaHom_ι_one`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaHom_ι_two`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv_toAlgHom`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv_apply`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv_symm_x`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv_symm_y`,
  `PaperLib.Algebra.SmithAlgebra.sl2UeaEquiv_symm_h`: `sl (Fin 2) R` specialization at
  `g = Polynomial.X` and inverse generator images when `IsUnit (2 : R)`.
* `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.mem_derivedSeries_one_iff`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.derivedSeries_two_eq_bot`,
  `PaperLib.Algebra.SmithAlgebra.ZeroLieAlgebra.not_isLieAbelian`: derived series and
  non-abelianness of `ZeroLieAlgebra R`.
* `PaperLib.Algebra.SmithAlgebra.y_mul_x_zero`,
  `PaperLib.Algebra.SmithAlgebra.h_mul_x_sub_x_mul_h_zero_ne_zero`,
  `PaperLib.Algebra.SmithAlgebra.h_mul_y_sub_y_mul_h_zero_ne_zero`,
  `PaperLib.Algebra.SmithAlgebra.exists_noncommute_zero`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι_xGen`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι_yGen`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι_hGen`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι_xGen'`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι_yGen'`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_ι_hGen'`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_symm_x`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_symm_y`,
  `PaperLib.Algebra.SmithAlgebra.zeroUeaEquiv_symm_h`: noncommutativity at `g = 0` and forward
  and inverse generator formulas for `zeroUeaEquiv R`.

## References

* S. P. Smith, *A class of algebras similar to the enveloping algebra of $\mathfrak{sl}(2)$*,
  Trans. Amer. Math. Soc. (1990).
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  (1972), Graduate Texts in Mathematics 9, Springer-Verlag, New York–Berlin, Ch. II, §7; Ch. V,
  §17, MR323842.

## Tags

Smith algebra, universal enveloping algebra, sl2, solvable Lie algebra
-/

public section

namespace PaperLib.Algebra.SmithAlgebra

open Polynomial TauCeti

/-! ### 1. Specialization at `g = X` (`U(sl₂)`) -/

section Sl2Specialization

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In `SmithAlgebra R Polynomial.X`, `[2h, y] = 2y`. -/
theorem lie_two_smul_h_y (R : Type*) [CommRing R] :
    ⁅(2 : R) • h R Polynomial.X, y R Polynomial.X⁆ = (2 : R) • y R Polynomial.X := by
  rw [smul_lie, Ring.lie_def, h_mul_y_sub_y_mul_h]

/-- In `SmithAlgebra R Polynomial.X`, `[2h, 2x] = -2(2x)`. -/
theorem lie_two_smul_h_two_smul_x (R : Type*) [CommRing R] :
    ⁅(2 : R) • h R Polynomial.X, (2 : R) • x R Polynomial.X⁆ =
      -((2 : R) • ((2 : R) • x R Polynomial.X)) := by
  rw [smul_lie, lie_smul, Ring.lie_def, h_mul_x_sub_x_mul_h, smul_neg, smul_neg]

/-- In `SmithAlgebra R Polynomial.X`, `[y, 2x] = 2h`. -/
theorem lie_y_two_smul_x (R : Type*) [CommRing R] :
    ⁅y R Polynomial.X, (2 : R) • x R Polynomial.X⁆ = (2 : R) • h R Polynomial.X := by
  rw [lie_smul, Ring.lie_def, y_mul_x_sub_x_mul_y, Polynomial.aeval_X]

/-- The canonical `R`-algebra homomorphism
`UniversalEnvelopingAlgebra R (sl (Fin 2) R) →ₐ[R] SmithAlgebra R Polynomial.X`
sending `(e, f, H)` to `(y, 2x, 2h)`. -/
noncomputable def sl2UeaHom (R : Type*) [CommRing R] :
    UniversalEnvelopingAlgebra R (LieAlgebra.SpecialLinear.sl (Fin 2) R) →ₐ[R]
      SmithAlgebra R Polynomial.X :=
  UniversalEnvelopingAlgebra.lift R <|
    TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis R)
      (TauCeti.lie_slFinTwoBasis_zero_one R)
      (TauCeti.lie_slFinTwoBasis_two_zero R)
      (TauCeti.lie_slFinTwoBasis_two_one R)
      (y R Polynomial.X) ((2 : R) • x R Polynomial.X) ((2 : R) • h R Polynomial.X)
      (lie_y_two_smul_x R) (lie_two_smul_h_y R) (lie_two_smul_h_two_smul_x R)

/-- Image of the standard `sl (Fin 2) R` basis under `sl2UeaHom R`. -/
@[grind =]
theorem sl2UeaHom_ι (R : Type*) [CommRing R] (k : Fin 3) :
    sl2UeaHom R (UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R k)) =
      ![y R Polynomial.X, (2 : R) • x R Polynomial.X, (2 : R) • h R Polynomial.X] k := by
  rw [sl2UeaHom, UniversalEnvelopingAlgebra.lift_ι_apply, TauCeti.lieHomOfSl2Basis_apply]

/-- Simp-normal form of `sl2UeaHom_ι` using `UniversalEnvelopingAlgebra.mkAlgHom`. -/
@[simp]
theorem sl2UeaHom_ι' (R : Type*) [CommRing R] (k : Fin 3) :
    sl2UeaHom R
        (UniversalEnvelopingAlgebra.mkAlgHom R (LieAlgebra.SpecialLinear.sl (Fin 2) R)
          (TensorAlgebra.ι R (TauCeti.slFinTwoBasis R k))) =
      ![y R Polynomial.X, (2 : R) • x R Polynomial.X, (2 : R) • h R Polynomial.X] k := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using sl2UeaHom_ι R k

/-- `sl2UeaHom R` maps the raising generator `e` of `sl (Fin 2) R` to `y`. -/
@[grind =]
theorem sl2UeaHom_ι_zero (R : Type*) [CommRing R] :
    sl2UeaHom R (UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 0)) =
      y R Polynomial.X := by
  rw [sl2UeaHom_ι, Matrix.cons_val_zero]

/-- `sl2UeaHom R` maps the lowering generator `f` of `sl (Fin 2) R` to `2 • x`. -/
@[grind =]
theorem sl2UeaHom_ι_one (R : Type*) [CommRing R] :
    sl2UeaHom R (UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 1)) =
      (2 : R) • x R Polynomial.X := by
  rw [sl2UeaHom_ι, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- `sl2UeaHom R` maps the Cartan generator `H` of `sl (Fin 2) R` to `2 • h`. -/
@[grind =]
theorem sl2UeaHom_ι_two (R : Type*) [CommRing R] :
    sl2UeaHom R (UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 2)) =
      (2 : R) • h R Polynomial.X := by
  rw [sl2UeaHom_ι]; rfl

private lemma isSmithTriple_sl2 (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    let c : R := ((h2.unit⁻¹ : Rˣ) : R)
    let ι := UniversalEnvelopingAlgebra.ι R (L := LieAlgebra.SpecialLinear.sl (Fin 2) R)
    IsSmithTriple R Polynomial.X
      (c • ι (TauCeti.slFinTwoBasis R 1))
      (ι (TauCeti.slFinTwoBasis R 0))
      (c • ι (TauCeti.slFinTwoBasis R 2)) := by
  intro c ι
  have hc2 : c * (2 : R) = 1 := by simp [c]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Ring.lie_def, smul_lie, ← LieHom.map_lie, TauCeti.lie_slFinTwoBasis_two_zero,
      map_smul, smul_smul, hc2, one_smul]
  · rw [← Ring.lie_def, smul_lie, lie_smul, ← LieHom.map_lie,
      TauCeti.lie_slFinTwoBasis_two_one, map_neg, map_smul, smul_neg, smul_neg,
      smul_smul, smul_smul, mul_assoc c c 2, hc2, mul_one]
  · rw [← Ring.lie_def, lie_smul, ← LieHom.map_lie, TauCeti.lie_slFinTwoBasis_zero_one,
      Polynomial.aeval_X]

private noncomputable def smithXToSl2Uea (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    SmithAlgebra R Polynomial.X →ₐ[R]
      UniversalEnvelopingAlgebra R (LieAlgebra.SpecialLinear.sl (Fin 2) R) :=
  liftAlgHom R Polynomial.X
    (((h2.unit⁻¹ : Rˣ) : R) •
      UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 1))
    (UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 0))
    (((h2.unit⁻¹ : Rˣ) : R) •
      UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 2))
    (isSmithTriple_sl2 R h2)

/-- When `2` is a unit in `R`, `sl2UeaHom R` is an `R`-algebra isomorphism
`UniversalEnvelopingAlgebra R (sl (Fin 2) R) ≃ₐ[R] SmithAlgebra R Polynomial.X`. -/
noncomputable def sl2UeaEquiv (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    UniversalEnvelopingAlgebra R (LieAlgebra.SpecialLinear.sl (Fin 2) R) ≃ₐ[R]
      SmithAlgebra R Polynomial.X :=
  AlgEquiv.ofAlgHom (sl2UeaHom R) (smithXToSl2Uea R h2)
    (algHom_ext R Polynomial.X
      (by
        dsimp only [AlgHom.comp_apply, smithXToSl2Uea]
        rw [liftAlgHom_x, map_smul, sl2UeaHom_ι_one, smul_smul]
        simp)
      (by
        dsimp only [AlgHom.comp_apply, smithXToSl2Uea]
        rw [liftAlgHom_y, sl2UeaHom_ι_zero]
        rfl)
      (by
        dsimp only [AlgHom.comp_apply, smithXToSl2Uea]
        rw [liftAlgHom_h, map_smul, sl2UeaHom_ι_two, smul_smul]
        simp))
    (UniversalEnvelopingAlgebra.hom_ext R <| TauCeti.lieHom_ext_slFinTwo
      (by
        dsimp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.id_apply,
          AlgHom.comp_apply, smithXToSl2Uea]
        rw [← TauCeti.slFinTwoBasis_zero, sl2UeaHom_ι_zero, liftAlgHom_y])
      (by
        dsimp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.id_apply,
          AlgHom.comp_apply, smithXToSl2Uea]
        rw [← TauCeti.slFinTwoBasis_one, sl2UeaHom_ι_one, map_smul, liftAlgHom_x, smul_smul]
        simp))

private lemma sl2UeaEquiv_toAlgHom_aux (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    (sl2UeaEquiv R h2).toAlgHom = sl2UeaHom R :=
  rfl

/-- Underlying algebra homomorphism of `sl2UeaEquiv R h2`. -/
theorem sl2UeaEquiv_toAlgHom (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    (sl2UeaEquiv R h2).toAlgHom = sl2UeaHom R :=
  sl2UeaEquiv_toAlgHom_aux R h2

private lemma sl2UeaEquiv_apply_aux (R : Type*) [CommRing R] (h2 : IsUnit (2 : R))
    (w : UniversalEnvelopingAlgebra R (LieAlgebra.SpecialLinear.sl (Fin 2) R)) :
    sl2UeaEquiv R h2 w = sl2UeaHom R w :=
  rfl

/-- Evaluation of `sl2UeaEquiv R h2` agrees with `sl2UeaHom R`. -/
@[simp, grind =]
theorem sl2UeaEquiv_apply (R : Type*) [CommRing R] (h2 : IsUnit (2 : R))
    (w : UniversalEnvelopingAlgebra R (LieAlgebra.SpecialLinear.sl (Fin 2) R)) :
    sl2UeaEquiv R h2 w = sl2UeaHom R w :=
  sl2UeaEquiv_apply_aux R h2 w

/-- Inverse image of `x R Polynomial.X` under `sl2UeaEquiv R h2`. -/
@[simp, grind =]
theorem sl2UeaEquiv_symm_x (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    (sl2UeaEquiv R h2).symm (x R Polynomial.X) =
      ((h2.unit⁻¹ : Rˣ) : R) •
        UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 1) :=
  liftAlgHom_x R Polynomial.X _ _ _ _

/-- Inverse image of `y R Polynomial.X` under `sl2UeaEquiv R h2`. -/
@[simp, grind =]
theorem sl2UeaEquiv_symm_y (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    (sl2UeaEquiv R h2).symm (y R Polynomial.X) =
      UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 0) :=
  liftAlgHom_y R Polynomial.X _ _ _ _

/-- Inverse image of `h R Polynomial.X` under `sl2UeaEquiv R h2`. -/
@[simp, grind =]
theorem sl2UeaEquiv_symm_h (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    (sl2UeaEquiv R h2).symm (h R Polynomial.X) =
      ((h2.unit⁻¹ : Rˣ) : R) •
        UniversalEnvelopingAlgebra.ι R (TauCeti.slFinTwoBasis R 2) :=
  liftAlgHom_h R Polynomial.X _ _ _ _

end Sl2Specialization

/-! ### 2. Specialization at `g = 0` (solvable Lie algebra) -/

section ZeroSpecialization

/-- The 3-dimensional solvable non-abelian `R`-Lie algebra with generators `xGen`, `yGen`, `hGen`
and relations `[hGen, yGen] = yGen`, `[hGen, xGen] = -xGen`, `[yGen, xGen] = 0`. -/
@[ext]
structure ZeroLieAlgebra (R : Type*) where
  /-- Coordinate along `xGen`. -/
  xCoeff : R
  /-- Coordinate along `yGen`. -/
  yCoeff : R
  /-- Coordinate along `hGen`. -/
  hCoeff : R

namespace ZeroLieAlgebra

section ModuleStructure

/-- Componentwise scalar multiplication on `ZeroLieAlgebra R`. -/
instance {S R : Type*} [SMul S R] : SMul S (ZeroLieAlgebra R) :=
  ⟨fun s u ↦ ⟨s • u.xCoeff, s • u.yCoeff, s • u.hCoeff⟩⟩

/-- First coordinate of a scalar multiple in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem smul_xCoeff {S R : Type*} [SMul S R] (s : S) (u : ZeroLieAlgebra R) :
    (s • u).xCoeff = s • u.xCoeff := rfl

/-- Second coordinate of a scalar multiple in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem smul_yCoeff {S R : Type*} [SMul S R] (s : S) (u : ZeroLieAlgebra R) :
    (s • u).yCoeff = s • u.yCoeff := rfl

/-- Third coordinate of a scalar multiple in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem smul_hCoeff {S R : Type*} [SMul S R] (s : S) (u : ZeroLieAlgebra R) :
    (s • u).hCoeff = s • u.hCoeff := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero element of `ZeroLieAlgebra R`. -/
instance : Zero (ZeroLieAlgebra R) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `ZeroLieAlgebra R`. -/
instance : Add (ZeroLieAlgebra R) :=
  ⟨fun u v ↦ ⟨u.xCoeff + v.xCoeff, u.yCoeff + v.yCoeff, u.hCoeff + v.hCoeff⟩⟩

/-- Componentwise negation on `ZeroLieAlgebra R`. -/
instance : Neg (ZeroLieAlgebra R) := ⟨fun u ↦ ⟨-u.xCoeff, -u.yCoeff, -u.hCoeff⟩⟩

/-- Componentwise subtraction on `ZeroLieAlgebra R`. -/
instance : Sub (ZeroLieAlgebra R) :=
  ⟨fun u v ↦ ⟨u.xCoeff - v.xCoeff, u.yCoeff - v.yCoeff, u.hCoeff - v.hCoeff⟩⟩

/-- First coordinate of `0` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem zero_xCoeff : (0 : ZeroLieAlgebra R).xCoeff = 0 := rfl

/-- Second coordinate of `0` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem zero_yCoeff : (0 : ZeroLieAlgebra R).yCoeff = 0 := rfl

/-- Third coordinate of `0` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem zero_hCoeff : (0 : ZeroLieAlgebra R).hCoeff = 0 := rfl

/-- First coordinate of a sum in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem add_xCoeff (u v : ZeroLieAlgebra R) :
    (u + v).xCoeff = u.xCoeff + v.xCoeff := rfl

/-- Second coordinate of a sum in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem add_yCoeff (u v : ZeroLieAlgebra R) :
    (u + v).yCoeff = u.yCoeff + v.yCoeff := rfl

/-- Third coordinate of a sum in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem add_hCoeff (u v : ZeroLieAlgebra R) :
    (u + v).hCoeff = u.hCoeff + v.hCoeff := rfl

/-- First coordinate of a negation in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem neg_xCoeff (u : ZeroLieAlgebra R) : (-u).xCoeff = -u.xCoeff := rfl

/-- Second coordinate of a negation in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem neg_yCoeff (u : ZeroLieAlgebra R) : (-u).yCoeff = -u.yCoeff := rfl

/-- Third coordinate of a negation in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem neg_hCoeff (u : ZeroLieAlgebra R) : (-u).hCoeff = -u.hCoeff := rfl

/-- First coordinate of a difference in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem sub_xCoeff (u v : ZeroLieAlgebra R) :
    (u - v).xCoeff = u.xCoeff - v.xCoeff := rfl

/-- Second coordinate of a difference in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem sub_yCoeff (u v : ZeroLieAlgebra R) :
    (u - v).yCoeff = u.yCoeff - v.yCoeff := rfl

/-- Third coordinate of a difference in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem sub_hCoeff (u v : ZeroLieAlgebra R) :
    (u - v).hCoeff = u.hCoeff - v.hCoeff := rfl

/-- Componentwise additive commutative group structure on `ZeroLieAlgebra R`. -/
instance : AddCommGroup (ZeroLieAlgebra R) :=
  Function.Injective.addCommGroup
    (fun u : ZeroLieAlgebra R ↦ (u.xCoeff, u.yCoeff, u.hCoeff))
    (fun u v h0 ↦ by
      cases u; cases v; simp only [Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `ZeroLieAlgebra R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (ZeroLieAlgebra R) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [smul_add]
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- Lie bracket on `ZeroLieAlgebra R` satisfying `[hGen, yGen] = yGen`, `[hGen, xGen] = -xGen`,
and `[yGen, xGen] = 0`. -/
instance : Bracket (ZeroLieAlgebra R) (ZeroLieAlgebra R) where
  bracket u v :=
    ⟨u.xCoeff * v.hCoeff - u.hCoeff * v.xCoeff,
      u.hCoeff * v.yCoeff - u.yCoeff * v.hCoeff, 0⟩

/-- First coordinate of a Lie bracket in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_xCoeff (u v : ZeroLieAlgebra R) :
    ⁅u, v⁆.xCoeff = u.xCoeff * v.hCoeff - u.hCoeff * v.xCoeff := rfl

/-- Second coordinate of a Lie bracket in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_yCoeff (u v : ZeroLieAlgebra R) :
    ⁅u, v⁆.yCoeff = u.hCoeff * v.yCoeff - u.yCoeff * v.hCoeff := rfl

/-- Third coordinate of a Lie bracket in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_hCoeff (u v : ZeroLieAlgebra R) : ⁅u, v⁆.hCoeff = 0 := rfl

/-- Lie ring structure on `ZeroLieAlgebra R`. -/
instance : LieRing (ZeroLieAlgebra R) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `ZeroLieAlgebra R`. -/
instance : LieAlgebra R (ZeroLieAlgebra R) where
  lie_smul _ _ _ := by ext <;> simp <;> ring

variable (R)

/-- Canonical `x`-generator `⟨1, 0, 0⟩` of `ZeroLieAlgebra R`. -/
@[expose] def xGen : ZeroLieAlgebra R := ⟨1, 0, 0⟩

/-- Canonical `y`-generator `⟨0, 1, 0⟩` of `ZeroLieAlgebra R`. -/
@[expose] def yGen : ZeroLieAlgebra R := ⟨0, 1, 0⟩

/-- Canonical `h`-generator `⟨0, 0, 1⟩` of `ZeroLieAlgebra R`. -/
@[expose] def hGen : ZeroLieAlgebra R := ⟨0, 0, 1⟩

/-- Definitional expansion of `xGen R`. -/
theorem xGen_def : xGen R = ⟨1, 0, 0⟩ := rfl

/-- Definitional expansion of `yGen R`. -/
theorem yGen_def : yGen R = ⟨0, 1, 0⟩ := rfl

/-- Definitional expansion of `hGen R`. -/
theorem hGen_def : hGen R = ⟨0, 0, 1⟩ := rfl

/-- Bracket relation `[hGen, yGen] = yGen` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_hGen_yGen : ⁅hGen R, yGen R⁆ = yGen R := by
  ext <;> simp [hGen_def, yGen_def]

/-- Bracket relation `[yGen, hGen] = -yGen` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_yGen_hGen : ⁅yGen R, hGen R⁆ = -yGen R := by
  ext <;> simp [hGen_def, yGen_def]

/-- Bracket relation `[hGen, xGen] = -xGen` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_hGen_xGen : ⁅hGen R, xGen R⁆ = -xGen R := by
  ext <;> simp [hGen_def, xGen_def]

/-- Bracket relation `[xGen, hGen] = xGen` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_xGen_hGen : ⁅xGen R, hGen R⁆ = xGen R := by
  ext <;> simp [hGen_def, xGen_def]

/-- Bracket relation `[yGen, xGen] = 0` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_yGen_xGen : ⁅yGen R, xGen R⁆ = 0 := by
  ext <;> simp [yGen_def, xGen_def]

/-- Bracket relation `[xGen, yGen] = 0` in `ZeroLieAlgebra R`. -/
@[simp, grind =] theorem lie_xGen_yGen : ⁅xGen R, yGen R⁆ = 0 := by
  ext <;> simp [xGen_def, yGen_def]

/-- Coordinate `R`-linear equivalence `ZeroLieAlgebra R ≃ₗ[R] (Fin 3 → R)`. -/
@[expose] def toFunLinearEquiv : ZeroLieAlgebra R ≃ₗ[R] (Fin 3 → R) where
  toFun u := ![u.xCoeff, u.yCoeff, u.hCoeff]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Definitional expansion of `toFunLinearEquiv R`. -/
theorem toFunLinearEquiv_def (u : ZeroLieAlgebra R) :
    toFunLinearEquiv R u = ![u.xCoeff, u.yCoeff, u.hCoeff] := rfl

/-- Application formula for `toFunLinearEquiv R`. -/
@[simp, grind =] theorem toFunLinearEquiv_apply (u : ZeroLieAlgebra R) :
    toFunLinearEquiv R u = ![u.xCoeff, u.yCoeff, u.hCoeff] := rfl

/-- Inverse application formula for `toFunLinearEquiv R`. -/
@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 3 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2⟩ := rfl

/-- Canonical `R`-basis `(xGen, yGen, hGen)` of `ZeroLieAlgebra R`. -/
@[expose] noncomputable def basis : Module.Basis (Fin 3) R (ZeroLieAlgebra R) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R)

/-- Definitional expansion of `basis R`. -/
theorem basis_def : basis R = Module.Basis.ofEquivFun (toFunLinearEquiv R) := rfl

/-- Coordinate representation equivalence of `basis R`. -/
@[simp] theorem basis_equivFun : (basis R).equivFun = toFunLinearEquiv R :=
  Module.Basis.equivFun_ofEquivFun _

/-- First basis vector of `ZeroLieAlgebra R` is `xGen R`. -/
@[simp] theorem basis_zero : basis R 0 = xGen R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [xGen_def]

/-- Second basis vector of `ZeroLieAlgebra R` is `yGen R`. -/
@[simp] theorem basis_one : basis R 1 = yGen R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [yGen_def]

/-- Third basis vector of `ZeroLieAlgebra R` is `hGen R`. -/
@[simp] theorem basis_two : basis R 2 = hGen R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [hGen_def]

/-- `ZeroLieAlgebra R` is a free `R`-module. -/
instance : Module.Free R (ZeroLieAlgebra R) := Module.Free.of_equiv (toFunLinearEquiv R).symm

/-- `ZeroLieAlgebra R` is a finite `R`-module. -/
instance : Module.Finite R (ZeroLieAlgebra R) := Module.Finite.equiv (toFunLinearEquiv R).symm

/-- `ZeroLieAlgebra R` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (ZeroLieAlgebra R) :=
  (toFunLinearEquiv R).symm.injective.nontrivial

variable {R}

/-- Exact coordinate characterization of the first derived ideal of `ZeroLieAlgebra R`:
`u ∈ derivedSeries R (ZeroLieAlgebra R) 1` if and only if `u.hCoeff = 0`. -/
theorem mem_derivedSeries_one_iff (u : ZeroLieAlgebra R) :
    u ∈ LieAlgebra.derivedSeries R (ZeroLieAlgebra R) 1 ↔ u.hCoeff = 0 := by
  constructor
  · intro hu
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction (p := fun w _ ↦ w.hCoeff = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, -, b, -, rfl⟩; exact rfl
    · exact rfl
    · rintro a b _ _ ha hb; simp [ha, hb]
    · rintro r a _ ha; simp [ha]
  · intro hh
    have hu : u = u.xCoeff • ⁅xGen R, hGen R⁆ + u.yCoeff • ⁅hGen R, yGen R⁆ := by
      rw [lie_xGen_hGen, lie_hGen_yGen]
      ext <;> simp [xGen_def, yGen_def, hh]
    rw [hu, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

variable (R)

/-- The second derived ideal of `ZeroLieAlgebra R` vanishes. -/
theorem derivedSeries_two_eq_bot :
    LieAlgebra.derivedSeries R (ZeroLieAlgebra R) 2 = ⊥ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  intro u hu v hv
  have huh := (mem_derivedSeries_one_iff u).mp hu
  have hvh := (mem_derivedSeries_one_iff v).mp hv
  ext <;> simp [huh, hvh]

/-- `ZeroLieAlgebra R` is a solvable Lie algebra (of derived length at most `2`). -/
instance instIsSolvableZeroLieAlgebra : LieAlgebra.IsSolvable (ZeroLieAlgebra R) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_eq_bot R)

/-- Over any nontrivial commutative ring, `ZeroLieAlgebra R` is not Lie abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (ZeroLieAlgebra R) := by
  intro hab
  have h0 : ⁅hGen R, yGen R⁆ = 0 := trivial_lie_zero (ZeroLieAlgebra R) (ZeroLieAlgebra R)
    (hGen R) (yGen R)
  rw [lie_hGen_yGen] at h0
  have hc := congrArg yCoeff h0
  simp only [yGen_def, zero_yCoeff, one_ne_zero] at hc

private def liftLieHom {L : Type*} [LieRing L] [LieAlgebra R L] (x' y' h' : L)
    (hhy : ⁅h', y'⁆ = y') (hhx : ⁅h', x'⁆ = -x') (hyx : ⁅y', x'⁆ = 0) :
    ZeroLieAlgebra R →ₗ⁅R⁆ L where
  toFun u := u.xCoeff • x' + u.yCoeff • y' + u.hCoeff • h'
  map_add' u v := by
    simp only [add_xCoeff, add_yCoeff, add_hCoeff, add_smul]
    abel
  map_smul' r u := by
    simp only [smul_xCoeff, smul_yCoeff, smul_hCoeff, RingHom.id_apply, smul_add, smul_eq_mul,
      mul_smul]
  map_lie' {u v} := by
    have hxy : ⁅x', y'⁆ = 0 := by rw [← lie_skew x' y', hyx, neg_zero]
    have hyh : ⁅y', h'⁆ = -y' := by rw [← lie_skew y' h', hhy]
    have hxh : ⁅x', h'⁆ = x' := by rw [← lie_skew x' h', hhx, neg_neg]
    simp only [lie_xCoeff, lie_yCoeff, lie_hCoeff, zero_smul, add_zero, add_lie, lie_add,
      smul_lie, lie_smul, lie_self, smul_zero, hxy, hyx, hhy, hyh, hhx, hxh, smul_neg,
      sub_smul, mul_smul]
    module

private theorem lieHom_ext {L : Type*} [LieRing L] [LieAlgebra R L]
    {φ ψ : ZeroLieAlgebra R →ₗ⁅R⁆ L}
    (hx : φ (xGen R) = ψ (xGen R)) (hy : φ (yGen R) = ψ (yGen R))
    (hh : φ (hGen R) = ψ (hGen R)) : φ = ψ := by
  ext u
  have hu : u = u.xCoeff • xGen R + u.yCoeff • yGen R + u.hCoeff • hGen R := by
    ext <;> simp [xGen_def, yGen_def, hGen_def]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_add, map_smul, hx, hy, hh]

end LieStructure

end ZeroLieAlgebra

/-- In `SmithAlgebra R 0`, `y` and `x` commute: `y R 0 * x R 0 = x R 0 * y R 0`. -/
theorem y_mul_x_zero (R : Type*) [CommRing R] : y R 0 * x R 0 = x R 0 * y R 0 := by
  rw [y_mul_x, map_zero, add_zero]

/-- In `SmithAlgebra R 0` over a nontrivial ring, `h` and `x` do not commute. -/
theorem h_mul_x_sub_x_mul_h_zero_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    h R 0 * x R 0 - x R 0 * h R 0 ≠ 0 := by
  rw [h_mul_x_sub_x_mul_h]
  exact neg_ne_zero.mpr (x_ne_zero R 0)

/-- In `SmithAlgebra R 0` over a nontrivial ring, `h` and `y` do not commute. -/
theorem h_mul_y_sub_y_mul_h_zero_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    h R 0 * y R 0 - y R 0 * h R 0 ≠ 0 := by
  rw [h_mul_y_sub_y_mul_h]
  exact y_ne_zero R 0

/-- Over any nontrivial commutative ring, `SmithAlgebra R 0` is non-commutative. -/
theorem exists_noncommute_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ a b : SmithAlgebra R 0, a * b ≠ b * a :=
  ⟨h R 0, y R 0, sub_ne_zero.mp (h_mul_y_sub_y_mul_h_zero_ne_zero R)⟩

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def zeroUeaToSmith (R : Type*) [CommRing R] :
    UniversalEnvelopingAlgebra R (ZeroLieAlgebra R) →ₐ[R] SmithAlgebra R 0 :=
  UniversalEnvelopingAlgebra.lift R <|
    ZeroLieAlgebra.liftLieHom R (x R 0) (y R 0) (h R 0)
      (by rw [Ring.lie_def, h_mul_y_sub_y_mul_h])
      (by rw [Ring.lie_def, h_mul_x_sub_x_mul_h])
      (by rw [Ring.lie_def, y_mul_x_zero, sub_self])

private lemma zeroUeaToSmith_ι (R : Type*) [CommRing R] (u : ZeroLieAlgebra R) :
    zeroUeaToSmith R (UniversalEnvelopingAlgebra.ι R u) =
      u.xCoeff • x R 0 + u.yCoeff • y R 0 + u.hCoeff • h R 0 := by
  rw [zeroUeaToSmith, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private lemma isSmithTriple_zero (R : Type*) [CommRing R] :
    IsSmithTriple R 0
      (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.xGen R))
      (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.yGen R))
      (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.hGen R)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Ring.lie_def, ← LieHom.map_lie, ZeroLieAlgebra.lie_hGen_yGen]
  · rw [← Ring.lie_def, ← LieHom.map_lie, ZeroLieAlgebra.lie_hGen_xGen, map_neg]
  · rw [← Ring.lie_def, ← LieHom.map_lie, ZeroLieAlgebra.lie_yGen_xGen, map_zero, map_zero]

private noncomputable def smithZeroToUea (R : Type*) [CommRing R] :
    SmithAlgebra R 0 →ₐ[R] UniversalEnvelopingAlgebra R (ZeroLieAlgebra R) :=
  liftAlgHom R 0
    (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.xGen R))
    (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.yGen R))
    (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.hGen R))
    (isSmithTriple_zero R)

/-- At `g = 0`, `SmithAlgebra R 0` is canonically isomorphic to the universal enveloping algebra of
the 3-dimensional solvable non-abelian Lie algebra `ZeroLieAlgebra R`. -/
noncomputable def zeroUeaEquiv (R : Type*) [CommRing R] :
    UniversalEnvelopingAlgebra R (ZeroLieAlgebra R) ≃ₐ[R] SmithAlgebra R 0 :=
  AlgEquiv.ofAlgHom (zeroUeaToSmith R) (smithZeroToUea R)
    (algHom_ext R 0
      (by
        dsimp only [AlgHom.comp_apply, smithZeroToUea]
        rw [liftAlgHom_x, zeroUeaToSmith_ι]
        simp [ZeroLieAlgebra.xGen_def])
      (by
        dsimp only [AlgHom.comp_apply, smithZeroToUea]
        rw [liftAlgHom_y, zeroUeaToSmith_ι]
        simp [ZeroLieAlgebra.yGen_def])
      (by
        dsimp only [AlgHom.comp_apply, smithZeroToUea]
        rw [liftAlgHom_h, zeroUeaToSmith_ι]
        simp [ZeroLieAlgebra.hGen_def]))
    (UniversalEnvelopingAlgebra.hom_ext R <| ZeroLieAlgebra.lieHom_ext R
      (by
        dsimp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.id_apply,
          AlgHom.comp_apply, smithZeroToUea]
        rw [zeroUeaToSmith_ι]
        simp [ZeroLieAlgebra.xGen_def, liftAlgHom_x])
      (by
        dsimp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.id_apply,
          AlgHom.comp_apply, smithZeroToUea]
        rw [zeroUeaToSmith_ι]
        simp [ZeroLieAlgebra.yGen_def, liftAlgHom_y])
      (by
        dsimp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.id_apply,
          AlgHom.comp_apply, smithZeroToUea]
        rw [zeroUeaToSmith_ι]
        simp [ZeroLieAlgebra.hGen_def, liftAlgHom_h]))

private lemma zeroUeaEquiv_apply_aux (R : Type*) [CommRing R]
    (w : UniversalEnvelopingAlgebra R (ZeroLieAlgebra R)) :
    zeroUeaEquiv R w = zeroUeaToSmith R w :=
  rfl

/-- Evaluation of `zeroUeaEquiv R` on a generator `UniversalEnvelopingAlgebra.ι R u`. -/
@[grind =]
theorem zeroUeaEquiv_ι (R : Type*) [CommRing R] (u : ZeroLieAlgebra R) :
    zeroUeaEquiv R (UniversalEnvelopingAlgebra.ι R u) =
      u.xCoeff • x R 0 + u.yCoeff • y R 0 + u.hCoeff • h R 0 := by
  rw [zeroUeaEquiv_apply_aux, zeroUeaToSmith_ι]

/-- `zeroUeaEquiv R` sends `ι (ZeroLieAlgebra.xGen R)` to `x R 0`. -/
@[grind =]
theorem zeroUeaEquiv_ι_xGen (R : Type*) [CommRing R] :
    zeroUeaEquiv R (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.xGen R)) = x R 0 := by
  rw [zeroUeaEquiv_ι, ZeroLieAlgebra.xGen_def]
  simp

/-- `zeroUeaEquiv R` sends `ι (ZeroLieAlgebra.yGen R)` to `y R 0`. -/
@[grind =]
theorem zeroUeaEquiv_ι_yGen (R : Type*) [CommRing R] :
    zeroUeaEquiv R (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.yGen R)) = y R 0 := by
  rw [zeroUeaEquiv_ι, ZeroLieAlgebra.yGen_def]
  simp

/-- `zeroUeaEquiv R` sends `ι (ZeroLieAlgebra.hGen R)` to `h R 0`. -/
@[grind =]
theorem zeroUeaEquiv_ι_hGen (R : Type*) [CommRing R] :
    zeroUeaEquiv R (UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.hGen R)) = h R 0 := by
  rw [zeroUeaEquiv_ι, ZeroLieAlgebra.hGen_def]
  simp

/-- Simp-normal form of `zeroUeaEquiv_ι_xGen`. -/
@[simp]
theorem zeroUeaEquiv_ι_xGen' (R : Type*) [CommRing R] :
    zeroUeaEquiv R
        (UniversalEnvelopingAlgebra.mkAlgHom R (ZeroLieAlgebra R)
          (TensorAlgebra.ι R (ZeroLieAlgebra.xGen R))) = x R 0 := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using zeroUeaEquiv_ι_xGen R

/-- Simp-normal form of `zeroUeaEquiv_ι_yGen`. -/
@[simp]
theorem zeroUeaEquiv_ι_yGen' (R : Type*) [CommRing R] :
    zeroUeaEquiv R
        (UniversalEnvelopingAlgebra.mkAlgHom R (ZeroLieAlgebra R)
          (TensorAlgebra.ι R (ZeroLieAlgebra.yGen R))) = y R 0 := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using zeroUeaEquiv_ι_yGen R

/-- Simp-normal form of `zeroUeaEquiv_ι_hGen`. -/
@[simp]
theorem zeroUeaEquiv_ι_hGen' (R : Type*) [CommRing R] :
    zeroUeaEquiv R
        (UniversalEnvelopingAlgebra.mkAlgHom R (ZeroLieAlgebra R)
          (TensorAlgebra.ι R (ZeroLieAlgebra.hGen R))) = h R 0 := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using zeroUeaEquiv_ι_hGen R

/-- Inverse image of `x R 0` under `zeroUeaEquiv R`. -/
@[simp, grind =]
theorem zeroUeaEquiv_symm_x (R : Type*) [CommRing R] :
    (zeroUeaEquiv R).symm (x R 0) = UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.xGen R) :=
  liftAlgHom_x R 0 _ _ _ _

/-- Inverse image of `y R 0` under `zeroUeaEquiv R`. -/
@[simp, grind =]
theorem zeroUeaEquiv_symm_y (R : Type*) [CommRing R] :
    (zeroUeaEquiv R).symm (y R 0) = UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.yGen R) :=
  liftAlgHom_y R 0 _ _ _ _

/-- Inverse image of `h R 0` under `zeroUeaEquiv R`. -/
@[simp, grind =]
theorem zeroUeaEquiv_symm_h (R : Type*) [CommRing R] :
    (zeroUeaEquiv R).symm (h R 0) = UniversalEnvelopingAlgebra.ι R (ZeroLieAlgebra.hGen R) :=
  liftAlgHom_h R 0 _ _ _ _

end ZeroSpecialization

section Examples

example :
    Nonempty
      (UniversalEnvelopingAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ≃ₐ[ℚ]
        SmithAlgebra ℚ Polynomial.X) :=
  ⟨sl2UeaEquiv ℚ (by norm_num)⟩

example : ¬ IsLieAbelian (ZeroLieAlgebra ℤ) :=
  ZeroLieAlgebra.not_isLieAbelian ℤ

example : ∃ a b : SmithAlgebra ℤ 0, a * b ≠ b * a :=
  exists_noncommute_zero ℤ

end Examples

end PaperLib.Algebra.SmithAlgebra
