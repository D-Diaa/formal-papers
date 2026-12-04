/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PiecewisePolynomial
public import PaperLib.AlgebraicGeometry.Tropical.ConeComplexStarSubdiv.ConeComplexSubdivision
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Piecewise Polynomial Rings on Cone Complexes, Subdivision Pullbacks, and Degree Grading

This module develops the strict piecewise polynomial cohomology ring `PP*(K)` on a rational cone
complex `K : RationalConeComplex J`, establishes compatibility with face maps via local affine fan
restrictions, identifies `PP*(K_Φ)` with `StrictPiecewisePolynomial Φ` for finite toric fans `Φ`,
and proves injectivity of contravariant pullbacks along subdivisions `ComplexSubdivision K`.

Using scale invariance of character-polynomial evaluation on pointed cones together with
orthant vanishing (`mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero`), we endow both
`StrictPiecewisePolynomial Φ` and `PiecewisePolynomialRing K` (over `[Finite J]`) with their
canonical `ℕ`-gradings by polynomial degree and establish `DirectSum.IsInternal`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Toric.PiecewisePolynomialRing`: ring `PP*(K)` of strict piecewise
  polynomial functions on a rational cone complex `K`.
* `PaperLib.AlgebraicGeometry.Toric.PiecewisePolynomialRing.faceConeFanHom`,
  `PaperLib.AlgebraicGeometry.Toric.PiecewisePolynomialRing.cellRestrict`,
  `PaperLib.AlgebraicGeometry.Toric.PiecewisePolynomialRing.comap`: local affine fan restrictions
  and contravariant complex pullbacks.
* `PaperLib.AlgebraicGeometry.Toric.ofFanRealizationEquiv`,
  `PaperLib.AlgebraicGeometry.Toric.piecewisePolynomialRingOfFanEquiv`: canonical realization
  bijection and ring isomorphism `PP*(K_Φ) ≃+* PP*(Φ)` for finite toric fans.
* `PaperLib.AlgebraicGeometry.Toric.subdivisionComplexHom`,
  `PaperLib.AlgebraicGeometry.Toric.ComplexSubdivision.pullbackRingHom`: canonical complex morphism
  and contravariant pullback along complex subdivisions `S₁ ≤ S₂`.
* `PaperLib.AlgebraicGeometry.Toric.strictPiecewisePolyHomogeneousSubmodule`,
  `PaperLib.AlgebraicGeometry.Toric.strictPiecewisePolyHomogeneousComponent`,
  `PaperLib.AlgebraicGeometry.Toric.piecewisePolyHomogeneousSubmodule`,
  `PaperLib.AlgebraicGeometry.Toric.piecewisePolyHomogeneousComponent`: degree-`d` homogeneous
  submodules and idempotent linear projections on `PP*(Φ)` and `PP*(K)`.

## Main results

* `PaperLib.AlgebraicGeometry.Toric.ComplexSubdivision.toComplexHom_realizationMap_bijective`,
  `PaperLib.AlgebraicGeometry.Toric.subdivisionComplexHom_realizationMap_bijective`,
  `PaperLib.AlgebraicGeometry.Toric.ComplexSubdivision.pullbackRingHom_injective`: realization
  bijections and injective contravariant subdivision pullbacks.
* `PaperLib.AlgebraicGeometry.Toric.mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero`,
  `PaperLib.AlgebraicGeometry.Toric.evalCharacterPoly_homogeneousComponent_eq_of_eq_on_cone`:
  nonnegative orthant vanishing and cone-wise homogeneity extraction.
* `PaperLib.AlgebraicGeometry.Toric.strictPiecewisePoly_isInternal_homogeneousSubmodule`,
  `PaperLib.AlgebraicGeometry.Toric.piecewisePoly_isInternal_homogeneousSubmodule`: internal
  `ℕ`-graded direct-sum decompositions of `PP*(Φ)` and `PP*(K)` (for `[Finite J]`).

## References

* W. Fulton, *Introduction to Toric Varieties* (1993), Annals of Mathematics Studies 131, §§1.2,
  3.3–3.4, ISBN 0-691-00049-2.
* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, varieties, and algorithms - an introduction to
  computational algebraic geometry and commutative algebra*][coxlittleoshea1997] (1997),
  Undergraduate Texts in Mathematics, Ch. 1, §1, ISBN 978-0-387-94680-1.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties* (2011), Graduate Studies in
  Mathematics 124, Ch. 3, §12.4, ISBN 978-0-8218-4819-7.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open AlgebraicGeometry.LogChowDoubleRamif CategoryTheory TauCeti.Toric

universe u v w u' v' w' u'' v''

/-! ### 1. Piecewise polynomial rings on rational cone complexes -/

section ConeComplexPiecewisePolynomial

/-- Ring `PP*(K)` of *strict piecewise polynomial functions* on a rational cone complex `K`:
functions `K.realization → ℝ` agreeing on each cell chart `K.cone j` with the evaluation of an
integer polynomial in the dual characters `K.lattice j →+ ℤ`. -/
structure PiecewisePolynomialRing {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) where
  /-- Pointwise real values on the geometric realization `|K|`. -/
  toFun : K.realization → ℝ
  /-- On every cell cone `K.cone j`, `toFun` agrees with some integer character polynomial. -/
  exists_poly : ∀ j : J, ∃ P : MvPolynomial (K.lattice j →+ ℤ) ℤ,
    ∀ (x : K.realSpace j) (hx : x ∈ K.cone j),
      toFun (K.realizationChart j ⟨x, hx⟩) = evalCharacterPoly (K.isIntegral j) P x

namespace PiecewisePolynomialRing

section RingAPI

variable {J : Type u} [Category.{v} J] {K : RationalConeComplex.{u, v, w} J}

/-- `FunLike` coercion of a piecewise polynomial function to `K.realization → ℝ`. -/
instance instFunLike : FunLike (PiecewisePolynomialRing K) K.realization ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The underlying function `f.toFun` agrees with the `FunLike` coercion `⇑f`. -/
@[simp] theorem toFun_eq_coe (f : PiecewisePolynomialRing K) : f.toFun = ⇑f := (rfl)

/-- Coercion of a `PiecewisePolynomialRing` constructor equals its underlying function. -/
@[simp] theorem coe_mk (f : K.realization → ℝ)
    (hf : ∀ j : J, ∃ P : MvPolynomial (K.lattice j →+ ℤ) ℤ,
      ∀ (x : K.realSpace j) (hx : x ∈ K.cone j),
        f (K.realizationChart j ⟨x, hx⟩) = evalCharacterPoly (K.isIntegral j) P x) :
    ⇑(⟨f, hf⟩ : PiecewisePolynomialRing K) = f := (rfl)

/-- Extensionality for strict piecewise polynomial functions on a rational cone complex. -/
@[ext] theorem ext {f g : PiecewisePolynomialRing K} (h : ∀ p : K.realization, f p = g p) :
    f = g := DFunLike.ext f g h

/-- Zero piecewise polynomial function on `K`. -/
instance instZero : Zero (PiecewisePolynomialRing K) :=
  ⟨⟨0, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩⟩

/-- Constant one piecewise polynomial function on `K`. -/
instance instOne : One (PiecewisePolynomialRing K) :=
  ⟨⟨1, fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩⟩⟩

/-- Pointwise addition of piecewise polynomial functions on `K`. -/
instance instAdd : Add (PiecewisePolynomialRing K) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; obtain ⟨Q, hQ⟩ := g.exists_poly j
    exact ⟨P + Q, fun x hx ↦ by simp [← hP x hx, ← hQ x hx]⟩⟩⟩

/-- Pointwise multiplication of piecewise polynomial functions on `K`. -/
instance instMul : Mul (PiecewisePolynomialRing K) :=
  ⟨fun f g ↦ ⟨⇑f * ⇑g, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; obtain ⟨Q, hQ⟩ := g.exists_poly j
    exact ⟨P * Q, fun x hx ↦ by simp [← hP x hx, ← hQ x hx]⟩⟩⟩

/-- Pointwise negation of piecewise polynomial functions on `K`. -/
instance instNeg : Neg (PiecewisePolynomialRing K) :=
  ⟨fun f ↦ ⟨-⇑f, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; exact ⟨-P, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

/-- Pointwise subtraction of piecewise polynomial functions on `K`. -/
instance instSub : Sub (PiecewisePolynomialRing K) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; obtain ⟨Q, hQ⟩ := g.exists_poly j
    exact ⟨P - Q, fun x hx ↦ by simp [← hP x hx, ← hQ x hx]⟩⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `PiecewisePolynomialRing K`. -/
instance instSMulNat : SMul ℕ (PiecewisePolynomialRing K) :=
  ⟨fun n f ↦ ⟨n • ⇑f, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; exact ⟨n • P, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `PiecewisePolynomialRing K`. -/
instance instSMulInt : SMul ℤ (PiecewisePolynomialRing K) :=
  ⟨fun z f ↦ ⟨z • ⇑f, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; exact ⟨z • P, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

/-- Pointwise natural power on `PiecewisePolynomialRing K`. -/
instance instPowNat : Pow (PiecewisePolynomialRing K) ℕ :=
  ⟨fun f n ↦ ⟨⇑f ^ n, fun j ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly j; exact ⟨P ^ n, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

/-- Natural number cast to constant piecewise polynomial functions on `K`. -/
instance instNatCast : NatCast (PiecewisePolynomialRing K) :=
  ⟨fun n ↦ ⟨fun _ ↦ (n : ℝ), fun _ ↦
    ⟨(n : MvPolynomial (K.lattice _ →+ ℤ) ℤ), fun _ _ ↦ by simp⟩⟩⟩

/-- Integer cast to constant piecewise polynomial functions on `K`. -/
instance instIntCast : IntCast (PiecewisePolynomialRing K) :=
  ⟨fun z ↦ ⟨fun _ ↦ (z : ℝ), fun _ ↦
    ⟨(z : MvPolynomial (K.lattice _ →+ ℤ) ℤ), fun _ _ ↦ by simp⟩⟩⟩

/-- Pointwise evaluation of `0 : PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem zero_apply (p : K.realization) :
    (0 : PiecewisePolynomialRing K) p = 0 := (rfl)

/-- Pointwise evaluation of `1 : PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem one_apply (p : K.realization) :
    (1 : PiecewisePolynomialRing K) p = 1 := (rfl)

/-- Pointwise evaluation of addition in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem add_apply (f g : PiecewisePolynomialRing K) (p : K.realization) :
    (f + g) p = f p + g p := (rfl)

/-- Pointwise evaluation of multiplication in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem mul_apply (f g : PiecewisePolynomialRing K) (p : K.realization) :
    (f * g) p = f p * g p := (rfl)

/-- Pointwise evaluation of negation in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem neg_apply (f : PiecewisePolynomialRing K) (p : K.realization) :
    (-f) p = -f p := (rfl)

/-- Pointwise evaluation of subtraction in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem sub_apply (f g : PiecewisePolynomialRing K) (p : K.realization) :
    (f - g) p = f p - g p := (rfl)

/-- Pointwise evaluation of `ℕ`-scalar multiplication in `PiecewisePolynomialRing K`. -/
@[grind =] theorem nsmul_apply (n : ℕ) (f : PiecewisePolynomialRing K) (p : K.realization) :
    (n • f) p = n • f p := (rfl)

/-- Pointwise evaluation of `ℤ`-scalar multiplication in `PiecewisePolynomialRing K`. -/
@[grind =] theorem zsmul_apply (z : ℤ) (f : PiecewisePolynomialRing K) (p : K.realization) :
    (z • f) p = z • f p := (rfl)

/-- Pointwise evaluation of natural powers in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem pow_apply (f : PiecewisePolynomialRing K) (n : ℕ) (p : K.realization) :
    (f ^ n) p = f p ^ n := (rfl)

/-- Pointwise evaluation of natural casts in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem natCast_apply (n : ℕ) (p : K.realization) :
    (n : PiecewisePolynomialRing K) p = (n : ℝ) := (rfl)

/-- Pointwise evaluation of integer casts in `PiecewisePolynomialRing K`. -/
@[simp, grind =] theorem intCast_apply (z : ℤ) (p : K.realization) :
    (z : PiecewisePolynomialRing K) p = (z : ℝ) := (rfl)

/-- `PiecewisePolynomialRing K` is a commutative ring under pointwise operations on `|K|`. -/
instance instCommRing : CommRing (PiecewisePolynomialRing K) :=
  DFunLike.coe_injective.commRing _
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Pointwise evaluation of a finite sum in `PiecewisePolynomialRing K`. -/
@[grind =] theorem sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → PiecewisePolynomialRing K) (p : K.realization) :
    (∑ a ∈ s, F a) p = ∑ a ∈ s, F a p :=
  map_sum ({ toFun := fun f : PiecewisePolynomialRing K ↦ f p
             map_zero' := rfl
             map_add' := fun _ _ ↦ rfl } : PiecewisePolynomialRing K →+ ℝ) F s

/-- Every piecewise polynomial `f : PiecewisePolynomialRing K` is invariant along face maps
`K.faceRealMap φ`. -/
theorem apply_faceRealMap (f : PiecewisePolynomialRing K) {j k : J} (φ : j ⟶ k)
    {x : K.realSpace j} (hx : x ∈ K.cone j) :
    f (K.realizationChart k ⟨K.faceRealMap φ x, K.faceRealMap_mem_cone φ hx⟩) =
      f (K.realizationChart j ⟨x, hx⟩) :=
  congrArg f (K.realizationChart_face φ ⟨x, hx⟩)

end RingAPI

section CellRestrictAndComap

variable {J : Type u} [Category.{v} J] (K : RationalConeComplex.{u, v, w} J)

/-- Canonical `FanHom` between the affine fans of cells `j` and `k` induced by `φ : j ⟶ k`. -/
def faceConeFanHom {j k : J} (φ : j ⟶ k) :
    FanHom (Fan.ofCone (K.isIntegral j) (K.isToricCone j))
      (Fan.ofCone (K.isIntegral k) (K.isToricCone k)) where
  latticeMap := K.faceLatMap φ
  realMap := K.faceRealMap φ
  map_lattice := K.face_comm φ
  map_cone {σ} hσ := by
    rw [Fan.mem_ofCone_cones] at hσ
    refine ⟨K.cone k, (Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl _), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (K.face_isFaceOf φ).le ⟨x, hσ.le hx, rfl⟩

/-- Restriction of `f : PiecewisePolynomialRing K` to the single-cone affine fan of `j : J`. -/
noncomputable def cellRestrict (j : J) :
    PiecewisePolynomialRing K →+*
      Fan.StrictPiecewisePolynomial (Fan.ofCone (K.isIntegral j) (K.isToricCone j)) where
  toFun f :=
    { toFun := fun x ↦
        f (K.realizationChart j
          ⟨x.1, (Fan.support_ofCone (K.isIntegral j) (K.isToricCone j)) ▸ x.2⟩)
      exists_poly := fun _ _ ↦ by
        obtain ⟨P, hP⟩ := f.exists_poly j
        exact ⟨P, fun x hx ↦ hP x _⟩ }
  map_one' := Fan.StrictPiecewisePolynomial.ext fun _ ↦ (rfl)
  map_mul' _ _ := Fan.StrictPiecewisePolynomial.ext fun _ ↦ (rfl)
  map_zero' := Fan.StrictPiecewisePolynomial.ext fun _ ↦ (rfl)
  map_add' _ _ := Fan.StrictPiecewisePolynomial.ext fun _ ↦ (rfl)

/-- Pointwise evaluation of cell restriction `cellRestrict K j f`. -/
@[simp, grind =] theorem cellRestrict_apply (j : J) (f : PiecewisePolynomialRing K)
    (x : (Fan.ofCone (K.isIntegral j) (K.isToricCone j)).support) :
    cellRestrict K j f x =
      f (K.realizationChart j
        ⟨x.1, (Fan.support_ofCone (K.isIntegral j) (K.isToricCone j)) ▸ x.2⟩) := (rfl)

/-- Cell restriction commutes contravariantly with face-map pullback. -/
@[simp] theorem comap_faceConeFanHom_cellRestrict {j k : J} (φ : j ⟶ k)
    (f : PiecewisePolynomialRing K) :
    Fan.StrictPiecewisePolynomial.comap (faceConeFanHom K φ) (cellRestrict K k f) =
      cellRestrict K j f := by
  ext x
  rw [Fan.StrictPiecewisePolynomial.comap_apply, cellRestrict_apply, cellRestrict_apply]
  exact f.apply_faceRealMap φ _

variable {K}

/-- Contravariant pullback ring homomorphism on `PiecewisePolynomialRing` along a morphism
`Φ : RationalConeComplexHom K₁ K₂`. -/
noncomputable def comap {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    {K₁ : RationalConeComplex.{u, v, w} J₁} {K₂ : RationalConeComplex.{u', v', w'} J₂}
    (Φ : RationalConeComplexHom K₁ K₂) :
    PiecewisePolynomialRing K₂ →+* PiecewisePolynomialRing K₁ where
  toFun g :=
    { toFun := fun p ↦ g (Φ.realizationMap p)
      exists_poly := fun j ↦ by
        obtain ⟨P, hP⟩ := g.exists_poly (Φ.toFunctor.obj j)
        have hP' : ∀ (y : K₂.realSpace (Φ.toFunctor.obj j))
            (hy : y ∈ K₂.cone (Φ.toFunctor.obj j)),
            g (K₂.realizationChart (Φ.toFunctor.obj j) ⟨y, hy⟩) =
              evalCharacterPoly (K₂.isIntegral _) P y := fun y hy ↦ hP y hy
        refine ⟨MvPolynomial.rename (fun m ↦ m.comp (Φ.latMap j)) P, fun x hx ↦ ?_⟩
        rw [Φ.realizationMap_chart j ⟨x, hx⟩, hP' _ (Φ.map_cone j hx)]
        symm; exact evalCharacterPoly_rename_comp (K₁.isIntegral j)
          (K₂.isIntegral _) (Φ.latMap j) (Φ.realMap j) (Φ.map_lattice j) P x }
  map_one' := ext fun _ ↦ (rfl)
  map_mul' _ _ := ext fun _ ↦ (rfl)
  map_zero' := ext fun _ ↦ (rfl)
  map_add' _ _ := ext fun _ ↦ (rfl)

/-- Pointwise evaluation of complex pullback `comap Φ g`. -/
@[simp, grind =] theorem comap_apply {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'}
    [Category.{v'} J₂]
    {K₁ : RationalConeComplex.{u, v, w} J₁} {K₂ : RationalConeComplex.{u', v', w'} J₂}
    (Φ : RationalConeComplexHom K₁ K₂) (g : PiecewisePolynomialRing K₂) (p : K₁.realization) :
    comap Φ g p = g (Φ.realizationMap p) := (rfl)

/-- Pullback along the identity cone-complex morphism is the identity ring homomorphism. -/
@[simp] theorem comap_id {J₁ : Type u} [Category.{v} J₁] (K₁ : RationalConeComplex.{u, v, w} J₁) :
    comap (RationalConeComplexHom.id K₁) = RingHom.id (PiecewisePolynomialRing K₁) := by
  ext g p; simp [RationalConeComplexHom.realizationMap_id]

/-- Pullback on `PiecewisePolynomialRing` is contravariantly functorial under composition. -/
@[simp] theorem comap_comp {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    {J₃ : Type u''} [Category.{v''} J₃] {K₁ : RationalConeComplex.{u, v, w} J₁}
    {K₂ : RationalConeComplex.{u', v', w'} J₂} {K₃ : RationalConeComplex.{u'', v'', w'} J₃}
    (Ψ : RationalConeComplexHom K₂ K₃) (Φ : RationalConeComplexHom K₁ K₂) :
    comap (Ψ.comp Φ) = (comap Φ).comp (comap Ψ) := by
  ext g p; simp [RationalConeComplexHom.realizationMap_comp]

/-- Pullback `comap Φ` is injective whenever `Φ.realizationMap` is surjective. -/
theorem comap_injective_of_surjective {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'}
    [Category.{v'} J₂] {K₁ : RationalConeComplex.{u, v, w} J₁}
    {K₂ : RationalConeComplex.{u', v', w'} J₂} (Φ : RationalConeComplexHom K₁ K₂)
    (hsurj : Function.Surjective Φ.realizationMap) :
    Function.Injective (comap Φ) := by
  intro g₁ g₂ h; ext p; obtain ⟨q, rfl⟩ := hsurj p; exact DFunLike.congr_fun h q

end CellRestrictAndComap

end PiecewisePolynomialRing

section OfFanEquiv

variable {N V : Type w} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Canonical bijection between `|(RationalConeComplex.ofFan Φ)|` and `Φ.support`. -/
noncomputable def ofFanRealizationEquiv (Φ : Fan i) :
    (RationalConeComplex.ofFan Φ).realization ≃ Φ.support where
  toFun := Quotient.lift (fun p ↦ ⟨p.2.1, Φ.subset_support p.1.2 p.2.2⟩) (by
    intro p q h
    induction h with
    | rel a b f =>
      rcases f with ⟨f, hf⟩
      change (a.2.1 : V) = (b.2.1 : V) at hf
      exact Subtype.ext hf
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  invFun x :=
    let hmem := Φ.mem_support.1 x.2
    (RationalConeComplex.ofFan Φ).realizationChart ⟨hmem.choose, hmem.choose_spec.1⟩
      ⟨x.1, hmem.choose_spec.2⟩
  left_inv p := by
    obtain ⟨σ, x, rfl⟩ := (RationalConeComplex.ofFan Φ).exists_realizationChart_eq p
    -- Step 1: pick the chosen covering cone `τ` and compare both charts via `σ ⊓ τ`.
    set hmem := Φ.mem_support.1 (Φ.subset_support σ.2 x.2)
    let τ : Φ.cones := ⟨hmem.choose, hmem.choose_spec.1⟩
    let υ : Φ.cones := σ ⊓ τ
    have hυσ : υ ⟶ σ := CategoryTheory.homOfLE (Subtype.coe_le_coe.1 inf_le_left)
    have hυτ : υ ⟶ τ := CategoryTheory.homOfLE (Subtype.coe_le_coe.1 inf_le_right)
    have hxυ : x.1 ∈ (RationalConeComplex.ofFan Φ).cone υ := ⟨x.2, hmem.choose_spec.2⟩
    -- Step 2: glue `τ` and `σ` through their common face `υ`.
    change (RationalConeComplex.ofFan Φ).realizationChart τ ⟨x.1, hmem.choose_spec.2⟩ =
      (RationalConeComplex.ofFan Φ).realizationChart σ x
    calc
      (RationalConeComplex.ofFan Φ).realizationChart τ ⟨x.1, hmem.choose_spec.2⟩
          = (RationalConeComplex.ofFan Φ).realizationChart υ ⟨x.1, hxυ⟩ :=
            (RationalConeComplex.ofFan Φ).realizationChart_face hυτ ⟨x.1, hxυ⟩
      _ = (RationalConeComplex.ofFan Φ).realizationChart σ x :=
            ((RationalConeComplex.ofFan Φ).realizationChart_face hυσ ⟨x.1, hxυ⟩).symm
  right_inv _ := rfl

/-- Evaluating `ofFanRealizationEquiv Φ` on a cell chart returns the ambient vector in
`Φ.support`. -/
@[simp] theorem ofFanRealizationEquiv_chart (Φ : Fan i) (σ : Φ.cones)
    (x : (σ.1 : Set V)) :
    ofFanRealizationEquiv Φ ((RationalConeComplex.ofFan Φ).realizationChart σ x) =
      ⟨x.1, Φ.subset_support σ.2 x.2⟩ := by
  rw [ofFanRealizationEquiv]; rfl

/-- Evaluating `(ofFanRealizationEquiv Φ).symm` on an ambient point recovers the cell chart. -/
theorem ofFanRealizationEquiv_symm_chart (Φ : Fan i) (σ : Φ.cones)
    (x : V) (hx : x ∈ σ.1) :
    (ofFanRealizationEquiv Φ).symm ⟨x, Φ.subset_support σ.2 hx⟩ =
      (RationalConeComplex.ofFan Φ).realizationChart σ ⟨x, hx⟩ := by
  apply (ofFanRealizationEquiv Φ).injective
  rw [Equiv.apply_symm_apply]
  exact (ofFanRealizationEquiv_chart Φ σ ⟨x, hx⟩).symm

/-- Canonical ring isomorphism `PiecewisePolynomialRing (RationalConeComplex.ofFan Φ) ≃+*
StrictPiecewisePolynomial Φ`. -/
noncomputable def piecewisePolynomialRingOfFanEquiv (Φ : Fan i) :
    PiecewisePolynomialRing (RationalConeComplex.ofFan Φ) ≃+*
      Fan.StrictPiecewisePolynomial Φ where
  toFun f :=
    { toFun := fun x ↦ f ((ofFanRealizationEquiv Φ).symm x)
      exists_poly := fun σ hσ ↦ by
        obtain ⟨P, hP⟩ := f.exists_poly ⟨σ, hσ⟩
        refine ⟨P, fun x hx ↦ ?_⟩
        rw [ofFanRealizationEquiv_symm_chart Φ ⟨σ, hσ⟩ x hx]; exact hP x hx }
  invFun g :=
    { toFun := fun p ↦ g (ofFanRealizationEquiv Φ p)
      exists_poly := fun σ ↦ by
        obtain ⟨P, hP⟩ := g.exists_poly σ.1 σ.2
        have hP' : ∀ (y : V) (hy : y ∈ σ.1),
            g ⟨y, Φ.subset_support σ.2 hy⟩ = evalCharacterPoly Φ.lattice P y :=
          fun y hy ↦ hP y hy
        exact ⟨P, fun (x : V) (hx : x ∈ σ.1) ↦ by
          have hchart : ofFanRealizationEquiv Φ
              ((RationalConeComplex.ofFan Φ).realizationChart σ ⟨x, hx⟩) =
              ⟨x, Φ.subset_support σ.2 hx⟩ :=
            ofFanRealizationEquiv_chart Φ σ ⟨x, hx⟩
          rw [hchart]; exact hP' x hx⟩ }
  left_inv f := PiecewisePolynomialRing.ext fun p ↦ by simp
  right_inv g := Fan.StrictPiecewisePolynomial.ext fun x ↦ by simp
  map_mul' _ _ := Fan.StrictPiecewisePolynomial.ext fun _ ↦ rfl
  map_add' _ _ := Fan.StrictPiecewisePolynomial.ext fun _ ↦ rfl

/-- Pointwise evaluation of `piecewisePolynomialRingOfFanEquiv Φ`. -/
@[simp] theorem piecewisePolynomialRingOfFanEquiv_apply (Φ : Fan i)
    (f : PiecewisePolynomialRing (RationalConeComplex.ofFan Φ)) (x : Φ.support) :
    piecewisePolynomialRingOfFanEquiv Φ f x = f ((ofFanRealizationEquiv Φ).symm x) := (rfl)

/-- Pointwise evaluation of `(piecewisePolynomialRingOfFanEquiv Φ).symm`. -/
@[simp] theorem piecewisePolynomialRingOfFanEquiv_symm_apply (Φ : Fan i)
    (g : Fan.StrictPiecewisePolynomial Φ) (p : (RationalConeComplex.ofFan Φ).realization) :
    (piecewisePolynomialRingOfFanEquiv Φ).symm g p = g (ofFanRealizationEquiv Φ p) := (rfl)

end OfFanEquiv

section ComplexSubdivisionPullback

variable {J : Type u} [Category.{v} J] {K : RationalConeComplex.{u, v, w} J}

private lemma realizationChart_eq_of_mem_same_obj (S : ComplexSubdivision K)
    {j : J} {τ₁ τ₂ : (S.cellFan j).cones} {x : K.realSpace j}
    (hx₁ : x ∈ τ₁.1) (hx₂ : x ∈ τ₂.1) :
    S.toRationalConeComplex.realizationChart ⟨j, τ₁⟩ ⟨x, hx₁⟩ =
      S.toRationalConeComplex.realizationChart ⟨j, τ₂⟩ ⟨x, hx₂⟩ := by
  let υ : (S.cellFan j).cones := τ₁ ⊓ τ₂
  let φ₁ : (⟨j, υ⟩ : ComplexSubdivisionCell S) ⟶ ⟨j, τ₁⟩ :=
    ⟨𝟙 j, by rw [K.faceRealMap_id, PointedCone.map_id]; exact inf_le_left⟩
  let φ₂ : (⟨j, υ⟩ : ComplexSubdivisionCell S) ⟶ ⟨j, τ₂⟩ :=
    ⟨𝟙 j, by rw [K.faceRealMap_id, PointedCone.map_id]; exact inf_le_right⟩
  have hmem : x ∈ S.toRationalConeComplex.cone ⟨j, υ⟩ := ⟨hx₁, hx₂⟩
  have h1 := S.toRationalConeComplex.realizationChart_face φ₁ ⟨x, hmem⟩
  have h2 := S.toRationalConeComplex.realizationChart_face φ₂ ⟨x, hmem⟩
  have heq : S.toRationalConeComplex.faceRealMap φ₁ x = x := K.faceRealMap_id_apply j x
  have heq₂ : S.toRationalConeComplex.faceRealMap φ₂ x = x := K.faceRealMap_id_apply j x
  calc
    S.toRationalConeComplex.realizationChart ⟨j, τ₁⟩ ⟨x, hx₁⟩
        = S.toRationalConeComplex.realizationChart ⟨j, υ⟩ ⟨x, hmem⟩ := by
          rw [← h1]; congr 1; exact Subtype.ext heq.symm
    _ = S.toRationalConeComplex.realizationChart ⟨j, τ₂⟩ ⟨x, hx₂⟩ := by
          rw [← h2]; congr 1; exact Subtype.ext heq₂

private noncomputable def complexSubdivisionRealizationInv (S : ComplexSubdivision K) :
    K.realization → S.toRationalConeComplex.realization :=
  Quotient.lift
    (fun p : Σ j : J, (K.cone j : Set (K.realSpace j)) ↦
      have hxsup : p.2.1 ∈ (S.cellFan p.1).support := by
        have hsupp := (S.isSubdivision_cell p.1).support_eq
        rw [Fan.support_ofCone] at hsupp; rw [hsupp]; exact p.2.2
      have hmem := (S.cellFan p.1).mem_support.1 hxsup
      S.toRationalConeComplex.realizationChart ⟨p.1, ⟨hmem.choose, hmem.choose_spec.1⟩⟩
        ⟨p.2.1, hmem.choose_spec.2⟩)
    (fun _ _ h ↦ by
      induction h with
      | rel a b rel =>
        rcases rel with ⟨f, hf⟩; obtain ⟨j, x, hx⟩ := a; obtain ⟨k, y, hy⟩ := b
        dsimp only at f hf x hx y hy ⊢
        -- Step 1: locate covering subcones `τj` and `τk` in cells `j` and `k`.
        have hxsup : x ∈ (S.cellFan j).support := by
          have hs := (S.isSubdivision_cell j).support_eq
          rw [Fan.support_ofCone] at hs; rw [hs]; exact hx
        have hysup : y ∈ (S.cellFan k).support := by
          have hs := (S.isSubdivision_cell k).support_eq
          rw [Fan.support_ofCone] at hs; rw [hs]; exact hy
        set hj := (S.cellFan j).mem_support.1 hxsup
        set hk := (S.cellFan k).mem_support.1 hysup
        let τj : (S.cellFan j).cones := ⟨hj.choose, hj.choose_spec.1⟩
        let τk : (S.cellFan k).cones := ⟨hk.choose, hk.choose_spec.1⟩
        -- Step 2: push `τj` forward along `f` and compare with `τk` in cell `k`.
        let τj' : (S.cellFan k).cones :=
          ⟨PointedCone.map (K.faceRealMap f) τj.1, S.map_mem f τj.2⟩
        let φ : (⟨j, τj⟩ : ComplexSubdivisionCell S) ⟶ ⟨k, τj'⟩ := ⟨f, le_rfl⟩
        have hyτ : y ∈ τj'.1 := ⟨x, hj.choose_spec.2, hf⟩
        have hstep := S.toRationalConeComplex.realizationChart_face φ ⟨x, hj.choose_spec.2⟩
        have hstep' : S.toRationalConeComplex.realizationChart ⟨k, τj'⟩ ⟨y, hyτ⟩ =
            S.toRationalConeComplex.realizationChart ⟨j, τj⟩ ⟨x, hj.choose_spec.2⟩ := by
          rw [← hstep]; congr 1; exact Subtype.ext hf.symm
        exact hstep'.symm.trans (realizationChart_eq_of_mem_same_obj S hyτ hk.choose_spec.2)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

/-- `S.toComplexHom.realizationMap` is a bijection for every complex subdivision `S`. -/
theorem ComplexSubdivision.toComplexHom_realizationMap_bijective (S : ComplexSubdivision K) :
    Function.Bijective S.toComplexHom.realizationMap := by
  refine Function.bijective_iff_has_inverse.2 ⟨complexSubdivisionRealizationInv S, ?_, ?_⟩
  · intro p; obtain ⟨c, x, rfl⟩ := S.toRationalConeComplex.exists_realizationChart_eq p
    rw [S.toComplexHom.realizationMap_chart]
    exact realizationChart_eq_of_mem_same_obj S _ x.2
  · intro q; obtain ⟨j, x, rfl⟩ := K.exists_realizationChart_eq q
    rw [RationalConeComplex.realizationChart_def]
    change S.toComplexHom.realizationMap (S.toRationalConeComplex.realizationChart _ _) =
      Quotient.mk K.gluingSetoid ⟨j, x⟩
    rw [S.toComplexHom.realizationMap_chart, RationalConeComplex.realizationChart_def]; rfl

private lemma cone_le_of_isSubdivision_ofCone {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} {C : PointedCone ℝ V'} {hL : IsIntegralLattice i'}
    {hC : IsToricCone i' C} {Φ : Fan i'} (hsub : Φ.IsSubdivision (Fan.ofCone hL hC))
    {σ : PointedCone ℝ V'} (hσ : σ ∈ Φ.cones) : σ ≤ C := by
  obtain ⟨τ, hτ, hστ⟩ := hsub.exists_cone_le hσ
  rw [Fan.mem_ofCone_cones] at hτ; exact hστ.trans hτ.le

/-- Canonical `RationalConeComplexHom` from a finer complex subdivision `S₂` to a coarser one `S₁`
(`S₁ ≤ S₂`). -/
noncomputable def subdivisionComplexHom {S₁ S₂ : ComplexSubdivision K} (h : S₁ ≤ S₂) :
    RationalConeComplexHom S₂.toRationalConeComplex S₁.toRationalConeComplex where
  toFunctor :=
    { obj := fun c ↦
        ⟨c.obj, ⟨(h c.obj).toFanHom.leastCone c.subcone.2,
          (h c.obj).toFanHom.leastCone_mem c.subcone.2⟩⟩
      map := fun {c₁ c₂} φ ↦
        ⟨φ.hom, by
          -- Step 1: intersect the enclosing cone `τ₂` in `S₁(c₂.obj)` with the face image `F`.
          let F : PointedCone ℝ (K.realSpace c₂.obj) :=
            PointedCone.map (K.faceRealMap φ.hom) (K.cone c₁.obj)
          let τ₂ : PointedCone ℝ (K.realSpace c₂.obj) :=
            (h c₂.obj).toFanHom.leastCone c₂.subcone.2
          have hτ₂_mem := (h c₂.obj).toFanHom.leastCone_mem c₂.subcone.2
          have hinf_mem := (S₁.cellFan c₂.obj).mem_of_isFaceOf hτ₂_mem
            ((K.face_isFaceOf φ.hom).inf_of_le
              (cone_le_of_isSubdivision_ofCone (S₁.isSubdivision_cell c₂.obj) hτ₂_mem))
          -- Step 2: pull the intersection face back along `φ.hom` to `S₁(c₁.obj)`.
          obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := S₁.pullback_face φ.hom hinf_mem inf_le_right
          have hc₁_le_τ₁ : c₁.subcone.1 ≤ τ₁ := by
            intro x hx
            have hxF : K.faceRealMap φ.hom x ∈ F :=
              ⟨x, cone_le_of_isSubdivision_ofCone (S₂.isSubdivision_cell c₁.obj) c₁.subcone.2 hx,
                rfl⟩
            have hxτ₂ : K.faceRealMap φ.hom x ∈ τ₂ :=
              (h c₂.obj).le_leastCone c₂.subcone.2 (φ.cone_le ⟨x, hx, rfl⟩)
            have hx_inf : K.faceRealMap φ.hom x ∈ τ₂ ⊓ F := ⟨hxτ₂, hxF⟩
            rw [← hτ₁_eq] at hx_inf
            obtain ⟨y, hy, hyx⟩ := hx_inf
            exact (K.faceRealMap_injective φ.hom hyx) ▸ hy
          -- Step 3: conclude by minimality of `leastCone` and monotonicity of `PointedCone.map`.
          have hleast_le : (h c₁.obj).toFanHom.leastCone c₁.subcone.2 ≤ τ₁ := by
            refine (h c₁.obj).toFanHom.leastCone_le c₁.subcone.2 hτ₁_mem ?_
            rw [(h c₁.obj).toFanHom_realMap, PointedCone.map_id]; exact hc₁_le_τ₁
          exact (show PointedCone.map (K.faceRealMap φ.hom) _ ≤
              PointedCone.map (K.faceRealMap φ.hom) τ₁ from
            Submodule.map_mono hleast_le).trans (hτ₁_eq ▸ inf_le_left)⟩
      map_id := fun c ↦ by cases c; rfl
      map_comp := fun _ _ ↦ rfl }
  latMap c := AddMonoidHom.id (K.lattice c.obj)
  realMap _ := LinearMap.id
  map_lattice _ _ := rfl
  map_cone c _ hv := (h c.obj).le_leastCone c.subcone.2 hv
  comm_face_lat _ _ := rfl
  comm_face_real _ _ := rfl

/-- `subdivisionComplexHom h` commutes with the canonical realization projections to `|K|`. -/
@[simp] theorem toComplexHom_realizationMap_subdivisionComplexHom {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) (p : S₂.toRationalConeComplex.realization) :
    S₁.toComplexHom.realizationMap ((subdivisionComplexHom h).realizationMap p) =
      S₂.toComplexHom.realizationMap p := by
  obtain ⟨c, x, rfl⟩ := S₂.toRationalConeComplex.exists_realizationChart_eq p
  rw [(subdivisionComplexHom h).realizationMap_chart, S₁.toComplexHom.realizationMap_chart,
    S₂.toComplexHom.realizationMap_chart]; rfl

/-- For `S₁ ≤ S₂`, `(subdivisionComplexHom h).realizationMap` is a bijection. -/
theorem subdivisionComplexHom_realizationMap_bijective {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) : Function.Bijective (subdivisionComplexHom h).realizationMap := by
  have hcomp : S₁.toComplexHom.realizationMap ∘ (subdivisionComplexHom h).realizationMap =
      S₂.toComplexHom.realizationMap := funext (toComplexHom_realizationMap_subdivisionComplexHom h)
  constructor
  · have hinj : Function.Injective (S₁.toComplexHom.realizationMap ∘
        (subdivisionComplexHom h).realizationMap) := by
      rw [hcomp]; exact (ComplexSubdivision.toComplexHom_realizationMap_bijective S₂).1
    exact hinj.of_comp
  · intro q
    obtain ⟨p, hp⟩ :=
      (ComplexSubdivision.toComplexHom_realizationMap_bijective S₂).2
        (S₁.toComplexHom.realizationMap q)
    refine ⟨p, (ComplexSubdivision.toComplexHom_realizationMap_bijective S₁).1 ?_⟩
    rw [toComplexHom_realizationMap_subdivisionComplexHom, hp]

/-- Contravariant pullback ring homomorphism `PP*(S₁) →+* PP*(S₂)` for complex subdivisions
`S₁ ≤ S₂`. -/
noncomputable def ComplexSubdivision.pullbackRingHom {S₁ S₂ : ComplexSubdivision K} (h : S₁ ≤ S₂) :
    PiecewisePolynomialRing S₁.toRationalConeComplex →+*
      PiecewisePolynomialRing S₂.toRationalConeComplex :=
  PiecewisePolynomialRing.comap (subdivisionComplexHom h)

/-- Definitional expansion of `ComplexSubdivision.pullbackRingHom`. -/
theorem ComplexSubdivision.pullbackRingHom_def {S₁ S₂ : ComplexSubdivision K} (h : S₁ ≤ S₂) :
    ComplexSubdivision.pullbackRingHom h =
      PiecewisePolynomialRing.comap (subdivisionComplexHom h) := (rfl)

/-- Pointwise evaluation of `ComplexSubdivision.pullbackRingHom h g`. -/
@[simp, grind =] theorem ComplexSubdivision.pullbackRingHom_apply {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) (g : PiecewisePolynomialRing S₁.toRationalConeComplex)
    (p : S₂.toRationalConeComplex.realization) :
    ComplexSubdivision.pullbackRingHom h g p = g ((subdivisionComplexHom h).realizationMap p) :=
  (rfl)

/-- Contravariant pullback `ComplexSubdivision.pullbackRingHom h` along `S₁ ≤ S₂` is injective. -/
theorem ComplexSubdivision.pullbackRingHom_injective {S₁ S₂ : ComplexSubdivision K} (h : S₁ ≤ S₂) :
    Function.Injective (ComplexSubdivision.pullbackRingHom h) :=
  PiecewisePolynomialRing.comap_injective_of_surjective _
    (subdivisionComplexHom_realizationMap_bijective h).2

/-- Pullback along the reflexive subdivision `S ≤ S` is the identity ring homomorphism. -/
@[simp] theorem ComplexSubdivision.pullbackRingHom_id (S : ComplexSubdivision K) :
    ComplexSubdivision.pullbackRingHom (le_refl S) =
      RingHom.id (PiecewisePolynomialRing S.toRationalConeComplex) := by
  ext f p; rw [ComplexSubdivision.pullbackRingHom_apply, RingHom.id_apply]
  congr 1; apply (ComplexSubdivision.toComplexHom_realizationMap_bijective S).1
  rw [toComplexHom_realizationMap_subdivisionComplexHom]

/-- Subdivision pullbacks compose contravariantly along `S₁ ≤ S₂ ≤ S₃`. -/
@[simp] theorem ComplexSubdivision.pullbackRingHom_comp {S₁ S₂ S₃ : ComplexSubdivision K}
    (h₁₂ : S₁ ≤ S₂) (h₂₃ : S₂ ≤ S₃) :
    (ComplexSubdivision.pullbackRingHom h₂₃).comp (ComplexSubdivision.pullbackRingHom h₁₂) =
      ComplexSubdivision.pullbackRingHom (h₁₂.trans h₂₃) := by
  ext f p
  simp only [RingHom.comp_apply, ComplexSubdivision.pullbackRingHom_apply]
  congr 1; apply (ComplexSubdivision.toComplexHom_realizationMap_bijective S₁).1
  simp only [toComplexHom_realizationMap_subdivisionComplexHom]

end ComplexSubdivisionPullback

end ConeComplexPiecewisePolynomial

/-! ### 2. Scale invariance on cones, polynomial-degree grading, and `DirectSum.IsInternal` -/

section HomogeneousGrading

private lemma mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero_fin :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℝ},
      (∀ t : Fin n → ℝ, (∀ j, 0 ≤ t j) → MvPolynomial.eval t P = 0) → P = 0
  | 0, P, h => by
    have hP : P = MvPolynomial.C (P.coeff 0) := by
      ext d; simp [Subsingleton.elim d 0, MvPolynomial.coeff_C]
    have hc := h Fin.elim0 fun j ↦ j.elim0
    rw [hP, MvPolynomial.eval_C] at hc
    rw [hP, hc, map_zero]
  | n + 1, P, h => by
    -- Step 1: view `P` as a univariate polynomial over `MvPolynomial (Fin n) ℝ` via `finSuccEquiv`.
    let Q := MvPolynomial.finSuccEquiv ℝ n P
    have hQ : Q = 0 := by
      apply AddMonoidAlgebra.coeff_injective; refine Finsupp.ext fun k ↦ ?_
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      -- Step 2: evaluate the tail variables on `(ℝ≥0)^n`, leaving infinitely many roots `y ≥ 0`.
      refine mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero_fin fun s hs ↦ ?_
      let q : Polynomial ℝ := Polynomial.map (MvPolynomial.eval s) Q
      have hroots : ∀ y : ℝ, 0 ≤ y → q.IsRoot y := fun y hy ↦ by
        rw [Polynomial.IsRoot.def]
        have hev := MvPolynomial.eval_eq_eval_mv_eval' (R := ℝ) (n := n) s y P
        change MvPolynomial.eval (Fin.cons y s) P = _ at hev
        dsimp only [q]; rw [← hev]; exact h (Fin.cons y s) (Fin.cases hy hs)
      have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
        ((Set.Ici_infinite (0 : ℝ)).mono fun y hy ↦ hroots y hy)
      have hk : q.coeff k = 0 := by rw [hq0, AddMonoidAlgebra.coeff_zero]; rfl
      simpa [q] using hk
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [Q] using hQ)

/-- A real multivariate polynomial over a finite variable type vanishing on `(ℝ≥0)^α` is zero. -/
theorem mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero {α : Type*} [Finite α]
    {P : MvPolynomial α ℝ} (h : ∀ t : α → ℝ, (∀ a, 0 ≤ t a) → MvPolynomial.eval t P = 0) :
    P = 0 := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hfin : MvPolynomial.rename e P = 0 :=
    mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero_fin fun t ht ↦ by
      rw [MvPolynomial.eval_rename]; exact h (t ∘ e) fun a ↦ ht (e a)
  exact MvPolynomial.rename_injective e e.injective (by simpa using hfin)

private lemma evalCharacterPoly_homogeneousComponent_smul {N' V' : Type*} [AddCommGroup N']
    [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'} (hL : IsIntegralLattice i')
    (P : MvPolynomial (N' →+ ℤ) ℤ) (d : ℕ) (t : ℝ) (x : V') :
    evalCharacterPoly hL (MvPolynomial.homogeneousComponent d P) (t • x) =
      t ^ d * evalCharacterPoly hL (MvPolynomial.homogeneousComponent d P) x := by
  rw [evalCharacterPoly_apply, evalCharacterPoly_apply,
    ← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
  have hhom : (MvPolynomial.map (Int.castRingHom ℝ)
      (MvPolynomial.homogeneousComponent d P)).IsHomogeneous d :=
    (MvPolynomial.homogeneousComponent_isHomogeneous d P).map (Int.castRingHom ℝ)
  have hsmul : (fun m : N' →+ ℤ ↦ hL.realCharacter m (t • x)) =
      t • (fun m : N' →+ ℤ ↦ hL.realCharacter m x) := by ext m; simp [map_smul, smul_eq_mul]
  rw [hsmul]; exact hhom.eval_smul t _

/-- If two character polynomials agree on a pointed cone `σ`, then every homogeneous component
`MvPolynomial.homogeneousComponent d` of them agrees on `σ`. -/
theorem evalCharacterPoly_homogeneousComponent_eq_of_eq_on_cone {N' V' : Type*} [AddCommGroup N']
    [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'} (hL : IsIntegralLattice i')
    (σ : PointedCone ℝ V') {P Q : MvPolynomial (N' →+ ℤ) ℤ}
    (heq : ∀ x ∈ σ, evalCharacterPoly hL P x = evalCharacterPoly hL Q x) (d : ℕ)
    {x : V'} (hx : x ∈ σ) :
    evalCharacterPoly hL (MvPolynomial.homogeneousComponent d P) x =
      evalCharacterPoly hL (MvPolynomial.homogeneousComponent d Q) x := by
  suffices ∀ R : MvPolynomial (N' →+ ℤ) ℤ, (∀ y ∈ σ, evalCharacterPoly hL R y = 0) →
      evalCharacterPoly hL (MvPolynomial.homogeneousComponent d R) x = 0 by
    have hsub := this (P - Q) fun y hy ↦ by simp [heq y hy]
    rw [map_sub, map_sub, Pi.sub_apply] at hsub; linarith
  intro R hR
  by_cases hd : R.totalDegree < d
  · rw [MvPolynomial.homogeneousComponent_eq_zero d R hd, map_zero]; rfl
  · -- Step 1: assemble the univariate ray polynomial `q(t) = ∑_k c_k(x) t^k` along `t • x`.
    let q : Polynomial ℝ := ∑ k ∈ Finset.range (R.totalDegree + 1),
        Polynomial.C (evalCharacterPoly hL (MvPolynomial.homogeneousComponent k R) x) *
          Polynomial.X ^ k
    have hroots : ∀ t : ℝ, 0 ≤ t → q.IsRoot t := fun t ht ↦ by
      rw [Polynomial.IsRoot.def]
      calc
        q.eval t = (Polynomial.evalRingHom t) q := (rfl)
        _ = ∑ k ∈ Finset.range (R.totalDegree + 1),
              evalCharacterPoly hL (MvPolynomial.homogeneousComponent k R) x * t ^ k := by
            simp only [q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
              Polynomial.eval_C, Polynomial.eval_X]
        _ = ∑ k ∈ Finset.range (R.totalDegree + 1),
              evalCharacterPoly hL (MvPolynomial.homogeneousComponent k R) (t • x) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [evalCharacterPoly_homogeneousComponent_smul, mul_comm]
        _ = evalCharacterPoly hL (∑ k ∈ Finset.range (R.totalDegree + 1),
              MvPolynomial.homogeneousComponent k R) (t • x) := by simp [map_sum]
        _ = evalCharacterPoly hL R (t • x) := by rw [MvPolynomial.sum_homogeneousComponent]
        _ = 0 := hR (t • x) (σ.smul_mem ht hx)
    -- Step 2: `q` has infinitely many roots `t ≥ 0`, hence `q = 0` and its `d`-th coefficient is 0.
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
      ((Set.Ici_infinite (0 : ℝ)).mono fun t ht ↦ hroots t ht)
    have hcoeff : (Polynomial.lcoeff ℝ d) q = 0 := by rw [hq0, map_zero]
    simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, ite_eq_left (by omega : d < R.totalDegree + 1)]
      at hcoeff
    exact hcoeff

section StrictPPGrading

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- `g : StrictPiecewisePolynomial Φ` is homogeneous of degree `d`. -/
@[expose] def strictPiecewisePolyIsHomogeneous (Φ : Fan i) (d : ℕ)
    (g : Fan.StrictPiecewisePolynomial Φ) : Prop :=
  ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones),
    ∃ P : MvPolynomial (N →+ ℤ) ℤ, P.IsHomogeneous d ∧
      ∀ (x : V) (hx : x ∈ σ), g ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice P x

/-- The `ℤ`-submodule of degree-`d` homogeneous strict piecewise polynomials on `Φ`. -/
def strictPiecewisePolyHomogeneousSubmodule (Φ : Fan i) (d : ℕ) :
    Submodule ℤ (Fan.StrictPiecewisePolynomial Φ) where
  carrier := {g | strictPiecewisePolyIsHomogeneous Φ d g}
  zero_mem' _ _ := ⟨0, MvPolynomial.isHomogeneous_zero _ _ d, fun _ _ ↦ by simp⟩
  add_mem' {g₁ g₂} h₁ h₂ σ hσ := by
    obtain ⟨P, hP, hPg⟩ := h₁ σ hσ; obtain ⟨Q, hQ, hQg⟩ := h₂ σ hσ
    exact ⟨P + Q, hP.add hQ, fun x hx ↦ by simp [hPg x hx, hQg x hx]⟩
  smul_mem' z {g} hg σ hσ := by
    obtain ⟨P, hP, hPg⟩ := hg σ hσ
    exact ⟨z • P,
      (MvPolynomial.mem_homogeneousSubmodule d (z • P)).1
        ((MvPolynomial.homogeneousSubmodule _ ℤ d).smul_mem z
          ((MvPolynomial.mem_homogeneousSubmodule d P).2 hP)),
      fun x hx ↦ by
        simp only [Fan.StrictPiecewisePolynomial.zsmul_apply, hPg x hx, map_zsmul, Pi.smul_apply]⟩

/-- Membership in `strictPiecewisePolyHomogeneousSubmodule Φ d` characterizes degree-`d`
homogeneity. -/
@[simp] theorem mem_strictPiecewisePolyHomogeneousSubmodule_iff (Φ : Fan i) (d : ℕ)
    (g : Fan.StrictPiecewisePolynomial Φ) :
    g ∈ strictPiecewisePolyHomogeneousSubmodule Φ d ↔ strictPiecewisePolyIsHomogeneous Φ d g :=
  Iff.rfl

private lemma strictPP_homog_eq_of_poly (Φ : Fan i) (d : ℕ) (g : Fan.StrictPiecewisePolynomial Φ)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) {P : MvPolynomial (N →+ ℤ) ℤ}
    (hP : ∀ (x : V) (hx : x ∈ σ), g ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice P x)
    {x : V} (hx : x ∈ σ) :
    let h := Φ.mem_support.1 (Φ.subset_support hσ hx)
    evalCharacterPoly Φ.lattice
        (MvPolynomial.homogeneousComponent d (g.exists_poly h.choose h.choose_spec.1).choose) x =
      evalCharacterPoly Φ.lattice (MvPolynomial.homogeneousComponent d P) x := by
  let h := Φ.mem_support.1 (Φ.subset_support hσ hx)
  exact evalCharacterPoly_homogeneousComponent_eq_of_eq_on_cone Φ.lattice (h.choose ⊓ σ)
    (fun y hy ↦ by
      rw [← (g.exists_poly h.choose h.choose_spec.1).choose_spec y hy.1,
        Fan.StrictPiecewisePolynomial.toFun_eq_coe, ← hP y hy.2])
    d ⟨h.choose_spec.2, hx⟩

private noncomputable def strictPiecewisePolyHomogeneousComponentFun (Φ : Fan i) (d : ℕ)
    (g : Fan.StrictPiecewisePolynomial Φ) : Fan.StrictPiecewisePolynomial Φ where
  toFun y :=
    let h := Φ.mem_support.1 y.2
    evalCharacterPoly Φ.lattice
      (MvPolynomial.homogeneousComponent d (g.exists_poly h.choose h.choose_spec.1).choose) y.1
  exists_poly σ hσ := by
    obtain ⟨P, hP⟩ := g.exists_poly σ hσ
    exact ⟨MvPolynomial.homogeneousComponent d P, fun x hx ↦
      strictPP_homog_eq_of_poly Φ d g hσ (fun y hy ↦ hP y hy) hx⟩

private lemma strictPiecewisePolyHomogeneousComponentFun_apply_on_cone (Φ : Fan i) (d : ℕ)
    (g : Fan.StrictPiecewisePolynomial Φ) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    {P : MvPolynomial (N →+ ℤ) ℤ}
    (hP : ∀ (x : V) (hx : x ∈ σ), g ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice P x)
    {x : V} (hx : x ∈ σ) :
    strictPiecewisePolyHomogeneousComponentFun Φ d g ⟨x, Φ.subset_support hσ hx⟩ =
      evalCharacterPoly Φ.lattice (MvPolynomial.homogeneousComponent d P) x :=
  strictPP_homog_eq_of_poly Φ d g hσ hP hx

/-- Canonical `ℤ`-linear projection of `StrictPiecewisePolynomial Φ` onto its homogeneous component
of degree `d`. -/
noncomputable def strictPiecewisePolyHomogeneousComponent (Φ : Fan i) (d : ℕ) :
    Fan.StrictPiecewisePolynomial Φ →ₗ[ℤ] Fan.StrictPiecewisePolynomial Φ where
  toFun := strictPiecewisePolyHomogeneousComponentFun Φ d
  map_add' g₁ g₂ := by
    ext y; obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 y.2
    obtain ⟨P₁, hP₁⟩ := g₁.exists_poly σ hσ; obtain ⟨P₂, hP₂⟩ := g₂.exists_poly σ hσ
    have hp1 : ∀ (x : V) (hx : x ∈ σ), g₁ ⟨x, Φ.subset_support hσ hx⟩ =
        evalCharacterPoly Φ.lattice P₁ x := fun x hx ↦ hP₁ x hx
    have hp2 : ∀ (x : V) (hx : x ∈ σ), g₂ ⟨x, Φ.subset_support hσ hx⟩ =
        evalCharacterPoly Φ.lattice P₂ x := fun x hx ↦ hP₂ x hx
    have hsum : ∀ (x : V) (hx : x ∈ σ),
        (g₁ + g₂) ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice (P₁ + P₂) x :=
      fun x hx ↦ by simp [hp1 x hx, hp2 x hx]
    rw [Fan.StrictPiecewisePolynomial.add_apply,
      strictPiecewisePolyHomogeneousComponentFun_apply_on_cone Φ d (g₁ + g₂) hσ hsum hxσ,
      strictPiecewisePolyHomogeneousComponentFun_apply_on_cone Φ d g₁ hσ hp1 hxσ,
      strictPiecewisePolyHomogeneousComponentFun_apply_on_cone Φ d g₂ hσ hp2 hxσ]
    simp [map_add]
  map_smul' z g := by
    ext y; obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 y.2; obtain ⟨Pg, hPg⟩ := g.exists_poly σ hσ
    have hpg : ∀ (x : V) (hx : x ∈ σ), g ⟨x, Φ.subset_support hσ hx⟩ =
        evalCharacterPoly Φ.lattice Pg x := fun x hx ↦ hPg x hx
    have hz : ∀ (x : V) (hx : x ∈ σ),
        (z • g) ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice (z • Pg) x :=
      fun x hx ↦ by simp [hpg x hx]
    rw [RingHom.id_apply, Fan.StrictPiecewisePolynomial.zsmul_apply,
      strictPiecewisePolyHomogeneousComponentFun_apply_on_cone Φ d (z • g) hσ hz hxσ,
      strictPiecewisePolyHomogeneousComponentFun_apply_on_cone Φ d g hσ hpg hxσ]
    change evalCharacterPoly Φ.lattice (MvPolynomial.homogeneousComponent d (z • Pg)) y.1 =
      z • evalCharacterPoly Φ.lattice (MvPolynomial.homogeneousComponent d Pg) y.1
    rw [LinearMap.map_smul_of_tower, map_zsmul, Pi.smul_apply]

/-- On a cone `σ` where `g` is represented by `P`, its degree-`d` homogeneous component is
represented by `MvPolynomial.homogeneousComponent d P`. -/
theorem strictPiecewisePolyHomogeneousComponent_apply_on_cone (Φ : Fan i) (d : ℕ)
    (g : Fan.StrictPiecewisePolynomial Φ) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    {P : MvPolynomial (N →+ ℤ) ℤ}
    (hP : ∀ (x : V) (hx : x ∈ σ), g ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice P x)
    {x : V} (hx : x ∈ σ) :
    strictPiecewisePolyHomogeneousComponent Φ d g ⟨x, Φ.subset_support hσ hx⟩ =
      evalCharacterPoly Φ.lattice (MvPolynomial.homogeneousComponent d P) x :=
  strictPiecewisePolyHomogeneousComponentFun_apply_on_cone Φ d g hσ hP hx

/-- The degree-`d` projection of `g : StrictPiecewisePolynomial Φ` lies in the degree-`d`
homogeneous submodule. -/
theorem strictPiecewisePolyHomogeneousComponent_mem (Φ : Fan i) (d : ℕ)
    (g : Fan.StrictPiecewisePolynomial Φ) :
    strictPiecewisePolyHomogeneousComponent Φ d g ∈
      strictPiecewisePolyHomogeneousSubmodule Φ d := by
  intro σ hσ; obtain ⟨P, hP⟩ := g.exists_poly σ hσ
  exact ⟨MvPolynomial.homogeneousComponent d P, MvPolynomial.homogeneousComponent_isHomogeneous d P,
    fun x hx ↦ strictPiecewisePolyHomogeneousComponent_apply_on_cone Φ d g hσ hP hx⟩

/-- `strictPiecewisePolyHomogeneousComponent Φ d` acts as the identity on degree `d` and vanishes
on degrees `j ≠ d`. -/
theorem strictPiecewisePolyHomogeneousComponent_of_mem (Φ : Fan i) {d j : ℕ}
    {g : Fan.StrictPiecewisePolynomial Φ} (hg : g ∈ strictPiecewisePolyHomogeneousSubmodule Φ j) :
    strictPiecewisePolyHomogeneousComponent Φ d g = if d = j then g else 0 := by
  ext y; obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 y.2; obtain ⟨P, hPj, hP⟩ := hg σ hσ
  rw [strictPiecewisePolyHomogeneousComponent_apply_on_cone Φ d g hσ hP hxσ,
    MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule j P).2 hPj)]
  split_ifs with hdj
  · subst hdj; exact (hP y.1 hxσ).symm
  · simp

/-- Internal direct-sum decomposition of `StrictPiecewisePolynomial Φ` into homogeneous degree
submodules. -/
theorem strictPiecewisePoly_isInternal_homogeneousSubmodule (Φ : Fan i) :
    DirectSum.IsInternal (strictPiecewisePolyHomogeneousSubmodule Φ) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · -- Step 1: linear independence via `strictPiecewisePolyHomogeneousComponent`.
    rw [iSupIndep_def]; intro d; rw [disjoint_iff_inf_le]; intro g ⟨hgd, hgne⟩
    have hkill : (⨆ j ≠ d, strictPiecewisePolyHomogeneousSubmodule Φ j) ≤
        LinearMap.ker (strictPiecewisePolyHomogeneousComponent Φ d) := by
      refine iSup₂_le fun j hjd h hhj ↦ ?_
      rw [LinearMap.mem_ker, strictPiecewisePolyHomogeneousComponent_of_mem Φ hhj,
        ite_eq_right (fun h' ↦ False.elim (hjd h'.symm))]
    have hker := hkill hgne
    rw [LinearMap.mem_ker, strictPiecewisePolyHomogeneousComponent_of_mem Φ hgd, ite_eq_left rfl]
      at hker
    exact hker
  · -- Step 2: every element decomposes as a finite sum up to the supremum degree over `Φ.cones`.
    rw [eq_top_iff]; intro g _
    let _ : Fintype Φ.cones := Fintype.ofFinite Φ.cones
    let degFun : Φ.cones → ℕ := fun σ ↦ (g.exists_poly σ.1 σ.2).choose.totalDegree
    let D : ℕ := Finset.sup Finset.univ degFun
    have hsum : (∑ d ∈ Finset.range (D + 1), strictPiecewisePolyHomogeneousComponent Φ d g) =
        g := by
      ext y; obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 y.2
      let P := (g.exists_poly σ hσ).choose
      have hP : ∀ (x : V) (hx : x ∈ σ), g ⟨x, Φ.subset_support hσ hx⟩ =
          evalCharacterPoly Φ.lattice P x := fun x hx ↦ (g.exists_poly σ hσ).choose_spec x hx
      have hD : P.totalDegree ≤ D :=
        Finset.le_sup (f := degFun) (Finset.mem_univ (⟨σ, hσ⟩ : Φ.cones))
      let evalY : Fan.StrictPiecewisePolynomial Φ →+ ℝ :=
        { toFun := fun f ↦ f y, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hsum_y :
          (∑ d ∈ Finset.range (D + 1), strictPiecewisePolyHomogeneousComponent Φ d g) y =
            ∑ d ∈ Finset.range (D + 1), strictPiecewisePolyHomogeneousComponent Φ d g y :=
        map_sum evalY _ _
      rw [hsum_y]
      calc
        ∑ d ∈ Finset.range (D + 1), strictPiecewisePolyHomogeneousComponent Φ d g y
            = ∑ d ∈ Finset.range (D + 1),
                evalCharacterPoly Φ.lattice (MvPolynomial.homogeneousComponent d P) y.1 :=
              Finset.sum_congr rfl fun d _ ↦
                strictPiecewisePolyHomogeneousComponent_apply_on_cone Φ d g hσ hP hxσ
        _ = evalCharacterPoly Φ.lattice
              (∑ d ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent d P) y.1 := by
              simp [map_sum]
        _ = evalCharacterPoly Φ.lattice P y.1 := by
              refine congrArg (fun Q ↦ evalCharacterPoly Φ.lattice Q y.1) ?_
              rw [← Finset.sum_subset (Finset.range_mono (by omega : P.totalDegree + 1 ≤ D + 1))]
              · exact MvPolynomial.sum_homogeneousComponent P
              · intro d _ hd; rw [Finset.mem_range, not_lt] at hd
                exact MvPolynomial.homogeneousComponent_eq_zero d P (by omega)
        _ = g y := (hP y.1 hxσ).symm
    rw [← hsum]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.mem_iSup_of_mem d (strictPiecewisePolyHomogeneousComponent_mem Φ d g)

end StrictPPGrading

section ComplexPPGrading

variable {J : Type u} [Category.{v} J]

/-- `f : PiecewisePolynomialRing K` is homogeneous of degree `d`. -/
@[expose] def piecewisePolyIsHomogeneous (K : RationalConeComplex.{u, v, w} J) (d : ℕ)
    (f : PiecewisePolynomialRing K) : Prop :=
  ∀ j : J, ∃ P : MvPolynomial (K.lattice j →+ ℤ) ℤ, P.IsHomogeneous d ∧
    ∀ (x : K.realSpace j) (hx : x ∈ K.cone j),
      f (K.realizationChart j ⟨x, hx⟩) = evalCharacterPoly (K.isIntegral j) P x

/-- The `ℤ`-submodule of degree-`d` homogeneous piecewise polynomials on `K`. -/
def piecewisePolyHomogeneousSubmodule (K : RationalConeComplex.{u, v, w} J) (d : ℕ) :
    Submodule ℤ (PiecewisePolynomialRing K) where
  carrier := {f | piecewisePolyIsHomogeneous K d f}
  zero_mem' _ := ⟨0, MvPolynomial.isHomogeneous_zero _ _ d, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} h₁ h₂ j := by
    obtain ⟨P, hP, hPf⟩ := h₁ j; obtain ⟨Q, hQ, hQg⟩ := h₂ j
    exact ⟨P + Q, hP.add hQ, fun x hx ↦ by simp [hPf x hx, hQg x hx]⟩
  smul_mem' z {f} hf j := by
    obtain ⟨P, hP, hPf⟩ := hf j
    exact ⟨z • P,
      (MvPolynomial.mem_homogeneousSubmodule d (z • P)).1
        ((MvPolynomial.homogeneousSubmodule _ ℤ d).smul_mem z
          ((MvPolynomial.mem_homogeneousSubmodule d P).2 hP)),
      fun x hx ↦ by
        simp only [PiecewisePolynomialRing.zsmul_apply, hPf x hx, map_zsmul, Pi.smul_apply]⟩

/-- Membership in `piecewisePolyHomogeneousSubmodule K d` characterizes degree-`d` homogeneity. -/
@[simp] theorem mem_piecewisePolyHomogeneousSubmodule_iff (K : RationalConeComplex.{u, v, w} J)
    (d : ℕ) (f : PiecewisePolynomialRing K) :
    f ∈ piecewisePolyHomogeneousSubmodule K d ↔ piecewisePolyIsHomogeneous K d f := Iff.rfl

private noncomputable def piecewisePolyHomogVal (K : RationalConeComplex.{u, v, w} J) (d : ℕ)
    (f : PiecewisePolynomialRing K) (a : Σ j : J, (K.cone j : Set (K.realSpace j))) : ℝ :=
  evalCharacterPoly (K.isIntegral a.1)
    (MvPolynomial.homogeneousComponent d (f.exists_poly a.1).choose) a.2.1

private lemma piecewisePolyHomogVal_eq_of_poly (K : RationalConeComplex.{u, v, w} J) (d : ℕ)
    (f : PiecewisePolynomialRing K) (j : J) {P : MvPolynomial (K.lattice j →+ ℤ) ℤ}
    (hP : ∀ (x : K.realSpace j) (hx : x ∈ K.cone j),
      f (K.realizationChart j ⟨x, hx⟩) = evalCharacterPoly (K.isIntegral j) P x)
    {x : K.realSpace j} (hx : x ∈ K.cone j) :
    piecewisePolyHomogVal K d f ⟨j, x, hx⟩ =
      evalCharacterPoly (K.isIntegral j) (MvPolynomial.homogeneousComponent d P) x :=
  evalCharacterPoly_homogeneousComponent_eq_of_eq_on_cone (K.isIntegral j) (K.cone j)
    (fun y hy ↦ by
      rw [← (f.exists_poly j).choose_spec y hy, PiecewisePolynomialRing.toFun_eq_coe, ← hP y hy])
    d hx

private lemma piecewisePolyHomogVal_gluingRel (K : RationalConeComplex.{u, v, w} J) (d : ℕ)
    (f : PiecewisePolynomialRing K) {a b : Σ j : J, (K.cone j : Set (K.realSpace j))}
    (h : K.gluingSetoid.r a b) :
    piecewisePolyHomogVal K d f a = piecewisePolyHomogVal K d f b := by
  change Relation.EqvGen K.gluingRel a b at h
  induction h with
  | rel p q rel =>
    rcases rel with ⟨φ, hφ⟩; obtain ⟨j, x, hx⟩ := p; obtain ⟨k, y, hy⟩ := q
    dsimp only at φ hφ x hx y hy ⊢
    -- Step 1: compare the chosen polynomials on `K.cone j` via pullback along `K.faceLatMap φ`.
    let Pj := (f.exists_poly j).choose; let Pk := (f.exists_poly k).choose
    let Pk_pull : MvPolynomial (K.lattice j →+ ℤ) ℤ :=
      MvPolynomial.rename (fun m ↦ m.comp (K.faceLatMap φ)) Pk
    have heq_cone : ∀ z ∈ K.cone j,
        evalCharacterPoly (K.isIntegral j) Pj z = evalCharacterPoly (K.isIntegral j) Pk_pull z := by
      intro z hz
      rw [← (f.exists_poly j).choose_spec z hz, PiecewisePolynomialRing.toFun_eq_coe,
        ← f.apply_faceRealMap φ hz, ← PiecewisePolynomialRing.toFun_eq_coe,
        (f.exists_poly k).choose_spec _ (K.faceRealMap_mem_cone φ hz)]
      symm
      exact evalCharacterPoly_rename_comp (K.isIntegral j) (K.isIntegral k) (K.faceLatMap φ)
        (K.faceRealMap φ) (K.face_comm φ) Pk z
    -- Step 2: extract degree-`d` agreement on `K.cone j` and commute `rename` with degree.
    have hcomp := evalCharacterPoly_homogeneousComponent_eq_of_eq_on_cone (K.isIntegral j)
      (K.cone j) heq_cone d hx
    rw [piecewisePolyHomogVal, hcomp, show MvPolynomial.homogeneousComponent d Pk_pull =
      MvPolynomial.rename (fun m ↦ m.comp (K.faceLatMap φ)) (MvPolynomial.homogeneousComponent d Pk)
      from (MvPolynomial.rename_homogeneousComponent d Pk).symm,
      evalCharacterPoly_rename_comp (K.isIntegral j) (K.isIntegral k) (K.faceLatMap φ)
        (K.faceRealMap φ) (K.face_comm φ) _ x, hφ]; rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical `ℤ`-linear projection of `PiecewisePolynomialRing K` onto its homogeneous component
of degree `d`. -/
noncomputable def piecewisePolyHomogeneousComponent (K : RationalConeComplex.{u, v, w} J) (d : ℕ) :
    PiecewisePolynomialRing K →ₗ[ℤ] PiecewisePolynomialRing K where
  toFun f :=
    { toFun := Quotient.lift (piecewisePolyHomogVal K d f) fun _ _ h ↦
        piecewisePolyHomogVal_gluingRel K d f h
      exists_poly := fun j ↦ ⟨MvPolynomial.homogeneousComponent d (f.exists_poly j).choose,
        fun _ _ ↦ rfl⟩ }
  map_add' f₁ f₂ := by
    ext p; obtain ⟨j, ⟨x, hx⟩, rfl⟩ := K.exists_realizationChart_eq p
    have h1 : ∀ (y : K.realSpace j) (hy : y ∈ K.cone j),
        f₁ (K.realizationChart j ⟨y, hy⟩) =
          evalCharacterPoly (K.isIntegral j) (f₁.exists_poly j).choose y :=
      fun y hy ↦ (f₁.exists_poly j).choose_spec y hy
    have h2 : ∀ (y : K.realSpace j) (hy : y ∈ K.cone j),
        f₂ (K.realizationChart j ⟨y, hy⟩) =
          evalCharacterPoly (K.isIntegral j) (f₂.exists_poly j).choose y :=
      fun y hy ↦ (f₂.exists_poly j).choose_spec y hy
    have hsum : ∀ (y : K.realSpace j) (hy : y ∈ K.cone j),
        (f₁ + f₂) (K.realizationChart j ⟨y, hy⟩) =
          evalCharacterPoly (K.isIntegral j)
            ((f₁.exists_poly j).choose + (f₂.exists_poly j).choose) y :=
      fun y hy ↦ by simp [h1 y hy, h2 y hy]
    change piecewisePolyHomogVal K d (f₁ + f₂) ⟨j, x, hx⟩ =
      piecewisePolyHomogVal K d f₁ ⟨j, x, hx⟩ + piecewisePolyHomogVal K d f₂ ⟨j, x, hx⟩
    rw [piecewisePolyHomogVal_eq_of_poly K d (f₁ + f₂) j hsum hx]; simp [piecewisePolyHomogVal]
  map_smul' z f := by
    ext p; obtain ⟨j, ⟨x, hx⟩, rfl⟩ := K.exists_realizationChart_eq p
    have hf : ∀ (y : K.realSpace j) (hy : y ∈ K.cone j),
        f (K.realizationChart j ⟨y, hy⟩) =
          evalCharacterPoly (K.isIntegral j) (f.exists_poly j).choose y :=
      fun y hy ↦ (f.exists_poly j).choose_spec y hy
    have hz : ∀ (y : K.realSpace j) (hy : y ∈ K.cone j),
        (z • f) (K.realizationChart j ⟨y, hy⟩) =
          evalCharacterPoly (K.isIntegral j) (z • (f.exists_poly j).choose) y :=
      fun y hy ↦ by simp [hf y hy]
    change piecewisePolyHomogVal K d (z • f) ⟨j, x, hx⟩ =
      z • piecewisePolyHomogVal K d f ⟨j, x, hx⟩
    rw [piecewisePolyHomogVal_eq_of_poly K d (z • f) j hz hx, LinearMap.map_smul_of_tower,
      map_zsmul, Pi.smul_apply]
    rfl

/-- On a cell `j` where `f` is represented by `P`, its degree-`d` homogeneous component evaluates as
`MvPolynomial.homogeneousComponent d P`. -/
theorem piecewisePolyHomogeneousComponent_apply_on_cell (K : RationalConeComplex.{u, v, w} J)
    (d : ℕ) (f : PiecewisePolynomialRing K) (j : J)
    {P : MvPolynomial (K.lattice j →+ ℤ) ℤ}
    (hP : ∀ (x : K.realSpace j) (hx : x ∈ K.cone j),
      f (K.realizationChart j ⟨x, hx⟩) = evalCharacterPoly (K.isIntegral j) P x)
    {x : K.realSpace j} (hx : x ∈ K.cone j) :
    piecewisePolyHomogeneousComponent K d f (K.realizationChart j ⟨x, hx⟩) =
      evalCharacterPoly (K.isIntegral j) (MvPolynomial.homogeneousComponent d P) x :=
  piecewisePolyHomogVal_eq_of_poly K d f j hP hx

/-- The degree-`d` projection of `f : PiecewisePolynomialRing K` lies in the degree-`d`
homogeneous submodule. -/
theorem piecewisePolyHomogeneousComponent_mem (K : RationalConeComplex.{u, v, w} J) (d : ℕ)
    (f : PiecewisePolynomialRing K) :
    piecewisePolyHomogeneousComponent K d f ∈ piecewisePolyHomogeneousSubmodule K d := by
  intro j; obtain ⟨P, hP⟩ := f.exists_poly j
  exact ⟨MvPolynomial.homogeneousComponent d P, MvPolynomial.homogeneousComponent_isHomogeneous d P,
    fun x hx ↦ piecewisePolyHomogeneousComponent_apply_on_cell K d f j hP hx⟩

/-- `piecewisePolyHomogeneousComponent K d` acts as the identity on degree `d` and vanishes on
degrees `k ≠ d`. -/
theorem piecewisePolyHomogeneousComponent_of_mem (K : RationalConeComplex.{u, v, w} J)
    {d k : ℕ} {f : PiecewisePolynomialRing K} (hf : f ∈ piecewisePolyHomogeneousSubmodule K k) :
    piecewisePolyHomogeneousComponent K d f = if d = k then f else 0 := by
  ext p; obtain ⟨j, ⟨x, hx⟩, rfl⟩ := K.exists_realizationChart_eq p; obtain ⟨P, hPk, hP⟩ := hf j
  rw [piecewisePolyHomogeneousComponent_apply_on_cell K d f j hP hx,
    MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule k P).2 hPk)]
  split_ifs with hdk
  · subst hdk; exact (hP x hx).symm
  · simp

/-- Over `[Finite J]`, every `f : PiecewisePolynomialRing K` equals the finite sum of its
homogeneous components up to some degree bound `D`. -/
theorem piecewisePoly_eq_sum_homogeneousComponent [Finite J]
    (K : RationalConeComplex.{u, v, w} J) (f : PiecewisePolynomialRing K) :
    ∃ D : ℕ, (∑ d ∈ Finset.range (D + 1), piecewisePolyHomogeneousComponent K d f) = f := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let degFun : J → ℕ := fun j ↦ (f.exists_poly j).choose.totalDegree
  let D : ℕ := Finset.sup Finset.univ degFun
  refine ⟨D, ?_⟩
  ext p; obtain ⟨j, ⟨x, hx⟩, rfl⟩ := K.exists_realizationChart_eq p
  let P := (f.exists_poly j).choose
  have hP : ∀ (y : K.realSpace j) (hy : y ∈ K.cone j),
      f (K.realizationChart j ⟨y, hy⟩) = evalCharacterPoly (K.isIntegral j) P y :=
    fun y hy ↦ (f.exists_poly j).choose_spec y hy
  have hD : P.totalDegree ≤ D := Finset.le_sup (f := degFun) (Finset.mem_univ j)
  rw [PiecewisePolynomialRing.sum_apply]
  calc
    ∑ d ∈ Finset.range (D + 1),
        piecewisePolyHomogeneousComponent K d f (K.realizationChart j ⟨x, hx⟩)
        = ∑ d ∈ Finset.range (D + 1),
            evalCharacterPoly (K.isIntegral j) (MvPolynomial.homogeneousComponent d P) x :=
          Finset.sum_congr rfl fun d _ ↦
            piecewisePolyHomogeneousComponent_apply_on_cell K d f j hP hx
    _ = evalCharacterPoly (K.isIntegral j)
          (∑ d ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent d P) x := by simp [map_sum]
    _ = evalCharacterPoly (K.isIntegral j) P x := by
          refine congrArg (fun Q ↦ evalCharacterPoly (K.isIntegral j) Q x) ?_
          rw [← Finset.sum_subset (Finset.range_mono (by omega : P.totalDegree + 1 ≤ D + 1))]
          · exact MvPolynomial.sum_homogeneousComponent P
          · intro d _ hd; rw [Finset.mem_range, not_lt] at hd
            exact MvPolynomial.homogeneousComponent_eq_zero d P (by omega)
    _ = f (K.realizationChart j ⟨x, hx⟩) := (hP x hx).symm

/-- Over `[Finite J]`, `PiecewisePolynomialRing K` admits an internal direct-sum decomposition
into homogeneous degree submodules. -/
theorem piecewisePoly_isInternal_homogeneousSubmodule [Finite J]
    (K : RationalConeComplex.{u, v, w} J) :
    DirectSum.IsInternal (piecewisePolyHomogeneousSubmodule K) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · -- Step 1: linear independence via `piecewisePolyHomogeneousComponent`.
    rw [iSupIndep_def]; intro d; rw [disjoint_iff_inf_le]; intro f ⟨hfd, hfne⟩
    have hkill : (⨆ k ≠ d, piecewisePolyHomogeneousSubmodule K k) ≤
        LinearMap.ker (piecewisePolyHomogeneousComponent K d) := by
      refine iSup₂_le fun k hkd h hhk ↦ ?_
      rw [LinearMap.mem_ker, piecewisePolyHomogeneousComponent_of_mem K hhk,
        ite_eq_right (fun h' ↦ False.elim (hkd h'.symm))]
    have hker := hkill hfne
    rw [LinearMap.mem_ker, piecewisePolyHomogeneousComponent_of_mem K hfd, ite_eq_left rfl]
      at hker
    exact hker
  · -- Step 2: finite decomposition via the global degree bound `D`.
    rw [eq_top_iff]; intro f _
    obtain ⟨D, hsum⟩ := piecewisePoly_eq_sum_homogeneousComponent K f
    rw [← hsum]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.mem_iSup_of_mem d (piecewisePolyHomogeneousComponent_mem K d f)

end ComplexPPGrading

end HomogeneousGrading

end PaperLib.AlgebraicGeometry.Toric
