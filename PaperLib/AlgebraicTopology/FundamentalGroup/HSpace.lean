/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.HSpace
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import Mathlib.GroupTheory.EckmannHilton
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Analysis.Complex.Circle

/-!
# H-Space Multiplication Bifunctors, Circle Winding Loops, and Serre's Eckmann–Hilton Theorem

Let `Y` be a topological H-space (`[TopologicalSpace Y] [HSpace Y]`) with continuous binary
multiplication `HSpace.hmul` (`y₁ ⋀ y₂`) and homotopy neutral element `HSpace.e`. Building on
`TauCeti.AlgebraicTopology.FundamentalGroupoid.HSpace` and
`TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup`, this module develops the
H-multiplication bifunctor on `FundamentalGroupoid Y`, explicit exponential winding loops on
`Circle`, and Serre's Eckmann–Hilton commutativity theorem for `FundamentalGroup Y`, all proved
under standard Lean axioms:

1. **Exponential winding loops and `π₁(S¹, 1) ≅ ℤ`**: for `n : ℤ`, the `n`-fold exponential
   loop `PaperLib.Circle.expWindingLoop n` (`t ↦ exp(2πint)` based at `1 : Circle`) has winding
   degree `n`, and sending `Multiplicative.ofAdd n` to its path-homotopy class defines an explicit
   group isomorphism `PaperLib.Circle.zpowersExpLoopEquiv` from `Multiplicative ℤ` to
   `FundamentalGroup Circle 1` inverse to `Circle.fundamentalGroupMulEquiv 1`.
2. **H-multiplication bifunctor and unitors**: `HSpace.pathHmul` assembles into a bifunctor
   `PaperLib.HSpace.hmulFunctor` factoring through `FundamentalGroupoidFunctor.prodToProdTop` and
   `FundamentalGroupoid.map HSpace.hmul`. Fixing either argument at `⟨HSpace.e⟩` yields
   endofunctors naturally isomorphic to `𝟭 (FundamentalGroupoid Y)` via the trace paths of
   `HSpace.eHmul` and `HSpace.hmulE`, coherent at `⟨HSpace.e⟩` with
   `eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e)`.
3. **Loop H-product and Serre's Eckmann–Hilton theorem**: transporting `HSpace.pathHmul` along
   `HSpace.hmul_e_e` (via `HSpace.loopHmul`) defines a unital binary operation
   `PaperLib.HSpace.loopProduct` on `FundamentalGroup Y HSpace.e` satisfying middle-four
   interchange with loop concatenation. By `EckmannHilton`, the two operations coincide and
   `FundamentalGroup Y y` is abelian at `HSpace.e`, across its path component, and globally when
   `Y` is path-connected, with nontriviality on `Metric.sphere (0 : ℂ) 1`.

## Main definitions

- `PaperLib.Circle.expWindingLoop`: the `n`-fold exponential winding loop `t ↦ exp(2πint)` based
  at `1 : Circle`.
- `PaperLib.Circle.zpowersExpLoopEquiv`: explicit group isomorphism
  `Multiplicative ℤ ≃* FundamentalGroup Circle 1` inverse to `Circle.fundamentalGroupMulEquiv 1`.
- `PaperLib.HSpace.hmulFunctor`: the H-multiplication bifunctor
  `FundamentalGroupoid Y × FundamentalGroupoid Y ⥤ FundamentalGroupoid Y`.
- `PaperLib.HSpace.leftUnitorNatIso`, `PaperLib.HSpace.rightUnitorNatIso`: explicit left and right
  unit natural isomorphisms on `FundamentalGroupoid Y` at `⟨HSpace.e⟩`.
- `PaperLib.HSpace.loopProduct`: the loop H-product on `FundamentalGroup Y HSpace.e`.
- `PaperLib.HSpace.fundamentalGroupCommGroup`,
  `PaperLib.HSpace.fundamentalGroupCommGroupOfJoined`,
  `PaperLib.HSpace.fundamentalGroupCommGroupOfPathConnected`: commutative group structures on
  `FundamentalGroup Y y` for an H-space `Y` (non-instance `def`s to avoid diamonds with
  `FundamentalGroup.instCommGroup`).

## Main results

- `PaperLib.Circle.expWindingLoop_apply`, `PaperLib.Circle.expWindingLoop_apply_coe`,
  `PaperLib.Circle.expWindingLoop_zero`, `PaperLib.Circle.expWindingLoop_one`,
  `PaperLib.Circle.expWindingLoop_neg`, `PaperLib.Circle.degree_expWindingLoop`,
  `PaperLib.Circle.zpowersExpLoopEquiv_ofAdd`, `PaperLib.Circle.zpowersExpLoopEquiv_symm_apply`,
  `PaperLib.Circle.zpowersExpLoopEquiv_symm_fromPath`,
  `PaperLib.Circle.zpowersExpLoopEquiv_eq_symm`,
  `PaperLib.Circle.fromPath_expWindingLoop_eq_zpow`: evaluation, degree, and generator properties
  of `PaperLib.Circle.expWindingLoop` and `PaperLib.Circle.zpowersExpLoopEquiv`.
- `PaperLib.HSpace.hmulFunctor_obj`, `PaperLib.HSpace.hmulFunctor_map`,
  `PaperLib.HSpace.hmulFunctor_eq_prodToProdTop_comp_map`: object/morphism formulas and product
  comparison factorization for `PaperLib.HSpace.hmulFunctor`.
- `PaperLib.HSpace.leftUnitorNatIso_hom_app`, `PaperLib.HSpace.leftUnitorNatIso_inv_app`,
  `PaperLib.HSpace.leftUnitorNatIso_hom_app_e`, `PaperLib.HSpace.leftUnitorNatIso_inv_app_e`,
  `PaperLib.HSpace.rightUnitorNatIso_hom_app`, `PaperLib.HSpace.rightUnitorNatIso_inv_app`,
  `PaperLib.HSpace.rightUnitorNatIso_hom_app_e`, `PaperLib.HSpace.rightUnitorNatIso_inv_app_e`,
  `PaperLib.HSpace.leftUnitorNatIso_hom_app_e_eq_rightUnitorNatIso_hom_app_e`: component formulas
  and basepoint coherence for the unitors.
- `PaperLib.HSpace.loopHmul_asHom`, `PaperLib.HSpace.one_loopHmul`,
  `PaperLib.HSpace.loopHmul_one`, `PaperLib.HSpace.loopHmul_mul_mul`: unit laws and middle-four
  interchange for `PaperLib.HSpace.loopProduct`.
- `PaperLib.HSpace.loopHmul_eq_mul`, `PaperLib.HSpace.fundamentalGroup_mul_comm`,
  `PaperLib.HSpace.fundamentalGroup_mul_comm_of_joined`,
  `PaperLib.HSpace.fundamentalGroup_mul_comm_of_pathConnected`: Serre's Eckmann–Hilton theorem at
  `HSpace.e`, on its path component, and on path-connected H-spaces.
- `PaperLib.HSpace.nontrivial_sphere_complex_one`,
  `PaperLib.HSpace.nontrivial_fundamentalGroup_sphere_complex_one`: nontriviality of the complex
  unit circle `Metric.sphere (0 : ℂ) 1` and its fundamental group at `HSpace.e`.

## References

* [J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*][serre1951] (1951), Ann. of
  Math. (2) 54, 425–505, doi:10.2307/1969485.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Section 1.1 (Theorem 1.7) and Section 3.C, ISBN 0-521-79540-0, Zbl 1044.55001.
* B. Eckmann and P. J. Hilton, *Group-like structures in general categories. I. Multiplications and
  comultiplications*, Math. Ann. 145 (1962), 227–255.

## Tags

H-space, fundamental group, fundamental groupoid, Eckmann–Hilton, winding number, circle
-/

public section

noncomputable section

open CategoryTheory
open scoped HSpaces

namespace PaperLib

universe u

/-! ### Exponential Winding Loops and the Fundamental Group of the Unit Circle -/

namespace Circle

/-- The `n`-fold exponential winding loop `t ↦ exp(2πint)` on `Circle` based at `1 : Circle`. -/
def expWindingLoop (n : ℤ) : Path (1 : _root_.Circle) 1 where
  toFun t := _root_.Circle.exp (2 * Real.pi * (n : ℝ) * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    exact _root_.Circle.exp_two_pi_mul_int n

/-- Pointwise evaluation of `PaperLib.Circle.expWindingLoop n` on `t : unitInterval`. -/
@[simp, grind =]
theorem expWindingLoop_apply (n : ℤ) (t : unitInterval) :
    expWindingLoop n t = _root_.Circle.exp (2 * Real.pi * (n : ℝ) * (t : ℝ)) := by
  rfl

/-- Evaluation of `PaperLib.Circle.expWindingLoop n t` in `ℂ` as `Complex.exp (2πint · I)`. -/
theorem expWindingLoop_apply_coe (n : ℤ) (t : unitInterval) :
    (expWindingLoop n t : ℂ) = Complex.exp (2 * Real.pi * (n : ℝ) * (t : ℝ) * Complex.I) := by
  simp [expWindingLoop_apply, _root_.Circle.coe_exp]

/-- The `0`-fold exponential winding loop is the constant path `Path.refl 1`. -/
@[simp, grind =]
theorem expWindingLoop_zero : expWindingLoop 0 = Path.refl 1 := by
  ext t
  simp

/-- The `1`-fold exponential winding loop coincides with `Circle.expLoop`. -/
@[simp, grind =]
theorem expWindingLoop_one : expWindingLoop 1 = _root_.Circle.expLoop := by
  ext t
  simp

/-- Reversing `PaperLib.Circle.expWindingLoop n` gives `PaperLib.Circle.expWindingLoop (-n)`. -/
theorem expWindingLoop_neg (n : ℤ) :
    expWindingLoop (-n) = (expWindingLoop n).symm := by
  refine Path.ext (funext fun t ↦ ?_)
  simp only [expWindingLoop_apply, Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq,
    Int.cast_neg]
  rw [mul_sub, mul_one, _root_.Circle.exp_sub, _root_.Circle.exp_two_pi_mul_int, one_div,
    ← _root_.Circle.exp_neg]
  congr 1
  ring

/-- The `n`-fold exponential winding loop `PaperLib.Circle.expWindingLoop n` has degree `n`. -/
@[simp, grind =]
theorem degree_expWindingLoop (n : ℤ) : _root_.Circle.degree (expWindingLoop n) = n :=
  _root_.Circle.degree_eq_of_sub_eq (expWindingLoop n)
    (θ := fun t : unitInterval ↦ 2 * Real.pi * (n : ℝ) * (t : ℝ))
    (by fun_prop) (fun _ ↦ rfl)
    (by simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, sub_zero]; ring)

/-- Explicit group isomorphism `Multiplicative ℤ ≃* FundamentalGroup Circle 1` sending
`Multiplicative.ofAdd n` to the path-homotopy class of the `n`-fold exponential winding loop
`PaperLib.Circle.expWindingLoop n`, with inverse `Circle.fundamentalGroupMulEquiv 1`. -/
def zpowersExpLoopEquiv : Multiplicative ℤ ≃* FundamentalGroup _root_.Circle 1 where
  toFun n := FundamentalGroup.fromPath (.mk (expWindingLoop n.toAdd))
  invFun := _root_.Circle.fundamentalGroupMulEquiv 1
  left_inv n := by
    dsimp only
    rw [_root_.Circle.fundamentalGroupMulEquiv_fromPath, degree_expWindingLoop, ofAdd_toAdd]
  right_inv γ := (_root_.Circle.fundamentalGroupMulEquiv 1).injective (by
    dsimp only
    rw [_root_.Circle.fundamentalGroupMulEquiv_fromPath, degree_expWindingLoop, ofAdd_toAdd])
  map_mul' m n := (_root_.Circle.fundamentalGroupMulEquiv 1).injective (by
    rw [MulEquiv.map_mul, _root_.Circle.fundamentalGroupMulEquiv_fromPath,
      _root_.Circle.fundamentalGroupMulEquiv_fromPath,
      _root_.Circle.fundamentalGroupMulEquiv_fromPath, degree_expWindingLoop,
      degree_expWindingLoop, degree_expWindingLoop, toAdd_mul, ofAdd_add])

/-- `PaperLib.Circle.zpowersExpLoopEquiv` sends `Multiplicative.ofAdd n` to the fundamental-group
element represented by `PaperLib.Circle.expWindingLoop n`. -/
@[simp, grind =]
theorem zpowersExpLoopEquiv_ofAdd (n : ℤ) :
    zpowersExpLoopEquiv (Multiplicative.ofAdd n) =
      FundamentalGroup.fromPath ⟦expWindingLoop n⟧ := by
  rfl

/-- The inverse of `PaperLib.Circle.zpowersExpLoopEquiv` agrees with
`Circle.fundamentalGroupMulEquiv 1`. -/
@[simp, grind =]
theorem zpowersExpLoopEquiv_symm_apply (γ : FundamentalGroup _root_.Circle 1) :
    zpowersExpLoopEquiv.symm γ = _root_.Circle.fundamentalGroupMulEquiv 1 γ := by
  rfl

/-- The inverse of `PaperLib.Circle.zpowersExpLoopEquiv` sends any loop class at `1 : Circle` to
its winding degree `Circle.degree`. -/
theorem zpowersExpLoopEquiv_symm_fromPath (γ : Path (1 : _root_.Circle) 1) :
    zpowersExpLoopEquiv.symm (FundamentalGroup.fromPath (.mk γ)) =
      Multiplicative.ofAdd (_root_.Circle.degree γ) :=
  _root_.Circle.fundamentalGroupMulEquiv_fromPath γ

/-- `PaperLib.Circle.zpowersExpLoopEquiv` coincides with
`(Circle.fundamentalGroupMulEquiv 1).symm`. -/
theorem zpowersExpLoopEquiv_eq_symm :
    zpowersExpLoopEquiv = (_root_.Circle.fundamentalGroupMulEquiv 1).symm :=
  MulEquiv.ext fun n ↦ (MulEquiv.eq_symm_apply (_root_.Circle.fundamentalGroupMulEquiv 1)).mpr
    (zpowersExpLoopEquiv.symm_apply_apply n)

/-- In `FundamentalGroup Circle 1`, the class of `PaperLib.Circle.expWindingLoop n` equals the
`n`-th integer power of the counterclockwise generator `Circle.expLoop`. -/
theorem fromPath_expWindingLoop_eq_zpow (n : ℤ) :
    FundamentalGroup.fromPath ⟦expWindingLoop n⟧ =
      (FundamentalGroup.fromPath ⟦_root_.Circle.expLoop⟧) ^ n := by
  rw [← zpowersExpLoopEquiv_ofAdd, ← expWindingLoop_one, ← zpowersExpLoopEquiv_ofAdd,
    ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

end Circle

namespace HSpace

/-! ### H-Space Multiplication Bifunctor and Unitors -/

section Bifunctor

variable (Y : Type u) [TopologicalSpace Y] [_root_.HSpace Y]

/-- The multiplication bifunctor `FundamentalGroupoid Y × FundamentalGroupoid Y ⥤
FundamentalGroupoid Y` of an H-space `Y`, sending `(x, y)` to `⟨x.as ⋀ y.as⟩` and a pair of
morphisms `(p, q)` to their pointwise H-product `HSpace.pathHmul p q`. -/
@[expose]
def hmulFunctor : FundamentalGroupoid Y × FundamentalGroupoid Y ⥤ FundamentalGroupoid Y where
  obj x := ⟨x.1.as ⋀ x.2.as⟩
  map pq := _root_.HSpace.pathHmul pq.1 pq.2
  map_id x := _root_.HSpace.pathHmul_id x.1.as x.2.as
  map_comp f g := _root_.HSpace.pathHmul_comp f.1 g.1 f.2 g.2

/-- Object formula for `PaperLib.HSpace.hmulFunctor Y` on pairs of objects. -/
@[simp, grind =]
theorem hmulFunctor_obj (x : FundamentalGroupoid Y × FundamentalGroupoid Y) :
    (hmulFunctor Y).obj x = ⟨x.1.as ⋀ x.2.as⟩ :=
  rfl

/-- Morphism formula for `PaperLib.HSpace.hmulFunctor Y` via `HSpace.pathHmul`. -/
@[simp, grind =]
theorem hmulFunctor_map {x y : FundamentalGroupoid Y × FundamentalGroupoid Y} (pq : x ⟶ y) :
    (hmulFunctor Y).map pq = _root_.HSpace.pathHmul pq.1 pq.2 :=
  rfl

/-- `PaperLib.HSpace.hmulFunctor Y` factors as the canonical product comparison functor
`FundamentalGroupoidFunctor.prodToProdTop` followed by `FundamentalGroupoid.map HSpace.hmul`. -/
theorem hmulFunctor_eq_prodToProdTop_comp_map :
    hmulFunctor Y =
      FundamentalGroupoidFunctor.prodToProdTop (TopCat.of Y) (TopCat.of Y) ⋙
        FundamentalGroupoid.map _root_.HSpace.hmul := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨p, q⟩
  refine heq_of_eq ?_
  have hprod :
      (FundamentalGroupoidFunctor.prodToProdTop (TopCat.of Y) (TopCat.of Y)).map
        (X := (x₁, x₂)) (Y := (y₁, y₂)) (p, q) = Path.Homotopic.prod p q :=
    FundamentalGroupoidFunctor.prodToProdTop_map (A := TopCat.of Y) (B := TopCat.of Y)
      (x₀ := x₁) (x₁ := y₁) (y₀ := x₂) (y₁ := y₂) p q
  refine Eq.trans ?_ (congrArg (FundamentalGroupoid.map _root_.HSpace.hmul).map hprod.symm)
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact _root_.HSpace.pathHmul_mk p q

/-- The left unit natural isomorphism on `FundamentalGroupoid Y` from left H-multiplication by
`⟨HSpace.e⟩` (`CategoryTheory.Prod.sectR ⟨HSpace.e⟩ (FundamentalGroupoid Y) ⋙ hmulFunctor Y`)
to `𝟭 (FundamentalGroupoid Y)`, whose component at `x` is `⟦HSpace.eHmul.evalAt x.as⟧`. -/
def leftUnitorNatIso :
    CategoryTheory.Prod.sectR ⟨(_root_.HSpace.e : Y)⟩ (FundamentalGroupoid Y) ⋙ hmulFunctor Y ≅
      𝟭 (FundamentalGroupoid Y) :=
  NatIso.ofComponents
    (fun x ↦ (Groupoid.isoEquivHom _ _).symm ⟦(_root_.HSpace.eHmul (X := Y)).evalAt x.as⟧)
    fun p ↦ _root_.HSpace.pathHmul_id_left_comp_evalAt_eHmul p

/-- Forward component of `PaperLib.HSpace.leftUnitorNatIso Y` at `x : FundamentalGroupoid Y`. -/
@[simp, grind =]
theorem leftUnitorNatIso_hom_app (x : FundamentalGroupoid Y) :
    (leftUnitorNatIso Y).hom.app x = ⟦(_root_.HSpace.eHmul (X := Y)).evalAt x.as⟧ := by
  rfl

/-- Inverse component of `PaperLib.HSpace.leftUnitorNatIso Y` at `x : FundamentalGroupoid Y`. -/
@[simp, grind =]
theorem leftUnitorNatIso_inv_app (x : FundamentalGroupoid Y) :
    (leftUnitorNatIso Y).inv.app x = ⟦((_root_.HSpace.eHmul (X := Y)).evalAt x.as).symm⟧ := by
  rfl

/-- Coherence of `PaperLib.HSpace.leftUnitorNatIso` at the neutral basepoint `⟨HSpace.e⟩`:
because `HSpace.eHmul` is relative to `{HSpace.e}`, its forward component at `⟨HSpace.e⟩` is the
canonical `eqToHom` along `HSpace.hmul_e_e`. -/
theorem leftUnitorNatIso_hom_app_e :
    (leftUnitorNatIso Y).hom.app ⟨_root_.HSpace.e⟩ =
      eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))) :=
  _root_.HSpace.mk_evalAt_eHmul_e

/-- Inverse coherence of `PaperLib.HSpace.leftUnitorNatIso` at `⟨HSpace.e⟩`: its inverse component
is `eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e).symm`. -/
theorem leftUnitorNatIso_inv_app_e :
    (leftUnitorNatIso Y).inv.app ⟨_root_.HSpace.e⟩ =
      eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))).symm := by
  rw [leftUnitorNatIso_inv_app,
    FundamentalGroupoid.eqToHom_eq (_root_.HSpace.hmul_e_e (X := Y)).symm]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  exact (_root_.HSpace.eHmul (X := Y)).eq_fst (unitInterval.symm t) rfl

/-- The right unit natural isomorphism on `FundamentalGroupoid Y` from right H-multiplication by
`⟨HSpace.e⟩` (`CategoryTheory.Prod.sectL (FundamentalGroupoid Y) ⟨HSpace.e⟩ ⋙ hmulFunctor Y`)
to `𝟭 (FundamentalGroupoid Y)`, whose component at `x` is `⟦HSpace.hmulE.evalAt x.as⟧`. -/
def rightUnitorNatIso :
    CategoryTheory.Prod.sectL (FundamentalGroupoid Y) ⟨(_root_.HSpace.e : Y)⟩ ⋙ hmulFunctor Y ≅
      𝟭 (FundamentalGroupoid Y) :=
  NatIso.ofComponents
    (fun x ↦ (Groupoid.isoEquivHom _ _).symm ⟦(_root_.HSpace.hmulE (X := Y)).evalAt x.as⟧)
    fun p ↦ _root_.HSpace.pathHmul_id_right_comp_evalAt_hmulE p

/-- Forward component of `PaperLib.HSpace.rightUnitorNatIso Y` at `x : FundamentalGroupoid Y`. -/
@[simp, grind =]
theorem rightUnitorNatIso_hom_app (x : FundamentalGroupoid Y) :
    (rightUnitorNatIso Y).hom.app x = ⟦(_root_.HSpace.hmulE (X := Y)).evalAt x.as⟧ := by
  rfl

/-- Inverse component of `PaperLib.HSpace.rightUnitorNatIso Y` at `x : FundamentalGroupoid Y`. -/
@[simp, grind =]
theorem rightUnitorNatIso_inv_app (x : FundamentalGroupoid Y) :
    (rightUnitorNatIso Y).inv.app x = ⟦((_root_.HSpace.hmulE (X := Y)).evalAt x.as).symm⟧ := by
  rfl

/-- Coherence of `PaperLib.HSpace.rightUnitorNatIso` at the neutral basepoint `⟨HSpace.e⟩`: its
forward component at `⟨HSpace.e⟩` is `eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e)`.
-/
theorem rightUnitorNatIso_hom_app_e :
    (rightUnitorNatIso Y).hom.app ⟨_root_.HSpace.e⟩ =
      eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))) :=
  _root_.HSpace.mk_evalAt_hmulE_e

/-- Inverse coherence of `PaperLib.HSpace.rightUnitorNatIso` at `⟨HSpace.e⟩`: its inverse
component is `eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e).symm`. -/
theorem rightUnitorNatIso_inv_app_e :
    (rightUnitorNatIso Y).inv.app ⟨_root_.HSpace.e⟩ =
      eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))).symm := by
  rw [rightUnitorNatIso_inv_app,
    FundamentalGroupoid.eqToHom_eq (_root_.HSpace.hmul_e_e (X := Y)).symm]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  exact (_root_.HSpace.hmulE (X := Y)).eq_fst (unitInterval.symm t) rfl

/-- At the neutral object `⟨HSpace.e⟩`, the left and right unitors of
`PaperLib.HSpace.hmulFunctor` have identical forward components. -/
theorem leftUnitorNatIso_hom_app_e_eq_rightUnitorNatIso_hom_app_e :
    (leftUnitorNatIso Y).hom.app ⟨_root_.HSpace.e⟩ =
      (rightUnitorNatIso Y).hom.app ⟨_root_.HSpace.e⟩ :=
  (leftUnitorNatIso_hom_app_e Y).trans (rightUnitorNatIso_hom_app_e Y).symm

end Bifunctor

/-! ### Loop H-Product and Serre's Eckmann–Hilton Theorem -/

section EckmannHilton

variable {Y : Type u} [TopologicalSpace Y] [_root_.HSpace Y]

/-- The loop H-product on `FundamentalGroup Y HSpace.e`, induced by `HSpace.loopHmul`
(equivalently, transporting `HSpace.pathHmul a.asHom b.asHom` along the basepoint equation
`HSpace.hmul_e_e : HSpace.e ⋀ HSpace.e = HSpace.e`). -/
def loopProduct (a b : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    FundamentalGroup Y (_root_.HSpace.e : Y) :=
  .of (_root_.HSpace.loopHmul a.asHom b.asHom)

/-- Underlying morphism in `FundamentalGroupoid Y` of `PaperLib.HSpace.loopProduct a b`. -/
@[simp, grind =]
theorem loopHmul_asHom (a b : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    (loopProduct a b).asHom =
      eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))).symm ≫
        _root_.HSpace.pathHmul a.asHom b.asHom ≫
        eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))) := by
  refine (_root_.HSpace.loopHmul_def a.asHom b.asHom).trans ?_
  let t : (⟨_root_.HSpace.e ⋀ _root_.HSpace.e⟩ : FundamentalGroupoid Y) ⟶ ⟨_root_.HSpace.e⟩ :=
    FundamentalGroupoid.fromPath ⟦(_root_.HSpace.eHmul (X := Y)).evalAt _root_.HSpace.e⟧
  have he : t = eqToHom (congrArg FundamentalGroupoid.mk (_root_.HSpace.hmul_e_e (X := Y))) :=
    _root_.HSpace.mk_evalAt_eHmul_e
  change CategoryTheory.inv t ≫ _root_.HSpace.pathHmul a.asHom b.asHom ≫ t = _
  rw [he, inv_eqToHom]

/-- Left unit law for `PaperLib.HSpace.loopProduct` on `FundamentalGroup Y HSpace.e`. -/
@[simp, grind =]
theorem one_loopHmul (a : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    loopProduct 1 a = a := by
  ext
  change _root_.HSpace.loopHmul (1 : FundamentalGroup Y (_root_.HSpace.e : Y)).asHom a.asHom =
    a.asHom
  rw [End.one_asHom, _root_.HSpace.loopHmul_id]

/-- Right unit law for `PaperLib.HSpace.loopProduct` on `FundamentalGroup Y HSpace.e`. -/
@[simp, grind =]
theorem loopHmul_one (a : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    loopProduct a 1 = a := by
  ext
  change _root_.HSpace.loopHmul a.asHom (1 : FundamentalGroup Y (_root_.HSpace.e : Y)).asHom =
    a.asHom
  rw [End.one_asHom, _root_.HSpace.loopHmul_eq_loop_comp, Category.comp_id]

/-- Middle-four interchange between `PaperLib.HSpace.loopProduct` and group multiplication in
`FundamentalGroup Y HSpace.e`. -/
theorem loopHmul_mul_mul (a b c d : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    loopProduct (a * b) (c * d) = loopProduct a c * loopProduct b d := by
  ext
  rw [End.mul_asHom, loopHmul_asHom, loopHmul_asHom, loopHmul_asHom,
    End.mul_asHom, End.mul_asHom, _root_.HSpace.pathHmul_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem isUnital_loopHmul :
    EckmannHilton.IsUnital (loopProduct (Y := Y)) 1 :=
  EckmannHilton.IsUnital.mk { left_id := one_loopHmul, right_id := loopHmul_one }

/-- **Serre's Eckmann–Hilton identity for H-spaces.** For any H-space `Y`, the pointwise
H-product `PaperLib.HSpace.loopProduct` on `FundamentalGroup Y HSpace.e` coincides with loop
concatenation multiplication. -/
theorem loopHmul_eq_mul (a b : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    loopProduct a b = a * b :=
  congrFun₂ (EckmannHilton.mul isUnital_loopHmul EckmannHilton.MulOneClass.isUnital
    loopHmul_mul_mul) a b

/-- **Serre's theorem: the fundamental group of an H-space at its neutral element is abelian.** -/
theorem fundamentalGroup_mul_comm (a b : FundamentalGroup Y (_root_.HSpace.e : Y)) :
    a * b = b * a :=
  (EckmannHilton.mul_comm isUnital_loopHmul EckmannHilton.MulOneClass.isUnital
    loopHmul_mul_mul).comm a b

variable (Y) in
/-- The commutative group structure on `FundamentalGroup Y HSpace.e` for an H-space `Y`. Defined
as a `def` rather than a global `instance` to avoid diamonds with
`FundamentalGroup.instCommGroup` on topological monoids. -/
@[expose, instance_reducible]
def fundamentalGroupCommGroup :
    CommGroup (FundamentalGroup Y (_root_.HSpace.e : Y)) :=
  { (inferInstance : Group (FundamentalGroup Y (_root_.HSpace.e : Y))) with
    mul_comm := fundamentalGroup_mul_comm }

/-- Commutativity of `FundamentalGroup Y y` at any point `y : Y` joined by a path to the neutral
element `HSpace.e`. -/
theorem fundamentalGroup_mul_comm_of_joined {y : Y} (hy : Joined _root_.HSpace.e y)
    (a b : FundamentalGroup Y y) : a * b = b * a := by
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath hy.somePath).symm.injective
  rw [map_mul, map_mul, fundamentalGroup_mul_comm]

/-- The commutative group structure on `FundamentalGroup Y y` for any basepoint `y` in the path
component of `HSpace.e`. -/
@[expose, instance_reducible]
def fundamentalGroupCommGroupOfJoined {y : Y} (hy : Joined _root_.HSpace.e y) :
    CommGroup (FundamentalGroup Y y) :=
  { (inferInstance : Group (FundamentalGroup Y y)) with
    mul_comm := fundamentalGroup_mul_comm_of_joined hy }

/-- In a path-connected H-space `Y`, the fundamental group `FundamentalGroup Y y` is commutative
at every basepoint `y : Y`. -/
theorem fundamentalGroup_mul_comm_of_pathConnected [PathConnectedSpace Y] {y : Y}
    (a b : FundamentalGroup Y y) : a * b = b * a :=
  fundamentalGroup_mul_comm_of_joined (PathConnectedSpace.joined _root_.HSpace.e y) a b

variable (Y) in
/-- The commutative group structure on `FundamentalGroup Y y` at any basepoint `y` of a
path-connected H-space `Y`. -/
@[expose, instance_reducible]
def fundamentalGroupCommGroupOfPathConnected [PathConnectedSpace Y] (y : Y) :
    CommGroup (FundamentalGroup Y y) :=
  { (inferInstance : Group (FundamentalGroup Y y)) with
    mul_comm := fundamentalGroup_mul_comm_of_pathConnected }

end EckmannHilton

/-! ### Complex Unit Circle Nontriviality and Non-Vacuity Witnesses -/

section Witness

/-- The complex unit circle `Metric.sphere (0 : ℂ) 1` is a nontrivial carrier. -/
theorem nontrivial_sphere_complex_one : Nontrivial (Metric.sphere (0 : ℂ) 1) :=
  ⟨⟨_root_.Circle.homeomorphSphere 1, _root_.Circle.homeomorphSphere (-1),
    _root_.Circle.homeomorphSphere.injective.ne (_root_.Circle.neg_ne_self 1).symm⟩⟩

/-- On the complex unit circle `Metric.sphere (0 : ℂ) 1` equipped with its topological-group
H-space structure (`IsTopologicalGroup.hSpace`), the fundamental group at `HSpace.e = 1` is
nontrivial (`π₁(S¹, 1) ≃* Multiplicative ℤ`). -/
theorem nontrivial_fundamentalGroup_sphere_complex_one :
    Nontrivial (FundamentalGroup (Metric.sphere (0 : ℂ) 1)
      (_root_.HSpace.e : Metric.sphere (0 : ℂ) 1)) := by
  have : Nontrivial (FundamentalGroup _root_.Circle 1) :=
    _root_.Circle.nontrivial_fundamentalGroup 1
  exact (FundamentalGroup.homeomorphMulEquivOfEq _root_.Circle.homeomorphSphere
    (Subtype.ext (_root_.Circle.coe_homeomorphSphere_apply 1) :
      _root_.Circle.homeomorphSphere 1 =
        (_root_.HSpace.e : Metric.sphere (0 : ℂ) 1))).symm.toEquiv.nontrivial

-- Non-vacuity and sanity witnesses: `Metric.sphere (0 : ℂ) 1` is a nontrivial H-space whose
-- fundamental group at `HSpace.e` is both nontrivial and abelian, and `expWindingLoop` realizes
-- integer winding numbers.
example :
    ∃ (Y : Type) (tY : TopologicalSpace Y) (hY : _root_.HSpace Y),
      Nontrivial Y ∧
        Nontrivial (@FundamentalGroup Y tY (@_root_.HSpace.e Y tY hY)) ∧
        ∀ a b : @FundamentalGroup Y tY (@_root_.HSpace.e Y tY hY), a * b = b * a :=
  ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance,
    nontrivial_sphere_complex_one, nontrivial_fundamentalGroup_sphere_complex_one,
    fundamentalGroup_mul_comm⟩

example :
    Circle.zpowersExpLoopEquiv (Multiplicative.ofAdd 2) =
      (FundamentalGroup.fromPath ⟦_root_.Circle.expLoop⟧) ^ (2 : ℤ) := by
  rw [Circle.zpowersExpLoopEquiv_ofAdd, Circle.fromPath_expWindingLoop_eq_zpow]

end Witness

end HSpace

end PaperLib

end

end
