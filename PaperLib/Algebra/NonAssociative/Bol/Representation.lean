module

public import PaperLib.Algebra.NonAssociative.Bol.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TraceForm

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Representations and Dual Representations of Lie Triple Systems and Bol Algebras

Representation theory of Lie triple systems and left Bol algebras over arbitrary
commutative rings `R`, their morphisms and equivalences, adjoint and coadjoint representations,
adjoint--coadjoint intertwining by quadratic forms, and sharp necessary and sufficient conditions
for dual representations:

1. **Representations and adjoint representation**: `PaperLib.LinearMap.IsLTSRepresentation`,
   `PaperLib.LinearMap.IsBolRepresentation`, `PaperLib.LinearMap.ltsRightMulMap`,
   `PaperLib.LinearMap.isLTSRepresentation_adjoint`,
   `PaperLib.LinearMap.isBolRepresentation_adjoint`.
2. **Representation morphisms and equivalences**: `PaperLib.BolAlgebra.BolRepHom`,
   `PaperLib.BolAlgebra.BolRepEquiv`, and equivalence transfer for `IsLTSRepresentation` and
   `IsBolRepresentation`.
3. **Dual representations and coadjoint representation**: `PaperLib.LinearMap.dualRho`,
   `PaperLib.LinearMap.dualThetaSwap`, `PaperLib.LinearMap.dualDtheta`,
   `PaperLib.LinearMap.isLTSRepresentation_dual`,
   `PaperLib.LinearMap.isBolRepresentation_coadjoint`, `PaperLib.BolAlgebra.bSharpBolRepHom`,
   `PaperLib.BolAlgebra.bSharpBolRepEquiv`, and
   `PaperLib.BolAlgebra.bSharpBolRepEquivOfFiniteDimensional`.
4. **Sharp characterization of dual Bol representations and $\mathfrak{sl}_2(\mathbb{R})$
   counterexample**: `PaperLib.LinearMap.IsDualCompatOne`,
   `PaperLib.LinearMap.IsDualCompatTwoSharp`, `PaperLib.LinearMap.IsDualCompatTwoStrong`,
   `PaperLib.LinearMap.isBolRepresentation_dual_iff`, and
   `PaperLib.BolAlgebra.sl2_dualCompat_sharp_not_strong`.

## Main declarations

* `PaperLib.LinearMap.IsLTSRepresentation`, `PaperLib.LinearMap.IsBolRepresentation`,
  `PaperLib.LinearMap.ltsRightMulMap`, `PaperLib.LinearMap.isLTSRepresentation_adjoint`,
  `PaperLib.LinearMap.isBolRepresentation_adjoint`
* `PaperLib.BolAlgebra.BolRepHom`, `PaperLib.BolAlgebra.BolRepEquiv`
* `PaperLib.LinearMap.dualRho`, `PaperLib.LinearMap.dualThetaSwap`,
  `PaperLib.LinearMap.dualDtheta`, `PaperLib.LinearMap.isLTSRepresentation_dual`,
  `PaperLib.LinearMap.isBolRepresentation_coadjoint`
* `PaperLib.BolAlgebra.bSharpBolRepHom`, `PaperLib.BolAlgebra.bSharpBolRepEquiv`,
  `PaperLib.BolAlgebra.bSharpBolRepEquivOfFiniteDimensional`
* `PaperLib.LinearMap.IsDualCompatOne`, `PaperLib.LinearMap.IsDualCompatTwoSharp`,
  `PaperLib.LinearMap.IsDualCompatTwoStrong`,
  `PaperLib.LinearMap.isBolRepresentation_dual_of_compat`,
  `PaperLib.LinearMap.isBolRepresentation_dual_iff`, `PaperLib.BolAlgebra.lieBolMul`,
  `PaperLib.BolAlgebra.lieBolTri`, `PaperLib.BolAlgebra.sl2_dualCompat_sharp_not_strong`
-/

public section

open _root_.LinearMap (BilinForm IsLieTripleSystem)

/-! ### Part 1: Representations of Lie Triple Systems and Left Bol Algebras -/

namespace PaperLib.LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

section RepresentationDefs

variable {R T V : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module R V]

/-- A *representation* of a Lie triple system `tri` on an `R`-module `V` consists of `R`-bilinear
maps `theta, Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V` obeying axioms (R1) and (R31)--(R33). -/
class IsLTSRepresentation (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) : Prop where
  /-- Relation `(R1)`: `Dtheta x y + theta x y - theta y x = 0`. -/
  dtheta_add_theta_sub : ∀ x y : T, Dtheta x y + theta x y - theta y x = 0
  /-- Relation `(R31)`: `[Dtheta u v, Dtheta x y] = Dtheta (tri u v x) y + Dtheta x (tri u v y)`.
  -/
  lie_dtheta_dtheta : ∀ u v x y : T,
    ⁅Dtheta u v, Dtheta x y⁆ = Dtheta (tri u v x) y + Dtheta x (tri u v y)
  /-- Relation `(R32)`: `[Dtheta u v, theta x y] = theta (tri u v x) y + theta x (tri u v y)`. -/
  lie_dtheta_theta : ∀ u v x y : T,
    ⁅Dtheta u v, theta x y⁆ = theta (tri u v x) y + theta x (tri u v y)
  /-- Relation `(R33)`:
  `theta u (tri x y z) = theta y z * theta u x - theta x z * theta u y + Dtheta x y * theta u z`.
  -/
  theta_tri : ∀ u x y z : T,
    theta u (tri x y z) =
      theta y z * theta u x - theta x z * theta u y + Dtheta x y * theta u z

theorem isLTSRepresentation_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsLTSRepresentation tri theta Dtheta ↔
      (∀ x y : T, Dtheta x y + theta x y - theta y x = 0) ∧
      (∀ u v x y : T, ⁅Dtheta u v, Dtheta x y⁆ = Dtheta (tri u v x) y + Dtheta x (tri u v y)) ∧
      (∀ u v x y : T, ⁅Dtheta u v, theta x y⁆ = theta (tri u v x) y + theta x (tri u v y)) ∧
      (∀ u x y z : T, theta u (tri x y z) =
        theta y z * theta u x - theta x z * theta u y + Dtheta x y * theta u z) :=
  ⟨fun h ↦ ⟨h.dtheta_add_theta_sub, h.lie_dtheta_dtheta, h.lie_dtheta_theta, h.theta_tri⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[grind =] theorem isLTSRepresentation_iff (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsLTSRepresentation tri theta Dtheta ↔
      (∀ x y : T, Dtheta x y + theta x y - theta y x = 0) ∧
      (∀ u v x y : T, ⁅Dtheta u v, Dtheta x y⁆ = Dtheta (tri u v x) y + Dtheta x (tri u v y)) ∧
      (∀ u v x y : T, ⁅Dtheta u v, theta x y⁆ = theta (tri u v x) y + theta x (tri u v y)) ∧
      (∀ u x y z : T, theta u (tri x y z) =
        theta y z * theta u x - theta x z * theta u y + Dtheta x y * theta u z) :=
  isLTSRepresentation_def tri theta Dtheta

/-- Expresses `Dtheta x y` as `theta y x - theta x y` from `(R1)`. -/
theorem IsLTSRepresentation.dtheta_eq {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} (h : IsLTSRepresentation tri theta Dtheta)
    (x y : T) : Dtheta x y = theta y x - theta x y := by
  have h1 := h.dtheta_add_theta_sub x y
  calc Dtheta x y = (Dtheta x y + theta x y - theta y x) + (theta y x - theta x y) := by abel
    _ = theta y x - theta x y := by rw [h1, zero_add]

/-- A *representation* of a left Bol algebra `(mul, tri)` on an `R`-module `V` consists of an
`R`-linear map `rho : T →ₗ[R] Module.End R V` and `R`-bilinear maps `theta, Dtheta` satisfying
`IsLTSRepresentation tri theta Dtheta` together with axioms (R21) and (R22). -/
class IsBolRepresentation (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) : Prop
    extends IsLTSRepresentation tri theta Dtheta where
  /-- Relation `(R21)`:
  `[Dtheta x y, rho z] = rho (tri x y z) + rho (mul x y) * rho z - theta z (mul x y)`. -/
  lie_dtheta_rho : ∀ x y z : T,
    ⁅Dtheta x y, rho z⁆ = rho (tri x y z) + rho (mul x y) * rho z - theta z (mul x y)
  /-- Relation `(R22)`:
  `theta x (mul y z) =
    rho y * theta x z - rho z * theta x y - (Dtheta y z - rho (mul y z)) * rho x`. -/
  theta_mul : ∀ x y z : T,
    theta x (mul y z) =
      rho y * theta x z - rho z * theta x y - (Dtheta y z - rho (mul y z)) * rho x

theorem isBolRepresentation_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsBolRepresentation mul tri rho theta Dtheta ↔
      IsLTSRepresentation tri theta Dtheta ∧
      (∀ x y z : T, ⁅Dtheta x y, rho z⁆ =
        rho (tri x y z) + rho (mul x y) * rho z - theta z (mul x y)) ∧
      (∀ x y z : T, theta x (mul y z) =
        rho y * theta x z - rho z * theta x y - (Dtheta y z - rho (mul y z)) * rho x) :=
  ⟨fun h ↦ ⟨h.toIsLTSRepresentation, h.lie_dtheta_rho, h.theta_mul⟩,
   fun ⟨h1, h2, h3⟩ ↦
     { toIsLTSRepresentation := h1, lie_dtheta_rho := h2, theta_mul := h3 }⟩

@[grind =] theorem isBolRepresentation_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (rho : T →ₗ[R] Module.End R V)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsBolRepresentation mul tri rho theta Dtheta ↔
      IsLTSRepresentation tri theta Dtheta ∧
      (∀ x y z : T, ⁅Dtheta x y, rho z⁆ =
        rho (tri x y z) + rho (mul x y) * rho z - theta z (mul x y)) ∧
      (∀ x y z : T, theta x (mul y z) =
        rho y * theta x z - rho z * theta x y - (Dtheta y z - rho (mul y z)) * rho x) :=
  isBolRepresentation_def mul tri rho theta Dtheta

/-- Bilinear right ternary operator `R : T →ₗ[R] T →ₗ[R] Module.End R T` sending `(u, v)` to
`w ↦ tri w u v`. -/
@[expose] def ltsRightMulMap (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    T →ₗ[R] T →ₗ[R] Module.End R T where
  toFun u :=
    { toFun := ltsRightMul tri u
      map_add' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ by simp [map_smul] }
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by simp [map_smul]

theorem ltsRightMulMap_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v : T) :
    ltsRightMulMap tri u v = ltsRightMul tri u v := rfl

@[simp, grind =] theorem ltsRightMulMap_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v w : T) :
    ltsRightMulMap tri u v w = tri w u v := rfl

/-- The adjoint representation `(T, ltsRightMulMap tri, ltsLeftMul tri)` of a Lie triple system.
-/
theorem isLTSRepresentation_adjoint (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) :
    IsLTSRepresentation tri (ltsRightMulMap tri) (ltsLeftMul tri) where
  dtheta_add_theta_sub x y := _root_.LinearMap.ext fun w ↦ by
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, ltsLeftMul_apply,
      ltsRightMulMap_apply, _root_.LinearMap.zero_apply]
    rw [hT.swap_left y w x, sub_neg_eq_add, add_right_comm, hT.2.1 x y w]
  lie_dtheta_dtheta u v x y := _root_.LinearMap.ext fun w ↦ by
    change tri u v (tri x y w) - tri x y (tri u v w) =
      tri (tri u v x) y w + tri x (tri u v y) w
    rw [hT.2.2 u v x y w]; abel
  lie_dtheta_theta u v x y := _root_.LinearMap.ext fun w ↦ by
    change tri u v (tri w x y) - tri (tri u v w) x y =
      tri w (tri u v x) y + tri w x (tri u v y)
    rw [hT.2.2 u v w x y]; abel
  theta_tri u x y z := _root_.LinearMap.ext fun w ↦ by
    change tri w u (tri x y z) =
      tri (tri w u x) y z - tri (tri w u y) x z + tri x y (tri w u z)
    rw [hT.2.2 w u x y z, hT.swap_left x (tri w u y) z]; abel

/-- The adjoint representation `(T, mul, ltsRightMulMap tri, ltsLeftMul tri)` of a left Bol
algebra. -/
theorem isBolRepresentation_adjoint (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    [hL : IsLeftBol mul tri] :
    IsBolRepresentation mul tri mul (ltsRightMulMap tri) (ltsLeftMul tri) := by
  refine { toIsLTSRepresentation :=
             isLTSRepresentation_adjoint tri hL.toIsLieTripleSystem,
           lie_dtheta_rho := fun x y z ↦ _root_.LinearMap.ext fun w ↦ ?_,
           theta_mul := fun x y z ↦ _root_.LinearMap.ext fun w ↦ ?_ }
  · change tri x y (mul z w) - mul z (tri x y w) =
      mul (tri x y z) w + mul (mul x y) (mul z w) - tri w z (mul x y)
    rw [hL.bol_id x y z w, hL.tri_skew_left z w (mul x y), hL.mul_skew (mul z w) (mul x y)]; abel
  · change tri w x (mul y z) =
      mul y (tri w x z) - mul z (tri w x y) - (tri y z (mul x w) - mul (mul y z) (mul x w))
    rw [hL.bol_id w x y z, hL.mul_skew (tri w x y) z, hL.mul_skew w x, map_neg, map_neg]; abel

end RepresentationDefs

end PaperLib.LinearMap

/-! ### Part 2: Morphisms and Equivalences of Bol Representations -/

namespace PaperLib.BolAlgebra

section RepHomAndEquiv

variable {R T V₁ V₂ V₃ V₄ : Type*} [CommRing R] [AddCommGroup T] [Module R T]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃] [AddCommGroup V₄] [Module R V₄]

/-- Bundled `R`-linear morphism of Bol representations intertwining `rho` and `theta`. -/
structure BolRepHom (rho₁ : T →ₗ[R] Module.End R V₁) (theta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁)
    (rho₂ : T →ₗ[R] Module.End R V₂) (theta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂)
    extends V₁ →ₗ[R] V₂ where
  /-- Intertwining with `rho`. -/
  map_rho' : ∀ (x : T) (v : V₁), toFun (rho₁ x v) = rho₂ x (toFun v)
  /-- Intertwining with `theta`. -/
  map_theta' : ∀ (x y : T) (v : V₁), toFun (theta₁ x y v) = theta₂ x y (toFun v)

namespace BolRepHom

variable {rho₁ : T →ₗ[R] Module.End R V₁} {theta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
variable {rho₂ : T →ₗ[R] Module.End R V₂} {theta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
variable {rho₃ : T →ₗ[R] Module.End R V₃} {theta₃ : T →ₗ[R] T →ₗ[R] Module.End R V₃}
variable {rho₄ : T →ₗ[R] Module.End R V₄} {theta₄ : T →ₗ[R] T →ₗ[R] Module.End R V₄}

attribute [coe] BolRepHom.toLinearMap

instance instCoeToLinearMap : CoeOut (BolRepHom rho₁ theta₁ rho₂ theta₂) (V₁ →ₗ[R] V₂) :=
  ⟨BolRepHom.toLinearMap⟩

instance instFunLike : FunLike (BolRepHom rho₁ theta₁ rho₂ theta₂) V₁ V₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact _root_.LinearMap.ext (congrFun h)

instance instLinearMapClass : LinearMapClass (BolRepHom rho₁ theta₁ rho₂ theta₂) R V₁ V₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : BolRepHom rho₁ theta₁ rho₂ theta₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : BolRepHom rho₁ theta₁ rho₂ theta₂) :
    ⇑(f : V₁ →ₗ[R] V₂) = f := rfl

@[simp, grind =] theorem map_rho (f : BolRepHom rho₁ theta₁ rho₂ theta₂) (x : T) (v : V₁) :
    f (rho₁ x v) = rho₂ x (f v) := f.map_rho' x v

@[simp, grind =] theorem map_theta (f : BolRepHom rho₁ theta₁ rho₂ theta₂) (x y : T) (v : V₁) :
    f (theta₁ x y v) = theta₂ x y (f v) := f.map_theta' x y v

@[ext] theorem ext {f g : BolRepHom rho₁ theta₁ rho₂ theta₂} (h : ∀ v : V₁, f v = g v) :
    f = g := DFunLike.ext f g h

/-- Automatic intertwining with `Dtheta` derived from `(R1)`. -/
theorem map_dtheta {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁} {Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (h1 : PaperLib.LinearMap.IsLTSRepresentation tri theta₁ Dtheta₁)
    (h2 : PaperLib.LinearMap.IsLTSRepresentation tri theta₂ Dtheta₂)
    (f : BolRepHom rho₁ theta₁ rho₂ theta₂) (x y : T) (v : V₁) :
    f (Dtheta₁ x y v) = Dtheta₂ x y (f v) := by
  rw [h1.dtheta_eq, h2.dtheta_eq, _root_.LinearMap.sub_apply, _root_.LinearMap.sub_apply, map_sub,
    f.map_theta, f.map_theta]

/-- Identity `BolRepHom`. -/
@[expose] def id : BolRepHom rho₁ theta₁ rho₁ theta₁ :=
  ⟨_root_.LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

instance instZero : Zero (BolRepHom rho₁ theta₁ rho₂ theta₂) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩

instance instInhabited : Inhabited (BolRepHom rho₁ theta₁ rho₂ theta₂) := ⟨0⟩

/-- Composition of `BolRepHom`s. -/
@[expose] def comp (f : BolRepHom rho₂ theta₂ rho₃ theta₃)
    (g : BolRepHom rho₁ theta₁ rho₂ theta₂) :
    BolRepHom rho₁ theta₁ rho₃ theta₃ :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

@[simp] theorem id_apply (v : V₁) : (id : BolRepHom rho₁ theta₁ rho₁ theta₁) v = v := rfl

@[simp] theorem zero_apply (v : V₁) : (0 : BolRepHom rho₁ theta₁ rho₂ theta₂) v = 0 := rfl

@[simp] theorem comp_apply (f : BolRepHom rho₂ theta₂ rho₃ theta₃)
    (g : BolRepHom rho₁ theta₁ rho₂ theta₂) (v : V₁) : f.comp g v = f (g v) := rfl

@[simp] theorem comp_id (f : BolRepHom rho₁ theta₁ rho₂ theta₂) : f.comp id = f := rfl

@[simp] theorem id_comp (f : BolRepHom rho₁ theta₁ rho₂ theta₂) : id.comp f = f := rfl

theorem comp_assoc (f : BolRepHom rho₃ theta₃ rho₄ theta₄)
    (g : BolRepHom rho₂ theta₂ rho₃ theta₃) (h : BolRepHom rho₁ theta₁ rho₂ theta₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

end BolRepHom

/-- Bundled `R`-linear equivalence of Bol representations intertwining `rho` and `theta`. -/
structure BolRepEquiv (rho₁ : T →ₗ[R] Module.End R V₁) (theta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁)
    (rho₂ : T →ₗ[R] Module.End R V₂) (theta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂)
    extends V₁ ≃ₗ[R] V₂ where
  /-- Intertwining with `rho`. -/
  map_rho' : ∀ (x : T) (v : V₁), toFun (rho₁ x v) = rho₂ x (toFun v)
  /-- Intertwining with `theta`. -/
  map_theta' : ∀ (x y : T) (v : V₁), toFun (theta₁ x y v) = theta₂ x y (toFun v)

namespace BolRepEquiv

variable {rho₁ : T →ₗ[R] Module.End R V₁} {theta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
variable {rho₂ : T →ₗ[R] Module.End R V₂} {theta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
variable {rho₃ : T →ₗ[R] Module.End R V₃} {theta₃ : T →ₗ[R] T →ₗ[R] Module.End R V₃}

/-- Underlying `BolRepHom` of a `BolRepEquiv`. -/
@[expose] def toBolRepHom (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) :
    BolRepHom rho₁ theta₁ rho₂ theta₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_rho', e.map_theta'⟩

attribute [coe] BolRepEquiv.toLinearEquiv
instance instCoeToLinearEquiv : CoeOut (BolRepEquiv rho₁ theta₁ rho₂ theta₂) (V₁ ≃ₗ[R] V₂) :=
  ⟨BolRepEquiv.toLinearEquiv⟩

instance instEquivLike : EquivLike (BolRepEquiv rho₁ theta₁ rho₂ theta₂) V₁ V₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

instance instLinearEquivClass : LinearEquivClass (BolRepEquiv rho₁ theta₁ rho₂ theta₂) R V₁ V₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) :
    ⇑(e : V₁ ≃ₗ[R] V₂) = e := rfl

@[simp] theorem coe_toBolRepHom (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) :
    ⇑e.toBolRepHom = e := rfl

@[simp, grind =] theorem map_rho (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (x : T) (v : V₁) :
    e (rho₁ x v) = rho₂ x (e v) := e.map_rho' x v

@[simp, grind =] theorem map_theta (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (x y : T) (v : V₁) :
    e (theta₁ x y v) = theta₂ x y (e v) := e.map_theta' x y v

@[ext] theorem ext {e₁ e₂ : BolRepEquiv rho₁ theta₁ rho₂ theta₂} (h : ∀ v : V₁, e₁ v = e₂ v) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Identity `BolRepEquiv`. -/
@[expose] def refl : BolRepEquiv rho₁ theta₁ rho₁ theta₁ :=
  ⟨LinearEquiv.refl R V₁, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

instance instInhabited : Inhabited (BolRepEquiv rho₁ theta₁ rho₁ theta₁) := ⟨refl⟩

@[simp] theorem refl_apply (v : V₁) : (refl : BolRepEquiv rho₁ theta₁ rho₁ theta₁) v = v := rfl

/-- Inverse of a `BolRepEquiv`. -/
@[expose, symm] def symm (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) :
    BolRepEquiv rho₂ theta₂ rho₁ theta₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rho' x v := e.toLinearEquiv.injective <| by
    have hv : e (e.toLinearEquiv.symm v) = v := e.toLinearEquiv.apply_symm_apply v
    have hrv : e (e.toLinearEquiv.symm (rho₂ x v)) = rho₂ x v :=
      e.toLinearEquiv.apply_symm_apply (rho₂ x v)
    change e (e.toLinearEquiv.symm (rho₂ x v)) = e (rho₁ x (e.toLinearEquiv.symm v))
    rw [hrv, e.map_rho, hv]
  map_theta' x y v := e.toLinearEquiv.injective <| by
    have hv : e (e.toLinearEquiv.symm v) = v := e.toLinearEquiv.apply_symm_apply v
    have htv : e (e.toLinearEquiv.symm (theta₂ x y v)) = theta₂ x y v :=
      e.toLinearEquiv.apply_symm_apply (theta₂ x y v)
    change e (e.toLinearEquiv.symm (theta₂ x y v)) = e (theta₁ x y (e.toLinearEquiv.symm v))
    rw [htv, e.map_theta, hv]

@[simp] theorem symm_apply_apply (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (v : V₁) :
    e.symm (e v) = v := e.toLinearEquiv.symm_apply_apply v

@[simp] theorem apply_symm_apply (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (v : V₂) :
    e (e.symm v) = v := e.toLinearEquiv.apply_symm_apply v

@[simp] theorem toLinearEquiv_symm (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) :
    (e.symm : V₂ ≃ₗ[R] V₁) = (e : V₁ ≃ₗ[R] V₂).symm := rfl

theorem symm_apply (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (v : V₂) :
    e.symm v = e.toLinearEquiv.symm v := rfl

@[simp] theorem symm_symm (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl : BolRepEquiv rho₁ theta₁ rho₁ theta₁).symm = refl := rfl

@[simp] theorem toBolRepHom_refl :
    (refl : BolRepEquiv rho₁ theta₁ rho₁ theta₁).toBolRepHom = BolRepHom.id := rfl

theorem toBolRepHom_apply (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (v : V₁) :
    e.toBolRepHom v = e v := rfl

/-- Composition of `BolRepEquiv`s (diagrammatic order `trans`). -/
@[expose, trans] def trans (e₁ : BolRepEquiv rho₁ theta₁ rho₂ theta₂)
    (e₂ : BolRepEquiv rho₂ theta₂ rho₃ theta₃) : BolRepEquiv rho₁ theta₁ rho₃ theta₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : BolRepEquiv rho₁ theta₁ rho₂ theta₂)
    (e₂ : BolRepEquiv rho₂ theta₂ rho₃ theta₃) (v : V₁) : (e₁.trans e₂) v = e₂ (e₁ v) := rfl

@[simp] theorem toBolRepHom_trans (e₁ : BolRepEquiv rho₁ theta₁ rho₂ theta₂)
    (e₂ : BolRepEquiv rho₂ theta₂ rho₃ theta₃) :
    (e₁.trans e₂).toBolRepHom = e₂.toBolRepHom.comp e₁.toBolRepHom := rfl

/-- Automatic intertwining of `BolRepEquiv` with `Dtheta` derived from `(R1)`. -/
theorem map_dtheta {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁} {Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (h1 : PaperLib.LinearMap.IsLTSRepresentation tri theta₁ Dtheta₁)
    (h2 : PaperLib.LinearMap.IsLTSRepresentation tri theta₂ Dtheta₂)
    (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂) (x y : T) (v : V₁) :
    e (Dtheta₁ x y v) = Dtheta₂ x y (e v) :=
  e.toBolRepHom.map_dtheta h1 h2 x y v

end BolRepEquiv

end RepHomAndEquiv

end PaperLib.BolAlgebra

namespace PaperLib.LinearMap

section EquivalenceTransfer

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R T V₁ V₂ : Type*} [CommRing R] [AddCommGroup T] [Module R T]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

private lemma isLTSRepresentation_of_linearEquiv
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {theta₁ Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
    {theta₂ Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (e : V₁ ≃ₗ[R] V₂)
    (ht : ∀ (x y : T) (v : V₁), e (theta₁ x y v) = theta₂ x y (e v))
    (hd : ∀ (x y : T) (v : V₁), e (Dtheta₁ x y v) = Dtheta₂ x y (e v))
    (h : IsLTSRepresentation tri theta₁ Dtheta₁) : IsLTSRepresentation tri theta₂ Dtheta₂ := by
  have hts : ∀ (x y : T) (w : V₂), theta₂ x y w = e (theta₁ x y (e.symm w)) := fun x y w ↦ by
    rw [ht x y (e.symm w), e.apply_symm_apply]
  have hds : ∀ (x y : T) (w : V₂), Dtheta₂ x y w = e (Dtheta₁ x y (e.symm w)) := fun x y w ↦ by
    rw [hd x y (e.symm w), e.apply_symm_apply]
  refine ⟨fun x y ↦ _root_.LinearMap.ext fun w ↦ ?_,
    fun u v x y ↦ _root_.LinearMap.ext fun w ↦ ?_,
    fun u v x y ↦ _root_.LinearMap.ext fun w ↦ ?_,
    fun u x y z ↦ _root_.LinearMap.ext fun w ↦ ?_⟩
  · have h1 := congrArg (fun E : Module.End R V₁ ↦ e (E (e.symm w)))
      (h.dtheta_add_theta_sub x y)
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, map_sub, map_add,
      _root_.LinearMap.zero_apply, map_zero] at h1
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
      _root_.LinearMap.zero_apply, hds, hts, h1]
  · have h31 := congrArg (fun E : Module.End R V₁ ↦ e (E (e.symm w)))
      (h.lie_dtheta_dtheta u v x y)
    simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
      _root_.LinearMap.add_apply, map_sub, map_add] at h31
    simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
      _root_.LinearMap.add_apply, hds, e.symm_apply_apply, h31]
  · have h32 := congrArg (fun E : Module.End R V₁ ↦ e (E (e.symm w))) (h.lie_dtheta_theta u v x y)
    simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
      _root_.LinearMap.add_apply, map_sub, map_add] at h32
    simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
      _root_.LinearMap.add_apply, hds, hts, e.symm_apply_apply, h32]
  · have h33 := congrArg (fun E : Module.End R V₁ ↦ e (E (e.symm w))) (h.theta_tri u x y z)
    simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, map_sub,
      map_add] at h33
    simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, hds, hts,
      e.symm_apply_apply, h33]

/-- Equivalence transfer for Lie triple system representations across any `V₁ ≃ₗ[R] V₂`. -/
theorem isLTSRepresentation_iff_of_linearEquiv
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {theta₁ Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
    {theta₂ Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (e : V₁ ≃ₗ[R] V₂)
    (ht : ∀ (x y : T) (v : V₁), e (theta₁ x y v) = theta₂ x y (e v))
    (hd : ∀ (x y : T) (v : V₁), e (Dtheta₁ x y v) = Dtheta₂ x y (e v)) :
    IsLTSRepresentation tri theta₁ Dtheta₁ ↔ IsLTSRepresentation tri theta₂ Dtheta₂ :=
  ⟨isLTSRepresentation_of_linearEquiv e ht hd,
   isLTSRepresentation_of_linearEquiv e.symm
     (fun x y w ↦ e.injective (by rw [e.apply_symm_apply, ht, e.apply_symm_apply]))
     (fun x y w ↦ e.injective (by rw [e.apply_symm_apply, hd, e.apply_symm_apply]))⟩

private lemma isBolRepresentation_of_linearEquiv
    {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {rho₁ : T →ₗ[R] Module.End R V₁} {theta₁ Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
    {rho₂ : T →ₗ[R] Module.End R V₂} {theta₂ Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (e : V₁ ≃ₗ[R] V₂)
    (hr : ∀ (x : T) (v : V₁), e (rho₁ x v) = rho₂ x (e v))
    (ht : ∀ (x y : T) (v : V₁), e (theta₁ x y v) = theta₂ x y (e v))
    (hd : ∀ (x y : T) (v : V₁), e (Dtheta₁ x y v) = Dtheta₂ x y (e v))
    (h : IsBolRepresentation mul tri rho₁ theta₁ Dtheta₁) :
    IsBolRepresentation mul tri rho₂ theta₂ Dtheta₂ := by
  have hrs : ∀ (x : T) (w : V₂), rho₂ x w = e (rho₁ x (e.symm w)) := fun x w ↦ by
    rw [hr x (e.symm w), e.apply_symm_apply]
  have hts : ∀ (x y : T) (w : V₂), theta₂ x y w = e (theta₁ x y (e.symm w)) := fun x y w ↦ by
    rw [ht x y (e.symm w), e.apply_symm_apply]
  have hds : ∀ (x y : T) (w : V₂), Dtheta₂ x y w = e (Dtheta₁ x y (e.symm w)) := fun x y w ↦ by
    rw [hd x y (e.symm w), e.apply_symm_apply]
  refine { toIsLTSRepresentation :=
             isLTSRepresentation_of_linearEquiv e ht hd h.toIsLTSRepresentation,
           lie_dtheta_rho := fun x y z ↦ _root_.LinearMap.ext fun w ↦ ?_,
           theta_mul := fun x y z ↦ _root_.LinearMap.ext fun w ↦ ?_ }
  · have h21 := congrArg (fun E : Module.End R V₁ ↦ e (E (e.symm w))) (h.lie_dtheta_rho x y z)
    simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
      _root_.LinearMap.add_apply, map_sub, map_add] at h21
    simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
      _root_.LinearMap.add_apply, hds, hrs, hts, e.symm_apply_apply, h21]
  · have h22 := congrArg (fun E : Module.End R V₁ ↦ e (E (e.symm w))) (h.theta_mul x y z)
    simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, map_sub] at h22
    simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, hts, hrs, hds,
      e.symm_apply_apply, h22]

/-- Equivalence transfer for left Bol representations across any `V₁ ≃ₗ[R] V₂`. -/
theorem isBolRepresentation_iff_of_linearEquiv
    {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {rho₁ : T →ₗ[R] Module.End R V₁} {theta₁ Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
    {rho₂ : T →ₗ[R] Module.End R V₂} {theta₂ Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (e : V₁ ≃ₗ[R] V₂)
    (hr : ∀ (x : T) (v : V₁), e (rho₁ x v) = rho₂ x (e v))
    (ht : ∀ (x y : T) (v : V₁), e (theta₁ x y v) = theta₂ x y (e v))
    (hd : ∀ (x y : T) (v : V₁), e (Dtheta₁ x y v) = Dtheta₂ x y (e v)) :
    IsBolRepresentation mul tri rho₁ theta₁ Dtheta₁ ↔
      IsBolRepresentation mul tri rho₂ theta₂ Dtheta₂ :=
  ⟨isBolRepresentation_of_linearEquiv e hr ht hd,
   isBolRepresentation_of_linearEquiv e.symm
     (fun x w ↦ e.injective (by rw [e.apply_symm_apply, hr, e.apply_symm_apply]))
     (fun x y w ↦ e.injective (by rw [e.apply_symm_apply, ht, e.apply_symm_apply]))
     (fun x y w ↦ e.injective (by rw [e.apply_symm_apply, hd, e.apply_symm_apply]))⟩

end EquivalenceTransfer

end PaperLib.LinearMap

namespace PaperLib.BolAlgebra

/-- Equivalence transfer for `PaperLib.LinearMap.IsBolRepresentation` along a `BolRepEquiv`
satisfying `Dtheta` intertwining. -/
theorem BolRepEquiv.isBolRepresentation_iff {R T V₁ V₂ : Type*} [CommRing R] [AddCommGroup T]
    [Module R T] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {rho₁ : T →ₗ[R] Module.End R V₁} {theta₁ Dtheta₁ : T →ₗ[R] T →ₗ[R] Module.End R V₁}
    {rho₂ : T →ₗ[R] Module.End R V₂} {theta₂ Dtheta₂ : T →ₗ[R] T →ₗ[R] Module.End R V₂}
    (e : BolRepEquiv rho₁ theta₁ rho₂ theta₂)
    (hd : ∀ (x y : T) (v : V₁), e (Dtheta₁ x y v) = Dtheta₂ x y (e v)) :
    PaperLib.LinearMap.IsBolRepresentation mul tri rho₁ theta₁ Dtheta₁ ↔
      PaperLib.LinearMap.IsBolRepresentation mul tri rho₂ theta₂ Dtheta₂ :=
  PaperLib.LinearMap.isBolRepresentation_iff_of_linearEquiv e.toLinearEquiv e.map_rho' e.map_theta'
    hd

end PaperLib.BolAlgebra

/-! ### Part 3: Dual Representations, Coadjoint Representation, and Adjoint Isomorphism -/

namespace PaperLib.LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

section DualAndCoadjoint

variable {R T V : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module R V]

/-- Dual action map `rho* : T →ₗ[R] Module.End R (Module.Dual R V)` given by
`rho* x f v = -f (rho x v)`. -/
@[expose] def dualRho (rho : T →ₗ[R] Module.End R V) :
    T →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x := -(rho x).dualMap
  map_add' x y := by ext f v; simp [map_add]; abel
  map_smul' r x := by ext f v; simp [map_smul]

theorem dualRho_def (rho : T →ₗ[R] Module.End R V) (x : T) (f : Module.Dual R V) :
    dualRho rho x f = -(f.comp (rho x)) := rfl

@[simp, grind =] theorem dualRho_apply_apply (rho : T →ₗ[R] Module.End R V) (x : T)
    (f : Module.Dual R V) (v : V) : dualRho rho x f v = -f (rho x v) := rfl

/-- Dual switched action `(-theta* ι)(x, y)(f) = f ∘ theta y x`. -/
@[expose] def dualThetaSwap (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    T →ₗ[R] T →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x :=
    { toFun := fun y ↦ (theta y x).dualMap
      map_add' := fun _ _ ↦ by ext f v; simp [map_add]
      map_smul' := fun _ _ ↦ by ext f v; simp [map_smul] }
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    _root_.LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    _root_.LinearMap.ext fun _ ↦ by simp [map_smul]

theorem dualThetaSwap_def (theta : T →ₗ[R] T →ₗ[R] Module.End R V) (x y : T)
    (f : Module.Dual R V) : dualThetaSwap theta x y f = f.comp (theta y x) := rfl

@[simp, grind =] theorem dualThetaSwap_apply_apply (theta : T →ₗ[R] T →ₗ[R] Module.End R V)
    (x y : T) (f : Module.Dual R V) (v : V) : dualThetaSwap theta x y f v = f (theta y x v) := rfl

/-- Dual derivation operator `Dtheta*(x, y)(f) = -(f ∘ Dtheta x y)`. -/
@[expose] def dualDtheta (Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    T →ₗ[R] T →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x :=
    { toFun := fun y ↦ -(Dtheta x y).dualMap
      map_add' := fun _ _ ↦ by ext f v; simp [map_add]; abel
      map_smul' := fun _ _ ↦ by ext f v; simp [map_smul] }
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    _root_.LinearMap.ext fun _ ↦ by simp [map_add]; abel
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    _root_.LinearMap.ext fun _ ↦ by simp [map_smul]

theorem dualDtheta_def (Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) (x y : T)
    (f : Module.Dual R V) : dualDtheta Dtheta x y f = -(f.comp (Dtheta x y)) := rfl

@[simp, grind =] theorem dualDtheta_apply_apply (Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V)
    (x y : T) (f : Module.Dual R V) (v : V) : dualDtheta Dtheta x y f v = -f (Dtheta x y v) := rfl

/-- Compatibility `Dtheta* x y = (-theta* ι)(y, x) - (-theta* ι)(x, y)` whenever `(R1)` holds. -/
theorem dualDtheta_eq_of_isLTSRepresentation {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} (h : IsLTSRepresentation tri theta Dtheta)
    (x y : T) : dualDtheta Dtheta x y = dualThetaSwap theta y x - dualThetaSwap theta x y := by
  ext f v
  have h1 := congrArg (fun E : Module.End R V ↦ f (E v)) (h.dtheta_eq x y)
  simp only [_root_.LinearMap.sub_apply, map_sub] at h1
  simp only [dualDtheta_apply_apply, _root_.LinearMap.sub_apply, dualThetaSwap_apply_apply, h1]
  abel

/-- Every representation `(V, theta, Dtheta)` of a Lie triple system induces a dual
representation `(Module.Dual R V, dualThetaSwap theta, dualDtheta Dtheta)`. -/
theorem isLTSRepresentation_dual {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} (h : IsLTSRepresentation tri theta Dtheta) :
    IsLTSRepresentation tri (dualThetaSwap theta) (dualDtheta Dtheta) where
  dtheta_add_theta_sub x y := by
    rw [dualDtheta_eq_of_isLTSRepresentation h x y]; abel
  lie_dtheta_dtheta u v x y := _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun w ↦ by
    have hbr : ∀ A B : Module.End R (Module.Dual R V), ⁅A, B⁆ f w = A (B f) w - B (A f) w :=
      fun _ _ ↦ rfl
    have h31 := congrArg (fun E : Module.End R V ↦ f (E w)) (h.lie_dtheta_dtheta u v x y)
    simp only [Ring.lie_def, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
      mul_apply_eq_comp, map_sub, map_add] at h31
    simp only [hbr, _root_.LinearMap.add_apply, dualDtheta_apply_apply, neg_neg]
    rw [show f (Dtheta x y (Dtheta u v w)) - f (Dtheta u v (Dtheta x y w)) =
        -(f (Dtheta u v (Dtheta x y w)) - f (Dtheta x y (Dtheta u v w))) by abel, h31]
    abel
  lie_dtheta_theta u v x y := _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun w ↦ by
    have hbr : ∀ A B : Module.End R (Module.Dual R V), ⁅A, B⁆ f w = A (B f) w - B (A f) w :=
      fun _ _ ↦ rfl
    have h32 := congrArg (fun E : Module.End R V ↦ f (E w)) (h.lie_dtheta_theta u v y x)
    simp only [Ring.lie_def, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
      mul_apply_eq_comp, map_sub, map_add] at h32
    simp only [hbr, _root_.LinearMap.add_apply, dualDtheta_apply_apply, dualThetaSwap_apply_apply]
    rw [show -f (theta y x (Dtheta u v w)) - -f (Dtheta u v (theta y x w)) =
        f (Dtheta u v (theta y x w)) - f (theta y x (Dtheta u v w)) by abel, h32]
    abel
  theta_tri u x y z := _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun w ↦ by
    have h32 := h.lie_dtheta_theta x y z u
    have h33 := h.theta_tri z x y u
    have hcomb : theta (tri x y z) u =
        theta x u * theta z y - theta y u * theta z x - theta z u * Dtheta x y := by
      have h0 : theta (tri x y z) u =
          Dtheta x y * theta z u - theta z u * Dtheta x y - theta z (tri x y u) := by
        rw [← Ring.lie_def, h32]; abel
      rw [h0, h33]; abel
    have hf := congrArg (fun E : Module.End R V ↦ f (E w)) hcomb
    simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, map_sub] at hf
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.sub_apply, mul_apply_eq_comp,
      dualThetaSwap_apply_apply, dualDtheta_apply_apply]
    rw [hf]
    abel

/-- **Coadjoint representation of a quadratic Bol algebra** (without finite-dimensionality or field
hypotheses): if `(mul, tri, b)` is a quadratic left Bol algebra, then
`(Module.Dual R T, dualRho mul, dualThetaSwap (ltsRightMulMap tri), dualDtheta (ltsLeftMul tri))`
is a representation of `(mul, tri)`. -/
theorem isBolRepresentation_coadjoint (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    [hL : IsLeftBol mul tri] {b : BilinForm R T} [hb : IsQuadraticBol mul tri b] :
    IsBolRepresentation mul tri (dualRho mul) (dualThetaSwap (ltsRightMulMap tri))
      (dualDtheta (ltsLeftMul tri)) := by
  have hadj := isBolRepresentation_adjoint mul tri
  have hbl := hb.tri_leftInv
  have hbmul : ∀ a v w : T, b v (mul a w) = -b (mul a v) w := fun a v w ↦ by
    rw [hb.mul_assoc.apply_skew hL.mul_skew a v w, neg_neg]
  have hbL : ∀ x y v w : T, b v (tri x y w) = -b (tri x y v) w := fun x y v w ↦ by
    rw [hbl x y v w, neg_neg]
  have hbR : ∀ a c v w : T, b v (tri w a c) = b (tri v c a) w := fun a c v w ↦ by
    calc b v (tri w a c) = b (tri w a c) v := hb.isSymm.eq _ _
      _ = b (tri c v w) a := hb.tri_rightInv w a c v
      _ = -b (tri v c w) a := by rw [hL.tri_skew_left v c w, map_neg, _root_.LinearMap.neg_apply]
      _ = -b (tri w a v) c := by rw [hb.tri_rightInv v c w a]
      _ = -(-b (tri a w v) c) := by
        rw [hL.tri_skew_left a w v, map_neg, _root_.LinearMap.neg_apply]
      _ = b (tri a w v) c := neg_neg _
      _ = b (tri v c a) w := hb.tri_rightInv a w v c
  refine { toIsLTSRepresentation := isLTSRepresentation_dual hadj.toIsLTSRepresentation,
           lie_dtheta_rho := fun x y z ↦
             _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun u ↦ ?_,
           theta_mul := fun x y z ↦
             _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun u ↦ ?_ }
  · have he1 :
        mul z (tri x y u) - tri x y (mul z u) + mul (tri x y z) u - mul z (mul (mul x y) u) +
          tri u (mul x y) z = 0 := by
      refine hb.nondegenerate.2 _ fun v ↦ ?_
      have hr := congrArg (fun E : Module.End R T ↦ b (E v) u) (hadj.lie_dtheta_rho x y z)
      simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
        _root_.LinearMap.add_apply, ltsLeftMul_apply, ltsRightMulMap_apply] at hr
      have h0 : b (tri x y (mul z v) - mul z (tri x y v) -
          (mul (tri x y z) v + mul (mul x y) (mul z v) - tri v z (mul x y))) u = 0 := by
        rw [map_sub, _root_.LinearMap.sub_apply]
        exact sub_eq_zero.mpr hr
      simp only [map_add, map_sub]
      rw [hbmul z v (tri x y u), hbL x y (mul z v) u, hbL x y v (mul z u),
        hbmul z (tri x y v) u, hbmul (tri x y z) v u, hbmul z v (mul (mul x y) u),
        hbmul (mul x y) (mul z v) u, hbR (mul x y) z v u]
      simp only [map_sub, map_add, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply] at h0
      rw [← h0]; abel
    have hf := congrArg f he1
    simp only [map_add, map_sub, map_zero] at hf
    change (dualDtheta (ltsLeftMul tri) x y (dualRho mul z f) -
      dualRho mul z (dualDtheta (ltsLeftMul tri) x y f)) u = _
    simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
      dualDtheta_apply_apply, dualRho_apply_apply, dualThetaSwap_apply_apply,
      ltsLeftMul_apply, ltsRightMulMap_apply, neg_neg]
    apply sub_eq_zero.mp
    rw [← hf]; abel
  · have he2 :
        tri u (mul y z) x + tri (mul y u) z x - tri (mul z u) y x + mul x (tri y z u) -
          mul x (mul (mul y z) u) = 0 := by
      refine hb.nondegenerate.2 _ fun v ↦ ?_
      have hr := congrArg (fun E : Module.End R T ↦ b (E v) u) (hadj.theta_mul x y z)
      simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, ltsLeftMul_apply,
        ltsRightMulMap_apply] at hr
      have h0 : b (tri v x (mul y z) -
          (mul y (tri v x z) - mul z (tri v x y) -
            (tri y z (mul x v) - mul (mul y z) (mul x v)))) u = 0 := by
        rw [map_sub, _root_.LinearMap.sub_apply]
        exact sub_eq_zero.mpr hr
      simp only [map_add, map_sub]
      rw [hbR (mul y z) x v u, hbR z x v (mul y u), hbmul y (tri v x z) u,
        hbR y x v (mul z u), hbmul z (tri v x y) u, hbmul x v (tri y z u),
        hbL y z (mul x v) u, hbmul x v (mul (mul y z) u), hbmul (mul y z) (mul x v) u]
      simp only [map_sub, _root_.LinearMap.sub_apply] at h0
      rw [← h0]; abel
    have hf := congrArg f he2
    simp only [map_add, map_sub, map_zero] at hf
    simp only [_root_.LinearMap.sub_apply, mul_apply_eq_comp, dualThetaSwap_apply_apply,
      dualRho_apply_apply, dualDtheta_apply_apply, ltsRightMulMap_apply, ltsLeftMul_apply,
      neg_neg]
    apply sub_eq_zero.mp
    rw [← hf]; abel

end DualAndCoadjoint

end PaperLib.LinearMap

namespace PaperLib.BolAlgebra

section AdjointCoadjointIso

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Canonical intertwining homomorphism `b^sharp : T → Module.Dual R T` from the adjoint
representation of a quadratic left Bol algebra `(T, mul, tri, b)` to its coadjoint
representation. -/
@[expose] def bSharpBolRepHom (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    [hL : PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    [hb : PaperLib.LinearMap.IsQuadraticBol mul tri b] :
    BolRepHom mul (PaperLib.LinearMap.ltsRightMulMap tri) (PaperLib.LinearMap.dualRho mul)
      (PaperLib.LinearMap.dualThetaSwap (PaperLib.LinearMap.ltsRightMulMap tri)) where
  toLinearMap := b
  map_rho' x z := _root_.LinearMap.ext fun u ↦ by
    change b (mul x z) u = -b z (mul x u)
    exact hb.mul_assoc.apply_skew hL.mul_skew x z u
  map_theta' x y z := _root_.LinearMap.ext fun u ↦ by
    change b (tri z x y) u = b z (tri u y x)
    rw [hb.tri_rightInv z x y u, hL.tri_skew_left u y z, map_neg, _root_.LinearMap.neg_apply,
      hb.tri_leftInv u y z x, neg_neg]

@[simp, grind =] theorem bSharpBolRepHom_apply (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    [PaperLib.LinearMap.IsQuadraticBol mul tri b] (x y : T) :
    bSharpBolRepHom mul tri b x y = b x y := rfl

/-- Injectivity of `bSharpBolRepHom` from weak nondegeneracy of `b`. -/
theorem bSharpBolRepHom_injective (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    [PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    [hb : PaperLib.LinearMap.IsQuadraticBol mul tri b] :
    Function.Injective (bSharpBolRepHom mul tri b) := fun x y h ↦
  sub_eq_zero.mp <| hb.nondegenerate.1 (x - y) fun z ↦ by
    simp only [map_sub, _root_.LinearMap.sub_apply, sub_eq_zero]
    exact DFunLike.congr_fun h z

/-- Adjoint--coadjoint representation isomorphism `b^sharp : T ≃ Module.Dual R T` whenever `b` is
surjective as a map into `Module.Dual R T`. -/
@[expose] noncomputable def bSharpBolRepEquiv (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [PaperLib.LinearMap.IsLeftBol mul tri]
    (b : BilinForm R T) [PaperLib.LinearMap.IsQuadraticBol mul tri b]
    (hsurj : Function.Surjective (b : T →ₗ[R] Module.Dual R T)) :
    BolRepEquiv mul (PaperLib.LinearMap.ltsRightMulMap tri) (PaperLib.LinearMap.dualRho mul)
      (PaperLib.LinearMap.dualThetaSwap (PaperLib.LinearMap.ltsRightMulMap tri)) where
  toLinearEquiv := LinearEquiv.ofBijective b ⟨bSharpBolRepHom_injective mul tri b, hsurj⟩
  map_rho' := (bSharpBolRepHom mul tri b).map_rho'
  map_theta' := (bSharpBolRepHom mul tri b).map_theta'

@[simp, grind =] theorem bSharpBolRepEquiv_apply (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    [PaperLib.LinearMap.IsQuadraticBol mul tri b]
    (hsurj : Function.Surjective (b : T →ₗ[R] Module.Dual R T)) (x y : T) :
    bSharpBolRepEquiv mul tri b hsurj x y = b x y := rfl

@[simp] theorem bSharpBolRepEquiv_toBolRepHom (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    [PaperLib.LinearMap.IsQuadraticBol mul tri b]
    (hsurj : Function.Surjective (b : T →ₗ[R] Module.Dual R T)) :
    (bSharpBolRepEquiv mul tri b hsurj).toBolRepHom = bSharpBolRepHom mul tri b := rfl

end AdjointCoadjointIso

/-- Adjoint--coadjoint representation isomorphism for every finite-dimensional quadratic left Bol
algebra over a field `K`. -/
noncomputable def bSharpBolRepEquivOfFiniteDimensional {K T : Type*} [Field K] [AddCommGroup T]
    [Module K T] [FiniteDimensional K T] (mul : T →ₗ[K] T →ₗ[K] T)
    (tri : T →ₗ[K] T →ₗ[K] T →ₗ[K] T) [PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm K T)
    [hb : PaperLib.LinearMap.IsQuadraticBol mul tri b] :
    BolRepEquiv mul (PaperLib.LinearMap.ltsRightMulMap tri) (PaperLib.LinearMap.dualRho mul)
      (PaperLib.LinearMap.dualThetaSwap (PaperLib.LinearMap.ltsRightMulMap tri)) :=
  bSharpBolRepEquiv mul tri b fun f ↦ by
    obtain ⟨x, hx⟩ := (b.toDual hb.nondegenerate).surjective f
    exact ⟨x, _root_.LinearMap.ext fun y ↦ by
      simpa only [BilinForm.toDual_def] using DFunLike.congr_fun hx y⟩

end PaperLib.BolAlgebra

/-! ### Part 4: Sharp Characterization of Dual Bol Representations and `sl₂(ℝ)` Witness -/

namespace PaperLib.LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

section DualCompatibility

variable {R T V : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module R V]

/-- First compatibility equation for a representation `(V, rho, theta, Dtheta)` to induce a dual
Bol representation:
`rho (mul u v) * rho w + rho w * rho (mul u v) = theta (mul u v) w + theta w (mul u v)`. -/
@[expose] def IsDualCompatOne (mul : T →ₗ[R] T →ₗ[R] T) (rho : T →ₗ[R] Module.End R V)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) : Prop :=
  ∀ u v w : T, rho (mul u v) * rho w + rho w * rho (mul u v) = theta (mul u v) w + theta w (mul u v)

theorem isDualCompatOne_def (mul : T →ₗ[R] T →ₗ[R] T) (rho : T →ₗ[R] Module.End R V)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsDualCompatOne mul rho theta ↔
      ∀ u v w : T,
        rho (mul u v) * rho w + rho w * rho (mul u v) = theta (mul u v) w + theta w (mul u v) :=
  Iff.rfl

@[grind =] theorem isDualCompatOne_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsDualCompatOne mul rho theta ↔
      ∀ u v w : T,
        rho (mul u v) * rho w + rho w * rho (mul u v) = theta (mul u v) w + theta w (mul u v) :=
  Iff.rfl

/-- Sharp second compatibility equation for a representation `(V, rho, theta, Dtheta)` to induce a
dual Bol representation:
`(theta z x * rho y - rho y * theta x z) - (theta y x * rho z - rho z * theta x y) +
  rho x * Dtheta y z + Dtheta y z * rho x = 0`. -/
@[expose] def IsDualCompatTwoSharp (rho : T →ₗ[R] Module.End R V)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) : Prop :=
  ∀ x y z : T,
    (theta z x * rho y - rho y * theta x z) - (theta y x * rho z - rho z * theta x y) +
      rho x * Dtheta y z + Dtheta y z * rho x = 0

theorem isDualCompatTwoSharp_def (rho : T →ₗ[R] Module.End R V)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsDualCompatTwoSharp rho theta Dtheta ↔
      ∀ x y z : T,
        (theta z x * rho y - rho y * theta x z) - (theta y x * rho z - rho z * theta x y) +
          rho x * Dtheta y z + Dtheta y z * rho x = 0 :=
  Iff.rfl

@[grind =] theorem isDualCompatTwoSharp_iff (rho : T →ₗ[R] Module.End R V)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsDualCompatTwoSharp rho theta Dtheta ↔
      ∀ x y z : T,
        (theta z x * rho y - rho y * theta x z) - (theta y x * rho z - rho z * theta x y) +
          rho x * Dtheta y z + Dtheta y z * rho x = 0 :=
  Iff.rfl

/-- Stronger symmetry-commutativity condition `theta u v * rho w - rho w * theta v u = 0`. -/
@[expose] def IsDualCompatTwoStrong (rho : T →ₗ[R] Module.End R V)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) : Prop :=
  ∀ u v w : T, theta u v * rho w - rho w * theta v u = 0

theorem isDualCompatTwoStrong_def (rho : T →ₗ[R] Module.End R V)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsDualCompatTwoStrong rho theta ↔
      ∀ u v w : T, theta u v * rho w - rho w * theta v u = 0 :=
  Iff.rfl

@[grind =] theorem isDualCompatTwoStrong_iff (rho : T →ₗ[R] Module.End R V)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsDualCompatTwoStrong rho theta ↔
      ∀ u v w : T, theta u v * rho w - rho w * theta v u = 0 :=
  Iff.rfl

/-- Under `(R1)`, `IsDualCompatTwoStrong` implies `IsDualCompatTwoSharp`. -/
theorem IsDualCompatTwoStrong.to_sharp {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    (hstrong : IsDualCompatTwoStrong rho theta)
    (hR1 : ∀ x y : T, Dtheta x y + theta x y - theta y x = 0) :
    IsDualCompatTwoSharp rho theta Dtheta := fun x y z ↦ by
  have hd : Dtheta y z = theta z y - theta y z :=
    sub_eq_zero.mp (by rw [← hR1 y z]; abel)
  have h1 : theta z x * rho y - rho y * theta x z = 0 := hstrong z x y
  have h2 : theta y x * rho z - rho z * theta x y = 0 := hstrong y x z
  have h3 : theta z y * rho x - rho x * theta y z = 0 := hstrong z y x
  have h4 : theta y z * rho x - rho x * theta z y = 0 := hstrong y z x
  rw [h1, h2, hd, mul_sub, sub_mul]
  calc 0 - 0 + (rho x * theta z y - rho x * theta y z) + (theta z y * rho x - theta y z * rho x)
      = (theta z y * rho x - rho x * theta y z) - (theta y z * rho x - rho x * theta z y) := by
        abel
    _ = 0 := by rw [h3, h4, sub_zero]

private lemma dual_r21_defect_apply {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {rho : T →ₗ[R] Module.End R V} {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    (h : IsBolRepresentation mul tri rho theta Dtheta) (x y z : T) (f : Module.Dual R V)
    (v : V) :
    (⁅dualDtheta Dtheta x y, dualRho rho z⁆ -
        (dualRho rho (tri x y z) + dualRho rho (mul x y) * dualRho rho z -
          dualThetaSwap theta z (mul x y))) f v =
      f (((theta (mul x y) z + theta z (mul x y)) -
        (rho (mul x y) * rho z + rho z * rho (mul x y))) v) := by
  have hbr : ∀ A B : Module.End R (Module.Dual R V), ⁅A, B⁆ f v = A (B f) v - B (A f) v :=
    fun _ _ ↦ rfl
  have h21 := congrArg (fun E : Module.End R V ↦ f (E v)) (h.lie_dtheta_rho x y z)
  simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
    _root_.LinearMap.add_apply,
    map_sub, map_add] at h21
  simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, mul_apply_eq_comp, hbr,
    dualDtheta_apply_apply, dualRho_apply_apply, dualThetaSwap_apply_apply, neg_neg, map_sub,
    map_add]
  rw [show f (rho z (Dtheta x y v)) - f (Dtheta x y (rho z v)) =
      -(f (Dtheta x y (rho z v)) - f (rho z (Dtheta x y v))) by abel, h21]
  abel

private lemma dual_r22_defect_apply {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {rho : T →ₗ[R] Module.End R V} {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    (h : IsBolRepresentation mul tri rho theta Dtheta)
    (h1 : IsDualCompatOne mul rho theta) (x y z : T) (f : Module.Dual R V) (v : V) :
    (dualThetaSwap theta x (mul y z) -
        (dualRho rho y * dualThetaSwap theta x z - dualRho rho z * dualThetaSwap theta x y -
          (dualDtheta Dtheta y z - dualRho rho (mul y z)) * dualRho rho x)) f v =
      f (((theta z x * rho y - rho y * theta x z) - (theta y x * rho z - rho z * theta x y) +
        rho x * Dtheta y z + Dtheta y z * rho x) v) := by
  have h22 := congrArg (fun E : Module.End R V ↦ f (E v)) (h.theta_mul x y z)
  have hc1 := congrArg (fun E : Module.End R V ↦ f (E v)) (h1 y z x)
  simp only [mul_apply_eq_comp, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, map_sub,
    map_add] at h22 hc1
  simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, mul_apply_eq_comp,
    dualThetaSwap_apply_apply, dualRho_apply_apply, dualDtheta_apply_apply, neg_neg, map_sub,
    map_add]
  have ht1 : f (theta (mul y z) x v) =
      f (rho (mul y z) (rho x v)) + f (rho x (rho (mul y z) v)) - f (theta x (mul y z) v) :=
    eq_sub_of_add_eq hc1.symm
  rw [ht1, h22]
  abel

/-- Sufficiency of `IsDualCompatOne` and `IsDualCompatTwoSharp` for the dual representation of a
left Bol algebra. -/
theorem isBolRepresentation_dual_of_compat {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    (h : IsBolRepresentation mul tri rho theta Dtheta)
    (h1 : IsDualCompatOne mul rho theta) (h2 : IsDualCompatTwoSharp rho theta Dtheta) :
    IsBolRepresentation mul tri (dualRho rho) (dualThetaSwap theta) (dualDtheta Dtheta) where
  toIsLTSRepresentation := isLTSRepresentation_dual h.toIsLTSRepresentation
  lie_dtheta_rho x y z := _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun v ↦ by
    apply sub_eq_zero.mp
    rw [← _root_.LinearMap.sub_apply, ← _root_.LinearMap.sub_apply,
      dual_r21_defect_apply h x y z f v]
    have hc := congrArg (fun E : Module.End R V ↦ f (E v)) (h1 x y z)
    simp only [_root_.LinearMap.add_apply, mul_apply_eq_comp, map_add] at hc
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, mul_apply_eq_comp, map_sub,
      map_add, hc, sub_self]
  theta_mul x y z := _root_.LinearMap.ext fun f ↦ _root_.LinearMap.ext fun v ↦ by
    apply sub_eq_zero.mp
    rw [← _root_.LinearMap.sub_apply, ← _root_.LinearMap.sub_apply,
      dual_r22_defect_apply h h1 x y z f v, h2 x y z, _root_.LinearMap.zero_apply, map_zero]

/-- Sharp necessary and sufficient characterization of when the dual maps form a Bol
representation, whenever `Module.Dual R V` separates points of `V`. -/
theorem isBolRepresentation_dual_iff {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    (h : IsBolRepresentation mul tri rho theta Dtheta)
    (hsep : ∀ v : V, (∀ f : Module.Dual R V, f v = 0) → v = 0) :
    IsBolRepresentation mul tri (dualRho rho) (dualThetaSwap theta) (dualDtheta Dtheta) ↔
      IsDualCompatOne mul rho theta ∧ IsDualCompatTwoSharp rho theta Dtheta := by
  refine ⟨fun hd ↦ ?_, fun ⟨h1, h2⟩ ↦ isBolRepresentation_dual_of_compat h h1 h2⟩
  have h1 : IsDualCompatOne mul rho theta := fun u v w ↦ _root_.LinearMap.ext fun x ↦ by
    apply eq_of_sub_eq_zero
    refine hsep _ fun f ↦ ?_
    have hd21 := congrArg (fun E : Module.End R (Module.Dual R V) ↦ E f x) (hd.lie_dtheta_rho u v w)
    have h0 := sub_eq_zero.mpr hd21
    rw [← _root_.LinearMap.sub_apply, ← _root_.LinearMap.sub_apply,
      dual_r21_defect_apply h u v w f x] at h0
    simp only [_root_.LinearMap.sub_apply] at h0 ⊢
    rw [← neg_sub, map_neg, neg_eq_zero] at h0
    exact h0
  refine ⟨h1, fun x y z ↦ _root_.LinearMap.ext fun v ↦ hsep _ fun f ↦ ?_⟩
  have hd22 := congrArg (fun E : Module.End R (Module.Dual R V) ↦ E f v) (hd.theta_mul x y z)
  have h0 := sub_eq_zero.mpr hd22
  rw [← _root_.LinearMap.sub_apply, ← _root_.LinearMap.sub_apply,
    dual_r22_defect_apply h h1 x y z f v] at h0
  exact h0

/-- Sharp characterization of dual Bol representations for every projective `R`-module `V` (in
particular, every vector space over a field). -/
theorem isBolRepresentation_dual_iff_of_projective {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} [Module.Projective R V]
    (h : IsBolRepresentation mul tri rho theta Dtheta) :
    IsBolRepresentation mul tri (dualRho rho) (dualThetaSwap theta) (dualDtheta Dtheta) ↔
      IsDualCompatOne mul rho theta ∧ IsDualCompatTwoSharp rho theta Dtheta :=
  isBolRepresentation_dual_iff h fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff R v).mp hv

end DualCompatibility

end PaperLib.LinearMap

namespace PaperLib.BolAlgebra

section LieBolAndWitness

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Binary product `x * y = ⁅x, y⁆` viewing a Lie algebra `L` as a left Bol algebra. -/
@[expose] def lieBolMul : L →ₗ[R] L →ₗ[R] L :=
  _root_.LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
    add_lie smul_lie lie_add lie_smul

theorem lieBolMul_def (x y : L) : lieBolMul R L x y = ⁅x, y⁆ := rfl

@[simp, grind =] theorem lieBolMul_apply (x y : L) : lieBolMul R L x y = ⁅x, y⁆ := rfl

/-- Ternary bracket `tri x y z = ⁅⁅x, y⁆, z⁆` viewing a Lie algebra `L` as a left Bol algebra. -/
@[expose] def lieBolTri : L →ₗ[R] L →ₗ[R] L →ₗ[R] L where
  toFun x := _root_.LinearMap.mk₂ R (fun y z : L ↦ ⁅⁅x, y⁆, z⁆)
    (fun _ _ _ ↦ by simp only [lie_add, add_lie])
    (fun _ _ _ ↦ by simp only [lie_smul, smul_lie])
    (fun _ _ _ ↦ by simp only [lie_add])
    (fun _ _ _ ↦ by simp only [lie_smul])
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.mk₂_apply, add_lie]
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.smul_apply, _root_.LinearMap.mk₂_apply, smul_lie, RingHom.id_apply]

theorem lieBolTri_def (x y z : L) : lieBolTri R L x y z = ⁅⁅x, y⁆, z⁆ := rfl

@[simp, grind =] theorem lieBolTri_apply (x y z : L) : lieBolTri R L x y z = ⁅⁅x, y⁆, z⁆ := rfl

/-- Every Lie algebra `L` over any commutative ring `R` is a left Bol algebra under
`(lieBolMul R L, lieBolTri R L)`. -/
theorem isLeftBol_lieBolTri : PaperLib.LinearMap.IsLeftBol (lieBolMul R L) (lieBolTri R L) where
  mul_self := lie_self
  toIsLieTripleSystem :=
    ⟨fun x z ↦ by simp only [lieBolTri_apply, lie_self, zero_lie],
     fun x y z ↦ by
      simp only [lieBolTri_apply]
      have hj := lie_jacobi x y z
      rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆, ← lie_skew z ⁅x, y⁆] at hj
      rw [← neg_eq_zero, ← hj]; abel,
     fun u v x y z ↦ by
      simp only [lieBolTri_apply]
      rw [leibniz_lie ⁅u, v⁆ ⁅x, y⁆ z, leibniz_lie ⁅u, v⁆ x y, add_lie]⟩
  bol_id u v x y := by
    simp only [lieBolTri_apply, lieBolMul_apply]
    rw [leibniz_lie ⁅u, v⁆ x y]
    abel

/-- Any symmetric nondegenerate Lie-invariant bilinear form equips `(lieBolMul R L, lieBolTri R L)`
with a quadratic left Bol algebra structure. -/
theorem isQuadraticBol_lieBolTri_of_lieInvariant {b : BilinForm R L} (hbs : b.IsSymm)
    (hbn : b.Nondegenerate) (hinv : b.lieInvariant L) :
    PaperLib.LinearMap.IsQuadraticBol (lieBolMul R L) (lieBolTri R L) b where
  isSymm := hbs
  nondegenerate := hbn
  mul_assoc x y z := by
    simp only [lieBolMul_apply]
    rw [← lie_skew x y, map_neg, _root_.LinearMap.neg_apply, hinv y x z, neg_neg]
  tri_rightInv x y z u := by
    simp only [lieBolTri_apply]
    have hassoc : ∀ a c d : L, b ⁅a, c⁆ d = b a ⁅c, d⁆ := fun a c d ↦ by
      rw [← lie_skew a c, map_neg, _root_.LinearMap.neg_apply, hinv c a d, neg_neg]
    rw [hassoc ⁅x, y⁆ z u, hbs.eq ⁅x, y⁆ ⁅z, u⁆, ← hassoc ⁅z, u⁆ x y]

/-- **Sharpness witness on `sl₂(ℝ)`**: for the adjoint representation of `sl (Fin 2) ℝ`, both
sharp dual compatibility conditions `IsDualCompatOne` and `IsDualCompatTwoSharp` hold (so the
dual is a Bol representation), whereas the stronger condition `IsDualCompatTwoStrong` fails. -/
theorem sl2_dualCompat_sharp_not_strong :
    let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
    let mul := lieBolMul ℝ L
    let tri := lieBolTri ℝ L
    let rho := mul
    let theta := PaperLib.LinearMap.ltsRightMulMap tri
    let Dtheta := PaperLib.LinearMap.ltsLeftMul tri
    PaperLib.LinearMap.IsLeftBol mul tri ∧
      PaperLib.LinearMap.IsBolRepresentation mul tri (PaperLib.LinearMap.dualRho rho)
        (PaperLib.LinearMap.dualThetaSwap theta) (PaperLib.LinearMap.dualDtheta Dtheta) ∧
      PaperLib.LinearMap.IsDualCompatOne mul rho theta ∧
      PaperLib.LinearMap.IsDualCompatTwoSharp rho theta Dtheta ∧
      ¬ PaperLib.LinearMap.IsDualCompatTwoStrong rho theta := by
  intro L mul tri rho theta Dtheta
  have hL : PaperLib.LinearMap.IsLeftBol mul tri := isLeftBol_lieBolTri ℝ L
  let b : BilinForm ℝ L := killingForm ℝ L
  have hbs : b.IsSymm := ⟨fun x y ↦ LieModule.traceForm_comm ℝ L L x y⟩
  have hbn : b.Nondegenerate := by
    let B := TauCeti.slFinTwoBasis ℝ
    have hrefl : b.IsRefl := hbs.isRefl
    refine hrefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
    have hx_eq : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
      simpa only [Fin.sum_univ_three] using (B.sum_repr x).symm
    have h0 := hx (B 1)
    have h1 := hx (B 0)
    have h2 := hx (B 2)
    have hk : ∀ i j : Fin 3, b (B i) (B j) = ![![0, 4, 0], ![4, 0, 0], ![0, 0, 8]] i j :=
      TauCeti.killingForm_slFinTwoBasis
    rw [hx_eq] at h0 h1 h2
    simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
      smul_eq_mul, hk] at h0 h1 h2
    norm_num at h0 h1 h2
    rw [hx_eq, h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hqb : PaperLib.LinearMap.IsQuadraticBol mul tri b :=
    isQuadraticBol_lieBolTri_of_lieInvariant ℝ L hbs hbn (by
      change (LieModule.traceForm ℝ L L).lieInvariant L
      exact LieModule.traceForm_lieInvariant ℝ L L)
  have hcoadj : PaperLib.LinearMap.IsBolRepresentation mul tri (PaperLib.LinearMap.dualRho rho)
      (PaperLib.LinearMap.dualThetaSwap theta) (PaperLib.LinearMap.dualDtheta Dtheta) :=
    PaperLib.LinearMap.isBolRepresentation_coadjoint mul tri (hL := hL) (b := b) (hb := hqb)
  have hadj : PaperLib.LinearMap.IsBolRepresentation mul tri rho theta Dtheta :=
    PaperLib.LinearMap.isBolRepresentation_adjoint mul tri (hL := hL)
  obtain ⟨hc1, hc2⟩ :=
    (PaperLib.LinearMap.isBolRepresentation_dual_iff_of_projective hadj).mp hcoadj
  refine ⟨hL, hcoadj, hc1, hc2, fun hstrong ↦ ?_⟩
  let B := TauCeti.slFinTwoBasis ℝ
  have hdef := congrArg (fun E : Module.End ℝ L ↦ E (B 2)) (hstrong (B 2) (B 0) (B 1))
  simp only [_root_.LinearMap.sub_apply, mul_apply_eq_comp,
    PaperLib.LinearMap.ltsRightMulMap_apply, _root_.LinearMap.zero_apply, rho, theta, mul, tri,
    lieBolMul_apply, lieBolTri_apply] at hdef
  have hef : ⁅B 0, B 1⁆ = B 2 := TauCeti.lie_slFinTwoBasis_zero_one ℝ
  have hhe : ⁅B 2, B 0⁆ = (2 : ℝ) • B 0 := TauCeti.lie_slFinTwoBasis_two_zero ℝ
  have hhf : ⁅B 2, B 1⁆ = -((2 : ℝ) • B 1) := TauCeti.lie_slFinTwoBasis_two_one ℝ
  have hfh : ⁅B 1, B 2⁆ = (2 : ℝ) • B 1 := by rw [← lie_skew, hhf, neg_neg]
  have hfe : ⁅B 1, B 0⁆ = -B 2 := by rw [← lie_skew, hef]
  have heh : ⁅B 0, B 2⁆ = -((2 : ℝ) • B 0) := by rw [← lie_skew, hhe]
  simp only [hfh, hhe, heh, hfe, smul_lie, lie_smul, lie_neg] at hdef
  have hzero : (-8 : ℝ) • B 2 = 0 := by
    convert hdef using 1
    module
  have hc2_eq := congrArg (fun z : L ↦ B.repr z 2) hzero
  simp only [map_smul, map_zero, B.repr_self] at hc2_eq
  norm_num at hc2_eq

end LieBolAndWitness

end PaperLib.BolAlgebra
