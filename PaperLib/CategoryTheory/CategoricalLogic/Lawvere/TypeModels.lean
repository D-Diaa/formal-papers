module

public import PaperLib.CategoryTheory.CategoricalLogic.Lawvere.Algebraic
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Ring

/-!
# Type-Valued and Eilenberg–Moore Models for Group and Ring Lawvere Theories

Equivalences between Eilenberg–Moore algebras for `grpMonad` and `ringMonad` and the bundled
categories `GrpCat` and `RingCat`, induced equivalences `grpLawvereTheory.{u}.Model (Type u) ≌
GrpCat.{u}` and `ringLawvereTheory.{u}.Model (Type u) ≌ RingCat.{u}` via Linton's equivalence, and
the identification `RingObjCat (Type u) ≌ RingCat.{u}` of internal ring objects in `Type u`.

## Main declarations

- `PaperLib.CategoryTheory.grpMonadAlgebraEquivGrpCat`: equivalence
  `grpMonad.{u}.Algebra ≌ GrpCat.{u}`.
- `PaperLib.CategoryTheory.ringMonadAlgebraEquivRingCat`: equivalence
  `ringMonad.{u}.Algebra ≌ RingCat.{u}`.
- `PaperLib.CategoryTheory.grpLawvereModelTypeEquiv`,
  `PaperLib.CategoryTheory.grpLawvereModelTypeEquivFunctorCompForget`,
  `PaperLib.CategoryTheory.grpLawvereModelTypeEquivInverseCompEvalObj`: equivalence
  `grpLawvereTheory.{u}.Model (Type u) ≌ GrpCat.{u}` over `Type u`.
- `PaperLib.CategoryTheory.ringLawvereModelTypeEquiv`,
  `PaperLib.CategoryTheory.ringLawvereModelTypeEquivFunctorCompForget`,
  `PaperLib.CategoryTheory.ringLawvereModelTypeEquivInverseCompEvalObj`: equivalence
  `ringLawvereTheory.{u}.Model (Type u) ≌ RingCat.{u}` over `Type u`.
- `PaperLib.CategoryTheory.RingObjTypeEquivalenceRing`,
  `PaperLib.CategoryTheory.ringObjTypeEquivalenceRingForget`: equivalence
  `RingObjCat (Type u) ≌ RingCat.{u}` over `Type u`.

## References

- F. W. Lawvere, *Functorial Semantics of Algebraic Theories*, PNAS 50 (1963), 869–872.
- F. E. J. Linton, *Some Aspects of Equational Categories*, Proc. Conf. Categorical Algebra
  (La Jolla, 1965), Springer, 1966, pp. 84–94.
- J. Adámek, J. Rosický, and E. M. Vitale, *Algebraic Theories*, Cambridge Univ. Press, 2010.
- F. Borceux, *Handbook of Categorical Algebra*, Vol. 2, Cambridge Univ. Press, 1994.
-/

public section

open CategoryTheory Limits Opposite

namespace PaperLib.CategoryTheory

universe u

section EilenbergMooreAndTypeModels

namespace grpLawvereTheory

/-- Structure map `FreeGroup B.A → B.A` of a `grpMonad`-algebra `B`. -/
@[expose] protected noncomputable def algEval (B : grpMonad.{u}.Algebra) :
    FreeGroup B.A → B.A := B.a

private lemma algEval_of (B : grpMonad.{u}.Algebra) (x : B.A) :
    grpLawvereTheory.algEval B (FreeGroup.of x) = x := ConcreteCategory.congr_hom B.unit x

private lemma algEval_mul (B : grpMonad.{u}.Algebra) (u v : FreeGroup B.A) :
    grpLawvereTheory.algEval B (u * v) = grpLawvereTheory.algEval B
      (FreeGroup.of (grpLawvereTheory.algEval B u) *
        FreeGroup.of (grpLawvereTheory.algEval B v)) := by
  let a : FreeGroup B.A → B.A := B.a
  have ha := ConcreteCategory.congr_hom B.assoc (FreeGroup.of u * FreeGroup.of v)
  have hl : FreeGroup.lift id (FreeGroup.of u * FreeGroup.of v) = u * v := by simp
  have hr : FreeGroup.map a (FreeGroup.of u * FreeGroup.of v) =
      FreeGroup.of (a u) * FreeGroup.of (a v) := by rw [map_mul, FreeGroup.map.of, FreeGroup.map.of]
  change a (FreeGroup.lift id _) = a (FreeGroup.map a _) at ha; rw [hl, hr] at ha; exact ha

private lemma algMul_l (B : grpMonad.{u}.Algebra) (u : FreeGroup B.A) (y : B.A) :
    grpLawvereTheory.algEval B (FreeGroup.of (grpLawvereTheory.algEval B u) * FreeGroup.of y) =
      grpLawvereTheory.algEval B (u * FreeGroup.of y) := by
  conv_lhs => arg 2; arg 2; rw [← algEval_of B y]
  exact (algEval_mul B _ _).symm

private lemma algMul_r (B : grpMonad.{u}.Algebra) (x : B.A) (v : FreeGroup B.A) :
    grpLawvereTheory.algEval B (FreeGroup.of x * FreeGroup.of (grpLawvereTheory.algEval B v)) =
      grpLawvereTheory.algEval B (FreeGroup.of x * v) := by
  conv_lhs => arg 2; arg 1; rw [← algEval_of B x]
  exact (algEval_mul B _ _).symm

private lemma algEval_hom {B₁ B₂ : grpMonad.{u}.Algebra} (φ : B₁ ⟶ B₂) (t : FreeGroup B₁.A) :
    grpLawvereTheory.algEval B₂ (FreeGroup.map φ.f t) = φ.f (grpLawvereTheory.algEval B₁ t) :=
  ConcreteCategory.congr_hom φ.h t

/-- Group structure on `B.A` induced by a `grpMonad`-algebra `B`. -/
@[expose, instance_reducible]
protected noncomputable def algGroup (B : grpMonad.{u}.Algebra) : Group B.A where
  one := grpLawvereTheory.algEval B 1
  mul x y := grpLawvereTheory.algEval B (FreeGroup.of x * FreeGroup.of y)
  inv x := grpLawvereTheory.algEval B (FreeGroup.of x)⁻¹
  mul_assoc x y z := by
    change grpLawvereTheory.algEval B (FreeGroup.of (grpLawvereTheory.algEval B _) * _) =
      grpLawvereTheory.algEval B (_ * FreeGroup.of (grpLawvereTheory.algEval B _))
    rw [algMul_l, algMul_r, _root_.mul_assoc]
  one_mul x := by
    change grpLawvereTheory.algEval B (FreeGroup.of (grpLawvereTheory.algEval B 1) * _) = x
    rw [algMul_l, _root_.one_mul, algEval_of]
  mul_one x := by
    change grpLawvereTheory.algEval B (_ * FreeGroup.of (grpLawvereTheory.algEval B 1)) = x
    rw [algMul_r, _root_.mul_one, algEval_of]
  inv_mul_cancel x := by
    change grpLawvereTheory.algEval B (FreeGroup.of (grpLawvereTheory.algEval B _) * _) = _
    rw [algMul_l, _root_.inv_mul_cancel]; rfl

private noncomputable def algEvalMonoidHom (B : grpMonad.{u}.Algebra) :
    let _ := grpLawvereTheory.algGroup B
    FreeGroup B.A →* B.A :=
  let _ := grpLawvereTheory.algGroup B
  { toFun := grpLawvereTheory.algEval B, map_one' := rfl, map_mul' := algEval_mul B }

end grpLawvereTheory

/-- Equivalence `grpMonad.{u}.Algebra ≌ GrpCat.{u}` between Eilenberg–Moore algebras for
`grpMonad` and bundled groups. -/
@[expose] noncomputable def grpMonadAlgebraEquivGrpCat : grpMonad.{u}.Algebra ≌ GrpCat.{u} where
  functor :=
    { obj := fun B ↦ @GrpCat.of B.A (grpLawvereTheory.algGroup B)
      map := fun {B₁ B₂} φ ↦
        let _ := grpLawvereTheory.algGroup B₁; let _ := grpLawvereTheory.algGroup B₂
        @GrpCat.ofHom B₁.A B₂.A (grpLawvereTheory.algGroup B₁) (grpLawvereTheory.algGroup B₂)
          { toFun := φ.f
            map_one' := by
              change φ.f (grpLawvereTheory.algEval B₁ 1) = grpLawvereTheory.algEval B₂ 1
              rw [← grpLawvereTheory.algEval_hom φ 1, map_one]
            map_mul' := fun x y ↦ by
              change φ.f (grpLawvereTheory.algEval B₁ (FreeGroup.of x * FreeGroup.of y)) =
                grpLawvereTheory.algEval B₂ (FreeGroup.of (φ.f x) * FreeGroup.of (φ.f y))
              rw [← grpLawvereTheory.algEval_hom φ _, map_mul]; rfl }
      map_id := fun _ ↦ GrpCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
      map_comp := fun _ _ ↦ GrpCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl) }
  inverse := _root_.CategoryTheory.Monad.comparison GrpCat.adj.{u}
  unitIso := NatIso.ofComponents
    (fun B ↦ _root_.CategoryTheory.Monad.Algebra.isoMk (Iso.refl B.A) (by
      ext t; let _ : Group B.A := grpLawvereTheory.algGroup B
      have hm : grpMonad.map (Iso.refl B.A).hom t = t := by
        have hid : FreeGroup.map (id : B.A → B.A) = MonoidHom.id _ :=
          FreeGroup.ext_hom _ _ fun _ ↦ rfl
        exact congrArg (fun f : FreeGroup B.A →* FreeGroup B.A ↦ f t) hid
      have ha : grpLawvereTheory.algEvalMonoidHom B = FreeGroup.lift id := by
        apply FreeGroup.ext_hom; intro x
        simp [grpLawvereTheory.algEvalMonoidHom, grpLawvereTheory.algEval_of]
      change FreeGroup.lift id (grpMonad.map (Iso.refl B.A).hom t) = grpLawvereTheory.algEval B t
      rw [hm]; exact (congrArg (fun f : FreeGroup B.A →* B.A ↦ f t) ha).symm))
    (fun _ ↦ by apply _root_.CategoryTheory.Monad.Algebra.Hom.ext; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun G ↦
      let B := (_root_.CategoryTheory.Monad.comparison GrpCat.adj.{u}).obj G
      let g₁ := grpLawvereTheory.algGroup B
      let hmul (x y : G) : FreeGroup.lift (id : G → G) (FreeGroup.of x * FreeGroup.of y) =
          (x * y : G) := by rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]; rfl
      { hom := { hom' := ({ toFun := id, map_one' := map_one (FreeGroup.lift (id : G → G))
                            map_mul' := hmul } :
          @MonoidHom B.A G g₁.toMulOneClass.toMulOne G.str.toMulOneClass.toMulOne) }
        inv := { hom' := ({ toFun := id, map_one' := (map_one (FreeGroup.lift (id : G → G))).symm
                            map_mul' := fun x y ↦ (hmul x y).symm } :
          @MonoidHom G B.A G.str.toMulOneClass.toMulOne g₁.toMulOneClass.toMulOne) }
        hom_inv_id := GrpCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
        inv_hom_id := GrpCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl) })
    (fun _ ↦ GrpCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl))
  functor_unitIso_comp := fun _ ↦ GrpCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

namespace ringLawvereTheory

/-- Structure map `FreeAlgebra ℤ B.A → B.A` of a `ringMonad`-algebra `B`. -/
@[expose] protected noncomputable def algEval (B : ringMonad.{u}.Algebra) :
    FreeAlgebra ℤ B.A → B.A := B.a

private lemma algEval_ι (B : ringMonad.{u}.Algebra) (x : B.A) :
    ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ x) = x := ConcreteCategory.congr_hom B.unit x

private lemma algEval_bin (B : ringMonad.{u}.Algebra)
    (op : ∀ {R : Type u} [Semiring R], R → R → R)
    (hop : ∀ {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) x y,
      φ (op x y) = op (φ x) (φ y))
    (u v : FreeAlgebra ℤ B.A) :
    ringLawvereTheory.algEval B (op u v) = ringLawvereTheory.algEval B
      (op (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B u))
        (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B v))) := by
  let a : FreeAlgebra ℤ B.A → B.A := B.a
  have ha := ConcreteCategory.congr_hom B.assoc
    (op (FreeAlgebra.ι ℤ u) (FreeAlgebra.ι ℤ v) : FreeAlgebra ℤ (FreeAlgebra ℤ B.A))
  have hl : (FreeAlgebra.lift ℤ id).toRingHom (op (FreeAlgebra.ι ℤ u) (FreeAlgebra.ι ℤ v)) =
      op u v := by rw [hop]; simp
  have hr : (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ a)).toRingHom
        (op (FreeAlgebra.ι ℤ u) (FreeAlgebra.ι ℤ v)) =
      op (FreeAlgebra.ι ℤ (a u)) (FreeAlgebra.ι ℤ (a v)) := by
    rw [hop]; simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, FreeAlgebra.lift_ι_apply]; rfl
  change a ((FreeAlgebra.lift ℤ id).toRingHom _) =
    a ((FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ a)).toRingHom _) at ha
  rw [hl, hr] at ha; exact ha

private lemma algBin_l (B : ringMonad.{u}.Algebra)
    (op : ∀ {R : Type u} [Semiring R], R → R → R)
    (hop : ∀ {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) x y,
      φ (op x y) = op (φ x) (φ y))
    (u : FreeAlgebra ℤ B.A) (y : B.A) :
    ringLawvereTheory.algEval B
        (op (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B u)) (FreeAlgebra.ι ℤ y)) =
      ringLawvereTheory.algEval B (op u (FreeAlgebra.ι ℤ y)) := by
  conv_lhs => arg 2; arg 2; rw [← algEval_ι B y]
  exact (algEval_bin B op hop u (FreeAlgebra.ι ℤ y)).symm

private lemma algBin_r (B : ringMonad.{u}.Algebra)
    (op : ∀ {R : Type u} [Semiring R], R → R → R)
    (hop : ∀ {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) x y,
      φ (op x y) = op (φ x) (φ y))
    (x : B.A) (v : FreeAlgebra ℤ B.A) :
    ringLawvereTheory.algEval B
        (op (FreeAlgebra.ι ℤ x) (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B v))) =
      ringLawvereTheory.algEval B (op (FreeAlgebra.ι ℤ x) v) := by
  conv_lhs => arg 2; arg 1; rw [← algEval_ι B x]
  exact (algEval_bin B op hop (FreeAlgebra.ι ℤ x) v).symm

private lemma algEval_hom {B₁ B₂ : ringMonad.{u}.Algebra} (φ : B₁ ⟶ B₂) (t : FreeAlgebra ℤ B₁.A) :
    ringLawvereTheory.algEval B₂ (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ φ.f) t) =
      φ.f (ringLawvereTheory.algEval B₁ t) := ConcreteCategory.congr_hom φ.h t

/-- Additive commutative group structure on `B.A` induced by a `ringMonad`-algebra `B`. -/
@[expose, instance_reducible]
protected noncomputable def algAddCommGroup (B : ringMonad.{u}.Algebra) : AddCommGroup B.A :=
  let _ : Zero B.A := ⟨ringLawvereTheory.algEval B 0⟩
  let _ : Add B.A := ⟨fun x y ↦ ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ x + FreeAlgebra.ι ℤ y)⟩
  let _ : Neg B.A := ⟨fun x ↦ ringLawvereTheory.algEval B (-FreeAlgebra.ι ℤ x)⟩
  let hadd {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) := map_add φ
  { zero := ringLawvereTheory.algEval B 0
    add := fun x y ↦ ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ x + FreeAlgebra.ι ℤ y)
    neg := fun x ↦ ringLawvereTheory.algEval B (-FreeAlgebra.ι ℤ x)
    nsmul := nsmulRec, zsmul := zsmulRec
    add_assoc := fun x y z ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _) + _) =
        ringLawvereTheory.algEval B (_ + FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _))
      rw [algBin_l B (· + ·) hadd, algBin_r B (· + ·) hadd, _root_.add_assoc]
    zero_add := fun x ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B 0) + _) = x
      rw [algBin_l B (· + ·) hadd, _root_.zero_add, algEval_ι]
    add_zero := fun x ↦ by
      change ringLawvereTheory.algEval B (_ + FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B 0)) = x
      rw [algBin_r B (· + ·) hadd, _root_.add_zero, algEval_ι]
    add_comm := fun x y ↦ congrArg (ringLawvereTheory.algEval B)
      (_root_.add_comm (FreeAlgebra.ι ℤ x) (FreeAlgebra.ι ℤ y))
    neg_add_cancel := fun x ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _) + _) = _
      rw [algBin_l B (· + ·) hadd, _root_.neg_add_cancel]; rfl }

/-- Unital associative ring structure on `B.A` induced by a `ringMonad`-algebra `B`. -/
@[expose, instance_reducible]
protected noncomputable def algRing (B : ringMonad.{u}.Algebra) : Ring B.A :=
  let hadd {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) := map_add φ
  let hmul {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) := map_mul φ
  { ringLawvereTheory.algAddCommGroup B with
    one := ringLawvereTheory.algEval B 1
    mul := fun x y ↦ ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ x * FreeAlgebra.ι ℤ y)
    mul_assoc := fun x y z ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _) * _) =
        ringLawvereTheory.algEval B (_ * FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _))
      rw [algBin_l B (· * ·) hmul, algBin_r B (· * ·) hmul, _root_.mul_assoc]
    one_mul := fun x ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B 1) * _) = x
      rw [algBin_l B (· * ·) hmul, _root_.one_mul, algEval_ι]
    mul_one := fun x ↦ by
      change ringLawvereTheory.algEval B (_ * FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B 1)) = x
      rw [algBin_r B (· * ·) hmul, _root_.mul_one, algEval_ι]
    zero_mul := fun x ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B 0) * _) = _
      rw [algBin_l B (· * ·) hmul, MulZeroClass.zero_mul]; rfl
    mul_zero := fun x ↦ by
      change ringLawvereTheory.algEval B (_ * FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B 0)) = _
      rw [algBin_r B (· * ·) hmul, MulZeroClass.mul_zero]; rfl
    left_distrib := fun x y z ↦ by
      change ringLawvereTheory.algEval B (_ * FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _)) = _
      rw [algBin_r B (· * ·) hmul, _root_.mul_add]; exact algEval_bin B (· + ·) hadd _ _
    right_distrib := fun x y z ↦ by
      change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ (ringLawvereTheory.algEval B _) * _) = _
      rw [algBin_l B (· * ·) hmul, _root_.add_mul]; exact algEval_bin B (· + ·) hadd _ _ }

private noncomputable def algEvalRingHom (B : ringMonad.{u}.Algebra) :
    let _ := ringLawvereTheory.algRing B; FreeAlgebra ℤ B.A →+* B.A :=
  let _ := ringLawvereTheory.algRing B
  { toFun := ringLawvereTheory.algEval B, map_zero' := rfl, map_one' := rfl
    map_add' := algEval_bin B (· + ·) fun φ ↦ map_add φ
    map_mul' := algEval_bin B (· * ·) fun φ ↦ map_mul φ }

end ringLawvereTheory

/-- Equivalence `ringMonad.{u}.Algebra ≌ RingCat.{u}` between Eilenberg–Moore algebras for
`ringMonad` and bundled rings. -/
@[expose] noncomputable def ringMonadAlgebraEquivRingCat :
    ringMonad.{u}.Algebra ≌ RingCat.{u} where
  functor :=
    { obj := fun B ↦ @RingCat.of B.A (ringLawvereTheory.algRing B)
      map := fun {B₁ B₂} φ ↦
        let _ := ringLawvereTheory.algRing B₁; let _ := ringLawvereTheory.algRing B₂
        @RingCat.ofHom B₁.A B₂.A (ringLawvereTheory.algRing B₁) (ringLawvereTheory.algRing B₂)
          { toFun := φ.f
            map_zero' := by
              change φ.f (ringLawvereTheory.algEval B₁ 0) = ringLawvereTheory.algEval B₂ 0
              rw [← ringLawvereTheory.algEval_hom φ 0, map_zero]
            map_add' := fun x y ↦ by
              change φ.f (ringLawvereTheory.algEval B₁
                  (FreeAlgebra.ι ℤ x + FreeAlgebra.ι ℤ y)) =
                ringLawvereTheory.algEval B₂
                  (FreeAlgebra.ι ℤ (φ.f x) + FreeAlgebra.ι ℤ (φ.f y))
              rw [← ringLawvereTheory.algEval_hom φ _, map_add]; simp
            map_one' := by
              change φ.f (ringLawvereTheory.algEval B₁ 1) = ringLawvereTheory.algEval B₂ 1
              rw [← ringLawvereTheory.algEval_hom φ 1, map_one]
            map_mul' := fun x y ↦ by
              change φ.f (ringLawvereTheory.algEval B₁
                  (FreeAlgebra.ι ℤ x * FreeAlgebra.ι ℤ y)) =
                ringLawvereTheory.algEval B₂
                  (FreeAlgebra.ι ℤ (φ.f x) * FreeAlgebra.ι ℤ (φ.f y))
              rw [← ringLawvereTheory.algEval_hom φ _, map_mul]; simp }
      map_id := fun _ ↦ RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
      map_comp := fun _ _ ↦ RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl) }
  inverse := _root_.CategoryTheory.Monad.comparison freeRingAdj.{u}
  unitIso := NatIso.ofComponents
    (fun B ↦ _root_.CategoryTheory.Monad.Algebra.isoMk (Iso.refl B.A) (by
      ext t; let _ := ringLawvereTheory.algRing B; let _ := Ring.toIntAlgebra B.A
      have hm : ringMonad.map (Iso.refl B.A).hom t = t := by
        have hid : FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ (id : B.A → B.A)) =
            AlgHom.id ℤ (FreeAlgebra ℤ B.A) := by apply FreeAlgebra.hom_ext; funext x; simp
        exact congrArg (fun f : FreeAlgebra ℤ B.A →ₐ[ℤ] FreeAlgebra ℤ B.A ↦ f t) hid
      have ha : (ringLawvereTheory.algEvalRingHom B).toIntAlgHom = FreeAlgebra.lift ℤ id := by
        apply FreeAlgebra.hom_ext; funext x
        change ringLawvereTheory.algEval B (FreeAlgebra.ι ℤ x) =
          FreeAlgebra.lift ℤ id (FreeAlgebra.ι ℤ x)
        rw [ringLawvereTheory.algEval_ι B x, FreeAlgebra.lift_ι_apply]; rfl
      change FreeAlgebra.lift ℤ id (ringMonad.map (Iso.refl B.A).hom t) =
        ringLawvereTheory.algEval B t
      rw [hm]; exact (congrArg (fun f : FreeAlgebra ℤ B.A →ₐ[ℤ] B.A ↦ f t) ha).symm))
    (fun _ ↦ by apply _root_.CategoryTheory.Monad.Algebra.Hom.ext; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun R ↦
      let _ := Ring.toIntAlgebra R; let φ := FreeAlgebra.lift ℤ (A := R) id
      let ha (x y : R) : φ (FreeAlgebra.ι ℤ x + FreeAlgebra.ι ℤ y) = x + y := by
        rw [map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; rfl
      let hm (x y : R) : φ (FreeAlgebra.ι ℤ x * FreeAlgebra.ι ℤ y) = x * y := by
        rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; rfl
      { hom := { hom' := { toFun := id, map_zero' := map_zero φ, map_one' := map_one φ
                           map_add' := ha, map_mul' := hm } }
        inv := { hom' := { toFun := id, map_zero' := (map_zero φ).symm
                           map_one' := (map_one φ).symm, map_add' := fun x y ↦ (ha x y).symm
                           map_mul' := fun x y ↦ (hm x y).symm } }
        hom_inv_id := RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
        inv_hom_id := RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl) })
    (fun _ ↦ RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl))
  functor_unitIso_comp := fun _ ↦ RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Equivalence `grpLawvereTheory.{u}.Model (Type u) ≌ GrpCat.{u}` via Linton's equivalence. -/
@[expose] noncomputable def grpLawvereModelTypeEquiv :
    grpLawvereTheory.{u}.Model (Type u) ≌ GrpCat.{u} :=
  (Monad.lawvereModelEquivAlgebra grpMonad.{u}).trans grpMonadAlgebraEquivGrpCat.{u}

/-- Forgetful compatibility for `grpLawvereModelTypeEquiv.functor`. -/
@[expose] noncomputable def grpLawvereModelTypeEquivFunctorCompForget :
    grpLawvereModelTypeEquiv.{u}.functor ⋙ forget GrpCat.{u} ≅
      grpLawvereTheory.{u}.evalObj (Type u) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Forgetful compatibility for `grpLawvereModelTypeEquiv.inverse`. -/
@[expose] noncomputable def grpLawvereModelTypeEquivInverseCompEvalObj :
    grpLawvereModelTypeEquiv.{u}.inverse ⋙ grpLawvereTheory.{u}.evalObj (Type u) ≅
      forget GrpCat.{u} :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft grpMonadAlgebraEquivGrpCat.{u}.inverse
    (Monad.lawvereModelEquivAlgebraInverseCompEvalObj grpMonad.{u}) ≪≫
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Equivalence `ringLawvereTheory.{u}.Model (Type u) ≌ RingCat.{u}` via Linton's equivalence. -/
@[expose] noncomputable def ringLawvereModelTypeEquiv :
    ringLawvereTheory.{u}.Model (Type u) ≌ RingCat.{u} :=
  (Monad.lawvereModelEquivAlgebra ringMonad.{u}).trans ringMonadAlgebraEquivRingCat.{u}

/-- Forgetful compatibility for `ringLawvereModelTypeEquiv.functor`. -/
@[expose] noncomputable def ringLawvereModelTypeEquivFunctorCompForget :
    ringLawvereModelTypeEquiv.{u}.functor ⋙ forget RingCat.{u} ≅
      ringLawvereTheory.{u}.evalObj (Type u) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Forgetful compatibility for `ringLawvereModelTypeEquiv.inverse`. -/
@[expose] noncomputable def ringLawvereModelTypeEquivInverseCompEvalObj :
    ringLawvereModelTypeEquiv.{u}.inverse ⋙ ringLawvereTheory.{u}.evalObj (Type u) ≅
      forget RingCat.{u} :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ringMonadAlgebraEquivRingCat.{u}.inverse
    (Monad.lawvereModelEquivAlgebraInverseCompEvalObj ringMonad.{u}) ≪≫
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

namespace RingObjTypeEquivalenceRing

open MonoidalCategory AddMonObj MonObj

open scoped RingObj in
/-- Ring structure on a `Type u`-carrier equipped with `[RingObj A]`. -/
@[expose, instance_reducible]
noncomputable def ringObjRing (A : Type u) [RingObj A] : Ring A :=
  let _ : Zero A := ⟨ζ[A] PUnit.unit⟩; let _ : Add A := ⟨fun x y ↦ σ[A] (x, y)⟩
  let _ : Neg A := ⟨fun x ↦ AddGrpObj.neg (X := A) x⟩
  let _ : One A := ⟨η[A] PUnit.unit⟩; let _ : Mul A := ⟨fun x y ↦ μ[A] (x, y)⟩
  { zero := ζ[A] PUnit.unit, add := fun x y ↦ σ[A] (x, y), neg := fun x ↦ AddGrpObj.neg (X := A) x
    one := η[A] PUnit.unit, mul := fun x y ↦ μ[A] (x, y), nsmul := nsmulRec, zsmul := zsmulRec
    npow := npowRec, zero_add := fun x ↦ congr($(AddMonObj.zero_add A) (PUnit.unit, x))
    add_zero := fun x ↦ congr($(AddMonObj.add_zero A) (x, PUnit.unit))
    add_assoc := fun x y z ↦ congr($(AddMonObj.add_assoc A) ((x, y), z))
    add_comm := fun x y ↦ congr($(IsCommAddMonObj.add_comm A) (y, x))
    neg_add_cancel := fun x ↦ congr($(AddGrpObj.left_neg A) x)
    one_mul := fun x ↦ congr($(MonObj.one_mul A) (PUnit.unit, x))
    mul_one := fun x ↦ congr($(MonObj.mul_one A) (x, PUnit.unit))
    mul_assoc := fun x y z ↦ congr($(MonObj.mul_assoc A) ((x, y), z))
    left_distrib := fun x y z ↦ congr($(RingObj.mul_add A) (x, (y, z)))
    right_distrib := fun x y z ↦ congr($(RingObj.add_mul A) ((x, y), z))
    zero_mul := fun x ↦
      congr($(@MulZeroClass.zero_mul (PUnit.{u + 1} ⟶ A) _ (↾fun _ ↦ x)) PUnit.unit)
    mul_zero := fun x ↦
      congr($(@MulZeroClass.mul_zero (PUnit.{u + 1} ⟶ A) _ (↾fun _ ↦ x)) PUnit.unit) }

/-- Internal ring-object structure on a bundled ring `R : RingCat.{u}` in `Type u`. -/
@[expose, instance_reducible]
def ringCatToRingObj (R : RingCat.{u}) : RingObj (R : Type u) :=
  let _ : AddGrpObj (R : Type u) :=
    { zero := ↾fun _ ↦ (0 : R), add := ↾fun p ↦ p.1 + p.2, neg := ↾fun x : R ↦ -x
      zero_add := by ext ⟨_, x⟩; exact zero_add x
      add_zero := by ext ⟨x, _⟩; exact add_zero x
      add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact add_assoc x y z
      left_neg := by ext x; exact neg_add_cancel x
      right_neg := by ext x; exact add_neg_cancel x }
  let _ : MonObj (R : Type u) :=
    { one := ↾fun _ ↦ (1 : R), mul := ↾fun p ↦ p.1 * p.2
      one_mul := by ext ⟨_, x⟩; exact one_mul x
      mul_one := by ext ⟨x, _⟩; exact mul_one x
      mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z }
  { add_comm := by ext ⟨x, y⟩; exact add_comm y x
    mul_add := by ext ⟨x, y, z⟩; exact mul_add x y z
    add_mul := by ext ⟨⟨x, y⟩, z⟩; exact add_mul x y z }

/-- Functor `RingObjCat (Type u) ⥤ RingCat.{u}`. -/
@[expose] noncomputable def functor : RingObjCat (Type u) ⥤ RingCat.{u} where
  obj R := @RingCat.of R.X (ringObjRing R.X)
  map {R₁ R₂} f :=
    let _ := ringObjRing R₁.X; let _ := ringObjRing R₂.X
    @RingCat.ofHom R₁.X R₂.X (ringObjRing R₁.X) (ringObjRing R₂.X)
      { toFun := f.hom, map_zero' := congr($(IsAddMonHom.zero_hom f.hom) PUnit.unit)
        map_add' := fun x y ↦ congr($(IsAddMonHom.add_hom f.hom) (x, y))
        map_one' := congr($(IsMonHom.one_hom f.hom) PUnit.unit)
        map_mul' := fun x y ↦ congr($(IsMonHom.mul_hom f.hom) (x, y)) }
  map_id _ := RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
  map_comp _ _ := RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Inverse functor `RingCat.{u} ⥤ RingObjCat (Type u)`. -/
@[expose] noncomputable def inverse : RingCat.{u} ⥤ RingObjCat (Type u) where
  obj R := { X := (R : Type u), ringObj := ringCatToRingObj R }
  map {R₁ R₂} f :=
    let _ := ringCatToRingObj R₁; let _ := ringCatToRingObj R₂
    { hom := ↾f
      isRingHom :=
        { zero_hom := by ext _; exact map_zero f.hom
          add_hom := by ext ⟨x, y⟩; exact map_add f.hom x y
          one_hom := by ext _; exact map_one f.hom
          mul_hom := by ext ⟨x, y⟩; exact map_mul f.hom x y } }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

end RingObjTypeEquivalenceRing

/-- Equivalence `RingObjCat (Type u) ≌ RingCat.{u}` between internal ring objects in `Type u`
and bundled rings. -/
@[expose] noncomputable def RingObjTypeEquivalenceRing : RingObjCat (Type u) ≌ RingCat.{u} where
  functor := RingObjTypeEquivalenceRing.functor
  inverse := RingObjTypeEquivalenceRing.inverse
  unitIso := NatIso.ofComponents
    (fun R ↦
      { hom := { hom := (𝟙 R.X : ((𝟭 (RingObjCat (Type u))).obj R).X ⟶ _)
                 isRingHom := { zero_hom := rfl, add_hom := rfl, one_hom := rfl, mul_hom := rfl } }
        inv := { hom := (𝟙 R.X : _ ⟶ ((𝟭 (RingObjCat (Type u))).obj R).X)
                 isRingHom := { zero_hom := rfl, add_hom := rfl, one_hom := rfl, mul_hom := rfl } }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (fun _ ↦ by ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun R ↦
      { hom := { hom' := { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
                           map_one' := rfl, map_mul' := fun _ _ ↦ rfl } }
        inv := { hom' := { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
                           map_one' := rfl, map_mul' := fun _ _ ↦ rfl } }
        hom_inv_id := RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
        inv_hom_id := RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl) })
    (fun _ ↦ RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl))
  functor_unitIso_comp := fun _ ↦ RingCat.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Forgetful compatibility for `RingObjTypeEquivalenceRing`. -/
@[expose] noncomputable def ringObjTypeEquivalenceRingForget :
    RingObjTypeEquivalenceRing.{u}.functor ⋙ forget RingCat.{u} ≅
      RingObjCat.forget (Type u) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Underlying carrier of `grpMonadAlgebraEquivGrpCat.functor.obj B`. -/
@[simp] lemma grpMonadAlgebraEquivGrpCat_functor_obj_coe (B : grpMonad.{u}.Algebra) :
    (grpMonadAlgebraEquivGrpCat.{u}.functor.obj B : Type u) = B.A := rfl

/-- Underlying carrier of `ringMonadAlgebraEquivRingCat.functor.obj B`. -/
@[simp] lemma ringMonadAlgebraEquivRingCat_functor_obj_coe (B : ringMonad.{u}.Algebra) :
    (ringMonadAlgebraEquivRingCat.{u}.functor.obj B : Type u) = B.A := rfl

/-- Underlying carrier of `grpLawvereModelTypeEquiv.functor.obj M`. -/
@[simp] lemma grpLawvereModelTypeEquiv_functor_obj_coe
    (M : grpLawvereTheory.{u}.Model (Type u)) :
    (grpLawvereModelTypeEquiv.{u}.functor.obj M : Type u) =
      M.obj.obj grpLawvereTheory.distinguished := rfl

/-- Underlying carrier of `ringLawvereModelTypeEquiv.functor.obj M`. -/
@[simp] lemma ringLawvereModelTypeEquiv_functor_obj_coe
    (M : ringLawvereTheory.{u}.Model (Type u)) :
    (ringLawvereModelTypeEquiv.{u}.functor.obj M : Type u) =
      M.obj.obj ringLawvereTheory.distinguished := rfl

/-- Underlying carrier of `RingObjTypeEquivalenceRing.functor.obj R`. -/
@[simp] lemma ringObjTypeEquivalenceRing_functor_obj_coe (R : RingObjCat (Type u)) :
    (RingObjTypeEquivalenceRing.{u}.functor.obj R : Type u) = R.X := rfl

/-- Underlying object of `RingObjTypeEquivalenceRing.inverse.obj R`. -/
@[simp] lemma ringObjTypeEquivalenceRing_inverse_obj_X (R : RingCat.{u}) :
    (RingObjTypeEquivalenceRing.{u}.inverse.obj R).X = (R : Type u) := rfl

end EilenbergMooreAndTypeModels

end PaperLib.CategoryTheory
