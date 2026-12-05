module

public import PaperLib.RingTheory.Homological.InjectiveGeneration.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Injective Generation for Formal Upper-Triangular Matrix Rings

Given associative rings `A, B : Type u` and an `(A, B)`-bimodule `M : Type u`, this module proves
under standard Lean axioms that both left and right injective generation of unbounded derived
categories pass from the diagonal factors `A` and `B` to the formal `2 × 2` upper-triangular
matrix ring `FormalTriangular A B M` (Cummings 2023, Example 6.11):

1. Restriction of scalars along `FormalTriangular.sndHom A B M` is exact, preserves `Type u`-indexed
   coproducts, and sends injective left `B`-modules directly to injective left
   `FormalTriangular A B M`-modules (being right adjoint to the exact corner functor `X ↦ e₂ • X`).
2. Restriction of scalars along `FormalTriangular.fstHom A B M` is exact and preserves
   `Type u`-indexed coproducts; for every injective left `A`-module `I`, its restriction sits in a
   canonical short exact sequence `0 ⟶ I ⟶ I × (M →ₗ[A] I) ⟶ (M →ₗ[A] I) ⟶ 0` whose middle term is
   injective over `FormalTriangular A B M` (right adjoint to `X ↦ e₁ • X`) and whose quotient term
   comes from `ModuleCat.{u} B` via `sndHom`.
3. Every left `FormalTriangular A B M`-module `X` fits into the Peirce corner short exact sequence
   `0 ⟶ e₁ • X ⟶ X ⟶ e₂ • X ⟶ 0` with `e₁ • X` restricted along `fstHom` and `e₂ • X` restricted
   along `sndHom`, yielding `PaperLib.DerivedCategory.injectivesGenerateLeft_formalTriangular`.
4. Combining with `FormalTriangular.opRingEquiv` and
   `PaperLib.RingEquiv.injectivesGenerateLeft_iff` yields right injective generation
   `PaperLib.DerivedCategory.injectivesGenerate_formalTriangular`, together with division-ring
   corollaries.

## Main results

* `PaperLib.DerivedCategory.injectivesGenerateLeft_formalTriangular`: left injective generation of
  `FormalTriangular A B M` from `PaperLib.DerivedCategory.InjectivesGenerateLeft A` and
  `PaperLib.DerivedCategory.InjectivesGenerateLeft B`.
* `PaperLib.DerivedCategory.injectivesGenerate_formalTriangular`: right injective generation of
  `FormalTriangular A B M` from `PaperLib.DerivedCategory.InjectivesGenerate A` and
  `PaperLib.DerivedCategory.InjectivesGenerate B`.
* `PaperLib.DerivedCategory.injectivesGenerateLeft_formalTriangular_of_divisionRing`,
  `PaperLib.DerivedCategory.injectivesGenerate_formalTriangular_of_divisionRing`: unconditional left
  and right injective generation for formal upper-triangular matrix rings over division rings.

## References

* Charley Cummings, *Ring Constructions and Generation of the Unbounded Derived Module Category*,
  Algebras and Representation Theory **26** (2023), 281–315, DOI `10.1007/s10468-021-10094-2`.
* Jeremy Rickard, *Unbounded derived categories and the finitistic dimension conjecture*,
  Adv. Math. **354** (2019), 106735, DOI `10.1016/j.aim.2019.106735`.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated MulOpposite

universe w w₁ w₂ u

namespace PaperLib

namespace DerivedCategory

open _root_.DerivedCategory

section PrivateCarriers

@[ext]
private structure LeftCorner {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (X : ModuleCat.{u} (FormalTriangular A B M)) where
  val : X
  idem_smul : FormalTriangular.idemLeft A B M • val = val

@[ext]
private structure RightCorner {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (X : ModuleCat.{u} (FormalTriangular A B M)) where
  val : X
  idem_smul : FormalTriangular.idemRight A B M • val = val

@[ext]
private structure HomRight {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]
    (B : Type u) (I : ModuleCat.{u} A) where
  hom : M →ₗ[A] I

@[ext]
private structure CoindLeft {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]
    (B : Type u) (I : ModuleCat.{u} A) where
  fst : I
  snd : M →ₗ[A] I

variable {A M : Type u} [Ring A] [AddCommGroup M] [Module A M] {B : Type u}

private instance instAddCommGroupHomRight (I : ModuleCat.{u} A) :
    AddCommGroup (HomRight (M := M) B I) where
  zero := ⟨0⟩; add x y := ⟨x.hom + y.hom⟩; neg x := ⟨-x.hom⟩
  sub x y := ⟨x.hom - y.hom⟩; nsmul n x := ⟨n • x.hom⟩; zsmul n x := ⟨n • x.hom⟩
  add_assoc _ _ _ := HomRight.ext (add_assoc _ _ _)
  zero_add _ := HomRight.ext (zero_add _); add_zero _ := HomRight.ext (add_zero _)
  nsmul_zero _ := HomRight.ext (zero_smul ℕ _); nsmul_succ n _ := HomRight.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := HomRight.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := HomRight.ext (zero_zsmul _)
  zsmul_succ' n _ := HomRight.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := HomRight.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := HomRight.ext (neg_add_cancel _)
  add_comm _ _ := HomRight.ext (add_comm _ _)

private instance instAddCommGroupCoindLeft (I : ModuleCat.{u} A) :
    AddCommGroup (CoindLeft (M := M) B I) where
  zero := ⟨0, 0⟩; add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩; neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩; zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := CoindLeft.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CoindLeft.ext (zero_add _) (zero_add _)
  add_zero _ := CoindLeft.ext (add_zero _) (add_zero _)
  nsmul_zero _ := CoindLeft.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := CoindLeft.ext (succ_nsmul _ n) (succ_nsmul _ n)
  sub_eq_add_neg _ _ := CoindLeft.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := CoindLeft.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := CoindLeft.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := CoindLeft.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := CoindLeft.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CoindLeft.ext (add_comm _ _) (add_comm _ _)

@[simp] private lemma coindLeft_zero_fst (I : ModuleCat.{u} A) :
    (0 : CoindLeft (M := M) B I).fst = 0 := rfl

@[simp] private lemma coindLeft_zero_snd (I : ModuleCat.{u} A) :
    (0 : CoindLeft (M := M) B I).snd = 0 := rfl

@[simp] private lemma coindLeft_add_fst {I : ModuleCat.{u} A} (x y : CoindLeft (M := M) B I) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp] private lemma coindLeft_add_snd {I : ModuleCat.{u} A} (x y : CoindLeft (M := M) B I) :
    (x + y).snd = x.snd + y.snd := rfl

end PrivateCarriers

noncomputable section PrivateTriangular

variable {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

private instance instAddCommGroupLeftCorner (X : ModuleCat.{u} (FormalTriangular A B M)) :
    AddCommGroup (LeftCorner X) where
  zero := ⟨0, smul_zero _⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.idem_smul, y.idem_smul]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.idem_smul]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.idem_smul, y.idem_smul]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.idem_smul]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.idem_smul]⟩
  add_assoc _ _ _ := LeftCorner.ext (add_assoc _ _ _)
  zero_add _ := LeftCorner.ext (zero_add _); add_zero _ := LeftCorner.ext (add_zero _)
  nsmul_zero _ := LeftCorner.ext (zero_smul ℕ _); nsmul_succ n _ := LeftCorner.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := LeftCorner.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := LeftCorner.ext (zero_zsmul _)
  zsmul_succ' n _ := LeftCorner.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := LeftCorner.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := LeftCorner.ext (neg_add_cancel _)
  add_comm _ _ := LeftCorner.ext (add_comm _ _)

@[simp] private lemma leftCorner_add_val {X : ModuleCat.{u} (FormalTriangular A B M)}
    (x y : LeftCorner X) : (x + y).val = x.val + y.val := rfl

private lemma idemLeft_smul_mk_left {X : ModuleCat.{u} (FormalTriangular A B M)}
    (a : A) (m : M) (x : X) :
    FormalTriangular.idemLeft A B M • ((⟨a, m, 0⟩ : FormalTriangular A B M) • x) =
      (⟨a, m, 0⟩ : FormalTriangular A B M) • x := by
  rw [← mul_smul, FormalTriangular.idemLeft_mul]

private instance instModuleLeftCorner
    (X : ModuleCat.{u} (FormalTriangular A B M)) :
    Module A (LeftCorner X) where
  smul a x := ⟨(⟨a, 0, 0⟩ : FormalTriangular A B M) • x.val, idemLeft_smul_mk_left a 0 x.val⟩
  one_smul x := LeftCorner.ext x.idem_smul
  mul_smul a₁ a₂ x := LeftCorner.ext <| by
    change (⟨a₁ * a₂, 0, 0⟩ : FormalTriangular A B M) • x.val =
      (⟨a₁, 0, 0⟩ : FormalTriangular A B M) • (⟨a₂, 0, 0⟩ : FormalTriangular A B M) • x.val
    rw [← mul_smul]; congr 1; ext <;> simp
  smul_zero a := LeftCorner.ext <| smul_zero (⟨a, 0, 0⟩ : FormalTriangular A B M)
  smul_add a x y := LeftCorner.ext <| smul_add (⟨a, 0, 0⟩ : FormalTriangular A B M) x.val y.val
  add_smul a₁ a₂ x := LeftCorner.ext <| by
    change (⟨a₁ + a₂, 0, 0⟩ : FormalTriangular A B M) • x.val =
      (⟨a₁, 0, 0⟩ : FormalTriangular A B M) • x.val +
        (⟨a₂, 0, 0⟩ : FormalTriangular A B M) • x.val
    rw [← add_smul]; congr 1; ext <;> simp
  zero_smul x := LeftCorner.ext <| zero_smul (FormalTriangular A B M) x.val

@[simp]
private lemma leftCorner_smul_val {X : ModuleCat.{u} (FormalTriangular A B M)}
    (a : A) (x : LeftCorner X) :
    (a • x).val = (⟨a, 0, 0⟩ : FormalTriangular A B M) • x.val := rfl

private abbrev leftCornerObj (X : ModuleCat.{u} (FormalTriangular A B M)) : ModuleCat.{u} A :=
  ModuleCat.of A (LeftCorner X)

private def leftCornerMap {X Y : ModuleCat.{u} (FormalTriangular A B M)} (f : X ⟶ Y) :
    leftCornerObj X ⟶ leftCornerObj Y :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.val, by rw [← map_smul f.hom, x.idem_smul]⟩
      map_add' := fun x y ↦ LeftCorner.ext (map_add f.hom x.val y.val)
      map_smul' := fun a x ↦ LeftCorner.ext
        (map_smul f.hom (⟨a, 0, 0⟩ : FormalTriangular A B M) x.val) }

private def mkLeftProj (X : ModuleCat.{u} (FormalTriangular A B M)) : X →+ LeftCorner X where
  toFun x := ⟨FormalTriangular.idemLeft A B M • x,
    by rw [← mul_smul, FormalTriangular.idemLeft_mul_idemLeft]⟩
  map_zero' := LeftCorner.ext (smul_zero _)
  map_add' x y := LeftCorner.ext (smul_add _ x y)

private def offLeftHom (X : ModuleCat.{u} (FormalTriangular A B M)) (x : X) :
    M →ₗ[A] LeftCorner X where
  toFun m := ⟨(⟨0, m, 0⟩ : FormalTriangular A B M) • x, idemLeft_smul_mk_left 0 m x⟩
  map_add' m₁ m₂ := LeftCorner.ext <| by
    rw [leftCorner_add_val]
    change (⟨0, m₁ + m₂, 0⟩ : FormalTriangular A B M) • x =
      (⟨0, m₁, 0⟩ : FormalTriangular A B M) • x + (⟨0, m₂, 0⟩ : FormalTriangular A B M) • x
    rw [← add_smul]; congr 1; ext <;> simp
  map_smul' a m := LeftCorner.ext <| by
    rw [RingHom.id_apply, leftCorner_smul_val]
    change (⟨0, a • m, 0⟩ : FormalTriangular A B M) • x =
      (⟨a, 0, 0⟩ : FormalTriangular A B M) • ((⟨0, m, 0⟩ : FormalTriangular A B M) • x)
    rw [← mul_smul]; congr 1; ext <;> simp

@[simp]
private lemma offLeftHom_val (X : ModuleCat.{u} (FormalTriangular A B M)) (x : X) (m : M) :
    (offLeftHom X x m).val = (⟨0, m, 0⟩ : FormalTriangular A B M) • x := rfl

private instance instAddCommGroupRightCorner (X : ModuleCat.{u} (FormalTriangular A B M)) :
    AddCommGroup (RightCorner X) where
  zero := ⟨0, smul_zero _⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.idem_smul, y.idem_smul]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.idem_smul]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.idem_smul, y.idem_smul]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.idem_smul]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.idem_smul]⟩
  add_assoc _ _ _ := RightCorner.ext (add_assoc _ _ _)
  zero_add _ := RightCorner.ext (zero_add _); add_zero _ := RightCorner.ext (add_zero _)
  nsmul_zero _ := RightCorner.ext (zero_smul ℕ _)
  nsmul_succ n _ := RightCorner.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := RightCorner.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := RightCorner.ext (zero_zsmul _)
  zsmul_succ' n _ := RightCorner.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := RightCorner.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := RightCorner.ext (neg_add_cancel _)
  add_comm _ _ := RightCorner.ext (add_comm _ _)

private lemma idemRight_smul_mk_right {X : ModuleCat.{u} (FormalTriangular A B M)}
    (b : B) (x : X) :
    FormalTriangular.idemRight A B M • ((⟨0, 0, b⟩ : FormalTriangular A B M) • x) =
      (⟨0, 0, b⟩ : FormalTriangular A B M) • x := by
  rw [← mul_smul, FormalTriangular.idemRight_mul]

private instance instModuleRightCorner (X : ModuleCat.{u} (FormalTriangular A B M)) :
    Module B (RightCorner X) where
  smul b x := ⟨(⟨0, 0, b⟩ : FormalTriangular A B M) • x.val, idemRight_smul_mk_right b x.val⟩
  one_smul x := RightCorner.ext x.idem_smul
  mul_smul b₁ b₂ x := RightCorner.ext <| by
    change (⟨0, 0, b₁ * b₂⟩ : FormalTriangular A B M) • x.val =
      (⟨0, 0, b₁⟩ : FormalTriangular A B M) • (⟨0, 0, b₂⟩ : FormalTriangular A B M) • x.val
    rw [← mul_smul]; congr 1; ext <;> simp
  smul_zero b := RightCorner.ext <| smul_zero (⟨0, 0, b⟩ : FormalTriangular A B M)
  smul_add b x y := RightCorner.ext <| smul_add (⟨0, 0, b⟩ : FormalTriangular A B M) x.val y.val
  add_smul b₁ b₂ x := RightCorner.ext <| by
    change (⟨0, 0, b₁ + b₂⟩ : FormalTriangular A B M) • x.val =
      (⟨0, 0, b₁⟩ : FormalTriangular A B M) • x.val +
        (⟨0, 0, b₂⟩ : FormalTriangular A B M) • x.val
    rw [← add_smul]; congr 1; ext <;> simp
  zero_smul x := RightCorner.ext <| zero_smul (FormalTriangular A B M) x.val

@[simp] private lemma rightCorner_smul_val {X : ModuleCat.{u} (FormalTriangular A B M)}
    (b : B) (x : RightCorner X) :
    (b • x).val = (⟨0, 0, b⟩ : FormalTriangular A B M) • x.val := rfl

private abbrev rightCornerObj (X : ModuleCat.{u} (FormalTriangular A B M)) : ModuleCat.{u} B :=
  ModuleCat.of B (RightCorner X)

private def rightCornerMap {X Y : ModuleCat.{u} (FormalTriangular A B M)} (f : X ⟶ Y) :
    rightCornerObj X ⟶ rightCornerObj Y :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.val, by rw [← map_smul f.hom, x.idem_smul]⟩
      map_add' := fun x y ↦ RightCorner.ext (map_add f.hom x.val y.val)
      map_smul' := fun b x ↦ RightCorner.ext
        (map_smul f.hom (⟨0, 0, b⟩ : FormalTriangular A B M) x.val) }

private def cornerInl (X : ModuleCat.{u} (FormalTriangular A B M)) :
    (ModuleCat.restrictScalars.{u} (FormalTriangular.fstHom A B M)).obj (leftCornerObj X) ⟶ X :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} (FormalTriangular.fstHom A B M)).obj
      (leftCornerObj X))
    { toFun := fun x : LeftCorner X ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun t (x : LeftCorner X) ↦ by
        change (t.fst • x).val = t • x.val
        rw [leftCorner_smul_val, ← FormalTriangular.mul_idemLeft t, mul_smul, x.idem_smul] }

private def cornerSndProj (X : ModuleCat.{u} (FormalTriangular A B M)) :
    X ⟶ (ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)).obj (rightCornerObj X) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)).obj
      (rightCornerObj X))
    { toFun := fun x ↦ (⟨FormalTriangular.idemRight A B M • x,
        by rw [← mul_smul, FormalTriangular.idemRight_mul_idemRight]⟩ : RightCorner X)
      map_add' := fun x y ↦ RightCorner.ext (smul_add _ x y)
      map_smul' := fun t x ↦ RightCorner.ext <| by
        change FormalTriangular.idemRight A B M • (t • x) =
          (t.snd • (⟨FormalTriangular.idemRight A B M • x,
            by rw [← mul_smul, FormalTriangular.idemRight_mul_idemRight]⟩ : RightCorner X)).val
        rw [rightCorner_smul_val, ← mul_smul, FormalTriangular.idemRight_mul, ← mul_smul,
          FormalTriangular.mul_idemRight] }

private lemma cornerInl_comp_cornerSndProj (X : ModuleCat.{u} (FormalTriangular A B M)) :
    cornerInl X ≫ cornerSndProj X = 0 := by
  ext (x : LeftCorner X) : 2
  apply RightCorner.ext
  change FormalTriangular.idemRight A B M • x.val = 0
  rw [← x.idem_smul, ← mul_smul, FormalTriangular.idemRight_mul_idemLeft, zero_smul]

private theorem cornerShortExact (X : ModuleCat.{u} (FormalTriangular A B M)) :
    (ShortComplex.mk (cornerInl X) (cornerSndProj X)
      (cornerInl_comp_cornerSndProj X)).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ by
    have hx0 : FormalTriangular.idemRight A B M • x = 0 := congrArg RightCorner.val hx
    have hx1 : FormalTriangular.idemLeft A B M • x = x := by
      calc FormalTriangular.idemLeft A B M • x
          = FormalTriangular.idemLeft A B M • x + FormalTriangular.idemRight A B M • x := by
              rw [hx0, add_zero]
        _ = (FormalTriangular.idemLeft A B M + FormalTriangular.idemRight A B M) • x :=
              (add_smul _ _ x).symm
        _ = x := by rw [FormalTriangular.idemLeft_add_idemRight, one_smul]
    exact ⟨(⟨x, hx1⟩ : LeftCorner X), rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦ LeftCorner.ext h
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun (y : RightCorner X) ↦
    ⟨y.val, RightCorner.ext y.idem_smul⟩

private theorem injective_restrictScalars_sndHom (K : ModuleCat.{u} B) [Injective K] :
    Injective ((ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)).obj K) where
  factors {X Y} g f hf := by
    have hf_inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    have hmono : Mono (rightCornerMap f) := (ModuleCat.mono_iff_injective _).mpr fun x₁ x₂ h ↦
      RightCorner.ext (hf_inj (congrArg RightCorner.val h))
    let g' : rightCornerObj X ⟶ K :=
      ModuleCat.ofHom
        { toFun := fun x ↦ g.hom x.val
          map_add' := fun x y ↦ map_add g.hom x.val y.val
          map_smul' := fun b x ↦ by
            rw [rightCorner_smul_val]
            exact g.hom.map_smul (⟨0, 0, b⟩ : FormalTriangular A B M) x.val }
    obtain ⟨h₀, hh₀⟩ := Injective.factors g' (rightCornerMap f)
    refine ⟨cornerSndProj Y ≫
      (ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)).map h₀, ?_⟩
    ext x
    have step := congrArg (fun φ : rightCornerObj X ⟶ K ↦
      φ.hom ⟨FormalTriangular.idemRight A B M • x,
        by rw [← mul_smul, FormalTriangular.idemRight_mul_idemRight]⟩) hh₀
    change h₀.hom ⟨f.hom (FormalTriangular.idemRight A B M • x), _⟩ =
      g.hom (FormalTriangular.idemRight A B M • x) at step
    change h₀.hom ⟨FormalTriangular.idemRight A B M • f.hom x, _⟩ = g.hom x
    have hfx : (⟨FormalTriangular.idemRight A B M • f.hom x,
        by rw [← mul_smul, FormalTriangular.idemRight_mul_idemRight]⟩ : RightCorner Y) =
        ⟨f.hom (FormalTriangular.idemRight A B M • x),
          by rw [← map_smul f.hom, ← mul_smul, FormalTriangular.idemRight_mul_idemRight]⟩ :=
      RightCorner.ext (map_smul f.hom _ x).symm
    rw [congrArg h₀.hom hfx, step]
    have hg1 := g.hom.map_smul (FormalTriangular.idemRight A B M) x
    exact hg1.trans (one_smul B (g.hom x))

private def precompOpSMul (I : ModuleCat.{u} A) (b : B) (φ : M →ₗ[A] I) : M →ₗ[A] I where
  toFun m := φ (op b • m)
  map_add' m₁ m₂ := by rw [smul_add, map_add]
  map_smul' a m := by rw [← smul_comm a (op b) m, map_smul]; rfl

@[simp]
private lemma precompOpSMul_apply (I : ModuleCat.{u} A) (b : B) (φ : M →ₗ[A] I) (m : M) :
    precompOpSMul (M := M) I b φ m = φ (op b • m) := rfl

private instance instModuleHomRight (I : ModuleCat.{u} A) :
    Module B (HomRight (M := M) B I) where
  smul b x := ⟨precompOpSMul I b x.hom⟩
  one_smul x := by ext m; exact congrArg x.hom (one_smul Bᵐᵒᵖ m)
  mul_smul b₁ b₂ x := by
    ext m
    change x.hom (op (b₁ * b₂) • m) = x.hom (op b₂ • (op b₁ • m))
    rw [op_mul, mul_smul]
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
  add_smul b₁ b₂ x := by
    ext m
    change x.hom (op (b₁ + b₂) • m) = x.hom (op b₁ • m) + x.hom (op b₂ • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul x := by
    ext m
    change x.hom (op (0 : B) • m) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero]

private instance instModuleCoindLeft (I : ModuleCat.{u} A) :
    Module (FormalTriangular A B M) (CoindLeft (M := M) B I) where
  smul t x := ⟨t.fst • x.fst + x.snd t.offDiag, precompOpSMul I t.snd x.snd⟩
  one_smul x := by
    ext
    · change (1 : A) • x.fst + x.snd 0 = x.fst
      rw [one_smul, map_zero, add_zero]
    · change x.snd (op (1 : B) • _) = x.snd _
      rw [op_one, one_smul]
  mul_smul t₁ t₂ x := by
    ext
    · change (t₁.fst * t₂.fst) • x.fst +
          x.snd (t₁.fst • t₂.offDiag + op t₂.snd • t₁.offDiag) =
        t₁.fst • (t₂.fst • x.fst + x.snd t₂.offDiag) + x.snd (op t₂.snd • t₁.offDiag)
      rw [mul_smul, map_add, map_smul, smul_add, add_assoc]
    · change x.snd (op (t₁.snd * t₂.snd) • _) = x.snd (op t₂.snd • (op t₁.snd • _))
      rw [op_mul, mul_smul]
  smul_zero t := by
    ext
    · change t.fst • (0 : I) + (0 : M →ₗ[A] I) t.offDiag = 0
      simp
    · rfl
  smul_add t x y := by
    ext
    · change t.fst • (x.fst + y.fst) + (x.snd + y.snd) t.offDiag =
        (t.fst • x.fst + x.snd t.offDiag) + (t.fst • y.fst + y.snd t.offDiag)
      rw [smul_add, LinearMap.add_apply]; abel
    · rfl
  add_smul t₁ t₂ x := by
    ext
    · change (t₁.fst + t₂.fst) • x.fst + x.snd (t₁.offDiag + t₂.offDiag) =
        (t₁.fst • x.fst + x.snd t₁.offDiag) + (t₂.fst • x.fst + x.snd t₂.offDiag)
      rw [add_smul, map_add]; abel
    · change x.snd (op (t₁.snd + t₂.snd) • _) = x.snd (op t₁.snd • _) + x.snd (op t₂.snd • _)
      rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul x := by
    ext
    · change (0 : A) • x.fst + x.snd 0 = 0
      simp
    · change x.snd (op (0 : B) • _) = 0
      rw [MulOpposite.op_zero, zero_smul, map_zero]

@[simp]
private lemma coindLeft_smul_fst {I : ModuleCat.{u} A}
    (t : FormalTriangular A B M) (x : CoindLeft (M := M) B I) :
    (t • x).fst = t.fst • x.fst + x.snd t.offDiag := rfl

@[simp]
private lemma coindLeft_smul_snd {I : ModuleCat.{u} A}
    (t : FormalTriangular A B M) (x : CoindLeft (M := M) B I) :
    (t • x).snd = precompOpSMul I t.snd x.snd := rfl

private theorem injective_coindLeft (I : ModuleCat.{u} A) [Injective I] :
    Injective (ModuleCat.of (FormalTriangular A B M) (CoindLeft (M := M) B I)) where
  factors {X Y} g f hf := by
    have hf_inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    have hmono : Mono (leftCornerMap f) := (ModuleCat.mono_iff_injective _).mpr fun x₁ x₂ h ↦
      LeftCorner.ext (hf_inj (congrArg LeftCorner.val h))
    let g' : leftCornerObj X ⟶ I :=
      ModuleCat.ofHom
        { toFun := fun x ↦ (g.hom x.val).fst
          map_add' := fun x y ↦ congrArg CoindLeft.fst (map_add g.hom x.val y.val)
          map_smul' := fun a x ↦ by
            rw [leftCorner_smul_val]
            have h1 := congrArg CoindLeft.fst
              (g.hom.map_smul (⟨a, 0, 0⟩ : FormalTriangular A B M) x.val)
            simp at h1 ⊢ }
    obtain ⟨h₀, hh₀⟩ := Injective.factors g' (leftCornerMap f)
    let h : Y ⟶ ModuleCat.of (FormalTriangular A B M) (CoindLeft (M := M) B I) :=
      ModuleCat.ofHom
        { toFun := fun y ↦ ⟨h₀.hom (mkLeftProj Y y), h₀.hom.comp (offLeftHom Y y)⟩
          map_add' := fun y₁ y₂ ↦ by
            ext
            · rw [coindLeft_add_fst, map_add (mkLeftProj Y), map_add h₀.hom]
            · rw [coindLeft_add_snd, LinearMap.add_apply]
              rename_i m
              have hl : offLeftHom Y (y₁ + y₂) m = offLeftHom Y y₁ m + offLeftHom Y y₂ m :=
                LeftCorner.ext (smul_add _ y₁ y₂)
              exact (congrArg h₀.hom hl).trans (map_add h₀.hom _ _)
          map_smul' := fun t y ↦ by
            ext
            · rw [RingHom.id_apply, coindLeft_smul_fst]
              have hmul : FormalTriangular.idemLeft A B M * t =
                  (⟨t.fst, 0, 0⟩ : FormalTriangular A B M) * FormalTriangular.idemLeft A B M +
                    ⟨0, t.offDiag, 0⟩ := by ext <;> simp
              have hl : mkLeftProj Y (t • y) =
                  t.fst • mkLeftProj Y y + offLeftHom Y y t.offDiag := LeftCorner.ext <| by
                change FormalTriangular.idemLeft A B M • (t • y) =
                  (⟨t.fst, 0, 0⟩ : FormalTriangular A B M) •
                    (FormalTriangular.idemLeft A B M • y) +
                    (⟨0, t.offDiag, 0⟩ : FormalTriangular A B M) • y
                rw [← mul_smul, hmul, add_smul, mul_smul]
              exact (congrArg h₀.hom hl).trans
                ((map_add h₀.hom _ _).trans (congrArg (· + _) (h₀.hom.map_smul t.fst _)))
            · rw [RingHom.id_apply, coindLeft_smul_snd, precompOpSMul_apply]
              rename_i m
              have hmul : (⟨0, m, 0⟩ : FormalTriangular A B M) * t =
                  ⟨0, op t.snd • m, 0⟩ := by ext <;> simp
              have hl : offLeftHom Y (t • y) m = offLeftHom Y y (op t.snd • m) :=
                LeftCorner.ext <| by
                  rw [offLeftHom_val, offLeftHom_val, ← mul_smul, hmul]
              exact congrArg h₀.hom hl }
    refine ⟨h, ?_⟩
    ext x
    · have step := congrArg (fun φ : leftCornerObj X ⟶ I ↦ φ.hom (mkLeftProj X x)) hh₀
      change h₀.hom (leftCornerMap f |>.hom (mkLeftProj X x)) =
        (g.hom (FormalTriangular.idemLeft A B M • x)).fst at step
      change h₀.hom (mkLeftProj Y (f.hom x)) = (g.hom x).fst
      have hfx : mkLeftProj Y (f.hom x) = (leftCornerMap f).hom (mkLeftProj X x) :=
        LeftCorner.ext (map_smul f.hom _ x).symm
      rw [hfx, step]
      have hg1 := congrArg CoindLeft.fst (g.hom.map_smul (FormalTriangular.idemLeft A B M) x)
      simp at hg1 ⊢
    · rename_i m
      have step := congrArg (fun φ : leftCornerObj X ⟶ I ↦ φ.hom (offLeftHom X x m)) hh₀
      change h₀.hom ((leftCornerMap f).hom (offLeftHom X x m)) =
        (g.hom ((⟨0, m, 0⟩ : FormalTriangular A B M) • x)).fst at step
      change h₀.hom (offLeftHom Y (f.hom x) m) = (g.hom x).snd m
      have hfx : offLeftHom Y (f.hom x) m = (leftCornerMap f).hom (offLeftHom X x m) :=
        LeftCorner.ext (map_smul f.hom _ x).symm
      rw [hfx, step]
      have hgm := congrArg CoindLeft.fst
        (g.hom.map_smul (⟨0, m, 0⟩ : FormalTriangular A B M) x)
      simp at hgm ⊢

private def coindInl (I : ModuleCat.{u} A) :
    (ModuleCat.restrictScalars.{u} (FormalTriangular.fstHom A B M)).obj I ⟶
      ModuleCat.of (FormalTriangular A B M) (CoindLeft (M := M) B I) :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} (FormalTriangular.fstHom A B M)).obj I)
    { toFun := fun i : I ↦ ⟨i, 0⟩
      map_add' := fun _ _ ↦ CoindLeft.ext rfl (zero_add 0).symm
      map_smul' := fun t (i : I) ↦ CoindLeft.ext (by
        change t.fst • i = t.fst • i + (0 : M →ₗ[A] I) t.offDiag
        simp) rfl }

private def coindSnd (I : ModuleCat.{u} A) :
    ModuleCat.of (FormalTriangular A B M) (CoindLeft (M := M) B I) ⟶
      (ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)).obj
        (ModuleCat.of B (HomRight (M := M) B I)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)).obj
      (ModuleCat.of B (HomRight (M := M) B I)))
    { toFun := fun z ↦ (⟨z.snd⟩ : HomRight (M := M) B I)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coindInl_comp_coindSnd (I : ModuleCat.{u} A) :
    coindInl (B := B) (M := M) I ≫ coindSnd (B := B) (M := M) I = 0 := by
  ext (i : I) : 2
  exact HomRight.ext rfl

private theorem coindShortExact (I : ModuleCat.{u} A) :
    (ShortComplex.mk (coindInl (B := B) (M := M) I) (coindSnd (B := B) (M := M) I)
      (coindInl_comp_coindSnd I)).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun z hz ↦ by
    have hz0 : z.snd = 0 := congrArg HomRight.hom hz
    exact ⟨z.fst, CoindLeft.ext rfl hz0.symm⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦ congrArg CoindLeft.fst h
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun (w : HomRight (M := M) B I) ↦
    ⟨⟨0, w.hom⟩, HomRight.ext rfl⟩

end PrivateTriangular

/-- **Left injective generation for formal upper-triangular matrix rings** (Cummings 2023,
Example 6.11): for associative rings `A, B : Type u` and an `(A, B)`-bimodule `M : Type u`, if
injectives generate the left derived categories of `A` and `B`, then injectives generate the left
derived category of `FormalTriangular A B M`. -/
theorem injectivesGenerateLeft_formalTriangular
    {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    [HasDerivedCategory.{w} (ModuleCat.{u} (FormalTriangular A B M))]
    (hA : InjectivesGenerateLeft A) (hB : InjectivesGenerateLeft B) :
    InjectivesGenerateLeft (FormalTriangular A B M) := by
  let T := FormalTriangular A B M
  let FA : ModuleCat.{u} A ⥤ ModuleCat.{u} T :=
    ModuleCat.restrictScalars.{u} (FormalTriangular.fstHom A B M)
  let FB : ModuleCat.{u} B ⥤ ModuleCat.{u} T :=
    ModuleCat.restrictScalars.{u} (FormalTriangular.sndHom A B M)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) FA := fun _ ↦ ⟨inferInstance⟩
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) FB := fun _ ↦ ⟨inferInstance⟩
  have hFB : ∀ K : ModuleCat.{u} B,
      CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle T)
        ((singleFunctor (ModuleCat.{u} T) 0).obj (FB.obj K)) := fun K ↦ by
    refine localizingClosureOfSize_single_map_of_injectivesGenerateLeft FB
      (fun I hI ↦ ?_) hB K
    have : Injective (FB.obj I) := injective_restrictScalars_sndHom I
    exact CategoryTheory.ObjectProperty.le_localizingClosureOfSize.{u} _ _
      (isInjectiveSingle_single (FB.obj I))
  have hFA : ∀ N : ModuleCat.{u} A,
      CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle T)
        ((singleFunctor (ModuleCat.{u} T) 0).obj (FA.obj N)) := fun N ↦ by
    refine localizingClosureOfSize_single_map_of_injectivesGenerateLeft FA
      (fun I hI ↦ ?_) hA N
    have : Injective (ModuleCat.of T (CoindLeft (M := M) B I)) := injective_coindLeft I
    have hCoind : CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle T)
        ((singleFunctor (ModuleCat.{u} T) 0).obj (ModuleCat.of T (CoindLeft (M := M) B I))) :=
      CategoryTheory.ObjectProperty.le_localizingClosureOfSize.{u} _ _
        (isInjectiveSingle_single (ModuleCat.of T (CoindLeft (M := M) B I)))
    have hSES := coindShortExact (B := B) (M := M) I
    exact (CategoryTheory.ObjectProperty.localizingClosureOfSize.{u}
        (isInjectiveSingle T)).ext_of_isTriangulatedClosed₁
      hSES.singleTriangle hSES.singleTriangle_distinguished hCoind
      (hFB (ModuleCat.of B (HomRight (M := M) B I)))
  rw [injectivesGenerateLeft_iff_forall_single]
  intro X
  have hSES := cornerShortExact X
  exact (CategoryTheory.ObjectProperty.localizingClosureOfSize.{u}
      (isInjectiveSingle T)).ext_of_isTriangulatedClosed₂
    hSES.singleTriangle hSES.singleTriangle_distinguished
    (hFA (leftCornerObj X)) (hFB (rightCornerObj X))

/-- **Right injective generation for formal upper-triangular matrix rings** (Cummings 2023,
Example 6.11): for associative rings `A, B : Type u` and an `(A, B)`-bimodule `M : Type u`, if
injectives generate the right-module derived categories of `A` and `B`, then injectives generate
the right-module derived category of `FormalTriangular A B M`. -/
theorem injectivesGenerate_formalTriangular
    {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} Aᵐᵒᵖ)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} Bᵐᵒᵖ)]
    [HasDerivedCategory.{w} (ModuleCat.{u} (FormalTriangular A B M)ᵐᵒᵖ)]
    (hA : InjectivesGenerate A) (hB : InjectivesGenerate B) :
    InjectivesGenerate (FormalTriangular A B M) := by
  let _ : HasDerivedCategory (ModuleCat.{u}
      (FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (FormalTriangular.OpBimodule A M))) :=
    HasDerivedCategory.standard _
  rw [injectivesGenerate_iff_left_op] at hA hB ⊢
  exact (PaperLib.RingEquiv.injectivesGenerateLeft_iff
      (FormalTriangular.opRingEquiv A B M)).mpr
    (injectivesGenerateLeft_formalTriangular hB hA)

/-- Over division rings `D₁, D₂ : Type u` with any `(D₁, D₂)`-bimodule `M : Type u`, injectives
generate the left derived category of `FormalTriangular D₁ D₂ M`. -/
theorem injectivesGenerateLeft_formalTriangular_of_divisionRing
    (D₁ D₂ M : Type u) [DivisionRing D₁] [DivisionRing D₂] [AddCommGroup M]
    [Module D₁ M] [Module D₂ᵐᵒᵖ M] [SMulCommClass D₁ D₂ᵐᵒᵖ M]
    [HasDerivedCategory.{w} (ModuleCat.{u} (FormalTriangular D₁ D₂ M))] :
    InjectivesGenerateLeft (FormalTriangular D₁ D₂ M) := by
  let _ : HasDerivedCategory (ModuleCat.{u} D₁) := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (ModuleCat.{u} D₂) := HasDerivedCategory.standard _
  exact injectivesGenerateLeft_formalTriangular
    (injectivesGenerateLeft_of_divisionRing D₁)
    (injectivesGenerateLeft_of_divisionRing D₂)

/-- Over division rings `D₁, D₂ : Type u` with any `(D₁, D₂)`-bimodule `M : Type u`, injectives
generate the right-module derived category of `FormalTriangular D₁ D₂ M`. -/
theorem injectivesGenerate_formalTriangular_of_divisionRing
    (D₁ D₂ M : Type u) [DivisionRing D₁] [DivisionRing D₂] [AddCommGroup M]
    [Module D₁ M] [Module D₂ᵐᵒᵖ M] [SMulCommClass D₁ D₂ᵐᵒᵖ M]
    [HasDerivedCategory.{w} (ModuleCat.{u} (FormalTriangular D₁ D₂ M)ᵐᵒᵖ)] :
    InjectivesGenerate (FormalTriangular D₁ D₂ M) := by
  let _ : HasDerivedCategory (ModuleCat.{u} D₁ᵐᵒᵖ) := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (ModuleCat.{u} D₂ᵐᵒᵖ) := HasDerivedCategory.standard _
  exact injectivesGenerate_formalTriangular
    (injectivesGenerate_of_divisionRing D₁)
    (injectivesGenerate_of_divisionRing D₂)

end DerivedCategory

end PaperLib
