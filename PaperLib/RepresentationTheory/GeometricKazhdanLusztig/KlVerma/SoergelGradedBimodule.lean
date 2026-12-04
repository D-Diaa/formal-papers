/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Module.GradedModule.Nakayama
public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.Algebra.Module.GradedModule.Shift
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelRing

/-!
# Graded `(R, R)`-Bimodules over the Soergel Polynomial Ring

For a vector space `N` over a field `F`, this file constructs the `F`-linear additive,
idempotent-complete category `GradedRBimodule F N` of `ℤ`-graded `(R, R)`-bimodules over
`R := soergelRing F N`, together with:

* degree shift functors `shift B n` (with `(B.shift n).piece k = B.piece (k + n)`),
* zero object, binary and finite biproducts, homogeneous subbimodules and quotients,
* idempotent completeness via homogeneous image subbimodules,
* lightweight `LeftMod B` / `RightMod B` wrappers avoiding left/right `Module` diamonds,
* the regular bimodule `regularBimodule F N`, and
* finite-dimensionality of degree-0 morphism spaces `Hom(B, C)` when `B` is left-finitely
  generated and `C` has finite-dimensional homogeneous pieces.

## Main definitions

* `SoergelBimodule.GradedRBimodule`: `ℤ`-graded `(R, R)`-bimodules over `R = soergelRing F N`.
* `SoergelBimodule.GradedRBimoduleHom`: degree-0 `(R, R)`-bimodule homomorphisms.
* `SoergelBimodule.GradedRBimodule.shift`, `SoergelBimodule.shiftFunctor`: grading shift `B(n)`.
* `SoergelBimodule.regularBimodule`: the unit `(R, R)`-bimodule `R`.
* `SoergelBimodule.LeftMod`, `SoergelBimodule.RightMod`: diamond-free left and right `R`-module
  views of a graded bimodule.

## Main results

* `SoergelBimodule.instHasFiniteBiproductsGradedRBimodule`: finite biproducts exist.
* `SoergelBimodule.instIsIdempotentCompleteGradedRBimodule`: all idempotents split.
* `SoergelBimodule.finiteDimensional_hom_of_leftFinite`: `FiniteDimensional F (B ⟶ C)` when `B` is
  finitely generated as a left `R`-module and `C` has finite-dimensional graded pieces.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory CategoryTheory.Limits TauCeti

universe uF uN

variable (F : Type uF) (N : Type uN) [Field F] [AddCommGroup N] [Module F N]

/-! ### Objects and Morphisms -/

/-- A `ℤ`-graded `(R, R)`-bimodule over `R := soergelRing F N` with central `F`-action.
Left and right `R`-module structures are stored explicitly as fields so there is no typeclass
diamond between the left and right actions. -/
structure GradedRBimodule where
  /-- Underlying carrier type. -/
  carrier : Type (max uF uN)
  [addCommGroup : AddCommGroup carrier]
  [moduleF : Module F carrier]
  /-- Left action of `R = soergelRing F N`. -/
  leftModule : Module (soergelRing F N) carrier
  /-- Right action of `R = soergelRing F N` (stored as a left module since `R` is commutative). -/
  rightModule : Module (soergelRing F N) carrier
  /-- Left and right `R`-actions commute. -/
  lsmul_rsmul : ∀ (r s : soergelRing F N) (x : carrier),
    @HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) r
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) s x) =
    @HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) s
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) r x)
  /-- Left `R`-action extends the `F`-action. -/
  lsmul_algebraMap : ∀ (c : F) (x : carrier),
    @HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) (algebraMap F (soergelRing F N) c) x =
      c • x
  /-- Right `R`-action extends the `F`-action. -/
  rsmul_algebraMap : ∀ (c : F) (x : carrier),
    @HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) (algebraMap F (soergelRing F N) c) x =
      c • x
  /-- Internal `ℤ`-grading over `F`. -/
  grading : TauCeti.InternalGrading F carrier ℤ
  /-- Left `R`-action is graded. -/
  lsmul_mem : ∀ {p q : ℤ} {r : soergelRing F N} {x : carrier},
    r ∈ soergelGrading F N p → x ∈ grading.piece q →
      @HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) r x ∈ grading.piece (p + q)
  /-- Right `R`-action is graded. -/
  rsmul_mem : ∀ {p q : ℤ} {r : soergelRing F N} {x : carrier},
    r ∈ soergelGrading F N p → x ∈ grading.piece q →
      @HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) r x ∈ grading.piece (q + p)

attribute [instance] GradedRBimodule.addCommGroup GradedRBimodule.moduleF

instance instCoeSortGradedRBimodule : CoeSort (GradedRBimodule F N) (Type (max uF uN)) :=
  ⟨GradedRBimodule.carrier⟩

variable {F N}

namespace GradedRBimodule

/-- Left scalar multiplication by `r : soergelRing F N`. -/
def lsmul (B : GradedRBimodule F N) (r : soergelRing F N) (x : B) : B :=
  @HSMul.hSMul _ _ _ (@instHSMul _ _ B.leftModule.toSMul) r x

/-- Right scalar multiplication by `r : soergelRing F N`. -/
def rsmul (B : GradedRBimodule F N) (x : B) (r : soergelRing F N) : B :=
  @HSMul.hSMul _ _ _ (@instHSMul _ _ B.rightModule.toSMul) r x

/-- Degree-`k` homogeneous piece of `B`. -/
abbrev piece (B : GradedRBimodule F N) (k : ℤ) : Submodule F B :=
  B.grading.piece k

@[simp] theorem lsmul_one (B : GradedRBimodule F N) (x : B) : B.lsmul 1 x = x :=
  B.leftModule.one_smul x

@[simp] theorem lsmul_zero (B : GradedRBimodule F N) (x : B) : B.lsmul 0 x = 0 :=
  B.leftModule.zero_smul x

@[simp] theorem lsmul_zero_right (B : GradedRBimodule F N) (r : soergelRing F N) :
    B.lsmul r 0 = 0 :=
  B.leftModule.smul_zero r

theorem lsmul_add (B : GradedRBimodule F N) (r : soergelRing F N) (x y : B) :
    B.lsmul r (x + y) = B.lsmul r x + B.lsmul r y :=
  B.leftModule.smul_add r x y

theorem add_lsmul (B : GradedRBimodule F N) (r s : soergelRing F N) (x : B) :
    B.lsmul (r + s) x = B.lsmul r x + B.lsmul s x :=
  B.leftModule.add_smul r s x

theorem lsmul_mul (B : GradedRBimodule F N) (r s : soergelRing F N) (x : B) :
    B.lsmul (r * s) x = B.lsmul r (B.lsmul s x) :=
  B.leftModule.mul_smul r s x

theorem lsmul_neg (B : GradedRBimodule F N) (r : soergelRing F N) (x : B) :
    B.lsmul r (-x) = -B.lsmul r x := by
  let _ := B.leftModule
  exact smul_neg r x

theorem lsmul_sub (B : GradedRBimodule F N) (r : soergelRing F N) (x y : B) :
    B.lsmul r (x - y) = B.lsmul r x - B.lsmul r y := by
  let _ := B.leftModule
  exact smul_sub r x y

theorem lsmul_algebraMap' (B : GradedRBimodule F N) (c : F) (x : B) :
    B.lsmul (algebraMap F (soergelRing F N) c) x = c • x :=
  B.lsmul_algebraMap c x

@[simp] theorem lsmul_smul (B : GradedRBimodule F N) (c : F) (r : soergelRing F N) (x : B) :
    B.lsmul (c • r) x = c • B.lsmul r x := by
  rw [Algebra.smul_def, B.lsmul_mul, B.lsmul_algebraMap']

@[simp] theorem lsmul_smul_right (B : GradedRBimodule F N) (r : soergelRing F N) (c : F) (x : B) :
    B.lsmul r (c • x) = c • B.lsmul r x := by
  rw [← B.lsmul_algebraMap' c x, ← B.lsmul_mul, mul_comm, B.lsmul_mul, B.lsmul_algebraMap']

@[simp] theorem rsmul_one (B : GradedRBimodule F N) (x : B) : B.rsmul x 1 = x :=
  B.rightModule.one_smul x

@[simp] theorem rsmul_zero (B : GradedRBimodule F N) (x : B) : B.rsmul x 0 = 0 :=
  B.rightModule.zero_smul x

@[simp] theorem rsmul_zero_left (B : GradedRBimodule F N) (r : soergelRing F N) :
    B.rsmul 0 r = 0 :=
  B.rightModule.smul_zero r

theorem rsmul_add (B : GradedRBimodule F N) (x y : B) (r : soergelRing F N) :
    B.rsmul (x + y) r = B.rsmul x r + B.rsmul y r :=
  B.rightModule.smul_add r x y

theorem add_rsmul (B : GradedRBimodule F N) (x : B) (r s : soergelRing F N) :
    B.rsmul x (r + s) = B.rsmul x r + B.rsmul x s :=
  B.rightModule.add_smul r s x

theorem rsmul_mul (B : GradedRBimodule F N) (x : B) (r s : soergelRing F N) :
    B.rsmul x (r * s) = B.rsmul (B.rsmul x r) s := by
  change @HSMul.hSMul _ _ _ (@instHSMul _ _ B.rightModule.toSMul) (r * s) x =
    @HSMul.hSMul _ _ _ (@instHSMul _ _ B.rightModule.toSMul) s
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ B.rightModule.toSMul) r x)
  rw [mul_comm r s]
  exact B.rightModule.mul_smul s r x

theorem rsmul_neg (B : GradedRBimodule F N) (x : B) (r : soergelRing F N) :
    B.rsmul (-x) r = -B.rsmul x r := by
  let _ := B.rightModule
  exact smul_neg r x

theorem rsmul_sub (B : GradedRBimodule F N) (x y : B) (r : soergelRing F N) :
    B.rsmul (x - y) r = B.rsmul x r - B.rsmul y r := by
  let _ := B.rightModule
  exact smul_sub r x y

theorem rsmul_algebraMap' (B : GradedRBimodule F N) (c : F) (x : B) :
    B.rsmul x (algebraMap F (soergelRing F N) c) = c • x :=
  B.rsmul_algebraMap c x

@[simp] theorem rsmul_smul (B : GradedRBimodule F N) (x : B) (c : F) (r : soergelRing F N) :
    B.rsmul x (c • r) = c • B.rsmul x r := by
  rw [Algebra.smul_def, mul_comm, B.rsmul_mul, B.rsmul_algebraMap']

@[simp] theorem rsmul_smul_left (B : GradedRBimodule F N) (c : F) (x : B) (r : soergelRing F N) :
    B.rsmul (c • x) r = c • B.rsmul x r := by
  rw [← B.rsmul_algebraMap' c x, ← B.rsmul_mul, mul_comm, B.rsmul_mul, B.rsmul_algebraMap']

theorem lsmul_rsmul_comm (B : GradedRBimodule F N) (r s : soergelRing F N) (x : B) :
    B.lsmul r (B.rsmul x s) = B.rsmul (B.lsmul r x) s :=
  B.lsmul_rsmul r s x

/-- Left multiplication by `r` as an `F`-linear endomorphism of `B`. -/
def lsmulLinear (B : GradedRBimodule F N) (r : soergelRing F N) : B →ₗ[F] B where
  toFun := B.lsmul r
  map_add' := B.lsmul_add r
  map_smul' c x := B.lsmul_smul_right r c x

@[simp] theorem lsmulLinear_apply (B : GradedRBimodule F N) (r : soergelRing F N) (x : B) :
    B.lsmulLinear r x = B.lsmul r x := rfl

/-- Right multiplication by `r` as an `F`-linear endomorphism of `B`. -/
def rsmulLinear (B : GradedRBimodule F N) (r : soergelRing F N) : B →ₗ[F] B where
  toFun x := B.rsmul x r
  map_add' x y := B.rsmul_add x y r
  map_smul' c x := B.rsmul_smul_left c x r

@[simp] theorem rsmulLinear_apply (B : GradedRBimodule F N) (r : soergelRing F N) (x : B) :
    B.rsmulLinear r x = B.rsmul x r := rfl

end GradedRBimodule

/-- A degree-`0` morphism of graded `(R, R)`-bimodules. -/
structure GradedRBimoduleHom (B C : GradedRBimodule F N) where
  /-- Underlying `F`-linear map. -/
  toLinearMap : B →ₗ[F] C
  /-- Preserves the left `R`-action. -/
  map_lsmul' : ∀ (r : soergelRing F N) (x : B),
    toLinearMap (B.lsmul r x) = C.lsmul r (toLinearMap x)
  /-- Preserves the right `R`-action. -/
  map_rsmul' : ∀ (x : B) (r : soergelRing F N),
    toLinearMap (B.rsmul x r) = C.rsmul (toLinearMap x) r
  /-- Preserves homogeneous pieces (degree `0`). -/
  map_piece' : ∀ {k : ℤ} {x : B}, x ∈ B.piece k → toLinearMap x ∈ C.piece k

instance instFunLikeGradedRBimoduleHom (B C : GradedRBimodule F N) :
    FunLike (GradedRBimoduleHom B C) B C where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr 1
    exact LinearMap.ext fun x ↦ congrFun h x

instance instLinearMapClassGradedRBimoduleHom (B C : GradedRBimodule F N) :
    LinearMapClass (GradedRBimoduleHom B C) F B C where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[ext] theorem GradedRBimoduleHom.ext {B C : GradedRBimodule F N}
    {f g : GradedRBimoduleHom B C} (h : ∀ x : B, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem GradedRBimoduleHom.coe_toLinearMap {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (x : B) : f.toLinearMap x = f x := rfl

theorem GradedRBimoduleHom.map_zero {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) : f 0 = 0 := f.toLinearMap.map_zero

theorem GradedRBimoduleHom.map_add {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (x y : B) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

theorem GradedRBimoduleHom.map_sub {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (x y : B) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

theorem GradedRBimoduleHom.map_neg {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (x : B) : f (-x) = -f x :=
  f.toLinearMap.map_neg x

theorem GradedRBimoduleHom.map_smul {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (c : F) (x : B) : f (c • x) = c • f x :=
  f.toLinearMap.map_smul c x

@[simp] theorem GradedRBimoduleHom.map_lsmul {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (r : soergelRing F N) (x : B) :
    f (B.lsmul r x) = C.lsmul r (f x) :=
  f.map_lsmul' r x

@[simp] theorem GradedRBimoduleHom.map_rsmul {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) (x : B) (r : soergelRing F N) :
    f (B.rsmul x r) = C.rsmul (f x) r :=
  f.map_rsmul' x r

theorem GradedRBimoduleHom.map_piece {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) {k : ℤ} {x : B} (hx : x ∈ B.piece k) :
    f x ∈ C.piece k :=
  f.map_piece' hx

theorem GradedRBimoduleHom.isHomogeneous {B C : GradedRBimodule F N}
    (f : GradedRBimoduleHom B C) :
    TauCeti.LinearMap.IsHomogeneous f.toLinearMap B.piece C.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro k x hx
  simpa only [add_zero] using f.map_piece' hx

/-! ### Category, Preadditive, and `F`-Linear Structure -/

instance instCategoryGradedRBimodule : Category (GradedRBimodule F N) where
  Hom := GradedRBimoduleHom
  id B :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' _ _ := rfl
      map_piece' hx := hx }
  comp f g :=
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      map_lsmul' r x := by simp
      map_rsmul' x r := by simp
      map_piece' hx := g.map_piece' (f.map_piece' hx) }

instance instCoeFunHom (B C : GradedRBimodule F N) : CoeFun (B ⟶ C) (fun _ ↦ B → C) :=
  ⟨fun f ↦ DFunLike.coe (F := GradedRBimoduleHom B C) f⟩

theorem GradedRBimoduleHom.toLinearMap_injective {B C : GradedRBimodule F N} :
    Function.Injective (GradedRBimoduleHom.toLinearMap (B := B) (C := C)) := by
  intro f g h
  cases f; cases g; congr

@[ext] theorem GradedRBimoduleHom.hom_ext {B C : GradedRBimodule F N}
    {f g : B ⟶ C} (h : ∀ x : B, f x = g x) : f = g :=
  GradedRBimoduleHom.toLinearMap_injective (LinearMap.ext h)

@[simp] theorem GradedRBimoduleHom.id_apply {B : GradedRBimodule F N} (x : B) :
    (𝟙 B : B ⟶ B) x = x := rfl

@[simp] theorem GradedRBimoduleHom.comp_apply {B C D : GradedRBimodule F N}
    (f : B ⟶ C) (g : C ⟶ D) (x : B) : (f ≫ g) x = g (f x) := rfl

/-- Construct a bimodule isomorphism from a bijective degree-0 morphism. -/
noncomputable def GradedRBimodule.isoOfBijective {B C : GradedRBimodule F N}
    (f : B ⟶ C) (hf : Function.Bijective f) : B ≅ C := by
  let e : B ≃ₗ[F] C := LinearEquiv.ofBijective f.toLinearMap hf
  have hinv_piece : ∀ {k : ℤ} {y : C}, y ∈ C.piece k → e.symm y ∈ B.piece k := by
    intro k y hy
    classical
    have hsum := DirectSum.sum_support_decompose B.piece (e.symm y)
    have hcomp : ∀ d : ℤ, d ≠ k → (DirectSum.decompose B.piece (e.symm y) d : B) = 0 := by
      intro d hd
      apply e.injective
      rw [map_zero]
      have hfdec := f.isHomogeneous.map_decompose d (e.symm y)
      have hfy : f (e.symm y) = y := e.apply_symm_apply y
      rw [add_zero] at hfdec
      change f (DirectSum.decompose B.piece (e.symm y) d : B) =
        (DirectSum.decompose C.piece (f (e.symm y)) d : C) at hfdec
      change f (DirectSum.decompose B.piece (e.symm y) d : B) = 0
      rw [hfdec, hfy]
      have hydec : DirectSum.decompose C.piece y = DirectSum.of (fun j ↦ C.piece j) k ⟨y, hy⟩ :=
        DirectSum.decompose_of_mem C.piece hy
      rw [hydec, DirectSum.of_eq_of_ne _ _ _ hd]
      rfl
    have heq : e.symm y = (DirectSum.decompose B.piece (e.symm y) k : B) := by
      conv_lhs => rw [← hsum]
      by_cases hk : k ∈ (DirectSum.decompose B.piece (e.symm y)).support
      · exact Finset.sum_eq_single k (fun d _ hdk ↦ hcomp d hdk) (fun h ↦ absurd hk h)
      · rw [Finset.sum_eq_zero fun d hd ↦ hcomp d (fun h ↦ hk (h ▸ hd))]
        have h0 : DirectSum.decompose B.piece (e.symm y) k = 0 := by
          by_contra hne
          exact hk (DFinsupp.mem_support_iff.mpr hne)
        change (0 : B) = (DirectSum.decompose B.piece (e.symm y) k : B)
        rw [h0]
        rfl
    rw [heq]
    exact (DirectSum.decompose B.piece (e.symm y) k).2
  refine
    { hom := f
      inv :=
        { toLinearMap := e.symm.toLinearMap
          map_lsmul' r y := by
            apply e.injective
            change e (e.symm (C.lsmul r y)) = f.toLinearMap (B.lsmul r (e.symm y))
            rw [e.apply_symm_apply, f.map_lsmul']
            exact congrArg (C.lsmul r) (e.apply_symm_apply y).symm
          map_rsmul' y r := by
            apply e.injective
            change e (e.symm (C.rsmul y r)) = f.toLinearMap (B.rsmul (e.symm y) r)
            rw [e.apply_symm_apply, f.map_rsmul']
            exact congrArg (fun z ↦ C.rsmul z r) (e.apply_symm_apply y).symm
          map_piece' hy := hinv_piece hy }
      hom_inv_id := GradedRBimoduleHom.hom_ext fun x ↦ e.symm_apply_apply x
      inv_hom_id := GradedRBimoduleHom.hom_ext fun y ↦ e.apply_symm_apply y }

instance instAddCommGroupHom (B C : GradedRBimodule F N) :
    AddCommGroup (B ⟶ C) :=
  let zeroH : B ⟶ C :=
    { toLinearMap := 0
      map_lsmul' _ _ := by simp
      map_rsmul' _ _ := by simp
      map_piece' _ := (C.piece _).zero_mem }
  let addH : (B ⟶ C) → (B ⟶ C) → (B ⟶ C) := fun f g ↦
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_lsmul' r x := by simp [C.lsmul_add]
      map_rsmul' x r := by simp [C.rsmul_add]
      map_piece' hx := (C.piece _).add_mem (f.map_piece' hx) (g.map_piece' hx) }
  let negH : (B ⟶ C) → (B ⟶ C) := fun f ↦
    { toLinearMap := -f.toLinearMap
      map_lsmul' r x := by simp [C.lsmul_neg]
      map_rsmul' x r := by simp [C.rsmul_neg]
      map_piece' hx := (C.piece _).neg_mem (f.map_piece' hx) }
  let subH : (B ⟶ C) → (B ⟶ C) → (B ⟶ C) := fun f g ↦
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_lsmul' r x := by simp [C.lsmul_sub]
      map_rsmul' x r := by simp [C.rsmul_sub]
      map_piece' hx := (C.piece _).sub_mem (f.map_piece' hx) (g.map_piece' hx) }
  let nsmulH : ℕ → (B ⟶ C) → (B ⟶ C) := fun n f ↦
    { toLinearMap := n • f.toLinearMap
      map_lsmul' r x := by
        change n • f.toLinearMap (B.lsmul r x) = C.lsmulLinear r (n • f.toLinearMap x)
        rw [f.map_lsmul', map_nsmul]; rfl
      map_rsmul' x r := by
        change n • f.toLinearMap (B.rsmul x r) = C.rsmulLinear r (n • f.toLinearMap x)
        rw [f.map_rsmul', map_nsmul]; rfl
      map_piece' hx := (C.piece _).toAddSubgroup.nsmul_mem (f.map_piece' hx) n }
  let zsmulH : ℤ → (B ⟶ C) → (B ⟶ C) := fun n f ↦
    { toLinearMap := n • f.toLinearMap
      map_lsmul' r x := by
        change n • f.toLinearMap (B.lsmul r x) = C.lsmulLinear r (n • f.toLinearMap x)
        rw [f.map_lsmul', map_zsmul]; rfl
      map_rsmul' x r := by
        change n • f.toLinearMap (B.rsmul x r) = C.rsmulLinear r (n • f.toLinearMap x)
        rw [f.map_rsmul', map_zsmul]; rfl
      map_piece' hx := (C.piece _).toAddSubgroup.zsmul_mem (f.map_piece' hx) n }
  let _ : Zero (B ⟶ C) := ⟨zeroH⟩
  let _ : Add (B ⟶ C) := ⟨addH⟩
  let _ : Neg (B ⟶ C) := ⟨negH⟩
  let _ : Sub (B ⟶ C) := ⟨subH⟩
  let _ : SMul ℕ (B ⟶ C) := ⟨nsmulH⟩
  let _ : SMul ℤ (B ⟶ C) := ⟨zsmulH⟩
  Function.Injective.addCommGroup GradedRBimoduleHom.toLinearMap
    GradedRBimoduleHom.toLinearMap_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem GradedRBimoduleHom.zero_apply {B C : GradedRBimodule F N} (x : B) :
    (0 : B ⟶ C) x = 0 := rfl

@[simp] theorem GradedRBimoduleHom.add_apply {B C : GradedRBimodule F N}
    (f g : B ⟶ C) (x : B) : (f + g) x = f x + g x := rfl

@[simp] theorem GradedRBimoduleHom.sub_apply {B C : GradedRBimodule F N}
    (f g : B ⟶ C) (x : B) : (f - g) x = f x - g x := rfl

@[simp] theorem GradedRBimoduleHom.neg_apply {B C : GradedRBimodule F N}
    (f : B ⟶ C) (x : B) : (-f) x = -f x := rfl

instance instPreadditiveGradedRBimodule : Preadditive (GradedRBimodule F N) where
  add_comp _ _ _ _ _ h := GradedRBimoduleHom.hom_ext fun x ↦ h.toLinearMap.map_add _ _
  comp_add _ _ _ _ _ _ := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

instance instModuleFHom (B C : GradedRBimodule F N) : Module F (B ⟶ C) :=
  let smulH : F → (B ⟶ C) → (B ⟶ C) := fun c f ↦
    { toLinearMap := c • f.toLinearMap
      map_lsmul' r x := by simp
      map_rsmul' x r := by simp
      map_piece' hx := (C.piece _).smul_mem c (f.map_piece' hx) }
  let _ : SMul F (B ⟶ C) := ⟨smulH⟩
  Function.Injective.module F
    { toFun := GradedRBimoduleHom.toLinearMap
      map_zero' := rfl
      map_add' _ _ := rfl }
    GradedRBimoduleHom.toLinearMap_injective (fun _ _ ↦ rfl)

@[simp] theorem GradedRBimoduleHom.smul_apply {B C : GradedRBimodule F N}
    (c : F) (f : B ⟶ C) (x : B) : (c • f) x = c • f x := rfl

instance instLinearGradedRBimodule : CategoryTheory.Linear F (GradedRBimodule F N) where
  smul_comp _ _ _ _ _ h := GradedRBimoduleHom.hom_ext fun x ↦ h.toLinearMap.map_smul _ _
  comp_smul _ _ _ _ _ _ := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

/-! ### Left and Right `R`-Module Views (Diamond-Free) -/

/-- Type synonym viewing a `GradedRBimodule F N` as a left `soergelRing F N`-module. -/
def LeftMod (B : GradedRBimodule F N) : Type (max uF uN) := B

/-- Type synonym viewing a `GradedRBimodule F N` as a right `soergelRing F N`-module. -/
def RightMod (B : GradedRBimodule F N) : Type (max uF uN) := B

instance instAddCommGroupLeftMod (B : GradedRBimodule F N) : AddCommGroup (LeftMod B) :=
  B.addCommGroup

instance instModuleFLeftMod (B : GradedRBimodule F N) : Module F (LeftMod B) :=
  B.moduleF

instance instModuleRLeftMod (B : GradedRBimodule F N) :
    Module (soergelRing F N) (LeftMod B) :=
  B.leftModule

instance instIsScalarTowerLeftMod (B : GradedRBimodule F N) :
    IsScalarTower F (soergelRing F N) (LeftMod B) where
  smul_assoc c r x := B.lsmul_smul c r x

/-- Degree-`k` piece of `LeftMod B`. -/
def LeftMod.piece (B : GradedRBimodule F N) (k : ℤ) : Submodule F (LeftMod B) :=
  B.piece k

instance instGradedSMulLeftMod (B : GradedRBimodule F N) :
    SetLike.GradedSMul (soergelGrading F N) (LeftMod.piece B) where
  smul_mem := fun {_ _ _ _} hr hx ↦ B.lsmul_mem hr hx

instance instAddCommGroupRightMod (B : GradedRBimodule F N) : AddCommGroup (RightMod B) :=
  B.addCommGroup

instance instModuleFRightMod (B : GradedRBimodule F N) : Module F (RightMod B) :=
  B.moduleF

instance instModuleRRightMod (B : GradedRBimodule F N) :
    Module (soergelRing F N) (RightMod B) :=
  B.rightModule

instance instIsScalarTowerRightMod (B : GradedRBimodule F N) :
    IsScalarTower F (soergelRing F N) (RightMod B) where
  smul_assoc c r x := B.rsmul_smul x c r

/-- Degree-`k` piece of `RightMod B`. -/
def RightMod.piece (B : GradedRBimodule F N) (k : ℤ) : Submodule F (RightMod B) :=
  B.piece k

instance instGradedSMulRightMod (B : GradedRBimodule F N) :
    SetLike.GradedSMul (soergelGrading F N) (RightMod.piece B) where
  smul_mem := fun {p q _ _} hr hx ↦ by
    change B.rsmul _ _ ∈ B.piece (p + q)
    rw [add_comm]
    exact B.rsmul_mem hr hx

/-! ### Zero Object, Biproducts, Subbimodules, Quotients, and Idempotent Completeness -/

section
variable (F N)
/-- The zero graded `(R, R)`-bimodule. -/
noncomputable def zeroBimodule : GradedRBimodule F N where
  carrier := PUnit
  addCommGroup := PUnit.addCommGroup
  moduleF := PUnit.module
  leftModule := PUnit.module
  rightModule := PUnit.module
  lsmul_rsmul _ _ _ := rfl
  lsmul_algebraMap _ _ := rfl
  rsmul_algebraMap _ _ := rfl
  grading :=
    { piece := fun _ ↦ ⊥
      isInternal := by
        refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun _ ↦ ⟨0, rfl⟩⟩ }
  lsmul_mem _ _ := Submodule.zero_mem _
  rsmul_mem _ _ := Submodule.zero_mem _
end

instance instHasZeroObjectGradedRBimodule : HasZeroObject (GradedRBimodule F N) :=
  ⟨⟨zeroBimodule F N,
    fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ GradedRBimoduleHom.hom_ext fun x ↦ by
      rcases x with ⟨⟩
      change f.toLinearMap 0 = (0 : zeroBimodule F N ⟶ Y).toLinearMap 0
      simp⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ GradedRBimoduleHom.hom_ext fun _ ↦ rfl⟩⟩⟩⟩

/-- Direct sum (biproduct) of two graded `(R, R)`-bimodules. -/
noncomputable def prodBimodule (B C : GradedRBimodule F N) : GradedRBimodule F N where
  carrier := B × C
  leftModule :=
    let _ := B.leftModule
    let _ := C.leftModule
    Prod.instModule
  rightModule :=
    let _ := B.rightModule
    let _ := C.rightModule
    Prod.instModule
  lsmul_rsmul r s x := Prod.ext (B.lsmul_rsmul r s x.1) (C.lsmul_rsmul r s x.2)
  lsmul_algebraMap c x := Prod.ext (B.lsmul_algebraMap c x.1) (C.lsmul_algebraMap c x.2)
  rsmul_algebraMap c x := Prod.ext (B.rsmul_algebraMap c x.1) (C.rsmul_algebraMap c x.2)
  grading := B.grading.prod C.grading
  lsmul_mem hr hx := by
    rw [TauCeti.InternalGrading.prod_piece] at hx ⊢
    exact ⟨B.lsmul_mem hr hx.1, C.lsmul_mem hr hx.2⟩
  rsmul_mem hr hx := by
    rw [TauCeti.InternalGrading.prod_piece] at hx ⊢
    exact ⟨B.rsmul_mem hr hx.1, C.rsmul_mem hr hx.2⟩

/-- Projection `prodBimodule B C ⟶ B`. -/
noncomputable def prodFst (B C : GradedRBimodule F N) : prodBimodule B C ⟶ B where
  toLinearMap := LinearMap.fst F B C
  map_lsmul' _ _ := rfl
  map_rsmul' _ _ := rfl
  map_piece' {k x} hx := by
    change x ∈ (B.grading.prod C.grading).piece k at hx
    rw [TauCeti.InternalGrading.prod_piece] at hx
    exact hx.1

/-- Projection `prodBimodule B C ⟶ C`. -/
noncomputable def prodSnd (B C : GradedRBimodule F N) : prodBimodule B C ⟶ C where
  toLinearMap := LinearMap.snd F B C
  map_lsmul' _ _ := rfl
  map_rsmul' _ _ := rfl
  map_piece' {k x} hx := by
    change x ∈ (B.grading.prod C.grading).piece k at hx
    rw [TauCeti.InternalGrading.prod_piece] at hx
    exact hx.2

/-- Inclusion `B ⟶ prodBimodule B C`. -/
noncomputable def prodInl (B C : GradedRBimodule F N) : B ⟶ prodBimodule B C where
  toLinearMap := LinearMap.inl F B C
  map_lsmul' _ _ := Prod.ext rfl (C.lsmul_zero_right _).symm
  map_rsmul' _ _ := Prod.ext rfl (C.rsmul_zero_left _).symm
  map_piece' {k x} hx := by
    change (x, (0 : C)) ∈ (B.grading.prod C.grading).piece k
    rw [TauCeti.InternalGrading.prod_piece]
    exact ⟨hx, Submodule.zero_mem _⟩

/-- Inclusion `C ⟶ prodBimodule B C`. -/
noncomputable def prodInr (B C : GradedRBimodule F N) : C ⟶ prodBimodule B C where
  toLinearMap := LinearMap.inr F B C
  map_lsmul' _ _ := Prod.ext (B.lsmul_zero_right _).symm rfl
  map_rsmul' _ _ := Prod.ext (B.rsmul_zero_left _).symm rfl
  map_piece' {k x} hx := by
    change ((0 : B), x) ∈ (B.grading.prod C.grading).piece k
    rw [TauCeti.InternalGrading.prod_piece]
    exact ⟨Submodule.zero_mem _, hx⟩

instance instHasBinaryBiproductsGradedRBimodule : HasBinaryBiproducts (GradedRBimodule F N) where
  has_binary_biproduct B C :=
    HasBinaryBiproduct.mk
      { bicone :=
          { pt := prodBimodule B C
            fst := prodFst B C
            snd := prodSnd B C
            inl := prodInl B C
            inr := prodInr B C
            inl_fst := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
            inl_snd := GradedRBimoduleHom.hom_ext fun _ ↦ by
              rw [GradedRBimoduleHom.comp_apply, GradedRBimoduleHom.zero_apply]; rfl
            inr_fst := GradedRBimoduleHom.hom_ext fun _ ↦ by
              rw [GradedRBimoduleHom.comp_apply, GradedRBimoduleHom.zero_apply]; rfl
            inr_snd := GradedRBimoduleHom.hom_ext fun _ ↦ rfl }
        isBilimit := isBinaryBilimitOfTotal _ (GradedRBimoduleHom.hom_ext fun ⟨x, y⟩ ↦ by
          change (x, (0 : C)) + ((0 : B), y) = (x, y)
          exact Prod.ext (add_zero x) (zero_add y)) }

instance instHasFiniteBiproductsGradedRBimodule : HasFiniteBiproducts (GradedRBimodule F N) := by
  have _ : HasTerminal (GradedRBimodule F N) := HasZeroObject.hasTerminal
  have _ : HasFiniteProducts (GradedRBimodule F N) :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- A homogeneous `(R, R)`-invariant `F`-submodule `U ≤ B` as a `GradedRBimodule F N`. -/
noncomputable def subBimodule (B : GradedRBimodule F N) (U : Submodule F B)
    (hl : ∀ (r : soergelRing F N) {x : B}, x ∈ U → B.lsmul r x ∈ U)
    (hr : ∀ {x : B} (r : soergelRing F N), x ∈ U → B.rsmul x r ∈ U)
    (hhom : DirectSum.SetLike.IsHomogeneous B.piece U) : GradedRBimodule F N where
  carrier := U
  leftModule :=
    { smul r x := ⟨B.lsmul r x.1, hl r x.2⟩
      one_smul x := Subtype.ext (B.lsmul_one x.1)
      mul_smul r s x := Subtype.ext (B.lsmul_mul r s x.1)
      smul_zero r := Subtype.ext (B.lsmul_zero_right r)
      smul_add r x y := Subtype.ext (B.lsmul_add r x.1 y.1)
      add_smul r s x := Subtype.ext (B.add_lsmul r s x.1)
      zero_smul x := Subtype.ext (B.lsmul_zero x.1) }
  rightModule :=
    { smul r x := ⟨B.rsmul x.1 r, hr r x.2⟩
      one_smul x := Subtype.ext (B.rsmul_one x.1)
      mul_smul r s x := Subtype.ext (by
        change B.rsmul x.1 (r * s) = B.rsmul (B.rsmul x.1 s) r
        rw [mul_comm, B.rsmul_mul])
      smul_zero r := Subtype.ext (B.rsmul_zero_left r)
      smul_add r x y := Subtype.ext (B.rsmul_add x.1 y.1 r)
      add_smul r s x := Subtype.ext (B.add_rsmul x.1 r s)
      zero_smul x := Subtype.ext (B.rsmul_zero x.1) }
  lsmul_rsmul r s x := Subtype.ext (B.lsmul_rsmul r s x.1)
  lsmul_algebraMap c x := Subtype.ext (B.lsmul_algebraMap c x.1)
  rsmul_algebraMap c x := Subtype.ext (B.rsmul_algebraMap c x.1)
  grading := B.grading.submodule U hhom
  lsmul_mem hrm hxm := by
    rw [TauCeti.InternalGrading.mem_submodule_piece] at hxm ⊢
    exact B.lsmul_mem hrm hxm
  rsmul_mem hrm hxm := by
    rw [TauCeti.InternalGrading.mem_submodule_piece] at hxm ⊢
    exact B.rsmul_mem hrm hxm

/-- Canonical inclusion of a homogeneous subbimodule into `B`. -/
noncomputable def subBimoduleIncl (B : GradedRBimodule F N) (U : Submodule F B)
    (hl : ∀ (r : soergelRing F N) {x : B}, x ∈ U → B.lsmul r x ∈ U)
    (hr : ∀ {x : B} (r : soergelRing F N), x ∈ U → B.rsmul x r ∈ U)
    (hhom : DirectSum.SetLike.IsHomogeneous B.piece U) :
    subBimodule B U hl hr hhom ⟶ B where
  toLinearMap := U.subtype
  map_lsmul' _ _ := rfl
  map_rsmul' _ _ := rfl
  map_piece' hx := (TauCeti.InternalGrading.mem_submodule_piece B.grading U hhom).mp hx

/-- Quotient of a graded bimodule `B` by a homogeneous `(R, R)`-invariant `F`-submodule `U`. -/
noncomputable def quotBimodule (B : GradedRBimodule F N) (U : Submodule F B)
    (hl : ∀ (r : soergelRing F N) {x : B}, x ∈ U → B.lsmul r x ∈ U)
    (hr : ∀ {x : B} (r : soergelRing F N), x ∈ U → B.rsmul x r ∈ U)
    (hhom : DirectSum.SetLike.IsHomogeneous B.piece U) : GradedRBimodule F N where
  carrier := B ⧸ U
  leftModule :=
    { smul r := Submodule.mapQ U U (B.lsmulLinear r) (fun _ hx ↦ hl r hx)
      one_smul x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.lsmul_one a)
      mul_smul r s x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.lsmul_mul r s a)
      smul_zero r := map_zero _
      smul_add r x y := map_add _ x y
      add_smul r s x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.add_lsmul r s a)
      zero_smul x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.lsmul_zero a) }
  rightModule :=
    { smul r := Submodule.mapQ U U (B.rsmulLinear r) (fun _ hx ↦ hr r hx)
      one_smul x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.rsmul_one a)
      mul_smul r s x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (by
          change B.rsmul a (r * s) = B.rsmul (B.rsmul a s) r
          rw [mul_comm, B.rsmul_mul])
      smul_zero r := map_zero _
      smul_add r x y := map_add _ x y
      add_smul r s x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.add_rsmul a r s)
      zero_smul x := Quotient.inductionOn' x fun a ↦
        congrArg Submodule.Quotient.mk (B.rsmul_zero a) }
  lsmul_rsmul r s x := Quotient.inductionOn' x fun a ↦
    congrArg Submodule.Quotient.mk (B.lsmul_rsmul r s a)
  lsmul_algebraMap c x := Quotient.inductionOn' x fun a ↦
    congrArg Submodule.Quotient.mk (B.lsmul_algebraMap c a)
  rsmul_algebraMap c x := Quotient.inductionOn' x fun a ↦
    congrArg Submodule.Quotient.mk (B.rsmul_algebraMap c a)
  grading := B.grading.quotient U hhom
  lsmul_mem hrm hxm := by
    rw [TauCeti.InternalGrading.quotient_piece] at hxm ⊢
    obtain ⟨a, ha, rfl⟩ := hxm
    exact ⟨B.lsmul _ a, B.lsmul_mem hrm ha, rfl⟩
  rsmul_mem hrm hxm := by
    rw [TauCeti.InternalGrading.quotient_piece] at hxm ⊢
    obtain ⟨a, ha, rfl⟩ := hxm
    exact ⟨B.rsmul a _, B.rsmul_mem hrm ha, rfl⟩

/-- Canonical quotient map `B ⟶ B / U`. -/
noncomputable def quotBimoduleMk (B : GradedRBimodule F N) (U : Submodule F B)
    (hl : ∀ (r : soergelRing F N) {x : B}, x ∈ U → B.lsmul r x ∈ U)
    (hr : ∀ {x : B} (r : soergelRing F N), x ∈ U → B.rsmul x r ∈ U)
    (hhom : DirectSum.SetLike.IsHomogeneous B.piece U) :
    B ⟶ quotBimodule B U hl hr hhom where
  toLinearMap := U.mkQ
  map_lsmul' _ _ := rfl
  map_rsmul' _ _ := rfl
  map_piece' {k x} hx := by
    change U.mkQ x ∈ (B.grading.quotient U hhom).piece k
    rw [TauCeti.InternalGrading.quotient_piece]
    exact ⟨_, hx, rfl⟩

/-- Universal property of `quotBimodule`: any morphism `f : B ⟶ C` vanishing on `U` factors
through `B / U`. -/
noncomputable def quotBimoduleDesc {B C : GradedRBimodule F N} (U : Submodule F B)
    (hl : ∀ (r : soergelRing F N) {x : B}, x ∈ U → B.lsmul r x ∈ U)
    (hr : ∀ {x : B} (r : soergelRing F N), x ∈ U → B.rsmul x r ∈ U)
    (hhom : DirectSum.SetLike.IsHomogeneous B.piece U)
    (f : B ⟶ C) (hf : U ≤ LinearMap.ker f.toLinearMap) :
    quotBimodule B U hl hr hhom ⟶ C where
  toLinearMap := U.liftQ f.toLinearMap hf
  map_lsmul' r x := Quotient.inductionOn' x fun a ↦ f.map_lsmul r a
  map_rsmul' x r := Quotient.inductionOn' x fun a ↦ f.map_rsmul a r
  map_piece' {k x} hx := by
    change x ∈ (B.grading.quotient U hhom).piece k at hx
    rw [TauCeti.InternalGrading.quotient_piece] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact f.map_piece ha

/-- Every idempotent in `GradedRBimodule F N` splits via its homogeneous image subbimodule. -/
instance instIsIdempotentCompleteGradedRBimodule : IsIdempotentComplete (GradedRBimodule F N) where
  idempotents_split X p hp := by
    let U : Submodule F X := LinearMap.range p.toLinearMap
    have hl : ∀ (r : soergelRing F N) {x : X}, x ∈ U → X.lsmul r x ∈ U := by
      rintro r _ ⟨y, rfl⟩
      exact ⟨X.lsmul r y, p.map_lsmul r y⟩
    have hr : ∀ {x : X} (r : soergelRing F N), x ∈ U → X.rsmul x r ∈ U := by
      rintro _ r ⟨y, rfl⟩
      exact ⟨X.rsmul y r, p.map_rsmul y r⟩
    have hhom : DirectSum.SetLike.IsHomogeneous X.piece U :=
      p.isHomogeneous.isHomogeneous_range
    let Y := subBimodule X U hl hr hhom
    let i : Y ⟶ X := subBimoduleIncl X U hl hr hhom
    let e : X ⟶ Y :=
      { toLinearMap := p.toLinearMap.rangeRestrict
        map_lsmul' r x := Subtype.ext (p.map_lsmul r x)
        map_rsmul' x r := Subtype.ext (p.map_rsmul x r)
        map_piece' {k x} hx := by
          change (⟨p x, x, rfl⟩ : U) ∈ (X.grading.submodule U hhom).piece k
          rw [TauCeti.InternalGrading.mem_submodule_piece]
          exact p.map_piece hx }
    refine ⟨Y, i, e, ?_, ?_⟩
    · apply GradedRBimoduleHom.hom_ext
      rintro ⟨x, y, rfl⟩
      apply Subtype.ext
      change p.toLinearMap (p.toLinearMap y) = p.toLinearMap y
      exact congrArg (fun f : X ⟶ X ↦ f.toLinearMap y) hp
    · apply GradedRBimoduleHom.hom_ext
      intro x
      rfl

/-! ### Degree Shifts `B(n)` -/

namespace GradedRBimodule

/-- Grading shift `B(n)` of a graded `(R, R)`-bimodule: `(B.shift n).piece k = B.piece (k + n)`. -/
def shift (B : GradedRBimodule F N) (n : ℤ) : GradedRBimodule F N where
  carrier := B.carrier
  addCommGroup := B.addCommGroup
  moduleF := B.moduleF
  leftModule := B.leftModule
  rightModule := B.rightModule
  lsmul_rsmul := B.lsmul_rsmul
  lsmul_algebraMap := B.lsmul_algebraMap
  rsmul_algebraMap := B.rsmul_algebraMap
  grading := B.grading.shift n
  lsmul_mem hr hx := by
    rw [TauCeti.InternalGrading.shift_piece] at hx ⊢
    rw [add_assoc]
    exact B.lsmul_mem hr hx
  rsmul_mem hr hx := by
    rw [TauCeti.InternalGrading.shift_piece] at hx ⊢
    rw [add_right_comm]
    exact B.rsmul_mem hr hx

@[simp] theorem shift_piece (B : GradedRBimodule F N) (n k : ℤ) :
    (B.shift n).piece k = B.piece (k + n) :=
  TauCeti.InternalGrading.shift_piece B.grading n k

/-- Map on shifted bimodules induced by `f : B ⟶ C`. -/
def shiftMap {B C : GradedRBimodule F N} (n : ℤ) (f : B ⟶ C) : B.shift n ⟶ C.shift n where
  toLinearMap := f.toLinearMap
  map_lsmul' := f.map_lsmul'
  map_rsmul' := f.map_rsmul'
  map_piece' hx := by
    rw [shift_piece] at hx ⊢
    exact f.map_piece hx

/-- Canonical isomorphism `B.shift 0 ≅ B`. -/
def shiftZeroIso (B : GradedRBimodule F N) : B.shift 0 ≅ B where
  hom :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' _ _ := rfl
      map_piece' {k x} hx := by
        rw [shift_piece, add_zero] at hx
        exact hx }
  inv :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' _ _ := rfl
      map_piece' {k x} hx := by
        rw [shift_piece, add_zero]
        exact hx }
  hom_inv_id := GradedRBimoduleHom.ext fun _ ↦ rfl
  inv_hom_id := GradedRBimoduleHom.ext fun _ ↦ rfl

/-- Canonical isomorphism `(B.shift m).shift n ≅ B.shift (n + m)`. -/
def shiftAddIso (B : GradedRBimodule F N) (m n : ℤ) :
    (B.shift m).shift n ≅ B.shift (n + m) where
  hom :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' _ _ := rfl
      map_piece' {k x} hx := by
        rw [shift_piece, shift_piece] at hx
        rw [shift_piece]
        rwa [← add_assoc] }
  inv :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' _ _ := rfl
      map_piece' {k x} hx := by
        rw [shift_piece] at hx
        rw [shift_piece, shift_piece]
        rwa [add_assoc] }
  hom_inv_id := GradedRBimoduleHom.ext fun _ ↦ rfl
  inv_hom_id := GradedRBimoduleHom.ext fun _ ↦ rfl

/-- Reindexing isomorphism `(B.shift m ⟶ C.shift n) ≃ₗ[F] (B ⟶ C.shift (n - m))`. -/
def homShiftEquiv (B C : GradedRBimodule F N) (m n : ℤ) :
    (B.shift m ⟶ C.shift n) ≃ₗ[F] (B ⟶ C.shift (n - m)) where
  toFun f :=
    { toLinearMap := f.toLinearMap
      map_lsmul' := f.map_lsmul'
      map_rsmul' := f.map_rsmul'
      map_piece' {k x} hx := by
        have hx' : x ∈ (B.shift m).piece (k - m) := by
          rw [shift_piece, sub_add_cancel]; exact hx
        have hfx := f.map_piece hx'
        rw [shift_piece] at hfx ⊢
        rwa [show k + (n - m) = k - m + n by omega] }
  invFun g :=
    { toLinearMap := g.toLinearMap
      map_lsmul' := g.map_lsmul'
      map_rsmul' := g.map_rsmul'
      map_piece' {k x} hx := by
        rw [shift_piece] at hx
        have hgx := g.map_piece hx
        rw [shift_piece] at hgx ⊢
        rwa [show k + n = k + m + (n - m) by omega] }
  map_add' f g := GradedRBimoduleHom.hom_ext fun x ↦ by
    change (f + g).toLinearMap x = f.toLinearMap x + g.toLinearMap x
    rfl
  map_smul' c f := GradedRBimoduleHom.hom_ext fun x ↦ by
    change (c • f).toLinearMap x = c • f.toLinearMap x
    rfl
  left_inv _ := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  right_inv _ := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

end GradedRBimodule

section
variable (F N)
/-- Grading shift by `n : ℤ` as an `F`-linear endofunctor of `GradedRBimodule F N`. -/
def shiftFunctor (n : ℤ) :
    GradedRBimodule F N ⥤ GradedRBimodule F N where
  obj B := B.shift n
  map f := GradedRBimodule.shiftMap n f
  map_id _ := GradedRBimoduleHom.ext fun _ ↦ rfl
  map_comp _ _ := GradedRBimoduleHom.ext fun _ ↦ rfl

/-! ### The Regular Bimodule `R` -/

/-- The regular graded `(R, R)`-bimodule `R = soergelRing F N`. -/
noncomputable def regularBimodule : GradedRBimodule F N where
  carrier := soergelRing F N
  leftModule := Semiring.toModule
  rightModule := Semiring.toModule
  lsmul_rsmul r s x := by
    change r * (s * x) = s * (r * x)
    ring
  lsmul_algebraMap c x := by
    change algebraMap F (soergelRing F N) c * x = c • x
    rw [Algebra.smul_def]
  rsmul_algebraMap c x := by
    change algebraMap F (soergelRing F N) c * x = c • x
    rw [Algebra.smul_def]
  grading := soergelInternalGrading F N
  lsmul_mem hr hx := by
    rw [soergelInternalGrading_piece] at hx ⊢
    exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hr hx
  rsmul_mem hr hx := by
    rw [soergelInternalGrading_piece] at hx ⊢
    change _ * _ ∈ _
    rw [mul_comm]
    exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hx hr
end

/-! ### Finite-Dimensionality of Degree-0 Morphism Spaces -/

/-- If `B` is finitely generated as a left `R`-module and every homogeneous piece of `C` is
finite-dimensional over `F`, then the space of degree-`0` bimodule morphisms `B ⟶ C` is
finite-dimensional over `F`. -/
theorem finiteDimensional_hom_of_leftFinite {B C : GradedRBimodule F N}
    [Module.Finite (soergelRing F N) (LeftMod B)]
    (hC : ∀ k : ℤ, FiniteDimensional F (C.piece k)) :
    FiniteDimensional F (B ⟶ C) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := soergelRing F N) (M := LeftMod B)
  let piecesOf : B → Finset (Σ k : ℤ, B.grading.piece k) := fun s ↦
    (DirectSum.decompose B.grading.piece s).support.attach.image fun ⟨k, _⟩ ↦
      ⟨k, DirectSum.decompose B.grading.piece s k⟩
  let T : Finset (Σ k : ℤ, B.grading.piece k) := S.biUnion piecesOf
  let ev : (B ⟶ C) →ₗ[F] (∀ t : T, C.piece t.1.1) :=
    { toFun f t := ⟨f t.1.2.1, f.map_piece t.1.2.2⟩
      map_add' f g := funext fun t ↦ Subtype.ext (by
        change (f + g).toLinearMap t.1.2.1 = f.toLinearMap t.1.2.1 + g.toLinearMap t.1.2.1
        rfl)
      map_smul' c f := funext fun t ↦ Subtype.ext (by
        change (c • f).toLinearMap t.1.2.1 = c • f.toLinearMap t.1.2.1
        rfl) }
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    have hfT : ∀ t ∈ T, f t.2.1 = 0 := fun t ht ↦
      congrArg Subtype.val (congrFun hf ⟨t, ht⟩)
    have hfS : ∀ s ∈ S, f (s : B) = 0 := by
      intro s hs
      let s' : B := s
      change f.toLinearMap s' = 0
      rw [← DirectSum.sum_support_decompose B.grading.piece s', map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hmem : (⟨k, DirectSum.decompose B.grading.piece s' k⟩ :
          Σ k : ℤ, B.grading.piece k) ∈ T := by
        refine Finset.mem_biUnion.mpr ⟨s', hs, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩
      exact hfT _ hmem
    let fL : LeftMod B →ₗ[soergelRing F N] LeftMod C :=
      { toFun := f
        map_add' := f.map_add
        map_smul' r x := f.map_lsmul r x }
    have hker : Submodule.span (soergelRing F N) (S : Set (LeftMod B)) ≤ LinearMap.ker fL := by
      rw [Submodule.span_le]
      intro s hs
      exact hfS s hs
    rw [hS, top_le_iff] at hker
    apply GradedRBimoduleHom.hom_ext
    intro x
    have hx : x ∈ LinearMap.ker fL := by rw [hker]; trivial
    exact hx
  have _ : ∀ t : T, FiniteDimensional F (C.piece t.1.1) := fun t ↦ hC t.1.1
  exact Module.Finite.of_injective ev hev

end SoergelBimodule
