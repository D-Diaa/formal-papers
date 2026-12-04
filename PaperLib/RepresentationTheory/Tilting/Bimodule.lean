/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

import PaperLib.RepresentationTheory.SiltingMutation.Defs
import PaperLib.RepresentationTheory.Tilting.Defs.ExtOrthogonal
import PaperLib.RepresentationTheory.Tilting.TorsionPair.Reflection
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Preadditive.Projectivization

/-!
# Endomorphism-Balanced Tilting Tensor Functor and Brenner--Butler Module Equivalence

For a ring `A` and a left `A`-module `T : ModuleCat.{u} A` with categorical endomorphism ring
`B = End T`, evaluation `b • t = b.asHom t` defines a commuting left `End T`-action
(`PaperLib.RepresentationTheory.Tilting.endLeftModule`). Using `BalancedTensorProduct ℤ (End T) N
T`, we construct `- ⊗_{End T} T : ModuleCat (End T)ᵐᵒᵖ ⥤ ModuleCat A`, prove its canonical
Hom--tensor adjunction with `preadditiveCoyonedaObj T`, establish reflexivity across
`TauCeti.additiveClosure T` and `TauCeti.finiteProjectiveModules (End T)ᵐᵒᵖ`, and prove cokernel
propagation and the module Brenner--Butler equivalence, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.Tilting.endLeftModule`: the canonical left `End T`-module
  structure on `T : ModuleCat.{u} A` via `b • t = b.asHom t`.
* `PaperLib.RepresentationTheory.Tilting.TiltingTensor`, `tiltingTmul`, `tiltingTensorLift`,
  `tiltingTensorMap`, `tiltingTensorFunctor`: the endomorphism-balanced tensor product
  `N ⊗_{End T} T` and its functor `- ⊗_{End T} T : ModuleCat (End T)ᵐᵒᵖ ⥤ ModuleCat A`.
* `PaperLib.RepresentationTheory.Tilting.tiltingHomEquiv`, `tiltingHomAddEquiv`,
  `tiltingUnit`, `tiltingCounit`, `tiltingAdjunction`: the canonical Hom--tensor adjunction
  `(- ⊗_{End T} T) ⊣ Hom_A(T, -)`.
* `PaperLib.RepresentationTheory.Tilting.tiltingTensorRegularLinearEquiv`,
  `tiltingTensorRegularIso`, `counitSelfInv`: explicit evaluation isomorphisms `(End T)ᵐᵒᵖ ⊗_{End T}
  T ≅ T` and `T ⟶ Hom_A(T, T) ⊗_{End T} T`.
* `PaperLib.RepresentationTheory.Tilting.tiltingReflexiveTorsion`, `tiltingReflexiveTorsionFree`,
  `brennerButlerFunctor`, `brennerButlerInverse`, `brennerButlerReflexiveEquivalence`: the
  Brenner--Butler reflexive torsion/torsion-free classes and restricted equivalence.

## Main results

Inside `PaperLib.RepresentationTheory.Tilting`:

* `tiltingAdjunction_unit_app_apply`, `tiltingAdjunction_counit_app_tmul`: explicit unit and
  counit formulas for `(- ⊗_{End T} T) ⊣ Hom_A(T, -)`.
* `isIso_tiltingAdjunction_counit_app_self`, `isIso_tiltingAdjunction_unit_app_regular`,
  `isIso_tiltingAdjunction_counit_app_of_additiveClosure`,
  `isIso_tiltingAdjunction_unit_app_of_finiteProjectiveModules`,
  `finiteProjectiveModules_coyoneda_of_additiveClosure`,
  `additiveClosure_tiltingTensor_of_finiteProjectiveModules`: reflexivity on `add(T)` and finitely
  generated projective right `End T`-modules.
* `shortExact_map_preadditiveCoyonedaObj`, `shortExact_map_coyoneda_comp_tiltingTensorFunctor`,
  `isIso_tiltingAdjunction_counit_app_X₃_of_shortExact`,
  `isIso_tiltingAdjunction_counit_app_of_twoTerm_additiveClosure`,
  `hasProjectiveDimensionLE_one_coyoneda_of_twoTerm_additiveClosure`: exactness and cokernel
  propagation for counit reflexivity.
* `brennerButlerReflexiveEquivalence`, `isZero_of_isIso_unit_of_forall_hom_tiltingTensor_eq_zero`,
  `tiltingReflexiveTorsion_regular`, `tiltingReflexiveTorsion_int`,
  `not_isIso_tiltingAdjunction_counit_zmod_two_int`, `exists_ext_zmod_two_ne_zero`,
  `not_tiltingReflexiveTorsion_zmod_two_self`: the module Brenner--Butler equivalence and concrete
  separation theorems over `ℤ`.

## References

* S. Brenner and M. C. R. Butler, *Generalizations of the Bernstein–Gelfand–Ponomarev reflection
  functors* (1980), Representation Theory II (Ottawa, 1979), Lecture Notes in Math. 832,
  Springer, 103–169.
* K. Bongartz, *Tilted algebras* (1981), Representations of Algebras (Puebla, 1980),
  Lecture Notes in Math. 903, Springer, 26–38.
* D. Happel and C. M. Ringel, *Tilted algebras* (1982), Trans. Amer. Math. Soc. 274, no. 2,
  399–443.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras* (1995),
  Cambridge Studies in Advanced Mathematics 36, Chapter VI, ISBN 978-0-521-41134-9.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory* (2006), London Mathematical Society
  Student Texts 65, Chapter VI, ISBN 978-0-521-58423-4.

## Tags

tilting module, endomorphism ring, balanced tensor product, Hom-tensor adjunction,
Brenner-Butler theorem
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MulOpposite TauCeti

namespace PaperLib.RepresentationTheory.Tilting

universe u

section TensorAndAdjunction

variable {A : Type u} [Ring A] (T : ModuleCat.{u} A)

/-- The canonical left `End T`-module structure on `T : ModuleCat.{u} A` via `b • t = b.asHom t`. -/
@[instance_reducible]
def endLeftModule : Module (End T) T :=
  Module.compHom T
    ({ toFun := fun b ↦ b.asHom.hom, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
       map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : End T →+* Module.End A T)

attribute [local instance 100] endLeftModule

/-- Endomorphism scalar multiplication on `T` evaluates the underlying `A`-linear endomorphism. -/
@[local simp]
theorem endLeftModule_smul (b : End T) (t : T) : b • t = b.asHom t := (rfl)

/-- The canonical left `End T`-action on `T` commutes with the left `A`-module action. -/
theorem endLeftModule_smulCommClass : SMulCommClass (End T) A T :=
  ⟨fun b a t ↦ b.asHom.hom.map_smul a t⟩

attribute [local instance 100] endLeftModule_smulCommClass

/-- The carrier type of the endomorphism-balanced tensor product `N ⊗_{End T} T`. -/
@[expose]
def TiltingTensor (N : ModuleCat.{u} (End T)ᵐᵒᵖ) : Type u :=
  BalancedTensorProduct ℤ (End T) N T

/-- Additive group structure on `N ⊗_{End T} T`. -/
instance instAddCommGroupTiltingTensor (N : ModuleCat.{u} (End T)ᵐᵒᵖ) :
    AddCommGroup (TiltingTensor T N) :=
  inferInstanceAs (AddCommGroup (BalancedTensorProduct ℤ (End T) N T))

/-- Left `A`-module structure on `N ⊗_{End T} T` induced by the outer left `A`-action on `T`. -/
@[expose, instance_reducible, instance]
def instModuleTiltingTensor (N : ModuleCat.{u} (End T)ᵐᵒᵖ) :
    Module A (TiltingTensor T N) :=
  BalancedTensorProduct.rightModule (k := ℤ) (A := End T) (M := N) (N := T) A

/-- The pure balanced tensor `n ⊗_{End T} t` in `TiltingTensor T N`. -/
@[expose]
def tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t : T) : TiltingTensor T N :=
  BalancedTensorProduct.tmul ℤ (End T) n t

/-- Left zero identity `0 ⊗_{End T} t = 0` in `TiltingTensor T N`. -/
@[simp]
theorem zero_tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (t : T) :
    tiltingTmul T (0 : N) t = 0 :=
  BalancedTensorProduct.zero_tmul ℤ (End T) t

/-- Right zero identity `n ⊗_{End T} 0 = 0` in `TiltingTensor T N`. -/
@[simp]
theorem tiltingTmul_zero {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) :
    tiltingTmul T n (0 : T) = 0 :=
  BalancedTensorProduct.tmul_zero ℤ (End T) n

/-- Left additivity `(n₁ + n₂) ⊗_{End T} t = n₁ ⊗_{End T} t + n₂ ⊗_{End T} t`. -/
@[simp]
theorem add_tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n₁ n₂ : N) (t : T) :
    tiltingTmul T (n₁ + n₂) t = tiltingTmul T n₁ t + tiltingTmul T n₂ t :=
  BalancedTensorProduct.add_tmul ℤ (End T) n₁ n₂ t

/-- Right additivity `n ⊗_{End T} (t₁ + t₂) = n ⊗_{End T} t₁ + n ⊗_{End T} t₂`. -/
@[simp]
theorem tiltingTmul_add {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t₁ t₂ : T) :
    tiltingTmul T n (t₁ + t₂) = tiltingTmul T n t₁ + tiltingTmul T n t₂ :=
  BalancedTensorProduct.tmul_add ℤ (End T) n t₁ t₂

/-- Left negation `(-n) ⊗_{End T} t = -(n ⊗_{End T} t)`. -/
@[simp]
theorem neg_tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t : T) :
    tiltingTmul T (-n) t = -tiltingTmul T n t :=
  BalancedTensorProduct.neg_tmul ℤ (End T) n t

/-- Right negation `n ⊗_{End T} (-t) = -(n ⊗_{End T} t)`. -/
@[simp]
theorem tiltingTmul_neg {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t : T) :
    tiltingTmul T n (-t) = -tiltingTmul T n t :=
  BalancedTensorProduct.tmul_neg ℤ (End T) n t

/-- Left subtraction `(n₁ - n₂) ⊗_{End T} t = n₁ ⊗_{End T} t - n₂ ⊗_{End T} t`. -/
@[simp]
theorem sub_tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n₁ n₂ : N) (t : T) :
    tiltingTmul T (n₁ - n₂) t = tiltingTmul T n₁ t - tiltingTmul T n₂ t :=
  BalancedTensorProduct.sub_tmul ℤ (End T) n₁ n₂ t

/-- Right subtraction `n ⊗_{End T} (t₁ - t₂) = n ⊗_{End T} t₁ - n ⊗_{End T} t₂`. -/
@[simp]
theorem tiltingTmul_sub {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t₁ t₂ : T) :
    tiltingTmul T n (t₁ - t₂) = tiltingTmul T n t₁ - tiltingTmul T n t₂ :=
  BalancedTensorProduct.tmul_sub ℤ (End T) n t₁ t₂

/-- Left `ℤ`-scalar multiplication `(r • n) ⊗_{End T} t = r • (n ⊗_{End T} t)`. -/
@[simp]
theorem zsmul_tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (r : ℤ) (n : N) (t : T) :
    tiltingTmul T (r • n) t = r • tiltingTmul T n t :=
  BalancedTensorProduct.smul_tmul ℤ (End T) r n t

/-- Right `ℤ`-scalar multiplication `n ⊗_{End T} (r • t) = r • (n ⊗_{End T} t)`. -/
@[simp]
theorem tiltingTmul_zsmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (r : ℤ) (n : N) (t : T) :
    tiltingTmul T n (r • t) = r • tiltingTmul T n t :=
  BalancedTensorProduct.tmul_smul ℤ (End T) r n t

/-- Outer left `A`-scalar action on a pure tensor: `a • (n ⊗_{End T} t) = n ⊗_{End T} (a • t)`. -/
@[simp]
theorem smul_tiltingTmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (a : A) (n : N) (t : T) :
    a • tiltingTmul T n t = tiltingTmul T n (a • t) :=
  BalancedTensorProduct.smul_tmul_right A a n t

/-- Balancing identity `(n · b) ⊗_{End T} t = n ⊗_{End T} b(t)` in `TiltingTensor T N`. -/
theorem tiltingTmul_balance {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (b : End T) (n : N) (t : T) :
    tiltingTmul T (op b • n) t = tiltingTmul T n (b.asHom t) :=
  BalancedTensorProduct.balance ℤ (End T) b n t

/-- Induction principle for `TiltingTensor T N` via pure tensors and addition. -/
@[elab_as_elim]
theorem tiltingTensor_induction_on {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    {P : TiltingTensor T N → Prop} (z : TiltingTensor T N)
    (ht : ∀ n t, P (tiltingTmul T n t)) (ha : ∀ x y, P x → P y → P (x + y)) : P z :=
  BalancedTensorProduct.induction_on ℤ (End T) z ht ha

/-- Two `A`-linear maps out of `TiltingTensor T N` agree if they agree on pure tensors. -/
@[ext (iff := false)]
theorem tiltingTensor_hom_ext {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : Type*}
    [AddCommGroup M] [Module A M] {f g : TiltingTensor T N →ₗ[A] M}
    (h : ∀ n t, f (tiltingTmul T n t) = g (tiltingTmul T n t)) : f = g := by
  ext z
  induction z using tiltingTensor_induction_on with
  | ht n t => exact h n t
  | ha x y hx hy => simp [hx, hy]

/-- Two `A`-linear maps out of `TiltingTensor T N` are equal iff they agree on pure tensors. -/
theorem tiltingTensor_hom_ext_iff {T : ModuleCat.{u} A} {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    {M : Type*} [AddCommGroup M] [Module A M] {f g : TiltingTensor T N →ₗ[A] M} :
    f = g ↔ ∀ n t, f (tiltingTmul T n t) = g (tiltingTmul T n t) :=
  ⟨fun h _ _ ↦ h ▸ rfl, tiltingTensor_hom_ext T⟩

/-- Universal `A`-linear lifting out of `TiltingTensor T N` from an additive `End T`-balanced
family of `A`-linear maps `N → (T →ₗ[A] M)`. -/
def tiltingTensorLift {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : Type u} [AddCommGroup M] [Module A M]
    (f : N → T →ₗ[A] M) (hadd : ∀ n₁ n₂ t, f (n₁ + n₂) t = f n₁ t + f n₂ t)
    (hbal : ∀ (b : End T) n t, f (op b • n) t = f n (b.asHom t)) : TiltingTensor T N →ₗ[A] M :=
  let fBilin : N →ₗ[ℤ] T →ₗ[ℤ] M := AddMonoidHom.toIntLinearMap
    { toFun n := (f n).toAddMonoidHom.toIntLinearMap
      map_add' n₁ n₂ := LinearMap.ext (hadd n₁ n₂)
      map_zero' := LinearMap.ext fun t ↦ add_left_cancel
        (by rw [← hadd 0 0 t, zero_add, add_zero] : f 0 t + f 0 t = f 0 t + 0) }
  have hfbal : ∀ (b : End T) (n : N) (t : T), fBilin (op b • n) t = fBilin n (b • t) := hbal
  { toFun := BalancedTensorProduct.lift fBilin hfbal
    map_add' x y := map_add _ x y
    map_smul' a z := by
      let _ : Module A (BalancedTensorProduct ℤ (End T) N T) := BalancedTensorProduct.rightModule A
      exact BalancedTensorProduct.lift_smul_right A fBilin hfbal (fun a' n t ↦ (f n).map_smul a' t)
        a z }

/-- Evaluation of `tiltingTensorLift` on a pure tensor `n ⊗_{End T} t`. -/
@[simp]
theorem tiltingTensorLift_tmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : Type u} [AddCommGroup M]
    [Module A M] (f : N → T →ₗ[A] M) (hadd : ∀ n₁ n₂ t, f (n₁ + n₂) t = f n₁ t + f n₂ t)
    (hbal : ∀ (b : End T) n t, f (op b • n) t = f n (b.asHom t)) (n : N) (t : T) :
    tiltingTensorLift T f hadd hbal (tiltingTmul T n t) = f n t :=
  BalancedTensorProduct.lift_tmul _ _ n t

/-- Pure-tensor right map `t ↦ n ⊗_{End T} t` as an `A`-linear map `T →ₗ[A] TiltingTensor T N`. -/
@[expose]
def tiltingTmulRight {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) :
    T →ₗ[A] TiltingTensor T N :=
  { toFun t := tiltingTmul T n t
    map_add' := tiltingTmul_add T n
    map_smul' a t := (smul_tiltingTmul T a n t).symm }

/-- Evaluation of `tiltingTmulRight T n` at `t : T`. -/
@[simp]
theorem tiltingTmulRight_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t : T) :
    tiltingTmulRight T n t = tiltingTmul T n t := rfl

/-- Functorial `A`-linear map `g ⊗_{End T} id_T : TiltingTensor T N₁ →ₗ[A] TiltingTensor T N₂`. -/
def tiltingTensorMap {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ} (g : N₁ ⟶ N₂) :
    TiltingTensor T N₁ →ₗ[A] TiltingTensor T N₂ :=
  tiltingTensorLift T (fun n ↦ tiltingTmulRight T (g n)) (fun _ _ _ ↦ by simp [map_add])
    fun b n t ↦ (congrArg (tiltingTmul T · t) (g.hom.map_smul (op b) n)).trans
      (tiltingTmul_balance T b (g n) t)

/-- Action of `tiltingTensorMap T g` on a pure tensor `n ⊗_{End T} t`. -/
@[simp, grind =]
theorem tiltingTensorMap_tmul {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ} (g : N₁ ⟶ N₂)
    (n : N₁) (t : T) : tiltingTensorMap T g (tiltingTmul T n t) = tiltingTmul T (g n) t :=
  tiltingTensorLift_tmul T _ _ _ n t

/-- `tiltingTensorMap T` sends the identity morphism to `LinearMap.id`. -/
@[simp]
theorem tiltingTensorMap_id (N : ModuleCat.{u} (End T)ᵐᵒᵖ) :
    tiltingTensorMap T (𝟙 N) = LinearMap.id := by
  ext n t
  simp

/-- `tiltingTensorMap T` respects composition of morphisms. -/
@[simp]
theorem tiltingTensorMap_comp {N₁ N₂ N₃ : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    tiltingTensorMap T (f ≫ g) = (tiltingTensorMap T g).comp (tiltingTensorMap T f) := by
  ext n t
  simp

/-- `tiltingTensorMap T` sends the zero morphism to `0`. -/
@[simp]
theorem tiltingTensorMap_zero {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ} :
    tiltingTensorMap T (0 : N₁ ⟶ N₂) = 0 := by
  ext n t
  simp

/-- `tiltingTensorMap T` is additive on morphisms. -/
@[simp]
theorem tiltingTensorMap_add {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ} (f g : N₁ ⟶ N₂) :
    tiltingTensorMap T (f + g) = tiltingTensorMap T f + tiltingTensorMap T g := by
  ext n t
  simp

/-- The tilting tensor functor `- ⊗_{End T} T : ModuleCat.{u} (End T)ᵐᵒᵖ ⥤ ModuleCat.{u} A`. -/
@[expose]
def tiltingTensorFunctor : ModuleCat.{u} (End T)ᵐᵒᵖ ⥤ ModuleCat.{u} A :=
  { obj N := ModuleCat.of A (TiltingTensor T N)
    map g := ModuleCat.ofHom (tiltingTensorMap T g)
    map_id N := ModuleCat.hom_ext (tiltingTensorMap_id T N)
    map_comp f g := ModuleCat.hom_ext (tiltingTensorMap_comp T f g) }

/-- Object action of `tiltingTensorFunctor T`. -/
theorem tiltingTensorFunctor_obj (N : ModuleCat.{u} (End T)ᵐᵒᵖ) :
    (tiltingTensorFunctor T).obj N = ModuleCat.of A (TiltingTensor T N) := rfl

/-- Underlying linear map of `(tiltingTensorFunctor T).map g`. -/
@[simp]
theorem tiltingTensorFunctor_map_hom {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ} (g : N₁ ⟶ N₂) :
    ((tiltingTensorFunctor T).map g).hom = tiltingTensorMap T g := rfl

/-- The tilting tensor functor `- ⊗_{End T} T` is additive. -/
instance instAdditiveTiltingTensorFunctor : (tiltingTensorFunctor T).Additive :=
  { map_add {_ _ f g} := ModuleCat.hom_ext (tiltingTensorMap_add T f g) }

/-- Forward Hom--tensor transpose sending `φ : N ⊗_{End T} T ⟶ M` to `n ↦ (t ↦ φ(n ⊗ t))`. -/
@[expose]
def tiltingHomToCoyoneda {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (φ : (tiltingTensorFunctor T).obj N ⟶ M) : N ⟶ (preadditiveCoyonedaObj T).obj M :=
  ModuleCat.ofHom
    { toFun n := (ModuleCat.ofHom (φ.hom.comp (tiltingTmulRight T n)) : T ⟶ M)
      map_add' n₁ n₂ := ModuleCat.hom_ext <| LinearMap.ext fun t ↦
        (congrArg φ.hom (add_tiltingTmul T n₁ n₂ t)).trans (φ.hom.map_add _ _)
      map_smul' b n := ModuleCat.hom_ext <| LinearMap.ext fun t ↦ by
        rcases b with ⟨b⟩
        exact congrArg φ.hom (tiltingTmul_balance T b n t) }

/-- Evaluation of `tiltingHomToCoyoneda T φ` at `n : N` and `t : T`. -/
@[simp, grind =]
theorem tiltingHomToCoyoneda_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    {M : ModuleCat.{u} A} (φ : (tiltingTensorFunctor T).obj N ⟶ M) (n : N) (t : T) :
    ((tiltingHomToCoyoneda T φ).hom n : T ⟶ M).hom t = φ.hom (tiltingTmul T n t) := rfl

private theorem coyoneda_add_eval {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (ψ : N ⟶ (preadditiveCoyonedaObj T).obj M) (n₁ n₂ : N) (t : T) :
    (ψ.hom (n₁ + n₂) : T ⟶ M).hom t = (ψ.hom n₁ : T ⟶ M).hom t + (ψ.hom n₂ : T ⟶ M).hom t := by
  have h : (ψ.hom (n₁ + n₂) : T ⟶ M) = (ψ.hom n₁ : T ⟶ M) + (ψ.hom n₂ : T ⟶ M) :=
    ψ.hom.map_add n₁ n₂
  exact congr(($h).hom t)

private theorem coyoneda_smul_eval {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (ψ : N ⟶ (preadditiveCoyonedaObj T).obj M) (b : End T) (n : N) (t : T) :
    (ψ.hom (op b • n) : T ⟶ M).hom t = (ψ.hom n : T ⟶ M).hom (b.asHom t) := by
  have h : (ψ.hom (op b • n) : T ⟶ M) = b.asHom ≫ (ψ.hom n : T ⟶ M) := ψ.hom.map_smul (op b) n
  exact congr(($h).hom t)

/-- Inverse Hom--tensor transpose descending `ψ : N ⟶ Hom_A(T, M)` via `n ⊗ t ↦ ψ(n)(t)`. -/
def tiltingCoyonedaToHom {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (ψ : N ⟶ (preadditiveCoyonedaObj T).obj M) : (tiltingTensorFunctor T).obj N ⟶ M :=
  ModuleCat.ofHom (tiltingTensorLift T (fun n ↦ (ψ.hom n : T ⟶ M).hom)
    (coyoneda_add_eval T ψ) (coyoneda_smul_eval T ψ) : TiltingTensor T N →ₗ[A] M)

/-- Evaluation of `tiltingCoyonedaToHom T ψ` on a pure tensor `n ⊗_{End T} t`. -/
@[simp, grind =]
theorem tiltingCoyonedaToHom_tmul {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    {M : ModuleCat.{u} A} (ψ : N ⟶ (preadditiveCoyonedaObj T).obj M) (n : N) (t : T) :
    (tiltingCoyonedaToHom T ψ).hom (tiltingTmul T n t) = (ψ.hom n : T ⟶ M).hom t :=
  tiltingTensorLift_tmul T (fun n ↦ (ψ.hom n : T ⟶ M).hom)
    (coyoneda_add_eval T ψ) (coyoneda_smul_eval T ψ) n t

/-- The Hom--tensor bijection `Hom_A(N ⊗_{End T} T, M) ≃ Hom_{(End T)ᵐᵒᵖ}(N, Hom_A(T, M))`. -/
@[expose]
def tiltingHomEquiv (N : ModuleCat.{u} (End T)ᵐᵒᵖ) (M : ModuleCat.{u} A) :
    ((tiltingTensorFunctor T).obj N ⟶ M) ≃ (N ⟶ (preadditiveCoyonedaObj T).obj M) :=
  { toFun := tiltingHomToCoyoneda T
    invFun := tiltingCoyonedaToHom T
    left_inv φ := ModuleCat.hom_ext <| tiltingTensor_hom_ext T fun n t ↦
      tiltingCoyonedaToHom_tmul T (tiltingHomToCoyoneda T φ) n t
    right_inv ψ := ModuleCat.hom_ext <| LinearMap.ext fun n ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun t ↦ tiltingCoyonedaToHom_tmul T ψ n t }

/-- Forward evaluation of `tiltingHomEquiv`. -/
@[simp]
theorem tiltingHomEquiv_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (φ : (tiltingTensorFunctor T).obj N ⟶ M) :
    tiltingHomEquiv T N M φ = tiltingHomToCoyoneda T φ := rfl

/-- Inverse evaluation of `tiltingHomEquiv`. -/
@[simp]
theorem tiltingHomEquiv_symm_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (ψ : N ⟶ (preadditiveCoyonedaObj T).obj M) :
    (tiltingHomEquiv T N M).symm ψ = tiltingCoyonedaToHom T ψ := rfl

/-- The unit natural transformation `η : 𝟭 _ ⟶ (- ⊗_{End T} T) ⋙ Hom_A(T, -)`. -/
@[expose]
def tiltingUnit : 𝟭 (ModuleCat.{u} (End T)ᵐᵒᵖ) ⟶
    tiltingTensorFunctor T ⋙ preadditiveCoyonedaObj T :=
  { app N := tiltingHomToCoyoneda T (𝟙 ((tiltingTensorFunctor T).obj N))
    naturality _ _ g := ModuleCat.hom_ext <| LinearMap.ext fun n ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun t ↦ (tiltingTensorMap_tmul T g n t).symm }

/-- The counit natural transformation `ε : Hom_A(T, -) ⋙ (- ⊗_{End T} T) ⟶ 𝟭 _`. -/
@[expose]
def tiltingCounit : preadditiveCoyonedaObj T ⋙ tiltingTensorFunctor T ⟶
    𝟭 (ModuleCat.{u} A) where
  app M := tiltingCoyonedaToHom T (𝟙 ((preadditiveCoyonedaObj T).obj M))
  naturality _ M₂ u := ModuleCat.hom_ext <| tiltingTensor_hom_ext T fun h t ↦
    (congrArg (tiltingCoyonedaToHom T (𝟙 ((preadditiveCoyonedaObj T).obj M₂))).hom
      (tiltingTensorMap_tmul T ((preadditiveCoyonedaObj T).map u) h t)).trans <|
    (tiltingCoyonedaToHom_tmul T (𝟙 ((preadditiveCoyonedaObj T).obj M₂))
      (((preadditiveCoyonedaObj T).map u) h) t).trans <|
    (congrArg u.hom (tiltingCoyonedaToHom_tmul T (𝟙 _) h t)).symm

/-- The canonical Hom--tensor adjunction `(- ⊗_{End T} T) ⊣ Hom_A(T, -)`. -/
@[expose]
def tiltingAdjunction : tiltingTensorFunctor T ⊣ preadditiveCoyonedaObj T :=
  Adjunction.mk'
    { homEquiv := tiltingHomEquiv T
      unit := tiltingUnit T
      counit := tiltingCounit T
      homEquiv_unit {_ _ _} := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      homEquiv_counit {_ M g} := ModuleCat.hom_ext <| tiltingTensor_hom_ext T fun n t ↦ by
        change (tiltingCoyonedaToHom T g).hom (tiltingTmul T n t) =
          (tiltingCoyonedaToHom T (𝟙 ((preadditiveCoyonedaObj T).obj M))).hom
            (tiltingTensorMap T g (tiltingTmul T n t))
        rw [tiltingTensorMap_tmul, tiltingCoyonedaToHom_tmul, tiltingCoyonedaToHom_tmul]
        rfl }

/-- The unit of `tiltingAdjunction T` is `tiltingUnit T`. -/
theorem tiltingAdjunction_unit : (tiltingAdjunction T).unit = tiltingUnit T := rfl

/-- The counit of `tiltingAdjunction T` is `tiltingCounit T`. -/
theorem tiltingAdjunction_counit : (tiltingAdjunction T).counit = tiltingCounit T := rfl

/-- Evaluation formula `η_N(n)(t) = n ⊗_{End T} t` for the unit of `tiltingAdjunction T`. -/
@[simp, grind =]
theorem tiltingAdjunction_unit_app_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (n : N) (t : T) :
    ((@ModuleCat.Hom.hom _ _ N ((preadditiveCoyonedaObj T).obj ((tiltingTensorFunctor T).obj N))
      ((tiltingAdjunction T).unit.app N)) n :
      T ⟶ (tiltingTensorFunctor T).obj N).hom t = tiltingTmul T n t := rfl

/-- Evaluation formula `ε_M(h ⊗_{End T} t) = h(t)` for the counit of `tiltingAdjunction T`. -/
@[simp, grind =]
theorem tiltingAdjunction_counit_app_tmul {M : ModuleCat.{u} A}
    (h : (preadditiveCoyonedaObj T).obj M) (t : T) :
    (@ModuleCat.Hom.hom _ _ ((tiltingTensorFunctor T).obj ((preadditiveCoyonedaObj T).obj M)) M
      ((tiltingAdjunction T).counit.app M)) (tiltingTmul T h t) = (h : T ⟶ M).hom t :=
  tiltingCoyonedaToHom_tmul T (𝟙 _) h t

/-- Additive group isomorphism refinement `(N ⊗_{End T} T ⟶ M) ≃+ (N ⟶ Hom_A(T, M))`. -/
def tiltingHomAddEquiv (N : ModuleCat.{u} (End T)ᵐᵒᵖ) (M : ModuleCat.{u} A) :
    ((tiltingTensorFunctor T).obj N ⟶ M) ≃+ (N ⟶ (preadditiveCoyonedaObj T).obj M) :=
  { tiltingHomEquiv T N M with
    map_add' φ₁ φ₂ := ModuleCat.hom_ext <| LinearMap.ext fun n ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun t ↦ LinearMap.add_apply φ₁.hom φ₂.hom (tiltingTmul T n t) }

/-- Forward evaluation of `tiltingHomAddEquiv`. -/
@[simp]
theorem tiltingHomAddEquiv_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (φ : (tiltingTensorFunctor T).obj N ⟶ M) :
    tiltingHomAddEquiv T N M φ = tiltingHomToCoyoneda T φ := (rfl)

/-- Inverse evaluation of `tiltingHomAddEquiv`. -/
@[simp]
theorem tiltingHomAddEquiv_symm_apply {N : ModuleCat.{u} (End T)ᵐᵒᵖ} {M : ModuleCat.{u} A}
    (ψ : N ⟶ (preadditiveCoyonedaObj T).obj M) :
    (tiltingHomAddEquiv T N M).symm ψ = tiltingCoyonedaToHom T ψ := (rfl)

/-- `tiltingTensorFunctor T` is a left adjoint (via `tiltingAdjunction T`). -/
instance instIsLeftAdjointTiltingTensorFunctor : (tiltingTensorFunctor T).IsLeftAdjoint :=
  (tiltingAdjunction T).isLeftAdjoint

/-- `preadditiveCoyonedaObj T` on `ModuleCat A` is a right adjoint (via `tiltingAdjunction T`). -/
scoped instance instIsRightAdjointPreadditiveCoyonedaObj :
    (preadditiveCoyonedaObj T).IsRightAdjoint :=
  (tiltingAdjunction T).isRightAdjoint

/-- As a left adjoint, `tiltingTensorFunctor T` preserves all colimits of any diagram size. -/
theorem preservesColimitsOfSize_tiltingTensorFunctor :
    PreservesColimitsOfSize (tiltingTensorFunctor T) :=
  (tiltingAdjunction T).leftAdjoint_preservesColimits

/-- `tiltingTensorFunctor T` is right exact (preserves all finite colimits). -/
theorem preservesFiniteColimits_tiltingTensorFunctor :
    PreservesFiniteColimits (tiltingTensorFunctor T) := inferInstance

/-- `tiltingTensorFunctor T` preserves epimorphisms. -/
theorem preservesEpimorphisms_tiltingTensorFunctor :
    (tiltingTensorFunctor T).PreservesEpimorphisms := inferInstance

/-- As a right adjoint, `preadditiveCoyonedaObj T` on `ModuleCat A` preserves all limits. -/
theorem preservesLimitsOfSize_preadditiveCoyonedaObj :
    PreservesLimitsOfSize (preadditiveCoyonedaObj T) :=
  (tiltingAdjunction T).rightAdjoint_preservesLimits

/-- `preadditiveCoyonedaObj T` on `ModuleCat A` is left exact (preserves all finite limits). -/
theorem preservesFiniteLimits_preadditiveCoyonedaObj :
    PreservesFiniteLimits (preadditiveCoyonedaObj T) := inferInstance

/-- `preadditiveCoyonedaObj T` on `ModuleCat A` preserves monomorphisms. -/
theorem preservesMonomorphisms_preadditiveCoyonedaObj :
    (preadditiveCoyonedaObj T).PreservesMonomorphisms := inferInstance

end TensorAndAdjunction

section Reflexivity

variable {A : Type u} [Ring A] (T : ModuleCat.{u} A)

/-- Explicit `A`-linear equivalence `(End T)ᵐᵒᵖ ⊗_{End T} T ≃ₗ[A] T` at the regular right
`End T`-module, sending `op f ⊗ t ↦ f.asHom t` with inverse `t ↦ 1 ⊗ t`. -/
@[expose]
def tiltingTensorRegularLinearEquiv :
    TiltingTensor T (ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ) ≃ₗ[A] T :=
  let R0 : ModuleCat.{u} (End T)ᵐᵒᵖ := ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ
  LinearEquiv.ofLinearMap
    (tiltingTensorLift T (N := R0) (fun r ↦ (unop r).asHom.hom) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl)
    (tiltingTmulRight T (N := R0) (1 : R0))
    (LinearMap.ext fun t ↦ tiltingTensorLift_tmul T (N := R0) (fun r ↦ (unop r).asHom.hom)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (1 : R0) t)
    (tiltingTensor_hom_ext T fun (r : R0) t ↦ by
      simp only [LinearMap.comp_apply, tiltingTensorLift_tmul, tiltingTmulRight_apply,
        LinearMap.id_apply, ← tiltingTmul_balance T (N := R0) (unop r) (1 : R0) t]
      exact congrArg (tiltingTmul T (N := R0) · t)
        (show op (unop r) * (1 : (End T)ᵐᵒᵖ) = r by rw [mul_one, op_unop]))

/-- Forward action of `tiltingTensorRegularLinearEquiv T` on pure tensors. -/
@[simp]
theorem tiltingTensorRegularLinearEquiv_tmul (r : (End T)ᵐᵒᵖ) (t : T) :
    tiltingTensorRegularLinearEquiv T
      (tiltingTmul T (N := ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ) r t) = (unop r).asHom t :=
  tiltingTensorLift_tmul T (N := ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ)
    (fun x ↦ (unop x).asHom.hom) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) r t

/-- Inverse action of `tiltingTensorRegularLinearEquiv T` at `t : T`. -/
@[simp]
theorem tiltingTensorRegularLinearEquiv_symm_apply (t : T) :
    (tiltingTensorRegularLinearEquiv T).symm t =
      tiltingTmul T (N := ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ) 1 t := rfl

/-- Categorical isomorphism `(End T)_B ⊗_B T ≅ T` in `ModuleCat A` at `(End T)ᵐᵒᵖ`. -/
@[expose]
def tiltingTensorRegularIso :
    (tiltingTensorFunctor T).obj (ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ) ≅ T :=
  (tiltingTensorRegularLinearEquiv T).toModuleIso

/-- Forward action of `tiltingTensorRegularIso T` on pure tensors. -/
@[simp, grind =]
theorem tiltingTensorRegularIso_hom_tmul (r : (End T)ᵐᵒᵖ) (t : T) :
    (tiltingTensorRegularIso T).hom.hom
      (tiltingTmul T (N := ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ) r t) = (unop r).asHom t :=
  tiltingTensorRegularLinearEquiv_tmul T r t

/-- Inverse action of `tiltingTensorRegularIso T` at `t : T`. -/
@[simp, grind =]
theorem tiltingTensorRegularIso_inv_apply (t : T) :
    (tiltingTensorRegularIso T).inv.hom t =
      tiltingTmul T (N := ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ) 1 t := rfl

/-- Explicit inverse `T ⟶ Hom_A(T, T) ⊗_{End T} T` to the counit `ε_T`, sending `t ↦ id_T ⊗ t`. -/
@[expose]
def counitSelfInv : T ⟶ (tiltingTensorFunctor T).obj ((preadditiveCoyonedaObj T).obj T) :=
  ModuleCat.ofHom (tiltingTmulRight T (𝟙 T : (preadditiveCoyonedaObj T).obj T))

/-- Evaluation of `counitSelfInv T` at `t : T`. -/
@[simp, grind =]
theorem counitSelfInv_apply (t : T) :
    (counitSelfInv T).hom t = tiltingTmul T (𝟙 T : (preadditiveCoyonedaObj T).obj T) t := rfl

/-- Right inverse identity `ε_T ≫ counitSelfInv T = 𝟙 _`. -/
@[simp]
theorem counit_app_self_comp_counitSelfInv :
    (tiltingAdjunction T).counit.app T ≫ counitSelfInv T =
      𝟙 ((tiltingTensorFunctor T).obj ((preadditiveCoyonedaObj T).obj T)) :=
  let HT : ModuleCat.{u} (End T)ᵐᵒᵖ := (preadditiveCoyonedaObj T).obj T
  ModuleCat.hom_ext <| tiltingTensor_hom_ext T fun (h : HT) t ↦
    (congrArg (counitSelfInv T).hom (tiltingAdjunction_counit_app_tmul T h t)).trans <|
      (tiltingTmul_balance T (N := HT) (End.of (h : T ⟶ T)) (𝟙 T : HT) t).symm.trans <|
      congrArg (tiltingTmul T · t) (Category.comp_id (h : T ⟶ T))

/-- Left inverse identity `counitSelfInv T ≫ ε_T = 𝟙 T`. -/
@[simp]
theorem counitSelfInv_comp_counit_app_self :
    counitSelfInv T ≫ (tiltingAdjunction T).counit.app T = 𝟙 T :=
  ModuleCat.hom_ext <| LinearMap.ext fun t ↦
    tiltingAdjunction_counit_app_tmul T (𝟙 T : (preadditiveCoyonedaObj T).obj T) t

/-- The counit `ε_T : Hom_A(T, T) ⊗_{End T} T ⟶ T` is an isomorphism via `counitSelfInv T`. -/
theorem isIso_tiltingAdjunction_counit_app_self : IsIso ((tiltingAdjunction T).counit.app T) :=
  ⟨⟨counitSelfInv T, counit_app_self_comp_counitSelfInv T, counitSelfInv_comp_counit_app_self T⟩⟩

/-- Triangle-identity transfer: `IsIso ε_M` implies `IsIso η_{Hom_A(T, M)}`. -/
theorem isIso_tiltingAdjunction_unit_app_of_isIso_counit_app {M : ModuleCat.{u} A}
    (hM : IsIso ((tiltingAdjunction T).counit.app M)) :
    IsIso ((tiltingAdjunction T).unit.app ((preadditiveCoyonedaObj T).obj M)) :=
  (tiltingAdjunction T).unitIsoObj_functor_obj hM

/-- Triangle-identity transfer: `IsIso η_N` implies `IsIso ε_{N ⊗_{End T} T}`. -/
theorem isIso_tiltingAdjunction_counit_app_of_isIso_unit_app {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (hN : IsIso ((tiltingAdjunction T).unit.app N)) :
    IsIso ((tiltingAdjunction T).counit.app ((tiltingTensorFunctor T).obj N)) :=
  (tiltingAdjunction T).counitIsoObj_leftAdjoint_obj hN

/-- Isomorphism invariance of counit invertibility along `M₁ ≅ M₂`. -/
theorem isIso_tiltingAdjunction_counit_app_of_iso {M₁ M₂ : ModuleCat.{u} A} (e : M₁ ≅ M₂)
    (h₁ : IsIso ((tiltingAdjunction T).counit.app M₁)) :
    IsIso ((tiltingAdjunction T).counit.app M₂) :=
  (NatTrans.isIso_app_iff_of_iso (tiltingAdjunction T).counit e).mp h₁

/-- Isomorphism invariance of unit invertibility along `N₁ ≅ N₂`. -/
theorem isIso_tiltingAdjunction_unit_app_of_iso {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ} (e : N₁ ≅ N₂)
    (h₁ : IsIso ((tiltingAdjunction T).unit.app N₁)) :
    IsIso ((tiltingAdjunction T).unit.app N₂) :=
  (NatTrans.isIso_app_iff_of_iso (tiltingAdjunction T).unit e).mp h₁

/-- At the regular module `(End T)ᵐᵒᵖ`, the unit `η_{(End T)ᵐᵒᵖ}` is an isomorphism. -/
theorem isIso_tiltingAdjunction_unit_app_regular :
    IsIso ((tiltingAdjunction T).unit.app (ModuleCat.of (End T)ᵐᵒᵖ (End T)ᵐᵒᵖ)) :=
  isIso_tiltingAdjunction_unit_app_of_iso T
    (Preadditive.homSelfLinearEquivEndMulOpposite T).toModuleIso <|
    isIso_tiltingAdjunction_unit_app_of_isIso_counit_app T
      (isIso_tiltingAdjunction_counit_app_self T)

/-- Counit invertibility for `tiltingAdjunction T` is stable under retracts. -/
theorem isIso_tiltingAdjunction_counit_app_of_retract {X Y : ModuleCat.{u} A} (r : Retract X Y)
    (hY : IsIso ((tiltingAdjunction T).counit.app Y)) :
    IsIso ((tiltingAdjunction T).counit.app X) :=
  (tiltingAdjunction T).counitIsoObj.prop_of_retract r hY

/-- Unit invertibility for `tiltingAdjunction T` is stable under retracts. -/
theorem isIso_tiltingAdjunction_unit_app_of_retract {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (r : Retract N₁ N₂) (h₂ : IsIso ((tiltingAdjunction T).unit.app N₂)) :
    IsIso ((tiltingAdjunction T).unit.app N₁) :=
  (tiltingAdjunction T).unitIsoObj.prop_of_retract r h₂

/-- Counit invertibility for `tiltingAdjunction T` is closed under binary biproducts. -/
theorem isIso_tiltingAdjunction_counit_app_biprod {X Y : ModuleCat.{u} A}
    (hX : IsIso ((tiltingAdjunction T).counit.app X))
    (hY : IsIso ((tiltingAdjunction T).counit.app Y)) :
    IsIso ((tiltingAdjunction T).counit.app (X ⊞ Y)) :=
  ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts (tiltingAdjunction T).counitIsoObj hX hY

/-- Unit invertibility for `tiltingAdjunction T` is closed under binary biproducts. -/
theorem isIso_tiltingAdjunction_unit_app_biprod {N₁ N₂ : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (h₁ : IsIso ((tiltingAdjunction T).unit.app N₁))
    (h₂ : IsIso ((tiltingAdjunction T).unit.app N₂)) :
    IsIso ((tiltingAdjunction T).unit.app (N₁ ⊞ N₂)) :=
  ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts (tiltingAdjunction T).unitIsoObj h₁ h₂

/-- Counit invertibility for `tiltingAdjunction T` is closed under finite biproducts. -/
theorem isIso_tiltingAdjunction_counit_app_biproduct {n : ℕ} (X : Fin n → ModuleCat.{u} A)
    (h : ∀ j, IsIso ((tiltingAdjunction T).counit.app (X j))) :
    IsIso ((tiltingAdjunction T).counit.app (⨁ X)) :=
  let _ := ObjectProperty.IsClosedUnderFiniteProducts.mk' (P := (tiltingAdjunction T).counitIsoObj)
  (tiltingAdjunction T).counitIsoObj.prop_of_iso (biproduct.isoProduct X).symm
    ((tiltingAdjunction T).counitIsoObj.prop_pi X h)

/-- Unit invertibility for `tiltingAdjunction T` is closed under finite biproducts. -/
theorem isIso_tiltingAdjunction_unit_app_biproduct {n : ℕ} (N : Fin n → ModuleCat.{u} (End T)ᵐᵒᵖ)
    (h : ∀ j, IsIso ((tiltingAdjunction T).unit.app (N j))) :
    IsIso ((tiltingAdjunction T).unit.app (⨁ N)) :=
  let _ := ObjectProperty.IsClosedUnderFiniteProducts.mk' (P := (tiltingAdjunction T).unitIsoObj)
  (tiltingAdjunction T).unitIsoObj.prop_of_iso (biproduct.isoProduct N).symm
    ((tiltingAdjunction T).unitIsoObj.prop_pi N h)

/-- Every object `W` in `TauCeti.additiveClosure T` is counit-reflexive. -/
theorem isIso_tiltingAdjunction_counit_app_of_additiveClosure {W : ModuleCat.{u} A}
    (hW : TauCeti.additiveClosure T W) : IsIso ((tiltingAdjunction T).counit.app W) :=
  let ⟨_, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hW
  isIso_tiltingAdjunction_counit_app_of_retract T r
    (isIso_tiltingAdjunction_counit_app_biproduct T _ fun _ ↦
      isIso_tiltingAdjunction_counit_app_self T)

/-- For every `W` in `TauCeti.additiveClosure T`, `Hom_A(T, W)` is finitely generated projective. -/
theorem finiteProjectiveModules_coyoneda_of_additiveClosure {W : ModuleCat.{u} A}
    (hW : TauCeti.additiveClosure T W) :
    TauCeti.finiteProjectiveModules (End T)ᵐᵒᵖ ((preadditiveCoyonedaObj T).obj W) :=
  TauCeti.finiteProjectiveModules_preadditiveCoyonedaObj_obj hW

/-- Every finitely generated projective right `End T`-module `P` is unit-reflexive. -/
theorem isIso_tiltingAdjunction_unit_app_of_finiteProjectiveModules {P : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (hP : TauCeti.finiteProjectiveModules (End T)ᵐᵒᵖ P) :
    IsIso ((tiltingAdjunction T).unit.app P) :=
  let ⟨W, ⟨e⟩⟩ := TauCeti.finiteProjectiveModules_le_essImage (M := T) P hP
  isIso_tiltingAdjunction_unit_app_of_iso T e <|
    isIso_tiltingAdjunction_unit_app_of_isIso_counit_app T
      (isIso_tiltingAdjunction_counit_app_of_additiveClosure T W.property)

/-- For every finitely generated projective right `End T`-module `P`, `P ⊗_{End T} T ∈ add(T)`. -/
theorem additiveClosure_tiltingTensor_of_finiteProjectiveModules {P : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (hP : TauCeti.finiteProjectiveModules (End T)ᵐᵒᵖ P) :
    TauCeti.additiveClosure T ((tiltingTensorFunctor T).obj P) :=
  let ⟨W, ⟨e⟩⟩ := TauCeti.finiteProjectiveModules_le_essImage (M := T) P hP
  have := isIso_tiltingAdjunction_counit_app_of_additiveClosure T W.property
  (TauCeti.additiveClosure T).prop_of_iso
    ((asIso ((tiltingAdjunction T).counit.app W.obj)).symm ≪≫ (tiltingTensorFunctor T).mapIso e)
    W.property

end Reflexivity

section BrennerButler

variable {A : Type u} [Ring A] (T : ModuleCat.{u} A)

/-- If `0 → S.X₁ → S.X₂ → S.X₃ → 0` is short exact in `ModuleCat A` with `Ext¹_A(T, S.X₁) = 0`,
then `Hom_A(T, -)` sends `S` to a short exact sequence in `ModuleCat (End T)ᵐᵒᵖ`. -/
theorem shortExact_map_preadditiveCoyonedaObj {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (hExt : ∀ e : Ext.{u} T S.X₁ 1, e = 0) :
    (S.map (preadditiveCoyonedaObj T)).ShortExact := by
  have hleft := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (preadditiveCoyonedaObj T)).mp inferInstance S hS
  refine ShortComplex.ShortExact.mk' hleft.1 hleft.2 (ModuleCat.epi_iff_surjective _ |>.mpr ?_)
  intro (x₃ : T ⟶ S.X₃)
  obtain ⟨e₂, he₂⟩ := (TauCeti.exact_postcomp₃ hS T 0 1 (zero_add 1) (Ext.mk₀ x₃)).mp (hExt _)
  refine ⟨Ext.addEquiv₀ e₂, (Ext.mk₀_bijective T S.X₃).injective ?_⟩
  change Ext.mk₀ (Ext.addEquiv₀ e₂ ≫ S.g) = Ext.mk₀ x₃
  rwa [← TauCeti.ext_addEquiv₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-- If `S` is short exact and `ε_{S.X₁}` is an isomorphism, then `Hom_A(T, S.f) ⊗_{End T} id_T` is
a monomorphism in `ModuleCat A`. -/
theorem mono_tiltingTensorFunctor_map_coyoneda_f {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (h₁ : IsIso ((tiltingAdjunction T).counit.app S.X₁)) :
    Mono ((tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.f)) := by
  have := hS.mono_f
  have hnat : (tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.f) ≫
      (tiltingAdjunction T).counit.app S.X₂ =
      (tiltingAdjunction T).counit.app S.X₁ ≫ S.f := (tiltingAdjunction T).counit.naturality S.f
  have : Mono ((tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.f) ≫
      (tiltingAdjunction T).counit.app S.X₂) := by
    rw [hnat]
    exact mono_comp _ _
  exact mono_of_mono _ ((tiltingAdjunction T).counit.app S.X₂)

/-- If `S` is short exact with `Ext¹_A(T, S.X₁) = 0` and `ε_{S.X₁}` an isomorphism, then
`S.map (preadditiveCoyonedaObj T ⋙ tiltingTensorFunctor T)` is short exact in `ModuleCat A`. -/
theorem shortExact_map_coyoneda_comp_tiltingTensorFunctor {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (hExt : ∀ e : Ext.{u} T S.X₁ 1, e = 0)
    (h₁ : IsIso ((tiltingAdjunction T).counit.app S.X₁)) :
    (S.map (preadditiveCoyonedaObj T ⋙ tiltingTensorFunctor T)).ShortExact :=
  let hright := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (tiltingTensorFunctor T)).mp inferInstance (S.map (preadditiveCoyonedaObj T))
    (shortExact_map_preadditiveCoyonedaObj T hS hExt)
  ShortComplex.ShortExact.mk' hright.1 (mono_tiltingTensorFunctor_map_coyoneda_f T hS h₁) hright.2

/-- **Cokernel propagation of counit reflexivity.** For any short exact sequence
`0 → S.X₁ → S.X₂ → S.X₃ → 0` in `ModuleCat A` with `Ext¹_A(T, S.X₁) = 0`, if `ε_{S.X₁}` and
`ε_{S.X₂}` are isomorphisms, then `ε_{S.X₃}` is an isomorphism. -/
theorem isIso_tiltingAdjunction_counit_app_X₃_of_shortExact {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (hExt : ∀ e : Ext.{u} T S.X₁ 1, e = 0)
    (h₁ : IsIso ((tiltingAdjunction T).counit.app S.X₁))
    (h₂ : IsIso ((tiltingAdjunction T).counit.app S.X₂)) :
    IsIso ((tiltingAdjunction T).counit.app S.X₃) := by
  have hSE := shortExact_map_coyoneda_comp_tiltingTensorFunctor T hS hExt h₁
  have hcok₂ := hS.gIsCokernel
  let g' := (tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.g)
  let ψ : S.X₃ ⟶ (tiltingTensorFunctor T).obj ((preadditiveCoyonedaObj T).obj S.X₃) :=
    hcok₂.desc <| CokernelCofork.ofπ (inv ((tiltingAdjunction T).counit.app S.X₂) ≫ g') <| by
      have hnat₁ : (tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.f) ≫
          (tiltingAdjunction T).counit.app S.X₂ =
          (tiltingAdjunction T).counit.app S.X₁ ≫ S.f := (tiltingAdjunction T).counit.naturality S.f
      have hinv : S.f ≫ inv ((tiltingAdjunction T).counit.app S.X₂) =
          inv ((tiltingAdjunction T).counit.app S.X₁) ≫
            (tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.f) := by
        rw [IsIso.comp_inv_eq, Category.assoc, hnat₁, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, hinv, Category.assoc]
      change inv ((tiltingAdjunction T).counit.app S.X₁) ≫
        ((tiltingTensorFunctor T).map ((preadditiveCoyonedaObj T).map S.f) ≫ g') = 0
      rw [← (tiltingTensorFunctor T).map_comp, ← (preadditiveCoyonedaObj T).map_comp,
        S.zero, Functor.map_zero, Functor.map_zero, comp_zero]
  have hψ : S.g ≫ ψ = inv ((tiltingAdjunction T).counit.app S.X₂) ≫ g' :=
    hcok₂.fac _ WalkingParallelPair.one
  have hnat₂ : g' ≫ (tiltingAdjunction T).counit.app S.X₃ =
      (tiltingAdjunction T).counit.app S.X₂ ≫ S.g := (tiltingAdjunction T).counit.naturality S.g
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · have : Epi g' := hSE.epi_g
    rw [← cancel_epi g', ← Category.assoc, hnat₂, Category.assoc, hψ, IsIso.hom_inv_id_assoc]
    exact (Category.comp_id g').symm
  · have := hS.epi_g
    rw [← cancel_epi S.g, ← Category.assoc, hψ, Category.assoc, hnat₂, IsIso.inv_hom_id_assoc]
    exact (Category.comp_id S.g).symm

private theorem ext_one_eq_zero_of_additiveClosure (hTT : ∀ e : Ext.{u} T T 1, e = 0)
    {W : ModuleCat.{u} A} (hW : TauCeti.additiveClosure T W) (e : Ext.{u} T W 1) : e = 0 := by
  have h : ObjectProperty.extLeftOrthogonalObj.{u} T 1 T :=
    (ObjectProperty.extLeftOrthogonalObj_iff.{u} T 1 T).mpr hTT
  rw [← ObjectProperty.extLeftOrthogonal_additiveClosure.{u} T 1] at h
  exact (ObjectProperty.extLeftOrthogonal_iff.{u}.mp h) hW e

/-- If `pd_A(T) ≤ 1` and `Ext¹_A(T, T) = 0`, then any module `S.X₃` admitting a short exact
two-term `add(T)`-presentation `0 → S.X₁ → S.X₂ → S.X₃ → 0` satisfies `Ext¹_A(T, S.X₃) = 0`. -/
theorem ext_eq_zero_of_twoTerm_additiveClosure [HasProjectiveDimensionLE T 1]
    (hTT : ∀ e : Ext.{u} T T 1, e = 0) {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₂ : TauCeti.additiveClosure T S.X₂) (e : Ext.{u} T S.X₃ 1) : e = 0 := by
  have hX₂ : ObjectProperty.extRightOrthogonalObj.{u} T 1 S.X₂ :=
    (ObjectProperty.extRightOrthogonalObj_iff.{u} T 1 S.X₂).mpr
      (ext_one_eq_zero_of_additiveClosure T hTT h₂)
  have := hS.epi_g
  exact (ObjectProperty.extRightOrthogonalObj_iff.{u} T 1 S.X₃).mp
    ((ObjectProperty.extRightOrthogonalObj.{u} T 1).prop_of_epi S.g hX₂) e

/-- If `Ext¹_A(T, T) = 0`, then for any short exact two-term `add(T)`-presentation
`0 → S.X₁ → S.X₂ → S.X₃ → 0` with `S.X₁, S.X₂ ∈ add(T)`, `ε_{S.X₃}` is an isomorphism. -/
theorem isIso_tiltingAdjunction_counit_app_of_twoTerm_additiveClosure
    (hTT : ∀ e : Ext.{u} T T 1, e = 0) {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₁ : TauCeti.additiveClosure T S.X₁) (h₂ : TauCeti.additiveClosure T S.X₂) :
    IsIso ((tiltingAdjunction T).counit.app S.X₃) :=
  isIso_tiltingAdjunction_counit_app_X₃_of_shortExact T hS
    (ext_one_eq_zero_of_additiveClosure T hTT h₁)
    (isIso_tiltingAdjunction_counit_app_of_additiveClosure T h₁)
    (isIso_tiltingAdjunction_counit_app_of_additiveClosure T h₂)

/-- If `Ext¹_A(T, T) = 0`, then for any short exact two-term `add(T)`-presentation
`0 → S.X₁ → S.X₂ → S.X₃ → 0` with `S.X₁, S.X₂ ∈ add(T)`, `Hom_A(T, S.X₃)` is unit-reflexive. -/
theorem isIso_tiltingAdjunction_unit_app_coyoneda_of_twoTerm_additiveClosure
    (hTT : ∀ e : Ext.{u} T T 1, e = 0) {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₁ : TauCeti.additiveClosure T S.X₁) (h₂ : TauCeti.additiveClosure T S.X₂) :
    IsIso ((tiltingAdjunction T).unit.app ((preadditiveCoyonedaObj T).obj S.X₃)) :=
  isIso_tiltingAdjunction_unit_app_of_isIso_counit_app T
    (isIso_tiltingAdjunction_counit_app_of_twoTerm_additiveClosure T hTT hS h₁ h₂)

/-- If `Ext¹_A(T, T) = 0`, then for any short exact two-term `add(T)`-presentation
`0 → S.X₁ → S.X₂ → S.X₃ → 0` with `S.X₁, S.X₂ ∈ add(T)`, `Hom_A(T, S.X₃)` has projective dimension
at most `1` in `ModuleCat (End T)ᵐᵒᵖ`. -/
theorem hasProjectiveDimensionLE_one_coyoneda_of_twoTerm_additiveClosure
    (hTT : ∀ e : Ext.{u} T T 1, e = 0) {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₁ : TauCeti.additiveClosure T S.X₁) (h₂ : TauCeti.additiveClosure T S.X₂) :
    HasProjectiveDimensionLE ((preadditiveCoyonedaObj T).obj S.X₃) 1 := by
  have hHom := shortExact_map_preadditiveCoyonedaObj T hS
    (ext_one_eq_zero_of_additiveClosure T hTT h₁)
  have : Module.Projective (End T)ᵐᵒᵖ ((preadditiveCoyonedaObj T).obj S.X₁) :=
    (TauCeti.finiteProjectiveModules_iff.mp
      (finiteProjectiveModules_coyoneda_of_additiveClosure T h₁)).2
  have : Module.Projective (End T)ᵐᵒᵖ ((preadditiveCoyonedaObj T).obj S.X₂) :=
    (TauCeti.finiteProjectiveModules_iff.mp
      (finiteProjectiveModules_coyoneda_of_additiveClosure T h₂)).2
  have : Projective (S.map (preadditiveCoyonedaObj T)).X₁ :=
    ((preadditiveCoyonedaObj T).obj S.X₁).projective_of_categoryTheory_projective
  have : Projective (S.map (preadditiveCoyonedaObj T)).X₂ :=
    ((preadditiveCoyonedaObj T).obj S.X₂).projective_of_categoryTheory_projective
  exact hHom.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- The Brenner--Butler counit-reflexive torsion class
`𝒯^ref_T = T^{⊥₁} ∩ Fix_ε((- ⊗_{End T} T) ⊣ Hom_A(T, -))` on `ModuleCat.{u} A`. -/
def tiltingReflexiveTorsion : ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ (∀ e : Ext.{u} T M 1, e = 0) ∧ IsIso ((tiltingAdjunction T).counit.app M)

/-- Membership characterization for `tiltingReflexiveTorsion T`. -/
@[grind =]
theorem tiltingReflexiveTorsion_iff {M : ModuleCat.{u} A} :
    tiltingReflexiveTorsion T M ↔
      (∀ e : Ext.{u} T M 1, e = 0) ∧ IsIso ((tiltingAdjunction T).counit.app M) := Iff.rfl

/-- Every module in `tiltingReflexiveTorsion T` is right `Ext¹`-orthogonal to `T`. -/
theorem tiltingReflexiveTorsion.ext_eq_zero {T M : ModuleCat.{u} A}
    (hM : tiltingReflexiveTorsion T M) (e : Ext.{u} T M 1) : e = 0 := hM.1 e

/-- Every module in `tiltingReflexiveTorsion T` has an isomorphism counit `ε_M`. -/
theorem tiltingReflexiveTorsion.isIso_counit {T M : ModuleCat.{u} A}
    (hM : tiltingReflexiveTorsion T M) : IsIso ((tiltingAdjunction T).counit.app M) := hM.2

/-- The Brenner--Butler unit-reflexive torsion-free class
`𝒴^ref_T = { N ∈ Fix_η((- ⊗_{End T} T) ⊣ Hom_A(T, -)) | N ⊗_{End T} T ∈ T^{⊥₁} }`. -/
def tiltingReflexiveTorsionFree : ObjectProperty (ModuleCat.{u} (End T)ᵐᵒᵖ) :=
  fun N ↦ IsIso ((tiltingAdjunction T).unit.app N) ∧
    ∀ e : Ext.{u} T ((tiltingTensorFunctor T).obj N) 1, e = 0

/-- Membership characterization for `tiltingReflexiveTorsionFree T`. -/
@[grind =]
theorem tiltingReflexiveTorsionFree_iff {N : ModuleCat.{u} (End T)ᵐᵒᵖ} :
    tiltingReflexiveTorsionFree T N ↔ IsIso ((tiltingAdjunction T).unit.app N) ∧
      ∀ e : Ext.{u} T ((tiltingTensorFunctor T).obj N) 1, e = 0 := Iff.rfl

/-- Every module in `tiltingReflexiveTorsionFree T` has an isomorphism unit `η_N`. -/
theorem tiltingReflexiveTorsionFree.isIso_unit {T : ModuleCat.{u} A}
    {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (hN : tiltingReflexiveTorsionFree T N) :
    IsIso ((tiltingAdjunction T).unit.app N) := hN.1

/-- For `N ∈ tiltingReflexiveTorsionFree T`, `N ⊗_{End T} T` is right `Ext¹`-orthogonal to `T`. -/
theorem tiltingReflexiveTorsionFree.ext_eq_zero {T : ModuleCat.{u} A}
    {N : ModuleCat.{u} (End T)ᵐᵒᵖ} (hN : tiltingReflexiveTorsionFree T N)
    (e : Ext.{u} T ((tiltingTensorFunctor T).obj N) 1) : e = 0 := hN.2 e

/-- `Hom_A(T, -)` maps `tiltingReflexiveTorsion T` into `tiltingReflexiveTorsionFree T`. -/
theorem tiltingReflexiveTorsionFree_coyoneda {M : ModuleCat.{u} A}
    (hM : tiltingReflexiveTorsion T M) :
    tiltingReflexiveTorsionFree T ((preadditiveCoyonedaObj T).obj M) :=
  have := hM.2
  ⟨isIso_tiltingAdjunction_unit_app_of_isIso_counit_app T hM.2, fun _ ↦
    (TauCeti.extAddEquivOfIso (Iso.refl T) (asIso ((tiltingAdjunction T).counit.app M)) 1)
      |>.map_eq_zero_iff.mp (hM.1 _)⟩

/-- `- ⊗_{End T} T` maps `tiltingReflexiveTorsionFree T` into `tiltingReflexiveTorsion T`. -/
theorem tiltingReflexiveTorsion_tiltingTensor {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (hN : tiltingReflexiveTorsionFree T N) :
    tiltingReflexiveTorsion T ((tiltingTensorFunctor T).obj N) :=
  ⟨hN.2, isIso_tiltingAdjunction_counit_app_of_isIso_unit_app T hN.1⟩

/-- The forward Brenner--Butler functor `Hom_A(T, -)` on `(tiltingReflexiveTorsion T)`. -/
@[expose]
def brennerButlerFunctor : (tiltingReflexiveTorsion T).FullSubcategory ⥤
    (tiltingReflexiveTorsionFree T).FullSubcategory :=
  (tiltingReflexiveTorsionFree T).lift ((tiltingReflexiveTorsion T).ι ⋙ preadditiveCoyonedaObj T)
    fun M ↦ tiltingReflexiveTorsionFree_coyoneda T M.property

/-- Object action of `brennerButlerFunctor T` on underlying modules. -/
@[simp]
theorem brennerButlerFunctor_obj_obj (M : (tiltingReflexiveTorsion T).FullSubcategory) :
    ((brennerButlerFunctor T).obj M).obj = (preadditiveCoyonedaObj T).obj M.obj := rfl

/-- Morphism action of `brennerButlerFunctor T` on underlying module homomorphisms. -/
@[simp]
theorem brennerButlerFunctor_map_hom
    {M₁ M₂ : (tiltingReflexiveTorsion T).FullSubcategory} (f : M₁ ⟶ M₂) :
    ((brennerButlerFunctor T).map f).hom = (preadditiveCoyonedaObj T).map f.hom := rfl

/-- The inverse Brenner--Butler functor `- ⊗_{End T} T` on `(tiltingReflexiveTorsionFree T)`. -/
@[expose]
def brennerButlerInverse : (tiltingReflexiveTorsionFree T).FullSubcategory ⥤
    (tiltingReflexiveTorsion T).FullSubcategory :=
  (tiltingReflexiveTorsion T).lift ((tiltingReflexiveTorsionFree T).ι ⋙ tiltingTensorFunctor T)
    fun N ↦ tiltingReflexiveTorsion_tiltingTensor T N.property

/-- Object action of `brennerButlerInverse T` on underlying modules. -/
@[simp]
theorem brennerButlerInverse_obj_obj (N : (tiltingReflexiveTorsionFree T).FullSubcategory) :
    ((brennerButlerInverse T).obj N).obj = (tiltingTensorFunctor T).obj N.obj := rfl

/-- Morphism action of `brennerButlerInverse T` on underlying module homomorphisms. -/
@[simp]
theorem brennerButlerInverse_map_hom
    {N₁ N₂ : (tiltingReflexiveTorsionFree T).FullSubcategory} (g : N₁ ⟶ N₂) :
    ((brennerButlerInverse T).map g).hom = (tiltingTensorFunctor T).map g.hom := rfl

/-- **Module Brenner--Butler Equivalence.** `Hom_A(T, -)` and `- ⊗_{End T} T` restrict to mutually
quasi-inverse equivalences `(tiltingReflexiveTorsion T).FullSubcategory ≌
(tiltingReflexiveTorsionFree T).FullSubcategory`. -/
noncomputable def brennerButlerReflexiveEquivalence :
    (tiltingReflexiveTorsion T).FullSubcategory ≌
      (tiltingReflexiveTorsionFree T).FullSubcategory :=
  (tiltingAdjunction T).subpropertyEquivalence
    (tiltingReflexiveTorsion T) (tiltingReflexiveTorsionFree T)
    (fun _ hM ↦ hM.2) (fun _ hN ↦ hN.1)
    (fun _ hM ↦ tiltingReflexiveTorsionFree_coyoneda T hM)
    (fun _ hN ↦ tiltingReflexiveTorsion_tiltingTensor T hN)

/-- The forward functor of `brennerButlerReflexiveEquivalence T` is `brennerButlerFunctor T`. -/
@[simp]
theorem brennerButlerReflexiveEquivalence_functor :
    (brennerButlerReflexiveEquivalence T).functor = brennerButlerFunctor T := (rfl)

/-- The inverse functor of `brennerButlerReflexiveEquivalence T` is `brennerButlerInverse T`. -/
@[simp]
theorem brennerButlerReflexiveEquivalence_inverse :
    (brennerButlerReflexiveEquivalence T).inverse = brennerButlerInverse T := (rfl)

/-- For any unit-reflexive right `End T`-module `N`, if `Hom_A(T, N ⊗_{End T} T) = 0`, then `N` is
a zero object. -/
theorem isZero_of_isIso_unit_of_forall_hom_tiltingTensor_eq_zero {N : ModuleCat.{u} (End T)ᵐᵒᵖ}
    (hN : IsIso ((tiltingAdjunction T).unit.app N))
    (h0 : ∀ f : T ⟶ (tiltingTensorFunctor T).obj N, f = 0) : IsZero N :=
  ((IsZero.iff_id_eq_zero _).mpr <| ModuleCat.hom_ext <| LinearMap.ext h0).of_iso
    (@asIso _ _ _ _ ((tiltingAdjunction T).unit.app N) hN)

end BrennerButler

section SharpnessAndWitnesses

/-- When `T = ModuleCat.of A A` is the free rank-`1` left `A`-module, the counit `ε_M` is an
isomorphism for **every** left `A`-module `M : ModuleCat.{u} A`. -/
theorem isIso_tiltingAdjunction_counit_app_of_regular {A : Type u} [Ring A] (M : ModuleCat.{u} A) :
    IsIso ((tiltingAdjunction (ModuleCat.of A A)).counit.app M) := by
  let T0 : ModuleCat.{u} A := ModuleCat.of A A
  let HM : ModuleCat.{u} (End T0)ᵐᵒᵖ := (preadditiveCoyonedaObj T0).obj M
  let smulHom (m : M) : HM := (ModuleCat.ofHom
    { toFun a := a • m
      map_add' a₁ a₂ := add_smul a₁ a₂ m
      map_smul' r a := mul_smul r a m } : T0 ⟶ M)
  let invHom : M ⟶ (tiltingTensorFunctor T0).obj HM := ModuleCat.ofHom
    ({ toFun m := tiltingTmul T0 (N := HM) (smulHom m) (1 : A)
       map_add' m₁ m₂ := by
         rw [show smulHom (m₁ + m₂) = smulHom m₁ + smulHom m₂ from
           ModuleCat.hom_ext <| LinearMap.ext fun a ↦ smul_add a m₁ m₂, add_tiltingTmul]
       map_smul' r m := by
         let b : End T0 := End.of (ModuleCat.ofHom (LinearMap.mulRight A r))
         have hm : smulHom (r • m) = op b • smulHom m :=
           ModuleCat.hom_ext <| LinearMap.ext fun a ↦ (mul_smul a r m).symm
         exact (congrArg (tiltingTmul T0 (N := HM) · (1 : A)) hm).trans <|
           (tiltingTmul_balance T0 (N := HM) b (smulHom m) (1 : A)).trans <|
           (congrArg (tiltingTmul T0 (smulHom m)) ((one_mul r).trans (mul_one r).symm)).trans <|
           (smul_tiltingTmul T0 (N := HM) r (smulHom m) (1 : A)).symm } :
      M →ₗ[A] TiltingTensor T0 HM)
  refine ⟨⟨invHom, ?_, ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    (tiltingAdjunction_counit_app_tmul T0 (smulHom m) (1 : A)).trans (one_smul A m)⟩⟩
  apply ModuleCat.hom_ext
  apply tiltingTensor_hom_ext
  intro (h : HM) (a : A)
  let h' : T0 ⟶ M := h
  let ba : End T0 := End.of (ModuleCat.ofHom (LinearMap.mulRight A a))
  have hsmul : smulHom (h'.hom a) = op ba • h := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change x • h'.hom a = h'.hom (x * a)
    rw [← h'.hom.map_smul]
    rfl
  exact (congrArg invHom.hom (tiltingAdjunction_counit_app_tmul T0 h a)).trans <|
    (congrArg (tiltingTmul T0 (N := HM) · (1 : A)) hsmul).trans <|
    (tiltingTmul_balance T0 (N := HM) ba h (1 : A)).trans <|
    congrArg (tiltingTmul T0 h) (one_mul a)

/-- For the regular rank-`1` free module `ModuleCat.of A A`, **every** left `A`-module `M` belongs
to `tiltingReflexiveTorsion (ModuleCat.of A A)`. -/
theorem tiltingReflexiveTorsion_regular {A : Type u} [Ring A] (M : ModuleCat.{u} A) :
    tiltingReflexiveTorsion (ModuleCat.of A A) M :=
  have : Module.Projective A (ModuleCat.of A A) := inferInstanceAs (Module.Projective A A)
  ⟨fun e ↦ e.eq_zero_of_projective, isIso_tiltingAdjunction_counit_app_of_regular M⟩

/-- Over `ℤ`, for the free rank-`1` tilting module `ModuleCat.of ℤ ℤ`, every `ℤ`-module
`M : ModuleCat.{0} ℤ` belongs to `tiltingReflexiveTorsion (ModuleCat.of ℤ ℤ)`. -/
theorem tiltingReflexiveTorsion_int (M : ModuleCat.{0} ℤ) :
    tiltingReflexiveTorsion (ModuleCat.of ℤ ℤ) M := tiltingReflexiveTorsion_regular M

/-- For `T = ModuleCat.of ℤ (ZMod 2)` and `M = ModuleCat.of ℤ ℤ`, the counit `ε_ℤ` is **not** an
isomorphism (whereas `ε_T` is an isomorphism by `isIso_tiltingAdjunction_counit_app_self`). -/
theorem not_isIso_tiltingAdjunction_counit_zmod_two_int :
    ¬ IsIso ((tiltingAdjunction (ModuleCat.of ℤ (ZMod 2))).counit.app (ModuleCat.of ℤ ℤ)) := by
  let T2 := ModuleCat.of ℤ (ZMod 2)
  let Z := ModuleCat.of ℤ ℤ
  intro hIso
  have hcounit0 : (tiltingAdjunction T2).counit.app Z = 0 :=
    ModuleCat.hom_ext <| tiltingTensor_hom_ext T2 fun h t ↦
      (tiltingAdjunction_counit_app_tmul T2 h t).trans
        congr(($(ModuleCat.hom_zmod_two_int_eq_zero h)).hom t)
  have hid : 𝟙 Z = 0 := (IsIso.inv_hom_id ((tiltingAdjunction T2).counit.app Z)).symm.trans <|
    (congrArg (inv ((tiltingAdjunction T2).counit.app Z) ≫ ·) hcounit0).trans comp_zero
  exact one_ne_zero congr(($hid).hom (1 : ℤ))

/-- Consequently, `ModuleCat.of ℤ ℤ` does **not** belong to
`tiltingReflexiveTorsion (ModuleCat.of ℤ (ZMod 2))`. -/
theorem not_tiltingReflexiveTorsion_zmod_two_int :
    ¬ tiltingReflexiveTorsion (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) :=
  fun h ↦ not_isIso_tiltingAdjunction_counit_zmod_two_int h.2

private def zmodTwoToFour : ZMod 2 →ₗ[ℤ] ZMod 4 := AddMonoidHom.toIntLinearMap
  { toFun x := if x = 0 then 0 else 2
    map_zero' := rfl
    map_add' x y := by fin_cases x <;> fin_cases y <;> decide }

private def zmodFourToTwo : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  AddMonoidHom.toIntLinearMap (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private theorem zmodTwoFourSeq_shortExact :
    (ShortComplex.mk (ModuleCat.ofHom zmodTwoToFour) (ModuleCat.ofHom zmodFourToTwo)
      (ModuleCat.hom_ext (by ext x; fin_cases x <;> decide))).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.moduleCat_exact_iff _ |>.mpr fun (x : ZMod 4) hx ↦ by
      change zmodFourToTwo x = 0 at hx
      fin_cases x
      · exact ⟨0, rfl⟩
      · exfalso
        revert hx
        decide
      · exact ⟨1, rfl⟩
      · exfalso
        revert hx
        decide)
    (ModuleCat.mono_iff_injective _ |>.mpr fun (x : ZMod 2) (y : ZMod 2) hxy ↦ by
      fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; revert hxy; decide))
    (ModuleCat.epi_iff_surjective _ |>.mpr fun (y : ZMod 2) ↦ by
      fin_cases y
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])

/-- Non-self-orthogonality witness: `Ext¹_ℤ(ZMod 2, ZMod 2) ≠ 0`, witnessed by the non-split
extension `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`. -/
theorem exists_ext_zmod_two_ne_zero :
    ∃ e : Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) 1, e ≠ 0 := by
  let S := ShortComplex.mk (ModuleCat.ofHom zmodTwoToFour) (ModuleCat.ofHom zmodFourToTwo)
    (ModuleCat.hom_ext (by ext x; fin_cases x <;> decide))
  have hS : S.ShortExact := zmodTwoFourSeq_shortExact
  refine ⟨hS.extClass, fun h0 ↦ ?_⟩
  have hzero : Ext.postcomp hS.extClass S.X₃ (zero_add 1) (Ext.mk₀ (𝟙 S.X₃)) = 0 := by
    change (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0
    rw [h0, Ext.comp_zero]
  obtain ⟨e₂, he₂⟩ := (TauCeti.exact_postcomp₃ hS S.X₃ 0 1 (zero_add 1) (Ext.mk₀ (𝟙 S.X₃))).mp hzero
  have hsec : Ext.addEquiv₀ e₂ ≫ S.g = 𝟙 S.X₃ := (Ext.mk₀_bijective S.X₃ S.X₃).injective <| by
    rwa [← TauCeti.ext_addEquiv₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
  let σ : ZMod 2 →ₗ[ℤ] ZMod 4 := (Ext.addEquiv₀ e₂).hom
  have h1 : zmodFourToTwo (σ 1) = 1 := congr(($hsec).hom (1 : ZMod 2))
  have h2 : σ 1 + σ 1 = 0 := by
    rw [← σ.map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have h0' : zmodFourToTwo (σ 1) = 0 := by
    generalize σ 1 = z at h2 ⊢
    fin_cases z <;> revert h2 <;> decide
  rw [h1] at h0'
  exact absurd h0' (by decide)

/-- Although `ε_{ZMod 2}` is an isomorphism for `T = ModuleCat.of ℤ (ZMod 2)`, `T` itself does not
belong to `tiltingReflexiveTorsion T` because `Ext¹_ℤ(ZMod 2, ZMod 2) ≠ 0`. -/
theorem not_tiltingReflexiveTorsion_zmod_two_self :
    ¬ tiltingReflexiveTorsion (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) :=
  fun ⟨hExt, _⟩ ↦ let ⟨e, he⟩ := exists_ext_zmod_two_ne_zero; he (hExt e)

private theorem exists_nontrivial_tiltingReflexiveTorsion :
    ∃ (T M : ModuleCat.{0} ℤ), Nontrivial T ∧ Nontrivial M ∧ tiltingReflexiveTorsion T M :=
  ⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, inferInstanceAs (Nontrivial ℤ),
    inferInstanceAs (Nontrivial ℤ), tiltingReflexiveTorsion_int _⟩

private theorem exists_nontrivial_not_tiltingReflexiveTorsion :
    ∃ (T M : ModuleCat.{0} ℤ), Nontrivial T ∧ Nontrivial M ∧ ¬ tiltingReflexiveTorsion T M :=
  ⟨ModuleCat.of ℤ (ZMod 2), ModuleCat.of ℤ ℤ, inferInstanceAs (Nontrivial (ZMod 2)),
    inferInstanceAs (Nontrivial ℤ), not_tiltingReflexiveTorsion_zmod_two_int⟩

private theorem exists_nontrivial_tiltingReflexiveTorsionFree :
    ∃ (T : ModuleCat.{0} ℤ) (N : ModuleCat.{0} (End T)ᵐᵒᵖ),
      Nontrivial T ∧ Nontrivial N ∧ tiltingReflexiveTorsionFree T N :=
  ⟨ModuleCat.of ℤ ℤ, ModuleCat.of _ (End (ModuleCat.of ℤ ℤ))ᵐᵒᵖ, inferInstanceAs (Nontrivial ℤ),
    ⟨op 0, op 1, fun h ↦ zero_ne_one congr((unop $h).asHom.hom (1 : ℤ))⟩,
    ⟨isIso_tiltingAdjunction_unit_app_regular _, fun e ↦ (tiltingReflexiveTorsion_int _).1 e⟩⟩

private theorem exists_nontrivial_not_tiltingReflexiveTorsionFree :
    ∃ (T : ModuleCat.{0} ℤ) (N : ModuleCat.{0} (End T)ᵐᵒᵖ),
      Nontrivial T ∧ Nontrivial N ∧ ¬ tiltingReflexiveTorsionFree T N := by
  let T2 := ModuleCat.of ℤ (ZMod 2)
  let N2 := ModuleCat.of (End T2)ᵐᵒᵖ (End T2)ᵐᵒᵖ
  refine ⟨T2, N2, inferInstanceAs (Nontrivial (ZMod 2)),
    ⟨op 0, op 1, fun h ↦ absurd congr((unop $h).asHom.hom (1 : ZMod 2)) (by decide)⟩, ?_⟩
  rintro ⟨-, hExt⟩
  obtain ⟨e, he⟩ := exists_ext_zmod_two_ne_zero
  exact he <| (TauCeti.extAddEquivOfIso (Iso.refl T2) (tiltingTensorRegularIso T2).symm 1)
    |>.map_eq_zero_iff.mp (hExt (TauCeti.extAddEquivOfIso (Iso.refl T2)
      (tiltingTensorRegularIso T2).symm 1 e))

end SharpnessAndWitnesses

end PaperLib.RepresentationTheory.Tilting
