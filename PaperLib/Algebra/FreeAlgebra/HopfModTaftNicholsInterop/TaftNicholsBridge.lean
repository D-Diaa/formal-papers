module

public import PaperLib.Algebra.HopfAlgebra.HopfModule
public import PaperLib.Algebra.HopfAlgebra.Nichols.Basic
public import PaperLib.Algebra.HopfAlgebra.Taft.Basic
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.HopfModuleCat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.HopfAlgebra.Antipode

/-! # Taft and Nichols Finite Hopf Module Realization Bridge
Interoperability bridge between `FreeAlgebra`, `TauCeti.FiniteHopfModuleCat`, right Hopf modules
(`PaperLib.Algebra.HopfAlgebra.HopfModule`), and `HopfAlgebra.TaftHopf` /
`HopfAlgebra.NicholsHopf` under standard Lean axioms (`\label{sec:tnh-bridge}`). -/

public section

open scoped Coalgebra Bialgebra TensorProduct
open CategoryTheory
open HopfAlgebra (TaftHopf NicholsHopf)
open Coalgebra (comul counit)
open TauCeti (FiniteHopfModuleCat Comodule)
open TauCeti.FiniteHopfModuleCat
  (toHopfModuleCat forgetToFiniteModule forgetToFiniteModuleCompIso forgetToModule)
open TauCeti.Comodule (coact fixedSubcomodule mem_fixedSubcomodule)

namespace Algebra.FiniteHopfTaftNicholsInterop

universe u

private lemma forgetToFiniteModule_finrank_eq {k : Type u} [Field k] {H : Type*} [Ring H]
    [Algebra k H] (M : FiniteHopfModuleCat k H) :
    Module.finrank k ((forgetToFiniteModule k H).obj M) = Module.finrank k M :=
  ((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv.finrank_eq

private def sqAntipodeAlgHom (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A] : A →ₐ[R] A :=
  { toFun := fun a ↦ HopfAlgebra.antipode R (HopfAlgebra.antipode R a), map_one' := by simp
    map_mul' := fun _ _ ↦ by simp [HopfAlgebra.antipode_mul_antidistrib]
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp
    commutes' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul]; simp }

private def conjByUnitAlgHom (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (g : Aˣ) :
    A →ₐ[R] A :=
  { toFun := fun a ↦ (↑g⁻¹ : A) * a * g, map_one' := by simp, map_zero' := by simp
    map_mul' := fun a b ↦ by simp [mul_assoc]
    map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
    commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one] }

private lemma bijective_of_antipode_sq_conj {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (g : Aˣ) (hsq : ∀ a : A, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = ↑g⁻¹ * a * g) :
    Function.Bijective (HopfAlgebra.antipode R : A → A) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ⟨HopfAlgebra.antipode R (g * a * ↑g⁻¹), by
    simp [hsq, mul_assoc]⟩⟩
  simpa [hsq, mul_assoc] using
    congrArg (fun x ↦ (g : A) * x * ↑g⁻¹) (congrArg (HopfAlgebra.antipode R) hab)

private noncomputable def regHomEquiv (k H : Type u) [Field k] [Ring H] [Algebra k H]
    [Module.Finite k H] (M : FiniteHopfModuleCat k H) :
    (FiniteHopfModuleCat.of (k := k) (H := H) H ⟶ M) ≃ₗ[k] M where
  toFun f := f.hom.hom (1 : H)
  invFun m := ObjectProperty.homMk <| ModuleCat.ofHom
    ({ toFun := (· • m), map_add' := (add_smul · · m), map_smul' := (mul_smul · · m) } :
      FiniteHopfModuleCat.of (k := k) (H := H) H →ₗ[H] M)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv f := FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
    change w • f.hom.hom (1 : H) = f.hom.hom w; rw [← f.hom.hom.map_smul, smul_eq_mul, mul_one]
  right_inv m := one_smul H m
section OpHelpers
variable {k H V : Type u} [Field k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
@[instance_reducible]
private noncomputable def opModInst (φ : H →ₐ[k] Module.End k V) : Module H V :=
  Module.compHom V φ.toRingHom

private lemma opIsScalarTower (φ : H →ₐ[k] Module.End k V) :
    @IsScalarTower k H V _ (opModInst φ).toSMul _ := by
  let : Module H V := opModInst φ; refine IsScalarTower.of_algebraMap_smul fun r v ↦ ?_
  change φ (algebraMap k H r) v = r • v; rw [AlgHom.commutes]; rfl

private noncomputable def opFiniteMod [Module.Finite k V] (φ : H →ₐ[k] Module.End k V) :
    FiniteHopfModuleCat k H :=
  let : Module H V := opModInst φ; let : IsScalarTower k H V := opIsScalarTower φ
  FiniteHopfModuleCat.of (k := k) (H := H) V

private noncomputable def opFiniteEquiv [Module.Finite k V] (φ : H →ₐ[k] Module.End k V) :
    opFiniteMod φ ≃ₗ[k] V :=
  let toV : opFiniteMod φ → V := fun w ↦ w
  have hs (a : H) (w : opFiniteMod φ) : toV (a • w) = φ a (toV w) := rfl
  { toFun := toV, invFun := fun v ↦ v, map_add' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_smul' := fun r w ↦ by
      rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul H r w, hs, AlgHom.commutes]; rfl }

private lemma opFiniteEquiv_smul [Module.Finite k V] (φ : H →ₐ[k] Module.End k V)
    (a : H) (w : opFiniteMod φ) : opFiniteEquiv φ (a • w) = φ a (opFiniteEquiv φ w) := rfl

private noncomputable def opFiniteHom {W : Type u} [AddCommGroup W] [Module k W]
    [Module.Finite k V] [Module.Finite k W] (φ₁ : H →ₐ[k] Module.End k V)
    (φ₂ : H →ₐ[k] Module.End k W) (f : V →ₗ[k] W) (hcomp : ∀ a, f ∘ₗ φ₁ a = φ₂ a ∘ₗ f) :
    opFiniteMod φ₁ ⟶ opFiniteMod φ₂ :=
  let L : (opFiniteMod φ₁ : Type u) →ₗ[H] (opFiniteMod φ₂ : Type u) :=
    { toFun := fun v ↦ (opFiniteEquiv φ₂).symm (f (opFiniteEquiv φ₁ v)),
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun a v ↦ (opFiniteEquiv φ₂).injective <| by
        simpa [opFiniteEquiv_smul] using LinearMap.congr_fun (hcomp a) (opFiniteEquiv φ₁ v) }
  ObjectProperty.homMk
    (ModuleCat.ofHom (X := (opFiniteMod φ₁ : Type u)) (Y := (opFiniteMod φ₂ : Type u)) L)
end OpHelpers

/-! ### 1. Free-algebra presentations and operator realizations -/

section Taft
variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : R} (hq : IsPrimitiveRoot q n)
/-- Canonical `R`-algebra surjection `FreeAlgebra R Bool →ₐ[R] TaftHopf R n q hq`. -/
noncomputable def taftFreeAlgebraHom : FreeAlgebra R Bool →ₐ[R] TaftHopf R n q hq :=
  FreeAlgebra.lift R (fun b : Bool ↦ if b then (TaftHopf.g : TaftHopf R n q hq) else TaftHopf.x)

/-- Unfolding formula for `taftFreeAlgebraHom`. -/
theorem taftFreeAlgebraHom_def : taftFreeAlgebraHom hq = FreeAlgebra.lift R
    (fun b : Bool ↦ if b then (TaftHopf.g : TaftHopf R n q hq) else TaftHopf.x) := by rfl

/-- Evaluation of `taftFreeAlgebraHom hq` on `FreeAlgebra.ι R b`. -/
@[simp] theorem taftFreeAlgebraHom_iota (b : Bool) : taftFreeAlgebraHom hq (FreeAlgebra.ι R b) =
    if b then (TaftHopf.g : TaftHopf R n q hq) else TaftHopf.x := by
  rw [taftFreeAlgebraHom_def, FreeAlgebra.lift_ι_apply]

/-- Surjectivity of `taftFreeAlgebraHom hq`. -/
theorem taftFreeAlgebraHom_surjective : Function.Surjective (taftFreeAlgebraHom hq) := fun a ↦
  ⟨∑ p : ZMod n × Fin n, a.coeff p •
      ((FreeAlgebra.ι R true) ^ p.1.val * (FreeAlgebra.ι R false) ^ p.2.val),
    by simp [TaftHopf.g_pow_mul_x_pow, TaftHopf.sum_coeff_smul_basisElem]⟩
end Taft
section Nichols
variable (R : Type u) [CommRing R] (m : ℕ)
/-- Canonical `R`-algebra surjection `FreeAlgebra R (Option (Fin m)) →ₐ[R] NicholsHopf R m`. -/
noncomputable def nicholsFreeAlgebraHom : FreeAlgebra R (Option (Fin m)) →ₐ[R] NicholsHopf R m :=
  FreeAlgebra.lift R (Option.elim · (NicholsHopf.g : NicholsHopf R m) NicholsHopf.x)

/-- Unfolding formula for `nicholsFreeAlgebraHom`. -/
theorem nicholsFreeAlgebraHom_def : nicholsFreeAlgebraHom R m = FreeAlgebra.lift R
    (Option.elim · (NicholsHopf.g : NicholsHopf R m) NicholsHopf.x) := by rfl

/-- `nicholsFreeAlgebraHom R m` sends `FreeAlgebra.ι R none` to `g`. -/
@[simp] theorem nicholsFreeAlgebraHom_iota_none :
    nicholsFreeAlgebraHom R m (FreeAlgebra.ι R none) = (NicholsHopf.g : NicholsHopf R m) := by
  rw [nicholsFreeAlgebraHom_def, FreeAlgebra.lift_ι_apply]; rfl

/-- `nicholsFreeAlgebraHom R m` sends `FreeAlgebra.ι R (some i)` to `x i`. -/
@[simp] theorem nicholsFreeAlgebraHom_iota_some (i : Fin m) :
    nicholsFreeAlgebraHom R m (FreeAlgebra.ι R (some i)) = (NicholsHopf.x i : NicholsHopf R m) := by
  rw [nicholsFreeAlgebraHom_def, FreeAlgebra.lift_ι_apply]; rfl

/-- Surjectivity of `nicholsFreeAlgebraHom R m`. -/
theorem nicholsFreeAlgebraHom_surjective :
    Function.Surjective (nicholsFreeAlgebraHom R m) := fun u ↦ by
  refine ⟨∑ p : Bool × Finset (Fin m), u.coeff p • ((if p.1 then FreeAlgebra.ι R none else 1) *
    ((p.2.sort (· ≤ ·)).map (fun i ↦ FreeAlgebra.ι R (some i))).prod), ?_⟩
  simp only [map_sum, map_smul, map_mul, map_list_prod, List.map_map]
  conv_rhs => rw [← NicholsHopf.basis_decomp u]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (u.coeff p • ·) ?_
  rw [NicholsHopf.basisElem_eq_mul_listProd]; cases p.1 <;> simp [Function.comp_def]
end Nichols
section TaftOperatorRealization
/-- Linear-operator presentation of a `TaftHopf k n q hq`-module on `V`. -/
structure TaftOperatorModule {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k}
    (hq : IsPrimitiveRoot q n) (V : Type u) [AddCommGroup V] [Module k V] where
  /-- Linear endomorphism representing `g`. -/ G : Module.End k V
  /-- Linear endomorphism representing `x`. -/ X : Module.End k V
  /-- Order relation `G ^ n = 1`. -/ g_pow_n : G ^ n = 1
  /-- Nilpotency relation `X ^ n = 0`. -/ x_pow_n : X ^ n = 0
  /-- Skew-commutation relation `X * G = q • (G * X)`. -/ x_mul_g : X * G = q • (G * X)
variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} {hq : IsPrimitiveRoot q n}
variable {V : Type u} [AddCommGroup V] [Module k V]
/-- `k`-algebra homomorphism `TaftHopf k n q hq →ₐ[k] Module.End k V` from `TaftOperatorModule`. -/
def taftOperatorAlgHom (M : TaftOperatorModule hq V) : TaftHopf k n q hq →ₐ[k] Module.End k V :=
  TaftHopf.liftAlgHom M.G M.X M.g_pow_n M.x_pow_n M.x_mul_g

/-- Unfolding formula for `taftOperatorAlgHom`. -/
theorem taftOperatorAlgHom_def (M : TaftOperatorModule hq V) :
    taftOperatorAlgHom M = TaftHopf.liftAlgHom M.G M.X M.g_pow_n M.x_pow_n M.x_mul_g := by rfl

/-- `taftOperatorAlgHom M` sends `g` to `M.G`. -/
@[simp] theorem taftOperatorAlgHom_g (M : TaftOperatorModule hq V) :
    taftOperatorAlgHom M TaftHopf.g = M.G := by rw [taftOperatorAlgHom_def, TaftHopf.liftAlgHom_g]

/-- `taftOperatorAlgHom M` sends `x` to `M.X`. -/
@[simp] theorem taftOperatorAlgHom_x (M : TaftOperatorModule hq V) :
    taftOperatorAlgHom M TaftHopf.x = M.X := by rw [taftOperatorAlgHom_def, TaftHopf.liftAlgHom_x]

/-- `taftOperatorAlgHom M` sends `basisElem i j` to `M.G ^ i.val * M.X ^ j.val`. -/
@[simp] theorem taftOperatorAlgHom_basisElem (M : TaftOperatorModule hq V) (i : ZMod n)
    (j : Fin n) : taftOperatorAlgHom M (TaftHopf.basisElem i j) = M.G ^ i.val * M.X ^ j.val := by
  rw [taftOperatorAlgHom_def, TaftHopf.liftAlgHom_basisElem]
section Finite
variable [Module.Finite k V]
/-- Realize a finite-dimensional `TaftOperatorModule` in `TauCeti.FiniteHopfModuleCat`. -/
noncomputable def taftFiniteHopfModuleOfOperators (M : TaftOperatorModule hq V) :
    FiniteHopfModuleCat k (TaftHopf k n q hq) := opFiniteMod (taftOperatorAlgHom M)

/-- Canonical `k`-linear equivalence `taftFiniteHopfModuleOfOperators M ≃ₗ[k] V`. -/
noncomputable def taftFiniteHopfModuleOfOperatorsEquiv (M : TaftOperatorModule hq V) :
    taftFiniteHopfModuleOfOperators M ≃ₗ[k] V := opFiniteEquiv (taftOperatorAlgHom M)

/-- Evaluation of `taftFiniteHopfModuleOfOperatorsEquiv M` on `a • w`. -/
@[simp] theorem taftFiniteHopfModuleOfOperatorsEquiv_smul (M : TaftOperatorModule hq V)
    (a : TaftHopf k n q hq) (w : taftFiniteHopfModuleOfOperators M) :
    taftFiniteHopfModuleOfOperatorsEquiv M (a • w) =
      taftOperatorAlgHom M a (taftFiniteHopfModuleOfOperatorsEquiv M w) := by rfl

/-- Action of `basisElem i j` on `taftFiniteHopfModuleOfOperators M`. -/
@[simp] theorem taftFiniteHopfModuleOfOperators_basisElem_smul (M : TaftOperatorModule hq V)
    (i : ZMod n) (j : Fin n) (v : V) : (TaftHopf.basisElem (hq := hq) i j : TaftHopf k n q hq) •
      (taftFiniteHopfModuleOfOperatorsEquiv M).symm v =
      (taftFiniteHopfModuleOfOperatorsEquiv M).symm ((M.G ^ i.val * M.X ^ j.val) v) :=
  (taftFiniteHopfModuleOfOperatorsEquiv M).injective <| by simp

/-- Action of `g` on `taftFiniteHopfModuleOfOperators M`. -/
@[simp] theorem taftFiniteHopfModuleOfOperators_g_smul (M : TaftOperatorModule hq V) (v : V) :
    (TaftHopf.g : TaftHopf k n q hq) • (taftFiniteHopfModuleOfOperatorsEquiv M).symm v =
      (taftFiniteHopfModuleOfOperatorsEquiv M).symm (M.G v) :=
  (taftFiniteHopfModuleOfOperatorsEquiv M).injective <| by simp

/-- Action of `x` on `taftFiniteHopfModuleOfOperators M`. -/
@[simp] theorem taftFiniteHopfModuleOfOperators_x_smul (M : TaftOperatorModule hq V) (v : V) :
    (TaftHopf.x : TaftHopf k n q hq) • (taftFiniteHopfModuleOfOperatorsEquiv M).symm v =
      (taftFiniteHopfModuleOfOperatorsEquiv M).symm (M.X v) :=
  (taftFiniteHopfModuleOfOperatorsEquiv M).injective <| by simp

/-- `taftFiniteHopfModuleOfOperators M` preserves `Module.finrank k V`. -/
theorem taftFiniteHopfModuleOfOperators_finrank (M : TaftOperatorModule hq V) :
    Module.finrank k (taftFiniteHopfModuleOfOperators M) = Module.finrank k V :=
  (taftFiniteHopfModuleOfOperatorsEquiv M).finrank_eq
end Finite
private lemma comp_pow_eq_pow_comp {W : Type u} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    {A : Module.End k V} {B : Module.End k W} (hAB : f ∘ₗ A = B ∘ₗ f) :
    ∀ m : ℕ, f ∘ₗ (A ^ m) = (B ^ m) ∘ₗ f
  | 0 => rfl
  | m + 1 => by simp only [pow_succ, Module.End.mul_eq_comp]; rw [← LinearMap.comp_assoc,
      comp_pow_eq_pow_comp f hAB m, LinearMap.comp_assoc, hAB, ← LinearMap.comp_assoc]

private lemma taftOperatorAlgHom_comp_eq {W : Type u} [AddCommGroup W] [Module k W]
    {M₁ : TaftOperatorModule hq V} {M₂ : TaftOperatorModule hq W} (f : V →ₗ[k] W)
    (hfG : f ∘ₗ M₁.G = M₂.G ∘ₗ f) (hfX : f ∘ₗ M₁.X = M₂.X ∘ₗ f) (a : TaftHopf k n q hq) :
    f ∘ₗ taftOperatorAlgHom M₁ a = taftOperatorAlgHom M₂ a ∘ₗ f := by
  suffices LinearMap.llcomp k V V W f ∘ₗ (taftOperatorAlgHom M₁).toLinearMap =
      (LinearMap.llcomp k V W W).flip f ∘ₗ (taftOperatorAlgHom M₂).toLinearMap from
    congrArg (· a) this
  refine TaftHopf.linearMap_ext fun i j ↦ ?_
  change f ∘ₗ taftOperatorAlgHom M₁ (TaftHopf.basisElem i j) =
    taftOperatorAlgHom M₂ (TaftHopf.basisElem i j) ∘ₗ f
  simp only [taftOperatorAlgHom_basisElem, Module.End.mul_eq_comp]; rw [← LinearMap.comp_assoc,
    comp_pow_eq_pow_comp f hfG i.val, LinearMap.comp_assoc, comp_pow_eq_pow_comp f hfX j.val,
    ← LinearMap.comp_assoc]
section Hom
variable {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k V] [Module.Finite k W]
  {M₁ : TaftOperatorModule hq V} {M₂ : TaftOperatorModule hq W} (f : V →ₗ[k] W)
  (hfG : f ∘ₗ M₁.G = M₂.G ∘ₗ f) (hfX : f ∘ₗ M₁.X = M₂.X ∘ₗ f)
/-- Intertwiner in `FiniteHopfModuleCat k (TaftHopf k n q hq)` from operator-equivariant `f`. -/
noncomputable def taftFiniteHopfModuleOfOperatorsHom :
    taftFiniteHopfModuleOfOperators M₁ ⟶ taftFiniteHopfModuleOfOperators M₂ :=
  opFiniteHom (taftOperatorAlgHom M₁)
    (taftOperatorAlgHom M₂) f (taftOperatorAlgHom_comp_eq f hfG hfX)

/-- Underlying linear evaluation of `taftFiniteHopfModuleOfOperatorsHom`. -/
@[simp] theorem taftFiniteHopfModuleOfOperatorsHom_apply (v : taftFiniteHopfModuleOfOperators M₁) :
    taftFiniteHopfModuleOfOperatorsEquiv M₂
        ((taftFiniteHopfModuleOfOperatorsHom f hfG hfX).hom.hom v) =
      f (taftFiniteHopfModuleOfOperatorsEquiv M₁ v) := by
  exact (taftFiniteHopfModuleOfOperatorsEquiv M₂).apply_symm_apply _
end Hom
end TaftOperatorRealization
section NicholsOperatorRealization
/-- Linear-operator presentation of a `NicholsHopf k m`-module on `V`. -/
structure NicholsOperatorModule (k : Type u) [Field k] (m : ℕ) (V : Type u)
    [AddCommGroup V] [Module k V] where
  /-- Linear involution representing `g`. -/ G : Module.End k V
  /-- Family of nilpotent operators representing `x i`. -/ X : Fin m → Module.End k V
  /-- Involution relation `G * G = 1`. -/ g_mul_g : G * G = 1
  /-- Square-zero relations `X i * X i = 0`. -/ x_mul_x : ∀ i, X i * X i = 0
  /-- Skew-commutation relations `X i * G = -(G * X i)`. -/ x_mul_g : ∀ i, X i * G = -(G * X i)
  /-- Anti-commutation relations `X i * X j = -(X j * X i)` (`i ≠ j`). -/
  x_mul_x_comm : ∀ i j, i ≠ j → X i * X j = -(X j * X i)
variable {k : Type u} [Field k] {m : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
/-- `k`-algebra homomorphism `NicholsHopf k m →ₐ[k] Module.End k V` from `NicholsOperatorModule`. -/
def nicholsOperatorAlgHom (M : NicholsOperatorModule k m V) :
    NicholsHopf k m →ₐ[k] Module.End k V :=
  NicholsHopf.liftAlgHom M.G M.X M.g_mul_g M.x_mul_x M.x_mul_g M.x_mul_x_comm

/-- Unfolding formula for `nicholsOperatorAlgHom`. -/
theorem nicholsOperatorAlgHom_def (M : NicholsOperatorModule k m V) : nicholsOperatorAlgHom M =
    NicholsHopf.liftAlgHom M.G M.X M.g_mul_g M.x_mul_x M.x_mul_g M.x_mul_x_comm := by rfl

/-- `nicholsOperatorAlgHom M` sends `g` to `M.G`. -/
@[simp] theorem nicholsOperatorAlgHom_g (M : NicholsOperatorModule k m V) :
    nicholsOperatorAlgHom M NicholsHopf.g = M.G := by
  rw [nicholsOperatorAlgHom_def, NicholsHopf.liftAlgHom_g]

/-- `nicholsOperatorAlgHom M` sends `x i` to `M.X i`. -/
@[simp] theorem nicholsOperatorAlgHom_x (M : NicholsOperatorModule k m V) (i : Fin m) :
    nicholsOperatorAlgHom M (NicholsHopf.x i) = M.X i := by
  rw [nicholsOperatorAlgHom_def, NicholsHopf.liftAlgHom_x]

/-- `nicholsOperatorAlgHom M` sends `gx i` to `M.G * M.X i`. -/
@[simp] theorem nicholsOperatorAlgHom_gx (M : NicholsOperatorModule k m V) (i : Fin m) :
    nicholsOperatorAlgHom M (NicholsHopf.gx i) = M.G * M.X i := by
  rw [nicholsOperatorAlgHom_def, NicholsHopf.liftAlgHom_gx]

/-- `nicholsOperatorAlgHom M` sends `basisElem b S` to `NicholsHopf.liftElem M.G M.X b S`. -/
@[simp] theorem nicholsOperatorAlgHom_basisElem (M : NicholsOperatorModule k m V) (b : Bool)
    (S : Finset (Fin m)) : nicholsOperatorAlgHom M (NicholsHopf.basisElem b S) =
      NicholsHopf.liftElem M.G M.X b S := by
  rw [nicholsOperatorAlgHom_def, NicholsHopf.liftAlgHom_basisElem]
section Finite
variable [Module.Finite k V]
/-- Realize a finite-dimensional `NicholsOperatorModule` in `TauCeti.FiniteHopfModuleCat`. -/
noncomputable def nicholsFiniteHopfModuleOfOperators (M : NicholsOperatorModule k m V) :
    FiniteHopfModuleCat k (NicholsHopf k m) := opFiniteMod (nicholsOperatorAlgHom M)

/-- Canonical `k`-linear equivalence `nicholsFiniteHopfModuleOfOperators M ≃ₗ[k] V`. -/
noncomputable def nicholsFiniteHopfModuleOfOperatorsEquiv (M : NicholsOperatorModule k m V) :
    nicholsFiniteHopfModuleOfOperators M ≃ₗ[k] V := opFiniteEquiv (nicholsOperatorAlgHom M)

/-- Evaluation of `nicholsFiniteHopfModuleOfOperatorsEquiv M` on `u • w`. -/
@[simp] theorem nicholsFiniteHopfModuleOfOperatorsEquiv_smul (M : NicholsOperatorModule k m V)
    (u : NicholsHopf k m) (w : nicholsFiniteHopfModuleOfOperators M) :
    nicholsFiniteHopfModuleOfOperatorsEquiv M (u • w) =
      nicholsOperatorAlgHom M u (nicholsFiniteHopfModuleOfOperatorsEquiv M w) := by rfl

/-- Action of `basisElem b S` on `nicholsFiniteHopfModuleOfOperators M`. -/
@[simp] theorem nicholsFiniteHopfModuleOfOperators_basisElem_smul
    (M : NicholsOperatorModule k m V) (b : Bool) (S : Finset (Fin m)) (v : V) :
    (NicholsHopf.basisElem b S : NicholsHopf k m) •
        (nicholsFiniteHopfModuleOfOperatorsEquiv M).symm v =
      (nicholsFiniteHopfModuleOfOperatorsEquiv M).symm (NicholsHopf.liftElem M.G M.X b S v) :=
  (nicholsFiniteHopfModuleOfOperatorsEquiv M).injective <| by simp

/-- Action of `g` on `nicholsFiniteHopfModuleOfOperators M`. -/
@[simp] theorem nicholsFiniteHopfModuleOfOperators_g_smul (M : NicholsOperatorModule k m V)
    (v : V) : (NicholsHopf.g : NicholsHopf k m) • (nicholsFiniteHopfModuleOfOperatorsEquiv M).symm
      v = (nicholsFiniteHopfModuleOfOperatorsEquiv M).symm (M.G v) :=
  (nicholsFiniteHopfModuleOfOperatorsEquiv M).injective <| by simp

/-- Action of `x i` on `nicholsFiniteHopfModuleOfOperators M`. -/
@[simp] theorem nicholsFiniteHopfModuleOfOperators_x_smul (M : NicholsOperatorModule k m V)
    (i : Fin m) (v : V) : (NicholsHopf.x i : NicholsHopf k m) •
      (nicholsFiniteHopfModuleOfOperatorsEquiv M).symm v =
        (nicholsFiniteHopfModuleOfOperatorsEquiv M).symm (M.X i v) :=
  (nicholsFiniteHopfModuleOfOperatorsEquiv M).injective <| by simp

/-- `nicholsFiniteHopfModuleOfOperators M` preserves `Module.finrank k V`. -/
theorem nicholsFiniteHopfModuleOfOperators_finrank (M : NicholsOperatorModule k m V) :
    Module.finrank k (nicholsFiniteHopfModuleOfOperators M) = Module.finrank k V :=
  (nicholsFiniteHopfModuleOfOperatorsEquiv M).finrank_eq
end Finite
private lemma comp_listProd_eq_listProd_comp {W : Type u} [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) {X₁ : Fin m → Module.End k V} {X₂ : Fin m → Module.End k W}
    (hfX : ∀ i, f ∘ₗ X₁ i = X₂ i ∘ₗ f) :
    ∀ L : List (Fin m), f ∘ₗ (L.map X₁).prod = (L.map X₂).prod ∘ₗ f
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp]; rw [
      ← LinearMap.comp_assoc, hfX a, LinearMap.comp_assoc, comp_listProd_eq_listProd_comp f hfX l,
      ← LinearMap.comp_assoc]

private lemma nicholsOperatorAlgHom_comp_eq {W : Type u} [AddCommGroup W] [Module k W]
    {M₁ : NicholsOperatorModule k m V} {M₂ : NicholsOperatorModule k m W} (f : V →ₗ[k] W)
    (hfG : f ∘ₗ M₁.G = M₂.G ∘ₗ f) (hfX : ∀ i, f ∘ₗ M₁.X i = M₂.X i ∘ₗ f) (u : NicholsHopf k m) :
    f ∘ₗ nicholsOperatorAlgHom M₁ u = nicholsOperatorAlgHom M₂ u ∘ₗ f := by
  suffices LinearMap.llcomp k V V W f ∘ₗ (nicholsOperatorAlgHom M₁).toLinearMap =
      (LinearMap.llcomp k V W W).flip f ∘ₗ (nicholsOperatorAlgHom M₂).toLinearMap from
    congrArg (· u) this
  refine NicholsHopf.linearMap_ext fun b S ↦ ?_
  change f ∘ₗ nicholsOperatorAlgHom M₁ (NicholsHopf.basisElem b S) =
    nicholsOperatorAlgHom M₂ (NicholsHopf.basisElem b S) ∘ₗ f
  simp only [nicholsOperatorAlgHom_basisElem, NicholsHopf.liftElem_def, Module.End.mul_eq_comp]
  rw [← LinearMap.comp_assoc, show f ∘ₗ (if b then M₁.G else 1) = (if b then M₂.G else 1) ∘ₗ f
      from by cases b <;> [rfl; exact hfG], LinearMap.comp_assoc,
    comp_listProd_eq_listProd_comp f hfX, ← LinearMap.comp_assoc]
section Hom
variable {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k V] [Module.Finite k W]
  {M₁ : NicholsOperatorModule k m V} {M₂ : NicholsOperatorModule k m W} (f : V →ₗ[k] W)
  (hfG : f ∘ₗ M₁.G = M₂.G ∘ₗ f) (hfX : ∀ i, f ∘ₗ M₁.X i = M₂.X i ∘ₗ f)
/-- Intertwiner in `FiniteHopfModuleCat k (NicholsHopf k m)` from operator-equivariant `f`. -/
noncomputable def nicholsFiniteHopfModuleOfOperatorsHom :
    nicholsFiniteHopfModuleOfOperators M₁ ⟶ nicholsFiniteHopfModuleOfOperators M₂ :=
  opFiniteHom (nicholsOperatorAlgHom M₁) (nicholsOperatorAlgHom M₂) f
    (nicholsOperatorAlgHom_comp_eq f hfG hfX)

/-- Underlying linear evaluation of `nicholsFiniteHopfModuleOfOperatorsHom`. -/
@[simp] theorem nicholsFiniteHopfModuleOfOperatorsHom_apply
    (v : nicholsFiniteHopfModuleOfOperators M₁) : nicholsFiniteHopfModuleOfOperatorsEquiv M₂
      ((nicholsFiniteHopfModuleOfOperatorsHom f hfG hfX).hom.hom v) =
    f (nicholsFiniteHopfModuleOfOperatorsEquiv M₁ v) := by
  exact (nicholsFiniteHopfModuleOfOperatorsEquiv M₂).apply_symm_apply _
end Hom
end NicholsOperatorRealization

/-! ### 2. Taft regular/character finite Hopf modules, antipode, and coinvariant splitting -/

section TaftModules
variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} (hq : IsPrimitiveRoot q n)
/-- Free rank-one left `TaftHopf k n q hq`-module bundled in `TauCeti.FiniteHopfModuleCat`. -/
noncomputable def taftRegularFiniteHopfModule : FiniteHopfModuleCat k (TaftHopf k n q hq) :=
  FiniteHopfModuleCat.of (k := k) (H := TaftHopf k n q hq) (TaftHopf k n q hq)

/-- Canonical `TaftHopf`-linear equivalence `taftRegularFiniteHopfModule hq ≃ₗ TaftHopf`. -/
noncomputable def taftRegularEquiv :
    taftRegularFiniteHopfModule hq ≃ₗ[TaftHopf k n q hq] TaftHopf k n q hq := LinearEquiv.refl _ _

/-- Underlying `k`-linear equivalence `taftRegularFiniteHopfModule hq ≃ₗ[k] TaftHopf`. -/
noncomputable def taftRegularLinearEquiv : taftRegularFiniteHopfModule hq ≃ₗ[k] TaftHopf k n q hq :=
  (taftRegularEquiv hq).restrictScalars k

/-- Evaluation of `taftRegularLinearEquiv hq`. -/
@[simp] theorem taftRegularLinearEquiv_apply (w : taftRegularFiniteHopfModule hq) :
    taftRegularLinearEquiv hq w = taftRegularEquiv hq w := by rfl

/-- Canonical basis element `g^i x^j` inside `taftRegularFiniteHopfModule hq`. -/
noncomputable def taftRegularBasisElem (i : ZMod n) (j : Fin n) : taftRegularFiniteHopfModule hq :=
  (taftRegularEquiv hq).symm (TaftHopf.basisElem i j)

/-- Unfolding formula for `taftRegularBasisElem`. -/
theorem taftRegularBasisElem_def (i : ZMod n) (j : Fin n) :
    taftRegularBasisElem hq i j = (taftRegularEquiv hq).symm (TaftHopf.basisElem i j) := by rfl

/-- `taftRegularEquiv hq` maps `taftRegularBasisElem hq i j` to `TaftHopf.basisElem i j`. -/
@[simp] theorem taftRegularEquiv_basisElem (i : ZMod n) (j : Fin n) :
    taftRegularEquiv hq (taftRegularBasisElem hq i j) = TaftHopf.basisElem i j := by
  rw [taftRegularBasisElem_def, LinearEquiv.apply_symm_apply]

/-- `taftRegularFiniteHopfModule hq` satisfies `TauCeti.HopfModuleCat.isFinite`. -/
theorem taftRegularFiniteHopfModule_isFinite : TauCeti.HopfModuleCat.isFinite k (TaftHopf k n q hq)
    ((toHopfModuleCat k (TaftHopf k n q hq)).obj (taftRegularFiniteHopfModule hq)) :=
  (taftRegularFiniteHopfModule hq).property

/-- Underlying `HopfModuleCat` object of `taftRegularFiniteHopfModule hq`. -/
theorem taftRegularFiniteHopfModule_toHopfModuleCat_obj :
    (toHopfModuleCat k (TaftHopf k n q hq)).obj (taftRegularFiniteHopfModule hq) =
      TauCeti.HopfModuleCat.of (k := k) (H := TaftHopf k n q hq) (TaftHopf k n q hq) := by rfl

/-- The `k`-dimension of `taftRegularFiniteHopfModule hq` equals `n ^ 2`. -/
theorem taftRegularFiniteHopfModule_finrank : Module.finrank k (taftRegularFiniteHopfModule hq) =
    n ^ 2 := by rw [(taftRegularLinearEquiv hq).finrank_eq, TaftHopf.finrank_eq]

/-- `forgetToFiniteModule` applied to `taftRegularFiniteHopfModule hq` has `finrank` `n ^ 2`. -/
theorem taftRegularFiniteHopfModule_forgetToFiniteModule_finrank : Module.finrank k
    ((forgetToFiniteModule k (TaftHopf k n q hq)).obj (taftRegularFiniteHopfModule hq)) = n ^ 2 :=
  by rw [forgetToFiniteModule_finrank_eq, taftRegularFiniteHopfModule_finrank]

/-- Action of `TaftHopf.basisElem i₁ j₁` on `taftRegularBasisElem hq i₂ j₂`. -/
@[simp] theorem taftRegular_basisElem_smul (i₁ i₂ : ZMod n) (j₁ j₂ : Fin n) :
    (TaftHopf.basisElem (hq := hq) i₁ j₁ : TaftHopf k n q hq) • taftRegularBasisElem hq i₂ j₂ =
      if h : j₁.val + j₂.val < n then
        q ^ (j₁.val * i₂.val) • taftRegularBasisElem hq (i₁ + i₂) ⟨j₁.val + j₂.val, h⟩
      else 0 := by
  apply (taftRegularEquiv hq).injective; rw [map_smul, taftRegularEquiv_basisElem, smul_eq_mul,
    TaftHopf.basisElem_mul_basisElem]; split_ifs with h
  · rw [← taftRegularLinearEquiv_apply hq, map_smul]; simp
  · simp

/-- Action of `g` on `taftRegularBasisElem hq i j`. -/
@[simp] theorem taftRegular_g_smul (i : ZMod n) (j : Fin n) : (TaftHopf.g : TaftHopf k n q hq) •
    taftRegularBasisElem hq i j = taftRegularBasisElem hq (i + 1) j := by
  rw [TaftHopf.g_def, taftRegular_basisElem_smul, dite_eq_left (by simp [j.isLt])]; simp [add_comm]

/-- Action of `x` on `taftRegularBasisElem hq i j`. -/
@[simp] theorem taftRegular_x_smul (i : ZMod n) (j : Fin n) : (TaftHopf.x : TaftHopf k n q hq) •
    taftRegularBasisElem hq i j =
      if h : j.val + 1 < n then q ^ i.val • taftRegularBasisElem hq i ⟨j.val + 1, h⟩ else 0 := by
  by_cases h1n : 1 < n
  · rw [TaftHopf.x_eq_basisElem h1n, taftRegular_basisElem_smul]; simp [Nat.add_comm 1 j.val]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1; rw [TaftHopf.x_def, dite_eq_right (by omega), zero_smul, dite_eq_right (by omega)]

/-- Universal property `(taftRegularFiniteHopfModule hq ⟶ M) ≃ₗ[k] M`. -/
noncomputable def taftRegularHomEquiv {M : FiniteHopfModuleCat k (TaftHopf k n q hq)} :
    (taftRegularFiniteHopfModule hq ⟶ M) ≃ₗ[k] M := regHomEquiv k (TaftHopf k n q hq) M

/-- Forward evaluation of `taftRegularHomEquiv`. -/
@[simp] theorem taftRegularHomEquiv_apply {M : FiniteHopfModuleCat k (TaftHopf k n q hq)}
    (f : taftRegularFiniteHopfModule hq ⟶ M) : taftRegularHomEquiv hq f =
      f.hom.hom (taftRegularBasisElem hq 0 ⟨0, NeZero.pos n⟩) := by
  rw [taftRegularBasisElem_def,
    taftRegularEquiv]; exact congrArg f.hom.hom TaftHopf.one_eq_basisElem

/-- Evaluation of `(taftRegularHomEquiv hq).symm m` on `taftRegularBasisElem hq i j`. -/
@[simp] theorem taftRegularHomEquiv_symm_apply_basisElem
    {M : FiniteHopfModuleCat k (TaftHopf k n q hq)} (m : M) (i : ZMod n) (j : Fin n) :
    ((taftRegularHomEquiv hq).symm m).hom.hom (taftRegularBasisElem hq i j) =
      (TaftHopf.basisElem (hq := hq) i j : TaftHopf k n q hq) • m := by
  rw [taftRegularBasisElem_def, taftRegularEquiv]; rfl

include hq in omit [NeZero n] in
private lemma q_pow_val_pow_n (r : ZMod n) : (q ^ r.val) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]

/-- Operator module on `k` realizing the 1-dimensional character `g ↦ q^r.val, x ↦ 0`. -/
noncomputable def taftCharOperatorModule (r : ZMod n) : TaftOperatorModule hq k where
  G := q ^ r.val • (1 : Module.End k k); X := 0
  g_pow_n := by rw [smul_pow, one_pow, q_pow_val_pow_n hq r, one_smul]
  x_pow_n := zero_pow (NeZero.ne n); x_mul_g := by simp

/-- 1-dimensional cyclic character finite Hopf module over `TaftHopf k n q hq`. -/
noncomputable def taftCharFiniteHopfModule (r : ZMod n) : FiniteHopfModuleCat k (TaftHopf k n q hq)
    := taftFiniteHopfModuleOfOperators (taftCharOperatorModule hq r)

/-- Canonical `k`-linear equivalence `taftCharFiniteHopfModule hq r ≃ₗ[k] k`. -/
noncomputable def taftCharEquiv (r : ZMod n) : taftCharFiniteHopfModule hq r ≃ₗ[k] k :=
  taftFiniteHopfModuleOfOperatorsEquiv (taftCharOperatorModule hq r)

/-- The finite dimension of `taftCharFiniteHopfModule hq r` equals `1`. -/
theorem taftCharFiniteHopfModule_finrank (r : ZMod n) :
    Module.finrank k (taftCharFiniteHopfModule hq r) = 1 := by
  rw [taftCharFiniteHopfModule, taftFiniteHopfModuleOfOperators_finrank, Module.finrank_self]

/-- Action of `g` on `taftCharFiniteHopfModule hq r`. -/
@[simp] theorem taftChar_g_smul (r : ZMod n) (v : taftCharFiniteHopfModule hq r) :
    (TaftHopf.g : TaftHopf k n q hq) • v = q ^ r.val • v := (taftCharEquiv hq r).injective <| by
  change taftOperatorAlgHom (taftCharOperatorModule hq r) TaftHopf.g (taftCharEquiv hq r v) = _
  simp [taftCharOperatorModule]

/-- Action of `x` on `taftCharFiniteHopfModule hq r`. -/
@[simp] theorem taftChar_x_smul (r : ZMod n) (v : taftCharFiniteHopfModule hq r) :
    (TaftHopf.x : TaftHopf k n q hq) • v = 0 := (taftCharEquiv hq r).injective <| by
  change taftOperatorAlgHom (taftCharOperatorModule hq r) TaftHopf.x (taftCharEquiv hq r v) = _
  simp [taftCharOperatorModule]

/-- Action of `TaftHopf.basisElem i j` on `taftCharFiniteHopfModule hq r`. -/
@[simp] theorem taftChar_basisElem_smul (r : ZMod n) (i : ZMod n) (j : Fin n)
    (v : taftCharFiniteHopfModule hq r) : (TaftHopf.basisElem (hq := hq) i j : TaftHopf k n q hq) •
      v = if j.val = 0 then q ^ (i.val * r.val) • v else 0 := by
  rw [← TaftHopf.g_pow_mul_x_pow i j, mul_smul]; by_cases hj : j.val = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hj, pow_zero, one_smul]
    induction i.val with | zero => simp | succ m ih =>
      rw [pow_succ', mul_smul, taftChar_g_smul, ih, smul_smul, ← pow_add]; congr 2; ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, hm, pow_succ', mul_smul, taftChar_x_smul]; simp

/-- Distinct residues `r₁ ≠ r₂` in `ZMod n` yield non-isomorphic cyclic character modules. -/
theorem taftCharFiniteHopfModule_nonIso_of_ne {r₁ r₂ : ZMod n} (hne : r₁ ≠ r₂) :
    IsEmpty (taftCharFiniteHopfModule hq r₁ ≅ taftCharFiniteHopfModule hq r₂) := by
  refine ⟨fun e ↦ hne ?_⟩
  let v₁ : taftCharFiniteHopfModule hq r₁ := (taftCharEquiv hq r₁).symm 1
  have hw : e.hom.hom.hom v₁ ≠ 0 := fun h ↦ one_ne_zero (α := k) <| by
    have h1 := congrArg (taftCharEquiv hq r₁)
      (show (e.hom ≫ e.inv).hom.hom v₁ = e.inv.hom.hom 0 from congrArg e.inv.hom.hom h)
    simp [v₁] at h1
  have hact : (TaftHopf.g : TaftHopf k n q hq) • e.hom.hom.hom v₁ =
      q ^ r₁.val • e.hom.hom.hom v₁ := by rw [← e.hom.hom.hom.map_smul, taftChar_g_smul,
    ← algebraMap_smul (TaftHopf k n q hq), e.hom.hom.hom.map_smul, algebraMap_smul]
  rw [taftChar_g_smul] at hact
  have hc := congrArg (taftCharEquiv hq r₂) hact; simp only [map_smul, smul_eq_mul] at hc
  exact ZMod.val_injective n (hq.pow_inj (ZMod.val_lt r₁) (ZMod.val_lt r₂)
    (mul_right_cancel₀ (fun h0 ↦ hw ((taftCharEquiv hq r₂).map_eq_zero_iff.mp h0)) hc.symm))
end TaftModules
section TaftAntipode
variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {q : R}
  (hq : IsPrimitiveRoot q n)
/-- Explicit inner-automorphism formula $S^2(a) = g^{-1} a g$ for the antipode of `TaftHopf`. -/
theorem taftHopf_antipode_sq_eq_conj (a : TaftHopf R n q hq) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R a) =
      (↑(TaftHopf.gUnit (hq := hq))⁻¹ : TaftHopf R n q hq) * a *
        (TaftHopf.gUnit (hq := hq) : TaftHopf R n q hq) := by
  suffices sqAntipodeAlgHom R (TaftHopf R n q hq) =
      conjByUnitAlgHom R (TaftHopf R n q hq) (TaftHopf.gUnit (hq := hq)) from congrArg (· a) this
  have hS2 (v) : sqAntipodeAlgHom R (TaftHopf R n q hq) v =
      HopfAlgebra.antipode R (HopfAlgebra.antipode R v) := rfl
  have hCg (v) : conjByUnitAlgHom R (TaftHopf R n q hq) (TaftHopf.gUnit (hq := hq)) v =
      (↑(TaftHopf.gUnit (hq := hq))⁻¹ : TaftHopf R n q hq) * v *
        (TaftHopf.gUnit (hq := hq) : TaftHopf R n q hq) := rfl
  refine TaftHopf.algHom_ext (by rw [hS2, hCg, TaftHopf.antipode_sq_g, ← TaftHopf.val_gUnit
    (hq := hq), ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]) ?_
  rw [hS2, hCg, TaftHopf.antipode_sq_x, TaftHopf.val_gUnit, mul_assoc, TaftHopf.x_mul_g,
    mul_smul_comm, ← mul_assoc, ← TaftHopf.val_gUnit (hq := hq), ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

/-- The antipode of `TaftHopf R n q hq` is bijective over any integral domain `R`. -/
theorem taftHopf_antipode_bijective :
    Function.Bijective (HopfAlgebra.antipode R : TaftHopf R n q hq → TaftHopf R n q hq) :=
  bijective_of_antipode_sq_conj (TaftHopf.gUnit (hq := hq)) (taftHopf_antipode_sq_eq_conj hq)
end TaftAntipode
section TaftHopfModuleSplitting
/-- Right `TaftHopf`-Hopf module compatibility predicate. -/
abbrev IsTaftRightHopfModule {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k}
    (_hq : IsPrimitiveRoot q n) (M : Type u) [AddCommMonoid M] [Module k M]
    [Module (TaftHopf k n q _hq)ᵐᵒᵖ M] [IsScalarTower k (TaftHopf k n q _hq)ᵐᵒᵖ M]
    [Comodule k (TaftHopf k n q _hq) M] : Prop :=
  Bialgebra.IsRightHopfModule k (TaftHopf k n q _hq) M
section CoinvariantComplement
variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommGroup M] [Module R M] [Module Hᵐᵒᵖ M] [IsScalarTower R Hᵐᵒᵖ M] [Comodule R H M]
  [Bialgebra.IsRightHopfModule R H M]
/-- The range of `HopfAlgebra.coinvariantProj R H M` equals `fixedSubcomodule R H M`. -/
theorem coinvariantProj_range_eq :
    LinearMap.range (HopfAlgebra.coinvariantProj R H M) =
      (fixedSubcomodule R H M).toSubmodule := by
  ext m; refine ⟨?_, fun hm ↦ ⟨m, HopfAlgebra.coinvariantProj_of_mem_fixedSubcomodule hm⟩⟩
  rintro ⟨y, rfl⟩; exact HopfAlgebra.coinvariantProj_mem_fixedSubcomodule y

/-- Direct-sum splitting `M = M^{co H} ⊕ ker(P_M)` for any right Hopf module. -/
theorem coinvariantProj_isCompl :
    IsCompl (fixedSubcomodule R H M).toSubmodule
      (LinearMap.ker (HopfAlgebra.coinvariantProj R H M)) := by
  rw [← coinvariantProj_range_eq (R := R) (H := H) (M := M)]
  refine ⟨disjoint_iff_inf_le.2 ?_, codisjoint_iff_le_sup.2 ?_⟩
  · rintro m ⟨⟨y, rfl⟩, hm⟩; rw [SetLike.mem_coe, LinearMap.mem_ker] at hm
    have hself := LinearMap.congr_fun
      (HopfAlgebra.coinvariantProj_comp_self (R := R) (H := H) (M := M)) y
    rw [LinearMap.comp_apply, hm] at hself; exact hself.symm
  · intro m _; rw [← add_sub_cancel (HopfAlgebra.coinvariantProj R H M m) m]
    exact Submodule.add_mem_sup ⟨m, rfl⟩ (by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply (HopfAlgebra.coinvariantProj R H M),
        HopfAlgebra.coinvariantProj_comp_self, sub_self])
end CoinvariantComplement
attribute [local instance] TauCeti.Comodule.cofree Bialgebra.cofreeRightModule
  Bialgebra.cofreeRightIsScalarTower in
/-- **Taft Finite Hopf Module Coinvariant Splitting Theorem**. -/
theorem taftHopf_finiteHopfModule_coinvariantSplit
    {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} (hq : IsPrimitiveRoot q n)
    (M : FiniteHopfModuleCat k (TaftHopf k n q hq)ᵐᵒᵖ) [Comodule k (TaftHopf k n q hq) M]
    [Bialgebra.IsRightHopfModule k (TaftHopf k n q hq) M] :
    IsCompl (fixedSubcomodule k (TaftHopf k n q hq) M).toSubmodule
        (LinearMap.ker (HopfAlgebra.coinvariantProj k (TaftHopf k n q hq) M)) ∧
      Module.finrank k ((forgetToFiniteModule k (TaftHopf k n q hq)ᵐᵒᵖ).obj M) =
        Module.finrank k (fixedSubcomodule k (TaftHopf k n q hq) M) * n ^ 2 ∧
      Nonempty (fixedSubcomodule k (TaftHopf k n q hq) M ⊗[k] TaftHopf k n q hq ≃ₗ[(TaftHopf k n q
        hq)ᵐᵒᵖ] M) := by
  let e := HopfAlgebra.fundamentalHopfModuleEquiv k (TaftHopf k n q hq) M
  let eOp : fixedSubcomodule k (TaftHopf k n q hq) M ⊗[k] TaftHopf k n q hq ≃ₗ[(TaftHopf k n q
      hq)ᵐᵒᵖ] M :=
    { e.toLinearEquiv with
      map_smul' := fun c z ↦ by
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective c
        exact e.map_op_smul b z }
  refine ⟨coinvariantProj_isCompl (R := k) (H := TaftHopf k n q hq) (M := M), ?_, ⟨eOp⟩⟩
  have he := e.toLinearEquiv.finrank_eq
  rw [forgetToFiniteModule_finrank_eq, ← he, Module.finrank_tensorProduct, TaftHopf.finrank_eq]
section SelfTaftSpecialization
section SelfTaftRing
variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {q : R}
  (hq : IsPrimitiveRoot q n)
/-- `TaftHopf R n q hq` satisfies `Bialgebra.IsRightHopfModule` over itself. -/
theorem taftHopf_self_isRightHopfCompat :
    Bialgebra.IsRightHopfModule R (TaftHopf R n q hq) (TaftHopf R n q hq) :=
  inferInstance

/-- On `TaftHopf R n q hq` over itself, `HopfAlgebra.coinvariantProj` equals
`algebraMap ∘ counit`. -/
theorem taftHopf_self_coinvariantProj_eq (a : TaftHopf R n q hq) :
    HopfAlgebra.coinvariantProj R (TaftHopf R n q hq) (TaftHopf R n q hq) a =
      algebraMap R (TaftHopf R n q hq) (counit (R := R) a) := by
  rw [HopfAlgebra.coinvariantProj_def, LinearMap.comp_apply, LinearMap.comp_apply]
  change Bialgebra.rightActionMap R (TaftHopf R n q hq) (TaftHopf R n q hq)
    ((HopfAlgebra.antipode R).lTensor _ (comul a)) = _
  rw [show Bialgebra.rightActionMap R (TaftHopf R n q hq) (TaftHopf R n q hq) = LinearMap.mul' R _
    from _root_.TensorProduct.ext' fun _ _ ↦ by simp, HopfAlgebra.mul_antipode_lTensor_comul_apply]

/-- Evaluation of `HopfAlgebra.coinvariantProj` on canonical basis elements
`TaftHopf.basisElem i j`. -/
@[scoped simp] theorem taftHopf_self_coinvariantProj_basisElem (i : ZMod n) (j : Fin n) :
    HopfAlgebra.coinvariantProj R (TaftHopf R n q hq) (TaftHopf R n q hq)
        (TaftHopf.basisElem (hq := hq) i j) =
      if j.val = 0 then (1 : TaftHopf R n q hq) else 0 := by
  rw [taftHopf_self_coinvariantProj_eq, TaftHopf.counit_basisElem]; split_ifs <;> simp
end SelfTaftRing
section SelfTaftCat
variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} (hq : IsPrimitiveRoot q n)
/-- Bundle `TaftHopf k n q hq` as a right `TaftHopf`-module in `FiniteHopfModuleCat`. -/
noncomputable def taftSelfOpFiniteHopfModule : FiniteHopfModuleCat k (TaftHopf k n q hq)ᵐᵒᵖ :=
  FiniteHopfModuleCat.of (k := k) (H := (TaftHopf k n q hq)ᵐᵒᵖ) (TaftHopf k n q hq)

/-- `(TaftHopf)ᵐᵒᵖ`-linear equivalence `taftSelfOpFiniteHopfModule hq ≃ₗ TaftHopf`. -/
noncomputable def taftSelfOpEquiv :
    taftSelfOpFiniteHopfModule hq ≃ₗ[(TaftHopf k n q hq)ᵐᵒᵖ] TaftHopf k n q hq :=
  LinearEquiv.refl _ _

/-- Underlying `k`-linear equivalence on `taftSelfOpFiniteHopfModule hq`. -/
noncomputable def taftSelfOpLinearEquiv : taftSelfOpFiniteHopfModule hq ≃ₗ[k] TaftHopf k n q hq :=
  (taftSelfOpEquiv hq).restrictScalars k

/-- Right `TaftHopf`-comodule structure on `taftSelfOpFiniteHopfModule hq`. -/
@[instance_reducible]
noncomputable def taftSelfOpComodule :
    Comodule k (TaftHopf k n q hq) (taftSelfOpFiniteHopfModule hq) :=
  Comodule.Transport (R := k) (C := TaftHopf k n q hq) (taftSelfOpLinearEquiv hq).symm

private lemma taftSelfOpComodule_coact (w : taftSelfOpFiniteHopfModule hq) :
    let : Comodule k (TaftHopf k n q hq) (taftSelfOpFiniteHopfModule hq) := taftSelfOpComodule hq
    coact (R := k) (C := TaftHopf k n q hq) w = _root_.TensorProduct.map
      (taftSelfOpLinearEquiv hq).symm.toLinearMap LinearMap.id (comul (taftSelfOpEquiv hq w)) :=
  Comodule.transport_coact_apply (taftSelfOpLinearEquiv hq).symm w

/-- `taftSelfOpFiniteHopfModule hq` with `taftSelfOpComodule hq` satisfies
`Bialgebra.IsRightHopfModule`. -/
theorem taftSelfOp_isRightHopfCompat :
    let : Comodule k (TaftHopf k n q hq) (taftSelfOpFiniteHopfModule hq) := taftSelfOpComodule hq
    Bialgebra.IsRightHopfModule k (TaftHopf k n q hq) (taftSelfOpFiniteHopfModule hq) := by
  intro _; refine ⟨fun m b ↦ ?_⟩; let e := taftSelfOpEquiv hq
  rw [taftSelfOpComodule_coact hq, taftSelfOpComodule_coact hq, e.map_smul]
  have hself := Bialgebra.IsRightHopfModule.coact_op_smul (R := k) (B := TaftHopf k n q hq)
    (M := TaftHopf k n q hq) (e m) b
  change comul (MulOpposite.op b • e m) = Bialgebra.diagRightAction k (TaftHopf k n q hq)
    (TaftHopf k n q hq) (comul (e m)) (comul b) at hself
  rw [hself]; induction comul (R := k) (e m) using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a₁ a₂ => induction comul (R := k) b using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul b₁ b₂ =>
      simp only [_root_.TensorProduct.map_tmul, LinearEquiv.coe_coe, taftSelfOpLinearEquiv,
        LinearEquiv.restrictScalars_symm_apply, LinearMap.id_apply, Bialgebra.diagRightAction_tmul]
      exact congrArg (· ⊗ₜ[k] (a₂ * b₂)) (e.symm.map_smul (MulOpposite.op b₁) a₁)

attribute [local instance] TauCeti.Comodule.cofree Bialgebra.cofreeRightModule
  Bialgebra.cofreeRightIsScalarTower in
/-- The coinvariant subspace of `TaftHopf k n q hq` over itself has `finrank = 1`. -/
theorem taftHopf_self_fixedSubcomodule_finrank :
    Module.finrank k (fixedSubcomodule k (TaftHopf k n q hq) (TaftHopf k n q hq)) = 1 := by
  have he := (HopfAlgebra.fundamentalHopfModuleEquiv k (TaftHopf k n q hq)
    (TaftHopf k n q hq)).toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct, TaftHopf.finrank_eq] at he
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos n) 2) (he.trans (one_mul _).symm)
end SelfTaftCat
end SelfTaftSpecialization
end TaftHopfModuleSplitting

/-! ### 3. Braid-inversion-graded Nichols filtration, regular module, and Loewy filtration -/

section ExplicitNicholsReg
variable (k : Type u) [Field k] (m : ℕ)
/-- Regular left `NicholsHopf k m`-module bundled in `TauCeti.FiniteHopfModuleCat`. -/
noncomputable def nicholsRegularFiniteHopfModule : FiniteHopfModuleCat k (NicholsHopf k m) :=
  FiniteHopfModuleCat.of (k := k) (H := NicholsHopf k m) (NicholsHopf k m)

/-- Canonical `NicholsHopf`-linear equivalence `nicholsRegularFiniteHopfModule ≃ₗ NicholsHopf`. -/
noncomputable def nicholsRegularEquiv :
    nicholsRegularFiniteHopfModule k m ≃ₗ[NicholsHopf k m] NicholsHopf k m := LinearEquiv.refl _ _

/-- Underlying `k`-linear equivalence `nicholsRegularFiniteHopfModule k m ≃ₗ[k] NicholsHopf`. -/
noncomputable def nicholsRegularLinearEquiv :
    nicholsRegularFiniteHopfModule k m ≃ₗ[k] NicholsHopf k m :=
  (nicholsRegularEquiv k m).restrictScalars k

/-- Evaluation of `nicholsRegularLinearEquiv k m`. -/
@[simp] theorem nicholsRegularLinearEquiv_apply (w : nicholsRegularFiniteHopfModule k m) :
    nicholsRegularLinearEquiv k m w = nicholsRegularEquiv k m w := by rfl

/-- Canonical basis element `g^b x_S` inside `nicholsRegularFiniteHopfModule k m`. -/
noncomputable def nicholsRegularBasisElem (b : Bool) (S : Finset (Fin m)) :
    nicholsRegularFiniteHopfModule k m := (nicholsRegularEquiv k m).symm (NicholsHopf.basisElem b S)

/-- Unfolding formula for `nicholsRegularBasisElem`. -/
theorem nicholsRegularBasisElem_def (b : Bool) (S : Finset (Fin m)) : nicholsRegularBasisElem k m b
    S = (nicholsRegularEquiv k m).symm (NicholsHopf.basisElem b S) := by rfl

/-- `nicholsRegularEquiv k m` maps `nicholsRegularBasisElem k m b S` to `basisElem b S`. -/
@[simp] theorem nicholsRegularEquiv_basisElem (b : Bool) (S : Finset (Fin m)) :
    nicholsRegularEquiv k m (nicholsRegularBasisElem k m b S) = NicholsHopf.basisElem b S := by
  exact (nicholsRegularEquiv k m).apply_symm_apply _

/-- The finite dimension of `nicholsRegularFiniteHopfModule k m` equals `2 ^ (m + 1)`. -/
theorem nicholsRegularFiniteHopfModule_finrank :
    Module.finrank k (nicholsRegularFiniteHopfModule k m) = 2 ^ (m + 1) := by
  rw [(nicholsRegularLinearEquiv k m).finrank_eq, NicholsHopf.finrank_eq]

/-- `forgetToFiniteModule` on `nicholsRegularFiniteHopfModule k m` has `finrank` `2 ^ (m + 1)`. -/
theorem nicholsRegularFiniteHopfModule_forgetToFiniteModule_finrank : Module.finrank k
    ((forgetToFiniteModule k (NicholsHopf k m)).obj (nicholsRegularFiniteHopfModule k m)) =
      2 ^ (m + 1) := by rw [forgetToFiniteModule_finrank_eq, nicholsRegularFiniteHopfModule_finrank]
end ExplicitNicholsReg

/-- Braid-inversion-graded Hopf module multiplication rule on `nicholsRegularFiniteHopfModule`. -/
@[simp] theorem nicholsHopf_invCount_hopfModuleGrading_simp {k : Type u} [Field k] {m : ℕ}
    (b₁ : Bool) (S₁ : Finset (Fin m)) (b₂ : Bool) (S₂ : Finset (Fin m)) :
    (NicholsHopf.basisElem b₁ S₁ : NicholsHopf k m) • nicholsRegularBasisElem k m b₂ S₂ =
      if Disjoint S₁ S₂ then
        (-1 : k) ^ (NicholsHopf.invCount S₁ S₂ + if b₂ then S₁.card else 0) •
          nicholsRegularBasisElem k m (xor b₁ b₂) (S₁ ∪ S₂)
      else 0 := by
  apply (nicholsRegularEquiv k m).injective; rw [map_smul, nicholsRegularEquiv_basisElem,
    smul_eq_mul, NicholsHopf.basisElem_mul_basisElem]; by_cases h : Disjoint S₁ S₂
  · simp only [h, ↓reduceIte]
    rw [← nicholsRegularLinearEquiv_apply k m, map_smul, nicholsRegularLinearEquiv_apply,
      nicholsRegularEquiv_basisElem]
  · simp [h]

/-- Action of `g` on `nicholsRegularBasisElem k m b S` flips `b`. -/
@[simp] theorem nicholsRegular_g_smul (k : Type u) [Field k] (m : ℕ) (b : Bool)
    (S : Finset (Fin m)) : (NicholsHopf.g : NicholsHopf k m) • nicholsRegularBasisElem k m b S =
      nicholsRegularBasisElem k m (!b) S := by
  rw [NicholsHopf.g_def, nicholsHopf_invCount_hopfModuleGrading_simp]
  simp [Finset.disjoint_empty_left]

/-- Action of `x i` on `nicholsRegularBasisElem k m b S`. -/
@[simp] theorem nicholsRegular_x_smul (k : Type u) [Field k] (m : ℕ) (i : Fin m) (b : Bool)
    (S : Finset (Fin m)) : (NicholsHopf.x i : NicholsHopf k m) • nicholsRegularBasisElem k m b S =
      if i ∈ S then 0 else (-1 : k) ^ ((S.filter (· < i)).card + if b then 1 else 0) •
        nicholsRegularBasisElem k m b (insert i S) := by
  rw [NicholsHopf.x_def, nicholsHopf_invCount_hopfModuleGrading_simp]
  by_cases hi : i ∈ S <;> [simp [hi]; simp [hi, NicholsHopf.invCount_singleton_left]]

/-- Universal property `(nicholsRegularFiniteHopfModule k m ⟶ M) ≃ₗ[k] M`. -/
noncomputable def nicholsRegularHomEquiv {k : Type u} [Field k] {m : ℕ}
    {M : FiniteHopfModuleCat k (NicholsHopf k m)} :
    (nicholsRegularFiniteHopfModule k m ⟶ M) ≃ₗ[k] M := regHomEquiv k (NicholsHopf k m) M

private def nicholsCardSubmodule (R : Type u) [CommRing R] (m : ℕ) (P : ℕ → Prop) :
    Submodule R (NicholsHopf R m) where
  carrier := { u | ∀ (b : Bool) (S : Finset (Fin m)), P S.card → u.coeff (b, S) = 0 }
  zero_mem' _ _ _ := rfl; add_mem' hu hv b S hS := by simp [hu b S hS, hv b S hS]
  smul_mem' _ _ hu b S hS := by simp [hu b S hS]

private lemma nicholsCardSubmodule_mul_le {R : Type u} [CommRing R] {m : ℕ} {P₁ P₂ P₃ : ℕ → Prop}
    (hadd : ∀ a b, P₃ (a + b) → P₁ a ∨ P₂ b) :
    nicholsCardSubmodule R m P₁ * nicholsCardSubmodule R m P₂ ≤ nicholsCardSubmodule R m P₃ := by
  rw [Submodule.mul_le]; intro u hu v hv b S hS; rw [NicholsHopf.mul_coeff]
  refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun S₁ hS₁ ↦ ?_
  have hcard : S₁.card + (S \ S₁).card = S.card :=
    add_comm (S \ S₁).card _ ▸ Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS₁)
  rcases hadd S₁.card (S \ S₁).card (hcard ▸ hS) with h1 | h2
  · rw [hu b₁ S₁ h1, mul_zero, zero_mul]
  · rw [hv (xor b₁ b) (S \ S₁) h2, mul_zero]

private lemma nicholsComul_tensor_le {R : Type u} [CommRing R] {m d : ℕ} {P : ℕ → Prop}
    (F : ℕ → Submodule R (NicholsHopf R m))
    (hstep : ∀ (b₁ b₂ : Bool) (S T : Finset (Fin m)), ¬ P S.card → T ∈ S.powerset →
      ∃ i : Fin (d + 1), (NicholsHopf.basisElem b₁ (S \ T) : NicholsHopf R m) ∈ F i.val ∧
        (NicholsHopf.basisElem b₂ T : NicholsHopf R m) ∈ F (d - i.val)) :
    (nicholsCardSubmodule R m P).map (comul (R := R)) ≤ ⨆ i : Fin (d + 1),
      LinearMap.range (_root_.TensorProduct.map (F i.val).subtype (F (d - i.val)).subtype) := by
  rintro _ ⟨u, hu, rfl⟩; rw [← NicholsHopf.basis_decomp u, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_; by_cases hp : P p.2.card
  · simp [hu p.1 p.2 hp]
  · rw [map_smul]; refine Submodule.smul_mem _ _ ?_; rw [NicholsHopf.comul_basisElem]
    refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨i, h1, h2⟩ := hstep _ p.1 p.2 T hp hT
    exact Submodule.mem_iSup_of_mem i ⟨⟨_, h1⟩ ⊗ₜ[R] ⟨_, h2⟩, rfl⟩

/-- Exterior-degree `d` homogeneous `R`-submodule of `NicholsHopf R m`. -/
def nicholsGradeSubmodule (R : Type u) [CommRing R] (m d : ℕ) : Submodule R (NicholsHopf R m) :=
  nicholsCardSubmodule R m (· ≠ d)

/-- Exterior-degree `≤ d` filtration `R`-submodule of `NicholsHopf R m`. -/
def nicholsFiltSubmodule (R : Type u) [CommRing R] (m d : ℕ) : Submodule R (NicholsHopf R m) :=
  nicholsCardSubmodule R m (d < ·)

/-- Linear projection onto the degree-`d` homogeneous piece `nicholsGradeSubmodule R m d`. -/
def nicholsGradeProj (R : Type u) [CommRing R] (m d : ℕ)
    : NicholsHopf R m →ₗ[R] NicholsHopf R m where
  toFun u := ⟨fun p ↦ if p.2.card = d then u.coeff p else 0⟩
  map_add' u v := by ext p; simp only [NicholsHopf.add_coeff]; split_ifs <;> simp
  map_smul' r u := by
    ext p; simp only [NicholsHopf.smul_coeff, RingHom.id_apply]; split_ifs <;> simp
section ImplicitGrade
variable {R : Type u} [CommRing R] {m : ℕ}
/-- Membership characterization for `nicholsGradeSubmodule`. -/
@[simp] theorem mem_nicholsGradeSubmodule {d : ℕ} {u : NicholsHopf R m} :
    u ∈ nicholsGradeSubmodule R m d ↔
      ∀ (b : Bool) (S : Finset (Fin m)), S.card ≠ d → u.coeff (b, S) = 0 := by rfl

/-- `NicholsHopf.basisElem b S` lies in `nicholsGradeSubmodule R m d` when `S.card = d`. -/
theorem basisElem_mem_nicholsGradeSubmodule {d : ℕ} (b : Bool) {S : Finset (Fin m)}
    (hS : S.card = d) :
    (NicholsHopf.basisElem b S : NicholsHopf R m) ∈ nicholsGradeSubmodule R m d :=
  fun b' S' hS' ↦ by simp [show (b', S') ≠ (b, S) from fun h ↦ hS' ((Prod.mk.inj h).2.symm ▸ hS)]

/-- `nicholsGradeSubmodule R m d` vanishes for `d > m`. -/
theorem nicholsGradeSubmodule_eq_bot_of_lt {d : ℕ} (hmd : m < d) :
    nicholsGradeSubmodule R m d = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; ext ⟨b, S⟩
  exact hu b S (by have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m); omega)

/-- Membership characterization for `nicholsFiltSubmodule`. -/
@[simp] theorem mem_nicholsFiltSubmodule {d : ℕ} {u : NicholsHopf R m} :
    u ∈ nicholsFiltSubmodule R m d ↔
      ∀ (b : Bool) (S : Finset (Fin m)), d < S.card → u.coeff (b, S) = 0 := by rfl

/-- `nicholsFiltSubmodule R m d = ⊤` whenever `m ≤ d`. -/
theorem nicholsFiltSubmodule_eq_top_of_le {d : ℕ} (hmd : m ≤ d) :
    nicholsFiltSubmodule R m d = ⊤ := by
  rw [Submodule.eq_top_iff']; intro u b S hS
  have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m); omega

/-- `nicholsGradeProj R m d` acts as the identity on `nicholsGradeSubmodule R m d`. -/
theorem nicholsGradeProj_of_mem {d : ℕ} {u : NicholsHopf R m}
    (hu : u ∈ nicholsGradeSubmodule R m d) : nicholsGradeProj R m d u = u := by
  ext ⟨b, S⟩; by_cases hS : S.card = d <;> simp [nicholsGradeProj, hS, hu b S]
end ImplicitGrade
section ExplicitGrade
variable (R : Type u) [CommRing R] (m : ℕ)
/-- Multiplication respects the exterior grading: `grade d₁ * grade d₂ ≤ grade (d₁ + d₂)`. -/
theorem nicholsGradeSubmodule_mul_le (d₁ d₂ : ℕ) :
    nicholsGradeSubmodule R m d₁ * nicholsGradeSubmodule R m d₂ ≤
      nicholsGradeSubmodule R m (d₁ + d₂) :=
  nicholsCardSubmodule_mul_le fun a b hab ↦ by by_contra h; push Not at h; exact hab (by omega)

/-- Antidiagonal tensor submodule of degree `d` in `NicholsHopf R m ⊗[R] NicholsHopf R m`. -/
noncomputable def nicholsGradeTensor (d : ℕ) :
    Submodule R (NicholsHopf R m ⊗[R] NicholsHopf R m) :=
  ⨆ i : Fin (d + 1), LinearMap.range (_root_.TensorProduct.map
    (nicholsGradeSubmodule R m i.val).subtype (nicholsGradeSubmodule R m (d - i.val)).subtype)

/-- Comultiplication maps `nicholsGradeSubmodule R m d` into `nicholsGradeTensor R m d`. -/
theorem nicholsGradeSubmodule_comul_le (d : ℕ) :
    (nicholsGradeSubmodule R m d).map (comul (R := R)) ≤ nicholsGradeTensor R m d :=
  nicholsComul_tensor_le (nicholsGradeSubmodule R m) fun b₁ b₂ S T hp hT ↦ by
    have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT); rw [not_ne_iff] at hp
    exact ⟨⟨(S \ T).card, by omega⟩, basisElem_mem_nicholsGradeSubmodule b₁ rfl,
      basisElem_mem_nicholsGradeSubmodule b₂ (by dsimp; omega)⟩

/-- `nicholsFiltSubmodule` is monotone in the degree bound `d`. -/
theorem nicholsFiltSubmodule_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    nicholsFiltSubmodule R m d₁ ≤ nicholsFiltSubmodule R m d₂ :=
  fun _ hu b S hS ↦ hu b S (lt_of_le_of_lt hd hS)

/-- Each graded piece `d₁ ≤ d₂` lies inside `nicholsFiltSubmodule R m d₂`. -/
theorem nicholsGradeSubmodule_le_nicholsFiltSubmodule {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    nicholsGradeSubmodule R m d₁ ≤ nicholsFiltSubmodule R m d₂ :=
  fun _ hu b S hS ↦ hu b S (by omega)

/-- Multiplication respects `nicholsFiltSubmodule`: `filt d₁ * filt d₂ ≤ filt (d₁ + d₂)`. -/
theorem nicholsFiltSubmodule_mul_le (d₁ d₂ : ℕ) :
    nicholsFiltSubmodule R m d₁ * nicholsFiltSubmodule R m d₂ ≤
      nicholsFiltSubmodule R m (d₁ + d₂) :=
  nicholsCardSubmodule_mul_le fun a b hab ↦ by by_contra h; push Not at h; omega

/-- Filtration-antidiagonal tensor submodule of degree `d` in `NicholsHopf R m` tensor square. -/
noncomputable def nicholsFiltTensor (d : ℕ) : Submodule R (NicholsHopf R m ⊗[R] NicholsHopf R m) :=
  ⨆ i : Fin (d + 1), LinearMap.range (_root_.TensorProduct.map
    (nicholsFiltSubmodule R m i.val).subtype (nicholsFiltSubmodule R m (d - i.val)).subtype)

/-- Comultiplication maps `nicholsFiltSubmodule R m d` into `nicholsFiltTensor R m d`. -/
theorem nicholsFiltSubmodule_comul_le (d : ℕ) :
    (nicholsFiltSubmodule R m d).map (comul (R := R)) ≤ nicholsFiltTensor R m d :=
  nicholsComul_tensor_le (nicholsFiltSubmodule R m) fun b₁ b₂ S T hp hT ↦ by
    have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT); rw [not_lt] at hp
    exact ⟨⟨(S \ T).card, by omega⟩, nicholsGradeSubmodule_le_nicholsFiltSubmodule R m (le_refl _)
      (basisElem_mem_nicholsGradeSubmodule b₁ rfl), nicholsGradeSubmodule_le_nicholsFiltSubmodule
        R m (by dsimp; omega) (basisElem_mem_nicholsGradeSubmodule b₂ rfl)⟩

/-- Coordinate formula for `nicholsGradeProj`. -/
@[simp] theorem nicholsGradeProj_coeff (d : ℕ) (u : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    (nicholsGradeProj R m d u).coeff p = if p.2.card = d then u.coeff p else 0 := by rfl

/-- Evaluation of `nicholsGradeProj` on `NicholsHopf.basisElem b S`. -/
@[simp] theorem nicholsGradeProj_basisElem (d : ℕ) (b : Bool) (S : Finset (Fin m)) :
    nicholsGradeProj R m d (NicholsHopf.basisElem b S) =
      if S.card = d then NicholsHopf.basisElem b S else 0 := by
  ext ⟨b', S'⟩; by_cases hS : S.card = d <;> by_cases hS' : S'.card = d <;> simp only
    [nicholsGradeProj_coeff, hS, hS', ↓reduceIte, NicholsHopf.basisElem_coeff,
      NicholsHopf.zero_coeff]
  · split_ifs with h <;> [exact absurd ((Prod.mk.inj h).2.symm ▸ hS) hS'; rfl]
  · split_ifs with h <;> [exact absurd ((Prod.mk.inj h).2 ▸ hS') hS; rfl]

/-- `nicholsGradeProj R m d u` lies in `nicholsGradeSubmodule R m d`. -/
theorem nicholsGradeProj_mem (d : ℕ) (u : NicholsHopf R m) :
    nicholsGradeProj R m d u ∈ nicholsGradeSubmodule R m d := fun _ _ hS ↦ by simp [hS]

/-- Idempotency of `nicholsGradeProj R m d`. -/
@[simp] theorem nicholsGradeProj_comp_self (d : ℕ) :
    nicholsGradeProj R m d ∘ₗ nicholsGradeProj R m d = nicholsGradeProj R m d :=
  LinearMap.ext fun u ↦ nicholsGradeProj_of_mem (nicholsGradeProj_mem R m d u)

/-- Orthogonality of `nicholsGradeProj` for `d₁ ≠ d₂`. -/
theorem nicholsGradeProj_comp_of_ne {d₁ d₂ : ℕ} (h : d₁ ≠ d₂) :
    nicholsGradeProj R m d₁ ∘ₗ nicholsGradeProj R m d₂ = 0 := by
  ext u ⟨b, S⟩; by_cases h1 : S.card = d₁ <;> simp [h1, h]

/-- Homogeneous decomposition: `∑ d ∈ Finset.range (m + 1), nicholsGradeProj R m d u = u`. -/
theorem sum_nicholsGradeProj (u : NicholsHopf R m) :
    ∑ d ∈ Finset.range (m + 1), nicholsGradeProj R m d u = u := by
  ext ⟨b, S⟩; have hmem : S.card ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)))
  rw [NicholsHopf.finset_sum_coeff, Finset.sum_eq_single S.card
    (fun d _ hd ↦ by simp [Ne.symm hd]) (fun h ↦ absurd hmem h)]; simp
end ExplicitGrade
section NicholsSocle
variable {k : Type u} [Field k] {m : ℕ}
/-- Canonical Loewy filtration `nicholsSocleFilt M d` on any finite `NicholsHopf k m`-module `M`. -/
def nicholsSocleFilt (M : FiniteHopfModuleCat k (NicholsHopf k m)) (d : ℕ) : Submodule k M where
  carrier := { v | ∀ S : Finset (Fin m), d < S.card →
    (NicholsHopf.basisElem false S : NicholsHopf k m) • v = 0 }
  zero_mem' _ _ := smul_zero _; add_mem' hu hv S hS := by rw [smul_add, hu S hS, hv S hS, add_zero]
  smul_mem' c v hv S hS := by rw [← algebraMap_smul (NicholsHopf k m) c v, ← mul_smul,
    ← Algebra.commutes, mul_smul, algebraMap_smul, hv S hS, smul_zero]

/-- Membership characterization for `nicholsSocleFilt`. -/
@[simp] theorem mem_nicholsSocleFilt {M : FiniteHopfModuleCat k (NicholsHopf k m)} {d : ℕ}
    {v : M} : v ∈ nicholsSocleFilt M d ↔ ∀ S : Finset (Fin m), d < S.card →
      (NicholsHopf.basisElem false S : NicholsHopf k m) • v = 0 := by rfl

/-- At degree `0`, `v ∈ nicholsSocleFilt M 0` iff all `x i` annihilate `v`. -/
theorem mem_nicholsSocleFilt_zero_iff {M : FiniteHopfModuleCat k (NicholsHopf k m)} {v : M} :
    v ∈ nicholsSocleFilt M 0 ↔ ∀ i : Fin m, (NicholsHopf.x i : NicholsHopf k m) • v = 0 := by
  refine ⟨fun hv i ↦ by simpa [NicholsHopf.x_def] using hv {i} (by simp), fun hx S hS ↦ ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hS
  have hmul : (NicholsHopf.basisElem false (S.erase a) : NicholsHopf k m) * NicholsHopf.x a =
      (-1 : k) ^ NicholsHopf.invCount (S.erase a) {a} • NicholsHopf.basisElem false S := by
    rw [NicholsHopf.x_def, NicholsHopf.basisElem_mul_basisElem]; simp [Finset.insert_erase ha]
  rw [show (NicholsHopf.basisElem false S : NicholsHopf k m) = (-1 : k) ^ NicholsHopf.invCount
      (S.erase a) {a} • (NicholsHopf.basisElem false (S.erase a) * NicholsHopf.x a) by
      rw [hmul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul],
    smul_assoc, mul_smul, hx a, smul_zero, smul_zero]

/-- Monotonicity of `nicholsSocleFilt`. -/
theorem nicholsSocleFilt_mono (M : FiniteHopfModuleCat k (NicholsHopf k m))
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : nicholsSocleFilt M d₁ ≤ nicholsSocleFilt M d₂ :=
  fun _ hv S hS ↦ hv S (lt_of_le_of_lt hd hS)

/-- `nicholsSocleFilt M d = ⊤` whenever `m ≤ d`. -/
theorem nicholsSocleFilt_eq_top_of_le (M : FiniteHopfModuleCat k (NicholsHopf k m))
    {d : ℕ} (hmd : m ≤ d) : nicholsSocleFilt M d = ⊤ := by
  rw [Submodule.eq_top_iff']; intro v S hS
  have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m); omega

/-- `nicholsSocleFilt M m = ⊤`. -/
theorem nicholsSocleFilt_top (M : FiniteHopfModuleCat k (NicholsHopf k m)) :
    nicholsSocleFilt M m = ⊤ := nicholsSocleFilt_eq_top_of_le M (le_refl m)

/-- `g`-invariance of `nicholsSocleFilt M d`. -/
theorem g_smul_mem_nicholsSocleFilt {M : FiniteHopfModuleCat k (NicholsHopf k m)}
    {d : ℕ} {v : M} (hv : v ∈ nicholsSocleFilt M d) :
    (NicholsHopf.g : NicholsHopf k m) • v ∈ nicholsSocleFilt M d := fun S hS ↦ by
  rw [← mul_smul, NicholsHopf.basisElem_mul_g, ← NicholsHopf.g_mul_basisElem, smul_assoc,
    mul_smul, hv S hS, smul_zero, smul_zero]

/-- Step decrease under `x i`: `v ∈ nicholsSocleFilt M d` implies `x i • v ∈ filt (d - 1)`. -/
theorem x_smul_mem_nicholsSocleFilt {M : FiniteHopfModuleCat k (NicholsHopf k m)}
    {d : ℕ} {v : M} (hv : v ∈ nicholsSocleFilt M d) (i : Fin m) :
    (NicholsHopf.x i : NicholsHopf k m) • v ∈ nicholsSocleFilt M (d - 1) := fun S hS ↦ by
  rw [← mul_smul, NicholsHopf.x_def, NicholsHopf.basisElem_mul_basisElem]
  by_cases hdisj : Disjoint S {i}
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdisj h, Bool.false_xor, smul_assoc,
      hv (S ∪ {i}) (by have := Finset.card_union_of_disjoint hdisj
                       simp only [Finset.card_singleton] at this; omega), smul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdisj, zero_smul]

/-- Degree-`d₁` elements shift `nicholsSocleFilt M d₂` down to `nicholsSocleFilt M (d₂ - d₁)`. -/
theorem grade_smul_mem_nicholsSocleFilt {M : FiniteHopfModuleCat k (NicholsHopf k m)}
    {d₁ d₂ : ℕ} {u : NicholsHopf k m} {v : M}
    (hu : u ∈ nicholsGradeSubmodule k m d₁) (hv : v ∈ nicholsSocleFilt M d₂) :
    u • v ∈ nicholsSocleFilt M (d₂ - d₁) := by
  intro S hS; rw [← NicholsHopf.basis_decomp u, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_eq_zero fun ⟨b, T⟩ _ ↦ ?_; by_cases hT : T.card = d₁
  · rw [← mul_smul, mul_smul_comm, NicholsHopf.basisElem_mul_basisElem]
    by_cases hdisj : Disjoint S T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdisj h]
      have hcomm : (NicholsHopf.basisElem (xor false b) (S ∪ T) : NicholsHopf k m) =
          (if xor false b then (NicholsHopf.g : NicholsHopf k m) else 1) *
            NicholsHopf.basisElem false (S ∪ T) := by cases b <;> simp [NicholsHopf.g_mul_basisElem]
      have hcard : (S ∪ T).card = S.card + d₁ := by rw [Finset.card_union_of_disjoint hdisj, hT]
      simp only [hcomm, smul_assoc, mul_smul, hv (S ∪ T) (by omega), smul_zero]
    · simp [ite_eq_right_iff.mpr fun h ↦ absurd h hdisj]
  · simp [hu b T hT]

/-- Functoriality of `nicholsSocleFilt`: every morphism `f : M ⟶ N` preserves `nicholsSocleFilt`. -/
theorem nicholsSocleFilt_map_le {M N : FiniteHopfModuleCat k (NicholsHopf k m)}
    (f : M ⟶ N) (d : ℕ) : (nicholsSocleFilt M d).map
      ((forgetToModule k (NicholsHopf k m)).map f).hom ≤ nicholsSocleFilt N d := by
  rintro _ ⟨v, hv, rfl⟩ S hS; let vM : M := v; have hvM : vM ∈ nicholsSocleFilt M d := hv
  change (NicholsHopf.basisElem false S : NicholsHopf k m) • f.hom.hom vM = 0
  rw [← f.hom.hom.map_smul, hvM S hS, map_zero]

/-- Induced `k`-linear map on `nicholsSocleFilt` layers for any morphism `f : M ⟶ N`. -/
noncomputable def nicholsSocleFiltMap {M N : FiniteHopfModuleCat k (NicholsHopf k m)}
    (f : M ⟶ N) (d : ℕ) : nicholsSocleFilt M d →ₗ[k] nicholsSocleFilt N d :=
  (((forgetToModule k (NicholsHopf k m)).map f).hom).restrict
    fun _ hv ↦ nicholsSocleFilt_map_le f d ⟨_, hv, rfl⟩

/-- Characterization of `nicholsSocleFilt` in `nicholsRegularFiniteHopfModule k m`. -/
theorem nicholsRegular_mem_nicholsSocleFilt_iff {d : ℕ} {w : nicholsRegularFiniteHopfModule k m} :
    w ∈ nicholsSocleFilt (nicholsRegularFiniteHopfModule k m) d ↔
      ∀ (b : Bool) (T : Finset (Fin m)), T.card < m - d →
        (nicholsRegularEquiv k m w).coeff (b, T) = 0 := by
  refine ⟨fun hw b T hT ↦ ?_, fun huCoeff S hS ↦ ?_⟩
  · have hcardAdd : (Finset.univ \ T).card + T.card = m := by
      simpa [Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    have hcoeff := congrArg (fun z : NicholsHopf k m ↦ z.coeff (b, Finset.univ))
      (by simpa using congrArg (nicholsRegularEquiv k m) (hw (Finset.univ \ T) (by omega)) :
        (NicholsHopf.basisElem false (Finset.univ \ T) : NicholsHopf k m) *
          nicholsRegularEquiv k m w = 0)
    rw [NicholsHopf.mul_coeff, Finset.sum_eq_single false (fun b₁ _ hb₁ ↦ Finset.sum_eq_zero fun
        S₁ _ ↦ by simp [NicholsHopf.basisElem_coeff, hb₁]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (Finset.univ \ T) (fun S₁ _ hS₁ ↦ by simp [NicholsHopf.basisElem_coeff,
        show (false, S₁) ≠ (false, Finset.univ \ T) from fun h ↦ hS₁ (Prod.mk.inj h).2])
      (fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h)] at hcoeff
    simp only [NicholsHopf.basisElem_coeff, ↓reduceIte, mul_one, Bool.false_xor,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ T), NicholsHopf.zero_coeff] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · apply (nicholsRegularEquiv k m).injective; rw [map_smul, smul_eq_mul, map_zero,
      ← NicholsHopf.basis_decomp (nicholsRegularEquiv k m w), Finset.mul_sum]
    refine Finset.sum_eq_zero fun ⟨b, T⟩ _ ↦ ?_; by_cases hT : T.card < m - d
    · simp [huCoeff b T hT]
    · have hnd : ¬ Disjoint S T := fun hd ↦ by
        have := Finset.card_union_of_disjoint hd
        have := (Finset.card_le_univ (S ∪ T)).trans_eq (Fintype.card_fin m); omega
      simp [NicholsHopf.basisElem_mul_basisElem, hnd]
end NicholsSocle
section NicholsAntipode
private def nicholsGUnit (R : Type u) [CommRing R] (m : ℕ) : (NicholsHopf R m)ˣ :=
  ⟨NicholsHopf.g, NicholsHopf.g, NicholsHopf.g_mul_g, NicholsHopf.g_mul_g⟩

/-- Explicit inner-automorphism formula $S^2(u) = g u g$ for `NicholsHopf R m`. -/
theorem nicholsHopf_antipode_sq_eq_conj {R : Type u} [CommRing R] {m : ℕ} (u : NicholsHopf R m) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R u) =
      (NicholsHopf.g : NicholsHopf R m) * u * NicholsHopf.g := by
  suffices sqAntipodeAlgHom R (NicholsHopf R m) =
      conjByUnitAlgHom R (NicholsHopf R m) (nicholsGUnit R m) from congrArg (· u) this
  have hS2 (v) : sqAntipodeAlgHom R (NicholsHopf R m) v =
      HopfAlgebra.antipode R (HopfAlgebra.antipode R v) := rfl
  have hCg (v) : conjByUnitAlgHom R (NicholsHopf R m) (nicholsGUnit R m) v =
      (NicholsHopf.g : NicholsHopf R m) * v * NicholsHopf.g := rfl
  refine NicholsHopf.algHom_ext (by rw [hS2, hCg]; simp [NicholsHopf.g_mul_g]) fun i ↦ by
    rw [hS2, hCg, NicholsHopf.antipode_sq_x, NicholsHopf.g_mul_x, NicholsHopf.gx_mul_g]

/-- The antipode of `NicholsHopf R m` is bijective over any commutative ring `R`. -/
theorem nicholsHopf_antipode_bijective (R : Type u) [CommRing R] (m : ℕ) :
    Function.Bijective (HopfAlgebra.antipode R : NicholsHopf R m → NicholsHopf R m) :=
  bijective_of_antipode_sq_conj (nicholsGUnit R m) nicholsHopf_antipode_sq_eq_conj
end NicholsAntipode

/-! ### 4. Concrete non-vacuity and separation witnesses over `ℚ` -/

/-- Concrete witness over `TaftHopf ℚ 2 (-1)` for the 4-dimensional regular module. -/
theorem taftRatTwo_regular_witness
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    Module.finrank ℚ
        ((forgetToFiniteModule ℚ (TaftHopf ℚ 2 (-1) hq)).obj (taftRegularFiniteHopfModule hq)) =
        4 ∧ (TaftHopf.g : TaftHopf ℚ 2 (-1) hq) • taftRegularBasisElem hq 0 0 =
        taftRegularBasisElem hq 1 0 ∧ (TaftHopf.x : TaftHopf ℚ 2 (-1) hq) •
          ((TaftHopf.g : TaftHopf ℚ 2 (-1) hq) • taftRegularBasisElem hq 0 0) ≠
        (TaftHopf.g : TaftHopf ℚ 2 (-1) hq) •
          ((TaftHopf.x : TaftHopf ℚ 2 (-1) hq) • taftRegularBasisElem hq 0 0) := by
  refine ⟨by simpa using taftRegularFiniteHopfModule_forgetToFiniteModule_finrank hq, by simp,
    fun h ↦ ?_⟩
  have he := congrArg (fun w ↦ (taftRegularEquiv hq w).coeff (1, ⟨1, by decide⟩)) h
  simp [show (1 : ZMod 2).val = 1 from rfl] at he; norm_num at he

/-- Concrete witness over `TaftHopf ℚ 2 (-1)` separating cyclic character modules `r = 0, 1`. -/
theorem taftRatTwo_char_witness
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    Module.finrank ℚ (taftCharFiniteHopfModule hq 0) = 1 ∧
      Module.finrank ℚ (taftCharFiniteHopfModule hq 1) = 1 ∧
      (∀ v : taftCharFiniteHopfModule hq 0, (TaftHopf.g : TaftHopf ℚ 2 (-1) hq) • v = v) ∧
      (∀ v : taftCharFiniteHopfModule hq 1, (TaftHopf.g : TaftHopf ℚ 2 (-1) hq) • v = -v) ∧
      IsEmpty (taftCharFiniteHopfModule hq 0 ≅ taftCharFiniteHopfModule hq 1) :=
  ⟨taftCharFiniteHopfModule_finrank hq 0, taftCharFiniteHopfModule_finrank hq 1,
    fun _ ↦ by simp, fun _ ↦ by simp [ZMod.val_one],
    taftCharFiniteHopfModule_nonIso_of_ne hq (by decide)⟩

attribute [local instance] Bialgebra.cofreeRightModule Bialgebra.cofreeRightIsScalarTower in
/-- Concrete witness for `taftHopf_finiteHopfModule_coinvariantSplit` on `TaftHopf ℚ 2 (-1)`. -/
theorem taftRatTwo_coinvariantSplit_witness
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    let M := taftSelfOpFiniteHopfModule hq
    let : Comodule ℚ (TaftHopf ℚ 2 (-1) hq) M := taftSelfOpComodule hq
    IsCompl (fixedSubcomodule ℚ (TaftHopf ℚ 2 (-1) hq) M).toSubmodule
        (LinearMap.ker (HopfAlgebra.coinvariantProj ℚ (TaftHopf ℚ 2 (-1) hq) M)) ∧
      Module.finrank ℚ ((forgetToFiniteModule ℚ (TaftHopf ℚ 2 (-1) hq)ᵐᵒᵖ).obj M) = 4 ∧
      Module.finrank ℚ (fixedSubcomodule ℚ (TaftHopf ℚ 2 (-1) hq) M) = 1 ∧
      HopfAlgebra.coinvariantProj ℚ (TaftHopf ℚ 2 (-1) hq) (TaftHopf ℚ 2 (-1) hq)
        (TaftHopf.basisElem 1 0) = 1 ∧
      HopfAlgebra.coinvariantProj ℚ (TaftHopf ℚ 2 (-1) hq) (TaftHopf ℚ 2 (-1) hq)
        (TaftHopf.basisElem 0 1) = 0 ∧
      Nonempty (fixedSubcomodule ℚ (TaftHopf ℚ 2 (-1) hq) M ⊗[ℚ]
        TaftHopf ℚ 2 (-1) hq ≃ₗ[(TaftHopf ℚ 2 (-1) hq)ᵐᵒᵖ] M) := by
  intro M; obtain ⟨hcompl, hdim, he⟩ := @taftHopf_finiteHopfModule_coinvariantSplit ℚ _ 2 _
    (-1) hq M (taftSelfOpComodule hq) (taftSelfOp_isRightHopfCompat hq)
  have hMfin : Module.finrank ℚ ((forgetToFiniteModule ℚ (TaftHopf ℚ 2 (-1) hq)ᵐᵒᵖ).obj M) = 4 :=
    by rw [forgetToFiniteModule_finrank_eq, (taftSelfOpLinearEquiv hq).finrank_eq,
      TaftHopf.finrank_eq]; norm_num
  exact ⟨hcompl, hMfin, Nat.eq_of_mul_eq_mul_right (by decide)
    (hdim.symm.trans hMfin |>.trans (one_mul 4).symm), by simp, by simp, he⟩

/-- Concrete witness over `NicholsHopf ℚ 2` (dim `8`) for braid signs and strict Loewy layers. -/
theorem nicholsRatTwo_hopfModuleGrading_socle_witness :
    Module.finrank ℚ (nicholsRegularFiniteHopfModule ℚ 2) = 8 ∧
      NicholsHopf.invCount ({1} : Finset (Fin 2)) {0} = 1 ∧
      (NicholsHopf.basisElem true ({1} : Finset (Fin 2)) : NicholsHopf ℚ 2) •
          nicholsRegularBasisElem ℚ 2 true {0} =
        nicholsRegularBasisElem ℚ 2 false ({0, 1} : Finset (Fin 2)) ∧
      (NicholsHopf.basisElem true ({1} : Finset (Fin 2)) : NicholsHopf ℚ 2) •
          nicholsRegularBasisElem ℚ 2 false {0} =
        -(nicholsRegularBasisElem ℚ 2 true ({0, 1} : Finset (Fin 2))) ∧
      nicholsRegularBasisElem ℚ 2 false ({0, 1} : Finset (Fin 2)) ∈
        nicholsSocleFilt (nicholsRegularFiniteHopfModule ℚ 2) 0 ∧
      nicholsRegularBasisElem ℚ 2 false ({0} : Finset (Fin 2)) ∈
        nicholsSocleFilt (nicholsRegularFiniteHopfModule ℚ 2) 1 ∧
      nicholsRegularBasisElem ℚ 2 false ({0} : Finset (Fin 2)) ∉
        nicholsSocleFilt (nicholsRegularFiniteHopfModule ℚ 2) 0 ∧
      nicholsRegularBasisElem ℚ 2 false ∅ ∉
        nicholsSocleFilt (nicholsRegularFiniteHopfModule ℚ 2) 1 ∧
      nicholsSocleFilt (nicholsRegularFiniteHopfModule ℚ 2) 2 = ⊤ := by
  have hinv : NicholsHopf.invCount ({1} : Finset (Fin 2)) {0} = 1 := by decide
  have hmul (b₂ : Bool) : (NicholsHopf.basisElem true ({1} : Finset (Fin 2)) : NicholsHopf ℚ 2) •
      nicholsRegularBasisElem ℚ 2 b₂ {0} = (-1 : ℚ) ^ (1 + if b₂ then 1 else 0) •
        nicholsRegularBasisElem ℚ 2 (!b₂) ({0, 1} : Finset (Fin 2)) := by
    simp [hinv, Finset.union_comm]
  have hmem {S : Finset (Fin 2)} {d : ℕ} (hS : 2 - d ≤ S.card) : nicholsRegularBasisElem ℚ 2
      false S ∈ nicholsSocleFilt (nicholsRegularFiniteHopfModule ℚ 2) d := by
    rw [nicholsRegular_mem_nicholsSocleFilt_iff]; intro b T hT
    simp [show (b, T) ≠ (false, S) from fun h ↦ by have := (Prod.mk.inj h).2; subst this; omega]
  refine ⟨by simpa using nicholsRegularFiniteHopfModule_finrank ℚ 2, hinv,
    by rw [hmul]; norm_num, by rw [hmul]; norm_num, hmem (by decide), hmem (by decide), ?_, ?_,
    nicholsSocleFilt_top (nicholsRegularFiniteHopfModule ℚ 2)⟩
  · intro h; simpa [hinv] using congrArg (fun w ↦ (nicholsRegularEquiv ℚ 2 w).coeff
      (false, {1, 0})) (h {1} (by decide))
  · intro h; simpa using congrArg (fun w ↦ (nicholsRegularEquiv ℚ 2 w).coeff (false, {0, 1}))
      (h {0, 1} (by decide))

/-- Canonical regular `TaftOperatorModule` on `TaftHopf k n q hq` via left multiplication. -/
noncomputable def taftRegularOperatorModule {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k}
    (hq : IsPrimitiveRoot q n) : TaftOperatorModule hq (TaftHopf k n q hq) where
  G := Algebra.lmul k (TaftHopf k n q hq) TaftHopf.g
  X := Algebra.lmul k (TaftHopf k n q hq) TaftHopf.x
  g_pow_n := by rw [← map_pow, TaftHopf.g_pow_n, map_one]
  x_pow_n := by rw [← map_pow, TaftHopf.x_pow_n, map_zero]
  x_mul_g := by rw [← map_mul, TaftHopf.x_mul_g, map_smul, map_mul]

/-- Canonical regular `NicholsOperatorModule` on `NicholsHopf k m` via left multiplication. -/
noncomputable def nicholsRegularOperatorModule (k : Type u) [Field k] (m : ℕ) :
    NicholsOperatorModule k m (NicholsHopf k m) where
  G := Algebra.lmul k (NicholsHopf k m) NicholsHopf.g
  X i := Algebra.lmul k (NicholsHopf k m) (NicholsHopf.x i)
  g_mul_g := by rw [← map_mul, NicholsHopf.g_mul_g, map_one]
  x_mul_x i := by rw [← map_mul, NicholsHopf.x_mul_x, map_zero]
  x_mul_g i := by rw [← map_mul, NicholsHopf.x_mul_g, ← NicholsHopf.g_mul_x, map_neg, map_mul]
  x_mul_x_comm i j hij := by rw [← map_mul, NicholsHopf.x_mul_x_comm hij, map_neg, map_mul]

/-- Non-degenerate rational witness for `TaftOperatorModule` (`X ≠ 0`) and
`NicholsOperatorModule` (`m = 2`, `X 0 ≠ 0`, `X 1 ≠ 0`, anticommuting operators). -/
theorem taftNicholsRatTwo_operatorModule_witness
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    let MT := taftRegularOperatorModule hq
    let MN := nicholsRegularOperatorModule ℚ 2
    MT.X ≠ 0 ∧ MT.X * MT.G ≠ MT.G * MT.X ∧
      Module.finrank ℚ (taftFiniteHopfModuleOfOperators MT) = 4 ∧
      MN.X 0 ≠ 0 ∧ MN.X 1 ≠ 0 ∧ MN.X 0 * MN.X 1 ≠ MN.X 1 * MN.X 0 ∧
      MN.X 0 * MN.G ≠ MN.G * MN.X 0 ∧
      Module.finrank ℚ (nicholsFiniteHopfModuleOfOperators MN) = 8 ∧
      (NicholsHopf.x 0 : NicholsHopf ℚ 2) •
          ((nicholsFiniteHopfModuleOfOperatorsEquiv MN).symm (NicholsHopf.x 1)) =
        (nicholsFiniteHopfModuleOfOperatorsEquiv MN).symm
          (NicholsHopf.basisElem false ({0, 1} : Finset (Fin 2))) := by
  intro MT MN
  have h01 : (NicholsHopf.x 0 : NicholsHopf ℚ 2) * NicholsHopf.x 1 =
      NicholsHopf.basisElem false ({0, 1} : Finset (Fin 2)) := by
    have hinv : NicholsHopf.invCount ({0} : Finset (Fin 2)) {1} = 0 := by decide
    rw [NicholsHopf.x_def, NicholsHopf.x_def, NicholsHopf.basisElem_mul_basisElem]; simp [hinv]
  refine ⟨fun h ↦ ?_, fun h ↦ TaftHopf.x_mul_g_ne_g_mul_x (R := ℚ) (hq := hq) (by decide) ?_,
    by simp [MT, taftFiniteHopfModuleOfOperators_finrank, TaftHopf.finrank_eq],
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    by simpa [MN, nicholsFiniteHopfModuleOfOperators_finrank] using
      (NicholsHopf.finrank_eq (R := ℚ) (m := 2)),
    by rw [nicholsFiniteHopfModuleOfOperators_x_smul]; exact congrArg _ h01⟩
  · simpa [MT, taftRegularOperatorModule, TaftHopf.x_eq_basisElem (by decide : 1 < 2)] using
      congrArg (fun a : TaftHopf ℚ 2 (-1) hq ↦ a.coeff (0, ⟨1, by decide⟩))
        (LinearMap.congr_fun h 1)
  · simpa [MT, taftRegularOperatorModule] using LinearMap.congr_fun h 1
  · simpa [MN, nicholsRegularOperatorModule, NicholsHopf.x_coeff] using
      congrArg (fun u : NicholsHopf ℚ 2 ↦ u.coeff (false, {0})) (LinearMap.congr_fun h 1)
  · simpa [MN, nicholsRegularOperatorModule, NicholsHopf.x_coeff] using
      congrArg (fun u : NicholsHopf ℚ 2 ↦ u.coeff (false, {1})) (LinearMap.congr_fun h 1)
  · dsimp only [MN, nicholsRegularOperatorModule] at h; rw [← map_mul, ← map_mul] at h
    have h1 := congrArg (fun u : NicholsHopf ℚ 2 ↦ u.coeff (false, {0, 1}))
      (LinearMap.congr_fun h 1)
    change ((NicholsHopf.x 0 : NicholsHopf ℚ 2) * NicholsHopf.x 1 * 1).coeff (false, {0, 1}) =
      ((NicholsHopf.x 1 : NicholsHopf ℚ 2) * NicholsHopf.x 0 * 1).coeff (false, {0, 1}) at h1
    rw [NicholsHopf.x_mul_x_comm (by decide : (1 : Fin 2) ≠ 0), h01, mul_one, neg_mul,
      NicholsHopf.neg_coeff, NicholsHopf.basisElem_coeff] at h1; norm_num at h1
  · dsimp only [MN, nicholsRegularOperatorModule] at h; rw [← map_mul, ← map_mul] at h
    have h1 := congrArg (fun u : NicholsHopf ℚ 2 ↦ u.coeff (true, {0})) (LinearMap.congr_fun h 1)
    change ((NicholsHopf.x 0 : NicholsHopf ℚ 2) * NicholsHopf.g * 1).coeff (true, {0}) =
      ((NicholsHopf.g : NicholsHopf ℚ 2) * NicholsHopf.x 0 * 1).coeff (true, {0}) at h1
    rw [NicholsHopf.x_mul_g 0, NicholsHopf.g_mul_x 0, neg_mul, mul_one, NicholsHopf.neg_coeff,
      NicholsHopf.gx_coeff] at h1; norm_num at h1
end Algebra.FiniteHopfTaftNicholsInterop
end
