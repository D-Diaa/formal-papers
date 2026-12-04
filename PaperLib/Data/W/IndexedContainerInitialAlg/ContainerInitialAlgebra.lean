module

public import Mathlib.Data.PFunctor.Univariate.Basic
public import PaperLib.Logic.Constructive.SetoidWType.DependentWType

import PaperLib.Data.W.Basic
import PaperLib.Data.W.Iso
import PaperLib.Data.W.Bisim
import PaperLib.Data.W.PlumpOrder
import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Basic
import PaperLib.CategoryTheory.Functor.PolynomialFunctor.FreeMonad
import Mathlib.Data.PFunctor.Multivariate.Basic
import Mathlib.Data.PFunctor.Multivariate.W
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Polynomial Endofunctors, W-Type Initial Algebras, Lambek's Lemma, and Indexed Containers

Formalization under standard Lean axioms at full universe polymorphism of:
1. Polynomial `P`-algebras (`PFunctorAlgebra`, `Hom`, `Iso`), initiality of `WType P.B` (`= P.W`),
   catamorphism `cata`, fusion (`cata_fusion`), banana-split (`cata_prod_eq_split`), and initial
   algebra uniqueness (`polynomialFunctor_wType_initialAlgebra_unique`).
2. Abstract and concrete Lambek's lemma (`lambekIsoOfInitial`, `lambekEquivOfInitial`,
   `wTypeLambekEquiv`, `lambekLemma_initialWType_structureMap_isEquiv`) and paramorphisms `para`
   with `para_mk`, `para_unique`, and reduction to `cata` (`para_eq_snd_cata`).
3. Univariate container closure (`idContainer`, `constContainer`, `sumContainer`, `prodContainer`,
   `compContainer`), indexed containers (`IndexedContainer`, `idIndexedContainer`,
   `compIndexedContainer`), indexed `DWType` initial algebras (`initialDWAlgebra`, `indexedCata`,
   `indexedLambekEquiv`), bridge to `WType`, and initial `μ`-fixed point closure (`muContainer`,
   `MuTree`, `muContainerObjEquiv`).
4. Well-founded subtree induction (`ProperSubtree`, `PlumpLt`), extensional collapse (`TreeIso`,
   `TreeBisim`, `IsExtensionalTree`), bisim-invariant inductive congruence
   (`wType_wellFoundedSubtree_extensionalInduction`), and concrete witnesses.

## Main declarations

- `PaperLib.Data.ThueMorseMannaWType.PFunctorAlgebra`, `initialWAlgebra`, `cata`, `cataHom`,
  `cata_fusion`, `cata_prod_eq_split`, `polynomialFunctor_wType_initialAlgebra_unique`.
- `PaperLib.Data.ThueMorseMannaWType.lambekIsoOfInitial`, `lambekEquivOfInitial`,
  `wTypeLambekEquiv`, `lambekLemma_initialWType_structureMap_isEquiv`, `para`, `paraAlg`,
  `para_eq_snd_cata`, `para_unique`.
- `PaperLib.Data.ThueMorseMannaWType.idContainer`, `constContainer`, `sumContainer`,
  `prodContainer`, `compContainer`, `IndexedContainer`, `initialDWAlgebra`, `indexedCata`,
  `indexedLambekEquiv`, `muContainer`, `MuTree`, `muContainerObjEquiv`.
- `PaperLib.Data.ThueMorseMannaWType.ProperSubtree`, `PlumpLt`, `TreeIso`, `TreeBisim`,
  `IsExtensionalTree`, `wType_wellFoundedSubtree_extensionalInduction`, and concrete witnesses.
-/

public section

universe u v w z u' v' w' z'

namespace PaperLib.Data.ThueMorseMannaWType

section PolynomialAlgebras

/-- An algebra for a univariate polynomial endofunctor `P : PFunctor.{u, v}`. -/
@[pp_with_univ]
structure PFunctorAlgebra (P : PFunctor.{u, v}) : Type (max u v (w + 1)) where
  /-- Underlying carrier type of the algebra. -/
  carrier : Type w
  /-- Structure map `P.Obj carrier → carrier`. -/
  alg : P.Obj carrier → carrier

namespace PFunctorAlgebra

variable {P : PFunctor.{u, v}}

/-- A homomorphism of `P`-algebras from `A` to `B`. -/
@[ext, pp_with_univ]
structure Hom (A : PFunctorAlgebra.{u, v, w} P) (B : PFunctorAlgebra.{u, v, z} P) :
    Type (max u v w z) where
  /-- Underlying function between carriers. -/
  toFun : A.carrier → B.carrier
  map_alg : ∀ x : P.Obj A.carrier, toFun (A.alg x) = B.alg (P.map toFun x)

theorem Hom.ext' {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
    {f g : Hom A B} (h : ∀ a : A.carrier, f.toFun a = g.toFun a) : f = g := Hom.ext (funext h)

/-- Identity homomorphism on a `P`-algebra `A`. -/
@[expose]
def Hom.id (A : PFunctorAlgebra.{u, v, w} P) : Hom A A where
  toFun := _root_.id
  map_alg x := by simp

/-- Composition `g.comp f` of `P`-algebra homomorphisms. -/
@[expose]
def Hom.comp {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
    {C : PFunctorAlgebra.{u, v, w'} P} (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun := g.toFun ∘ f.toFun
  map_alg x := by simp only [Function.comp_apply, f.map_alg, g.map_alg, PFunctor.map_map]

section HomIsoSimp
variable {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
  {C : PFunctorAlgebra.{u, v, w'} P} {D : PFunctorAlgebra.{u, v, z'} P}
@[simp, grind =] theorem Hom.id_toFun (A : PFunctorAlgebra.{u, v, w} P) (a : A.carrier) :
    (Hom.id A).toFun a = a := rfl
@[simp, grind =] theorem Hom.comp_toFun (g : Hom B C) (f : Hom A B) (a : A.carrier) :
    (g.comp f).toFun a = g.toFun (f.toFun a) := rfl
@[simp, grind =] theorem Hom.id_comp (f : Hom A B) : (Hom.id B).comp f = f :=
  Hom.ext' fun _ ↦ rfl
@[simp, grind =] theorem Hom.comp_id (f : Hom A B) : f.comp (Hom.id A) = f :=
  Hom.ext' fun _ ↦ rfl
@[simp, grind =] theorem Hom.comp_assoc (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := Hom.ext' fun _ ↦ rfl
end HomIsoSimp

/-- An isomorphism of `P`-algebras consists of mutually inverse homomorphisms. -/
@[ext, pp_with_univ]
structure Iso (A : PFunctorAlgebra.{u, v, w} P) (B : PFunctorAlgebra.{u, v, z} P) :
    Type (max u v w z) where
  /-- Forward algebra homomorphism. -/
  hom : Hom A B
  /-- Inverse algebra homomorphism. -/
  inv : Hom B A
  inv_comp_hom : inv.comp hom = Hom.id A
  hom_comp_inv : hom.comp inv = Hom.id B

section IsoOps
variable {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
  {C : PFunctorAlgebra.{u, v, w'} P}
/-- Reflexive isomorphism on a `P`-algebra `A`. -/
@[expose] def Iso.refl (A : PFunctorAlgebra.{u, v, w} P) : Iso A A where
  hom := Hom.id A; inv := Hom.id A; inv_comp_hom := Hom.id_comp _; hom_comp_inv := Hom.id_comp _
/-- Symmetry of `P`-algebra isomorphisms. -/
@[expose] def Iso.symm (e : Iso A B) : Iso B A where
  hom := e.inv; inv := e.hom; inv_comp_hom := e.hom_comp_inv; hom_comp_inv := e.inv_comp_hom
/-- Transitivity of `P`-algebra isomorphisms. -/
@[expose] def Iso.trans (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C where
  hom := e₂.hom.comp e₁.hom; inv := e₁.inv.comp e₂.inv
  inv_comp_hom := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₂.inv, e₂.inv_comp_hom, Hom.id_comp, e₁.inv_comp_hom]
  hom_comp_inv := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₁.hom, e₁.hom_comp_inv, Hom.id_comp, e₂.hom_comp_inv]
/-- Underlying carrier equivalence induced by a `P`-algebra isomorphism. -/
@[expose] def Iso.toEquiv (e : Iso A B) : A.carrier ≃ B.carrier where
  toFun := e.hom.toFun; invFun := e.inv.toFun
  left_inv a := congrFun (congrArg Hom.toFun e.inv_comp_hom) a
  right_inv b := congrFun (congrArg Hom.toFun e.hom_comp_inv) b
@[simp, grind =] theorem Iso.refl_hom (A : PFunctorAlgebra.{u, v, w} P) :
    (Iso.refl A).hom = Hom.id A := rfl
@[simp, grind =] theorem Iso.refl_inv (A : PFunctorAlgebra.{u, v, w} P) :
    (Iso.refl A).inv = Hom.id A := rfl
@[simp, grind =] theorem Iso.symm_hom (e : Iso A B) : e.symm.hom = e.inv := rfl
@[simp, grind =] theorem Iso.symm_inv (e : Iso A B) : e.symm.inv = e.hom := rfl
@[simp, grind =] theorem Iso.trans_hom (e₁ : Iso A B) (e₂ : Iso B C) :
    (e₁.trans e₂).hom = e₂.hom.comp e₁.hom := rfl
@[simp, grind =] theorem Iso.trans_inv (e₁ : Iso A B) (e₂ : Iso B C) :
    (e₁.trans e₂).inv = e₁.inv.comp e₂.inv := rfl
@[simp, grind =] theorem Iso.toEquiv_apply (e : Iso A B) (a : A.carrier) :
    e.toEquiv a = e.hom.toFun a := rfl
@[simp, grind =] theorem Iso.toEquiv_symm_apply (e : Iso A B) (b : B.carrier) :
    e.toEquiv.symm b = e.inv.toFun b := rfl
end IsoOps

/-- Induced `P`-algebra on `P.Obj A.carrier` with structure map `P.map A.alg`. -/
@[expose] def pObjAlgebra (A : PFunctorAlgebra.{u, v, w} P) :
    PFunctorAlgebra.{u, v, max u v w} P where
  carrier := P.Obj A.carrier; alg := P.map A.alg
/-- Structure map `A.alg` viewed as a `P`-algebra homomorphism `pObjAlgebra A ⟶ A`. -/
@[expose] def algHom (A : PFunctorAlgebra.{u, v, w} P) : Hom (pObjAlgebra A) A where
  toFun := A.alg; map_alg _ := rfl
@[simp, grind =] theorem algHom_toFun (A : PFunctorAlgebra.{u, v, w} P) (x : P.Obj A.carrier) :
    (algHom A).toFun x = A.alg x := rfl

/-- Universe-lifted copy of a `P`-algebra `A`. -/
@[expose] def uliftAlgebra (A : PFunctorAlgebra.{u, v, w} P) :
    PFunctorAlgebra.{u, v, max w z} P where
  carrier := ULift.{z} A.carrier; alg x := ULift.up (A.alg (P.map ULift.down x))

/-- Canonical isomorphism between `A` and its universe lift `uliftAlgebra A`. -/
def uliftAlgebraIso (A : PFunctorAlgebra.{u, v, w} P) : Iso A (uliftAlgebra.{u, v, w, z} A) where
  hom :=
    { toFun := ULift.up
      map_alg x := by
        change ULift.up (A.alg x) = ULift.up (A.alg (P.map ULift.down (P.map ULift.up x)))
        rw [PFunctor.map_map]; exact congrArg (fun t ↦ ULift.up (A.alg t)) (P.id_map x).symm }
  inv := { toFun := ULift.down, map_alg _ := rfl }
  inv_comp_hom := Hom.ext' fun _ ↦ rfl; hom_comp_inv := Hom.ext' fun _ ↦ rfl

/-- Product `P`-algebra `A × B` with componentwise structure map. -/
@[expose] def prodAlgebra (A : PFunctorAlgebra.{u, v, w} P) (B : PFunctorAlgebra.{u, v, z} P) :
    PFunctorAlgebra.{u, v, max w z} P where
  carrier := A.carrier × B.carrier; alg x := (A.alg (P.map Prod.fst x), B.alg (P.map Prod.snd x))
/-- First projection homomorphism `prodAlgebra A B ⟶ A`. -/
@[expose] def prodAlgebraFst (A : PFunctorAlgebra.{u, v, w} P) (B : PFunctorAlgebra.{u, v, z} P) :
    Hom (prodAlgebra A B) A where toFun := Prod.fst; map_alg _ := rfl
/-- Second projection homomorphism `prodAlgebra A B ⟶ B`. -/
@[expose] def prodAlgebraSnd (A : PFunctorAlgebra.{u, v, w} P) (B : PFunctorAlgebra.{u, v, z} P) :
    Hom (prodAlgebra A B) B where toFun := Prod.snd; map_alg _ := rfl
/-- Universal pairing homomorphism `C ⟶ prodAlgebra A B`. -/
@[expose] def prodAlgebraLift {C : PFunctorAlgebra.{u, v, w'} P}
    {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
    (f : Hom C A) (g : Hom C B) : Hom C (prodAlgebra A B) where
  toFun c := (f.toFun c, g.toFun c)
  map_alg x := by
    apply Prod.ext
    · simp [prodAlgebra, f.map_alg, PFunctor.map_map, Function.comp_def]
    · simp [prodAlgebra, g.map_alg, PFunctor.map_map, Function.comp_def]
@[simp, grind =] theorem prodAlgebraFst_toFun (A : PFunctorAlgebra.{u, v, w} P)
    (B : PFunctorAlgebra.{u, v, z} P) (p : A.carrier × B.carrier) :
    (prodAlgebraFst A B).toFun p = p.1 := rfl
@[simp, grind =] theorem prodAlgebraSnd_toFun (A : PFunctorAlgebra.{u, v, w} P)
    (B : PFunctorAlgebra.{u, v, z} P) (p : A.carrier × B.carrier) :
    (prodAlgebraSnd A B).toFun p = p.2 := rfl
@[simp, grind =] theorem prodAlgebraLift_toFun {C : PFunctorAlgebra.{u, v, w'} P}
    {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
    (f : Hom C A) (g : Hom C B) (c : C.carrier) :
    (prodAlgebraLift f g).toFun c = (f.toFun c, g.toFun c) := rfl

end PFunctorAlgebra

/-- Initiality of `A : PFunctorAlgebra.{u, v, w} P` with respect to algebras in universe `z`. -/
def IsInitialAlgebra {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P) : Prop :=
  ∀ B : PFunctorAlgebra.{u, v, z} P,
    ∃ f : PFunctorAlgebra.Hom A B, ∀ g : PFunctorAlgebra.Hom A B, g = f

theorem isInitialAlgebra_iff {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P) :
    IsInitialAlgebra.{u, v, w, z} A ↔
      ∀ B : PFunctorAlgebra.{u, v, z} P,
        ∃ f : PFunctorAlgebra.Hom A B, ∀ g : PFunctorAlgebra.Hom A B, g = f := Iff.rfl

/-- The initial `P`-algebra on `WType P.B` (`= P.W`). -/
@[expose]
def initialWAlgebra (P : PFunctor.{u, v}) : PFunctorAlgebra.{u, v, max u v} P where
  carrier := WType P.B; alg x := WType.mk x.1 x.2
@[simp, grind =] theorem initialWAlgebra_alg_mk (P : PFunctor.{u, v}) (a : P.A)
    (f : P.B a → WType P.B) : (initialWAlgebra P).alg (.mk a f) = WType.mk a f := rfl

/-- Structural catamorphism (`fold`) from `WType P.B` into any `P`-algebra `A`. -/
@[expose]
def cata {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P) : WType P.B → A.carrier
  | .mk a f => A.alg (.mk a (fun i ↦ cata A (f i)))
@[simp, grind =] theorem cata_mk {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P)
    (a : P.A) (f : P.B a → WType P.B) :
    cata A (WType.mk a f) = A.alg (.mk a (fun i ↦ cata A (f i))) := rfl
@[simp, grind =] theorem cata_alg {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P)
    (x : P.Obj (WType P.B)) :
    cata A ((initialWAlgebra P).alg x) = A.alg (P.map (cata A) x) := by cases x; rfl

/-- Canonical homomorphism `initialWAlgebra P ⟶ A` induced by `cata A`. -/
@[expose]
def cataHom {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P) :
    PFunctorAlgebra.Hom (initialWAlgebra P) A where
  toFun := cata A; map_alg := cata_alg A
@[simp, grind =] theorem cataHom_toFun {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P)
    (t : WType P.B) : (cataHom A).toFun t = cata A t := rfl
theorem cataHom_toFun_def {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P) :
    (cataHom A).toFun = cata A := rfl

/-- Uniqueness of `cataHom A`: every homomorphism `initialWAlgebra P ⟶ A` equals `cataHom A`. -/
theorem cata_unique {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    (f : PFunctorAlgebra.Hom (initialWAlgebra P) A) : f = cataHom A := by
  refine PFunctorAlgebra.Hom.ext' fun t ↦ ?_
  induction t with
  | mk a g ih =>
    have hstep := f.map_alg (.mk a g)
    change f.toFun (WType.mk a g) = A.alg (P.map f.toFun (.mk a g)) at hstep
    rw [hstep, show P.map f.toFun (.mk a g) = .mk a (f.toFun ∘ g) from rfl, cataHom_toFun, cata_mk]
    congr 2; funext i; exact ih i

theorem cata_unique_apply {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    (f : PFunctorAlgebra.Hom (initialWAlgebra P) A) (t : WType P.B) :
    f.toFun t = cata A t := by rw [cata_unique f]; rfl

instance instUniqueHomInitialWAlgebra (P : PFunctor.{u, v}) (A : PFunctorAlgebra.{u, v, w} P) :
    Unique (PFunctorAlgebra.Hom (initialWAlgebra P) A) where
  default := cataHom A; uniq := cata_unique

@[simp, grind =] theorem cata_id {P : PFunctor.{u, v}} (t : WType P.B) :
    cata (initialWAlgebra P) t = t := by
  have h := cata_unique (PFunctorAlgebra.Hom.id (initialWAlgebra P))
  exact (congrFun (congrArg PFunctorAlgebra.Hom.toFun h) t).symm

/-- Catamorphism fusion law: `f.toFun ∘ cata A = cata B` for `f : Hom A B`. -/
theorem cata_fusion {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    {B : PFunctorAlgebra.{u, v, z} P} (f : PFunctorAlgebra.Hom A B) :
    f.toFun ∘ cata A = cata B :=
  congrArg PFunctorAlgebra.Hom.toFun (cata_unique (f.comp (cataHom A)))

@[simp, grind =] theorem cata_fusion_apply {P : PFunctor.{u, v}}
    {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
    (f : PFunctorAlgebra.Hom A B) (t : WType P.B) : f.toFun (cata A t) = cata B t :=
  congrFun (cata_fusion f) t

/-- Banana-split law: `(cata A t, cata B t) = cata (prodAlgebra A B) t`. -/
theorem cata_prod_eq_split {P : PFunctor.{u, v}} (A : PFunctorAlgebra.{u, v, w} P)
    (B : PFunctorAlgebra.{u, v, z} P) (t : WType P.B) :
    (cata A t, cata B t) = cata (PFunctorAlgebra.prodAlgebra A B) t :=
  Prod.ext (cata_fusion_apply (PFunctorAlgebra.prodAlgebraFst A B) t).symm
    (cata_fusion_apply (PFunctorAlgebra.prodAlgebraSnd A B) t).symm

theorem initialWAlgebra_isInitial (P : PFunctor.{u, v}) :
    IsInitialAlgebra.{u, v, max u v, w} (initialWAlgebra P) :=
  fun A ↦ ⟨cataHom (P := P) A, cata_unique⟩

private theorem isInitialAlgebra_lift_hom {P : PFunctor.{u, v}}
    {A : PFunctorAlgebra.{u, v, w} P} (hA : IsInitialAlgebra.{u, v, w, max z w'} A) :
    IsInitialAlgebra.{u, v, w, z} A := by
  intro C
  let e := PFunctorAlgebra.uliftAlgebraIso.{u, v, z, w'} C
  obtain ⟨f', hf'⟩ := hA (PFunctorAlgebra.uliftAlgebra.{u, v, z, w'} C)
  refine ⟨e.inv.comp f', fun g ↦ ?_⟩
  rw [← PFunctorAlgebra.Hom.id_comp g, ← e.inv_comp_hom, PFunctorAlgebra.Hom.comp_assoc,
    hf' (e.hom.comp g)]

/-- Any two initial `P`-algebras `A` and `B` are isomorphic in `PFunctorAlgebra`. -/
theorem initialAlgebra_iso {P : PFunctor.{u, v}}
    {A : PFunctorAlgebra.{u, v, w} P} {B : PFunctorAlgebra.{u, v, z} P}
    (hA : IsInitialAlgebra.{u, v, w, max w z} A)
    (hB : IsInitialAlgebra.{u, v, z, max w z} B) : Nonempty (PFunctorAlgebra.Iso A B) := by
  classical
  have hAB : IsInitialAlgebra.{u, v, w, z} A :=
    isInitialAlgebra_lift_hom (by simpa [max_comm] using hA)
  have hAA : IsInitialAlgebra.{u, v, w, w} A := isInitialAlgebra_lift_hom hA
  have hBA : IsInitialAlgebra.{u, v, z, w} B :=
    isInitialAlgebra_lift_hom (by simpa [max_comm] using hB)
  have hBB : IsInitialAlgebra.{u, v, z, z} B := isInitialAlgebra_lift_hom hB
  let f := Classical.choose (hAB B); let g := Classical.choose (hBA A)
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · have hg := Classical.choose_spec (hAA A)
    exact (hg (g.comp f)).trans (hg (PFunctorAlgebra.Hom.id A)).symm
  · have hg := Classical.choose_spec (hBB B)
    exact (hg (f.comp g)).trans (hg (PFunctorAlgebra.Hom.id B)).symm

/-- Main initiality and uniqueness theorem for `WType P.B`. -/
theorem polynomialFunctor_wType_initialAlgebra_unique (P : PFunctor.{u, v}) :
    IsInitialAlgebra.{u, v, max u v, w} (initialWAlgebra P) ∧
    (∀ B : PFunctorAlgebra.{u, v, z} P,
      IsInitialAlgebra.{u, v, z, max (max u v) z} B →
        Nonempty (PFunctorAlgebra.Iso (initialWAlgebra P) B)) ∧
    (∀ A : PFunctorAlgebra.{u, v, w} P,
      Nonempty (Unique (PFunctorAlgebra.Hom (initialWAlgebra P) A))) :=
  ⟨initialWAlgebra_isInitial P,
   fun _ hB ↦ initialAlgebra_iso (initialWAlgebra_isInitial P) hB,
   fun A ↦ ⟨instUniqueHomInitialWAlgebra P A⟩⟩

end PolynomialAlgebras

section LambekAndParamorphism

theorem exists_lambek_inv {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    (hA : IsInitialAlgebra.{u, v, w, max u v w} A) :
    ∃ inv : PFunctorAlgebra.Hom A (PFunctorAlgebra.pObjAlgebra A),
      inv.comp (PFunctorAlgebra.algHom A) = PFunctorAlgebra.Hom.id _ ∧
      (PFunctorAlgebra.algHom A).comp inv = PFunctorAlgebra.Hom.id A := by
  classical
  have hA0 : IsInitialAlgebra.{u, v, w, w} A :=
    isInitialAlgebra_lift_hom (by simpa [max_comm] using hA)
  obtain ⟨invHom, _⟩ := hA (PFunctorAlgebra.pObjAlgebra A)
  let homAlg := PFunctorAlgebra.algHom A
  have hcomp_id : homAlg.comp invHom = PFunctorAlgebra.Hom.id A := by
    obtain ⟨_, hf0⟩ := hA0 A
    exact (hf0 (homAlg.comp invHom)).trans (hf0 (PFunctorAlgebra.Hom.id A)).symm
  have hid_comp : invHom.comp homAlg = PFunctorAlgebra.Hom.id (PFunctorAlgebra.pObjAlgebra A) := by
    refine PFunctorAlgebra.Hom.ext' fun x ↦ ?_
    have hcomp_pt : A.alg ∘ invHom.toFun = _root_.id :=
      funext fun a ↦ congrFun (congrArg PFunctorAlgebra.Hom.toFun hcomp_id) a
    let g : A.carrier → P.Obj A.carrier := invHom.toFun
    change invHom.toFun (A.alg x) = x
    rw [invHom.map_alg x]
    change P.map A.alg (P.map g x) = x
    rw [P.map_map g A.alg x, hcomp_pt, P.id_map x]
  exact ⟨invHom, hid_comp, hcomp_id⟩

/-- Abstract Lambek isomorphism for any initial `P`-algebra `A`. -/
@[expose]
noncomputable def lambekIsoOfInitial {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    (hA : IsInitialAlgebra.{u, v, w, max u v w} A) :
    PFunctorAlgebra.Iso (PFunctorAlgebra.pObjAlgebra A) A :=
  ⟨PFunctorAlgebra.algHom A, Classical.choose (exists_lambek_inv hA),
    (Classical.choose_spec (exists_lambek_inv hA)).1,
    (Classical.choose_spec (exists_lambek_inv hA)).2⟩
/-- Abstract Lambek equivalence `P.Obj A.carrier ≃ A.carrier` induced by `A.alg`. -/
@[expose]
noncomputable def lambekEquivOfInitial {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    (hA : IsInitialAlgebra.{u, v, w, max u v w} A) : P.Obj A.carrier ≃ A.carrier :=
  (lambekIsoOfInitial hA).toEquiv
@[simp, grind =] theorem lambekEquivOfInitial_apply {P : PFunctor.{u, v}}
    {A : PFunctorAlgebra.{u, v, w} P}
    (hA : IsInitialAlgebra.{u, v, w, max u v w} A) (x : P.Obj A.carrier) :
    lambekEquivOfInitial hA x = A.alg x := rfl

theorem lambek_bijectiveOfInitial {P : PFunctor.{u, v}} {A : PFunctorAlgebra.{u, v, w} P}
    (hA : IsInitialAlgebra.{u, v, w, max u v w} A) : Function.Bijective A.alg :=
  (lambekEquivOfInitial hA).bijective

/-- Concrete Lambek equivalence `P.Obj (WType P.B) ≃ WType P.B` on `initialWAlgebra P`. -/
@[expose]
def wTypeLambekEquiv (P : PFunctor.{u, v}) : P.Obj (WType P.B) ≃ WType P.B where
  toFun x := WType.mk x.1 x.2
  invFun w₀ := PFunctor.Obj.mk (PaperLib.WType.node w₀) (PaperLib.WType.branches w₀)
  left_inv x := by cases x; rfl
  right_inv w₀ := by cases w₀; rfl
@[simp, grind =] theorem wTypeLambekEquiv_apply (P : PFunctor.{u, v}) (x : P.Obj (WType P.B)) :
    wTypeLambekEquiv P x = WType.mk x.1 x.2 := rfl
theorem wTypeLambekEquiv_mk (P : PFunctor.{u, v}) (a : P.A)
    (f : P.B a → WType P.B) : wTypeLambekEquiv P (.mk a f) = WType.mk a f := rfl
@[simp, grind =] theorem wTypeLambekEquiv_symm_apply (P : PFunctor.{u, v}) (w₀ : WType P.B) :
    (wTypeLambekEquiv P).symm w₀ =
      PFunctor.Obj.mk (PaperLib.WType.node w₀) (PaperLib.WType.branches w₀) := rfl
@[simp, grind =] theorem wTypeLambekEquiv_symm_mk (P : PFunctor.{u, v}) (a : P.A)
    (f : P.B a → WType P.B) : (wTypeLambekEquiv P).symm (WType.mk a f) = PFunctor.Obj.mk a f := rfl
theorem wTypeLambekEquiv_symm_apply_apply (P : PFunctor.{u, v})
    (x : P.Obj (WType P.B)) : (wTypeLambekEquiv P).symm (wTypeLambekEquiv P x) = x :=
  (wTypeLambekEquiv P).left_inv x
theorem wTypeLambekEquiv_apply_symm_apply (P : PFunctor.{u, v})
    (w₀ : WType P.B) : wTypeLambekEquiv P ((wTypeLambekEquiv P).symm w₀) = w₀ :=
  (wTypeLambekEquiv P).right_inv w₀

theorem wTypeLambekEquiv_eq_wMk (P : PFunctor.{u, v}) (x : P.Obj (WType P.B)) :
    wTypeLambekEquiv P x = PFunctor.W.mk x := by cases x; rfl
theorem wTypeLambekEquiv_symm_eq_wDest (P : PFunctor.{u, v}) (w₀ : WType P.B) :
    (wTypeLambekEquiv P).symm w₀ = PFunctor.W.dest w₀ := by cases w₀; rfl
theorem wTypeLambekEquiv_symm_eq_toSigma (P : PFunctor.{u, v}) (w₀ : WType P.B) :
    (wTypeLambekEquiv P).symm w₀ =
      PFunctor.Obj.mk (WType.toSigma w₀).1 (WType.toSigma w₀).2 := by cases w₀; rfl

/-- Algebra isomorphism `pObjAlgebra (initialWAlgebra P) ≅ initialWAlgebra P`. -/
@[expose]
def wTypeLambekIso (P : PFunctor.{u, v}) :
    PFunctorAlgebra.Iso (PFunctorAlgebra.pObjAlgebra (initialWAlgebra P)) (initialWAlgebra P) where
  hom := PFunctorAlgebra.algHom (initialWAlgebra P)
  inv :=
    { toFun := (wTypeLambekEquiv P).symm
      map_alg x := by
        cases x with | mk a f =>
        simp only [PFunctorAlgebra.pObjAlgebra, initialWAlgebra, wTypeLambekEquiv_symm_mk]
        congr 1; funext i; exact (wTypeLambekEquiv_apply_symm_apply P (f i)).symm }
  inv_comp_hom := PFunctorAlgebra.Hom.ext' fun x ↦ by cases x; rfl
  hom_comp_inv := PFunctorAlgebra.Hom.ext' fun w₀ ↦ by cases w₀; rfl

theorem lambekLemma_initialWType_structureMap_isEquiv (P : PFunctor.{u, v}) :
    Function.Bijective (initialWAlgebra P).alg ∧
    (∀ x : P.Obj (WType P.B), (wTypeLambekEquiv P).symm ((initialWAlgebra P).alg x) = x) ∧
    (∀ w₀ : WType P.B, (initialWAlgebra P).alg ((wTypeLambekEquiv P).symm w₀) = w₀) ∧
    (∀ w₀ : WType P.B, (wTypeLambekEquiv P).symm w₀ =
      PFunctor.Obj.mk (WType.toSigma w₀).1 (WType.toSigma w₀).2) ∧
    (∀ x : P.Obj (PFunctor.W P), PFunctor.W.dest (PFunctor.W.mk x) = x) ∧
    (∀ w₀ : PFunctor.W P, PFunctor.W.mk (PFunctor.W.dest w₀) = w₀) :=
  ⟨(wTypeLambekEquiv P).bijective, fun x ↦ (wTypeLambekEquiv P).left_inv x,
   fun w₀ ↦ (wTypeLambekEquiv P).right_inv w₀, wTypeLambekEquiv_symm_eq_toSigma P,
   PFunctor.W.dest_mk, PFunctor.W.mk_dest⟩

/-- Paramorphism recursion (`primitive recursion` on `WType P.B`). -/
@[expose] def para {P : PFunctor.{u, v}} {X : Type w}
    (step : P.Obj (WType P.B × X) → X) : WType P.B → X
  | .mk a f => step (.mk a (fun i ↦ (f i, para step (f i))))
@[simp, grind =] theorem para_mk {P : PFunctor.{u, v}} {X : Type w}
    (step : P.Obj (WType P.B × X) → X) (a : P.A) (f : P.B a → WType P.B) :
    para step (WType.mk a f) = step (.mk a (fun i ↦ (f i, para step (f i)))) := rfl

/-- Auxiliary `P`-algebra on `WType P.B × X` encoding paramorphism recursion as `cata`. -/
@[expose] def paraAlg {P : PFunctor.{u, v}} {X : Type w}
    (step : P.Obj (WType P.B × X) → X) : PFunctorAlgebra.{u, v, max u v w} P where
  carrier := WType P.B × X; alg x := (WType.mk x.1 (Prod.fst ∘ x.2), step x)

theorem para_fst_cata {P : PFunctor.{u, v}} {X : Type w}
    (step : P.Obj (WType P.B × X) → X) (t : WType P.B) : (cata (paraAlg step) t).1 = t := by
  induction t with | mk a f ih => simp only [cata_mk, paraAlg]; congr 1; funext i; exact ih i

/-- Universal reduction of paramorphism recursion to a catamorphism. -/
theorem para_eq_snd_cata {P : PFunctor.{u, v}} {X : Type w}
    (step : P.Obj (WType P.B × X) → X) (t : WType P.B) :
    para step t = (cata (paraAlg step) t).2 := by
  induction t with
  | mk a f ih =>
    simp only [para_mk, cata_mk, paraAlg]
    congr 2; funext i; exact Prod.ext (para_fst_cata step (f i)).symm (ih i)

/-- Uniqueness principle for paramorphisms. -/
theorem para_unique {P : PFunctor.{u, v}} {X : Type w}
    (step : P.Obj (WType P.B × X) → X) (h : WType P.B → X)
    (hh : ∀ a (f : P.B a → WType P.B),
      h (WType.mk a f) = step (.mk a (fun i ↦ (f i, h (f i))))) (t : WType P.B) :
    h t = para step t := by
  induction t with
  | mk a f ih => rw [hh a f, para_mk]; congr 2; funext i; exact Prod.ext rfl (ih i)

end LambekAndParamorphism

section UnivariateContainerClosure

/-- Identity container `X ↦ X`. -/
@[expose] def idContainer : PFunctor.{u, v} where A := PUnit.{u + 1}; B _ := PUnit.{v + 1}
/-- Constant container `X ↦ K`. -/
@[expose] def constContainer (K : Type u) : PFunctor.{u, v} where A := K; B _ := PEmpty.{v + 1}
/-- Sum container `X ↦ P.Obj X ⊕ Q.Obj X`. -/
@[expose] def sumContainer (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) :
    PFunctor.{max u u', max v v'} where
  A := P.A ⊕ Q.A
  B := Sum.elim (fun a ↦ ULift.{v'} (P.B a)) (fun b ↦ ULift.{v} (Q.B b))
/-- Product container `X ↦ P.Obj X × Q.Obj X`. -/
@[expose] def prodContainer (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) :
    PFunctor.{max u u', max v v'} where A := P.A × Q.A; B ab := P.B ab.1 ⊕ Q.B ab.2
/-- Composition container `X ↦ P.Obj (Q.Obj X)`. -/
@[expose] def compContainer (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) :
    PFunctor.{max u' u v, max v' v} := PFunctor.comp P Q

theorem compContainer_def (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) :
    compContainer P Q = PFunctor.comp P Q := rfl

/-- Evaluation equivalence `(idContainer.Obj X) ≃ X`. -/
@[expose] def idContainerObjEquiv (X : Type w) : (idContainer.{u, v}).Obj X ≃ X where
  toFun x := x.2 PUnit.unit; invFun x := PFunctor.Obj.mk PUnit.unit (fun _ ↦ x)
  left_inv x := by rcases x with ⟨⟨⟩, f⟩; rfl
  right_inv _ := rfl
@[simp, grind =] theorem idContainerObjEquiv_apply (X : Type w) (x : (idContainer.{u, v}).Obj X) :
    idContainerObjEquiv X x = x.2 PUnit.unit := rfl
@[simp, grind =] theorem idContainerObjEquiv_symm_apply (X : Type w) (x : X) :
    (idContainerObjEquiv.{u, v} X).symm x = PFunctor.Obj.mk PUnit.unit (fun _ ↦ x) := rfl

/-- Evaluation equivalence `(constContainer K).Obj X ≃ K`. -/
@[expose] def constContainerObjEquiv (K : Type u) (X : Type w) :
    (constContainer.{u, v} K).Obj X ≃ K where
  toFun x := x.1; invFun k := PFunctor.Obj.mk k PEmpty.elim
  left_inv x := by rcases x with ⟨k, f⟩; exact congrArg (PFunctor.Obj.mk k) (funext fun e ↦ e.elim)
  right_inv _ := rfl
@[simp, grind =] theorem constContainerObjEquiv_apply (K : Type u) (X : Type w)
    (x : (constContainer.{u, v} K).Obj X) : constContainerObjEquiv K X x = x.1 := rfl
@[simp, grind =] theorem constContainerObjEquiv_symm_apply (K : Type u) (X : Type w) (k : K) :
    (constContainerObjEquiv.{u, v} K X).symm k = PFunctor.Obj.mk k PEmpty.elim := rfl

/-- Evaluation equivalence `(sumContainer P Q).Obj X ≃ P.Obj X ⊕ Q.Obj X`. -/
@[expose] def sumContainerObjEquiv (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) (X : Type w) :
    (sumContainer P Q).Obj X ≃ P.Obj X ⊕ Q.Obj X where
  toFun
    | ⟨Sum.inl a, f⟩ => Sum.inl (PFunctor.Obj.mk a (f ∘ ULift.up))
    | ⟨Sum.inr b, g⟩ => Sum.inr (PFunctor.Obj.mk b (g ∘ ULift.up))
  invFun
    | Sum.inl ⟨a, f⟩ => PFunctor.Obj.mk (Sum.inl a) (f ∘ ULift.down)
    | Sum.inr ⟨b, g⟩ => PFunctor.Obj.mk (Sum.inr b) (g ∘ ULift.down)
  left_inv x := by rcases x with ⟨a | b, f⟩ <;> rfl
  right_inv y := by rcases y with ⟨a, f⟩ | ⟨b, g⟩ <;> rfl
@[simp, grind =] theorem sumContainerObjEquiv_inl (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'})
    (X : Type w) (a : P.A) (f : (sumContainer P Q).B (Sum.inl a) → X) :
    sumContainerObjEquiv P Q X (.mk (Sum.inl a) f) =
      Sum.inl (PFunctor.Obj.mk a (f ∘ ULift.up)) := rfl
@[simp, grind =] theorem sumContainerObjEquiv_inr (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'})
    (X : Type w) (b : Q.A) (g : (sumContainer P Q).B (Sum.inr b) → X) :
    sumContainerObjEquiv P Q X (.mk (Sum.inr b) g) =
      Sum.inr (PFunctor.Obj.mk b (g ∘ ULift.up)) := rfl
@[simp, grind =] theorem sumContainerObjEquiv_symm_inl (P : PFunctor.{u, v})
    (Q : PFunctor.{u', v'}) (X : Type w) (x : P.Obj X) :
    (sumContainerObjEquiv P Q X).symm (Sum.inl x) =
      PFunctor.Obj.mk (Sum.inl x.1) (x.2 ∘ ULift.down) := by cases x; rfl
@[simp, grind =] theorem sumContainerObjEquiv_symm_inr (P : PFunctor.{u, v})
    (Q : PFunctor.{u', v'}) (X : Type w) (y : Q.Obj X) :
    (sumContainerObjEquiv P Q X).symm (Sum.inr y) =
      PFunctor.Obj.mk (Sum.inr y.1) (y.2 ∘ ULift.down) := by cases y; rfl
/-- Evaluation equivalence `(prodContainer P Q).Obj X ≃ P.Obj X × Q.Obj X`. -/
@[expose] def prodContainerObjEquiv (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) (X : Type w) :
    (prodContainer P Q).Obj X ≃ P.Obj X × Q.Obj X where
  toFun x := (PFunctor.Obj.mk x.1.1 (x.2 ∘ Sum.inl), PFunctor.Obj.mk x.1.2 (x.2 ∘ Sum.inr))
  invFun y := PFunctor.Obj.mk (y.1.1, y.2.1) (Sum.elim y.1.2 y.2.2)
  left_inv x := by
    cases x with | mk ab f => cases ab with | mk a b =>
    exact congrArg (PFunctor.Obj.mk (P := prodContainer P Q) (a, b))
      (funext fun p ↦ by cases p <;> rfl)
  right_inv y := by rcases y with ⟨⟨a, f⟩, ⟨b, g⟩⟩; rfl
@[simp, grind =] theorem prodContainerObjEquiv_apply (P : PFunctor.{u, v})
    (Q : PFunctor.{u', v'}) (X : Type w) (x : (prodContainer P Q).Obj X) :
    prodContainerObjEquiv P Q X x =
      (PFunctor.Obj.mk x.1.1 (x.2 ∘ Sum.inl), PFunctor.Obj.mk x.1.2 (x.2 ∘ Sum.inr)) := rfl
@[simp, grind =] theorem prodContainerObjEquiv_symm_apply (P : PFunctor.{u, v})
    (Q : PFunctor.{u', v'}) (X : Type w) (x : P.Obj X) (y : Q.Obj X) :
    (prodContainerObjEquiv P Q X).symm (x, y) =
      PFunctor.Obj.mk (x.1, y.1) (Sum.elim x.2 y.2) := rfl
/-- Evaluation equivalence `(compContainer P Q).Obj X ≃ P.Obj (Q.Obj X)`. -/
@[expose] def compContainerObjEquiv (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'}) (X : Type w) :
    (compContainer P Q).Obj X ≃ P.Obj (Q.Obj X) where
  toFun := PFunctor.comp.get P Q; invFun := PFunctor.comp.mk P Q
  left_inv x := by rcases x with ⟨⟨a, b⟩, f⟩; rfl
  right_inv y := by rcases y with ⟨a, f⟩; rfl
@[simp, grind =] theorem compContainerObjEquiv_apply (P : PFunctor.{u, v})
    (Q : PFunctor.{u', v'}) (X : Type w) (x : (compContainer P Q).Obj X) :
    compContainerObjEquiv P Q X x = PFunctor.comp.get P Q x := rfl
@[simp, grind =] theorem compContainerObjEquiv_symm_apply (P : PFunctor.{u, v})
    (Q : PFunctor.{u', v'}) (X : Type w) (y : P.Obj (Q.Obj X)) :
    (compContainerObjEquiv P Q X).symm y = PFunctor.comp.mk P Q y := rfl

theorem idContainerObjEquiv_naturality {X : Type w} {Y : Type z} (f : X → Y)
    (x : (idContainer.{u, v}).Obj X) :
    idContainerObjEquiv Y (idContainer.map f x) = f (idContainerObjEquiv X x) := rfl
theorem constContainerObjEquiv_naturality (K : Type u) {X : Type w} {Y : Type z} (f : X → Y)
    (x : (constContainer.{u, v} K).Obj X) :
    constContainerObjEquiv K Y ((constContainer K).map f x) = constContainerObjEquiv K X x := rfl
theorem sumContainerObjEquiv_naturality (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'})
    {X : Type w} {Y : Type z} (f : X → Y) (x : (sumContainer P Q).Obj X) :
    sumContainerObjEquiv P Q Y ((sumContainer P Q).map f x) =
      Sum.map (P.map f) (Q.map f) (sumContainerObjEquiv P Q X x) := by
  rcases x with ⟨a | b, g⟩ <;> rfl
theorem prodContainerObjEquiv_naturality (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'})
    {X : Type w} {Y : Type z} (f : X → Y) (x : (prodContainer P Q).Obj X) :
    prodContainerObjEquiv P Q Y ((prodContainer P Q).map f x) =
      Prod.map (P.map f) (Q.map f) (prodContainerObjEquiv P Q X x) := rfl
theorem compContainerObjEquiv_naturality (P : PFunctor.{u, v}) (Q : PFunctor.{u', v'})
    {X : Type w} {Y : Type z} (f : X → Y) (x : (compContainer P Q).Obj X) :
    compContainerObjEquiv P Q Y ((compContainer P Q).map f x) =
      P.map (Q.map f) (compContainerObjEquiv P Q X x) := by rcases x with ⟨⟨a, b⟩, g⟩; rfl

private def ofCategoryPoly (P : CategoryTheory.PolynomialFunctor.{u, v}) : PFunctor.{u, v} where
  A := P.pos; B := P.dir

private theorem categoryPoly_yon_const_prod_coprod_coherent (K : Type u)
    (P Q : CategoryTheory.PolynomialFunctor.{u, u}) (X : Type w) :
    Nonempty ((idContainer.{u, u}).Obj X ≃
        (CategoryTheory.PolynomialFunctor.yon.{u, u}).evalObj X) ∧
    Nonempty ((constContainer.{u, u} K).Obj X ≃
        (CategoryTheory.PolynomialFunctor.const.{u, u} K).evalObj X) ∧
    Nonempty ((sumContainer (ofCategoryPoly P) (ofCategoryPoly Q)).Obj X ≃
        (CategoryTheory.PolynomialFunctor.coprod P Q).evalObj X) ∧
    Nonempty ((prodContainer (ofCategoryPoly P) (ofCategoryPoly Q)).Obj X ≃
        (CategoryTheory.PolynomialFunctor.prod P Q).evalObj X) := by
  let eP : (ofCategoryPoly P).Obj X ≃ P.evalObj X := Equiv.sigmaCongrRight fun _ ↦ Equiv.refl _
  let eQ : (ofCategoryPoly Q).Obj X ≃ Q.evalObj X := Equiv.sigmaCongrRight fun _ ↦ Equiv.refl _
  exact
    ⟨⟨(idContainerObjEquiv X).trans (CategoryTheory.PolynomialFunctor.evalObjYonEquiv X).symm⟩,
     ⟨(constContainerObjEquiv K X).trans
       (CategoryTheory.PolynomialFunctor.evalObjConstEquiv K X).symm⟩,
     ⟨((sumContainerObjEquiv _ _ X).trans (Equiv.sumCongr eP eQ)).trans
       (CategoryTheory.PolynomialFunctor.evalObjCoprodEquiv P Q X).symm⟩,
     ⟨((prodContainerObjEquiv _ _ X).trans (Equiv.prodCongr eP eQ)).trans
       (CategoryTheory.PolynomialFunctor.evalObjProdEquiv P Q X).symm⟩⟩

end UnivariateContainerClosure

section IndexedContainers

/-- An indexed container from index type `I` to index type `J`. -/
@[pp_with_univ]
structure IndexedContainer (I : Type u) (J : Type v) : Type (max u v (w + 1) (z + 1)) where
  /-- Family of shapes indexed by output index `J`. -/
  Shape : J → Type w
  /-- Family of position types for each output index and shape. -/
  Pos : ∀ j : J, Shape j → Type z
  /-- Target index in `I` assigned to each position. -/
  next : ∀ (j : J) (s : Shape j), Pos j s → I

namespace IndexedContainer

/-- Extension functor `C.Obj X j` evaluating an indexed container on an `I`-family `X`. -/
@[expose] def Obj {I : Type u} {J : Type v} (C : IndexedContainer.{u, v, w, z} I J)
    (X : I → Type u') (j : J) : Type (max w z u') :=
  Σ s : C.Shape j, ∀ p : C.Pos j s, X (C.next j s p)
/-- Functorial action `C.map f` of an indexed container on an `I`-indexed map `f`. -/
@[expose] def map {I : Type u} {J : Type v} (C : IndexedContainer.{u, v, w, z} I J)
    {X : I → Type u'} {Y : I → Type v'} (f : ∀ i : I, X i → Y i) {j : J} :
    C.Obj X j → C.Obj Y j
  | ⟨s, g⟩ => ⟨s, fun p ↦ f (C.next j s p) (g p)⟩
@[simp, grind =] theorem map_mk {I : Type u} {J : Type v} (C : IndexedContainer.{u, v, w, z} I J)
    {X : I → Type u'} {Y : I → Type v'} (f : ∀ i : I, X i → Y i) {j : J}
    (s : C.Shape j) (g : ∀ p : C.Pos j s, X (C.next j s p)) :
    C.map f (j := j) ⟨s, g⟩ = ⟨s, fun p ↦ f (C.next j s p) (g p)⟩ := rfl
@[simp, grind =] theorem id_map {I : Type u} {J : Type v} (C : IndexedContainer.{u, v, w, z} I J)
    {X : I → Type u'} {j : J} (x : C.Obj X j) :
    C.map (fun _ ↦ _root_.id) (j := j) x = x := by cases x; rfl
@[simp, grind =] theorem map_map {I : Type u} {J : Type v} (C : IndexedContainer.{u, v, w, z} I J)
    {X : I → Type u'} {Y : I → Type v'} {Z : I → Type w'}
    (f : ∀ i : I, X i → Y i) (g : ∀ i : I, Y i → Z i) {j : J} (x : C.Obj X j) :
    C.map g (C.map f (j := j) x) = C.map (fun i x ↦ g i (f i x)) (j := j) x := by cases x; rfl
end IndexedContainer

/-- Identity indexed container on index type `I`. -/
@[expose] def idIndexedContainer (I : Type u) : IndexedContainer.{u, u, w, z} I I where
  Shape _ := PUnit.{w + 1}; Pos _ _ := PUnit.{z + 1}; next i _ _ := i
/-- Evaluation equivalence `(idIndexedContainer I).Obj X i ≃ X i`. -/
@[expose] def idIndexedContainerObjEquiv (I : Type u) (X : I → Type u') (i : I) :
    (idIndexedContainer.{u, w, z} I).Obj X i ≃ X i where
  toFun x := x.2 PUnit.unit; invFun x := ⟨PUnit.unit, fun _ ↦ x⟩
  left_inv x := by rcases x with ⟨⟨⟩, f⟩; rfl
  right_inv _ := rfl
@[simp, grind =] theorem idIndexedContainerObjEquiv_apply (I : Type u) (X : I → Type u') (i : I)
    (x : (idIndexedContainer.{u, w, z} I).Obj X i) :
    idIndexedContainerObjEquiv I X i x = x.2 PUnit.unit := rfl
@[simp, grind =] theorem idIndexedContainerObjEquiv_symm_apply (I : Type u) (X : I → Type u')
    (i : I) (x : X i) :
    (idIndexedContainerObjEquiv.{u, w, z} I X i).symm x = ⟨PUnit.unit, fun _ ↦ x⟩ := rfl
theorem idIndexedContainerObjEquiv_naturality (I : Type u) {X : I → Type u'} {Y : I → Type v'}
    (f : ∀ i : I, X i → Y i) (i : I) (x : (idIndexedContainer.{u, w, z} I).Obj X i) :
    idIndexedContainerObjEquiv I Y i ((idIndexedContainer.{u, w, z} I).map f (j := i) x) =
      f i (idIndexedContainerObjEquiv I X i x) := rfl

/-- Composition `C ∘ D` of two indexed containers. -/
@[expose] def compIndexedContainer {I₁ : Type u} {I₂ : Type v} {I₃ : Type u'}
    (C : IndexedContainer.{v, u', w, z} I₂ I₃) (D : IndexedContainer.{u, v, w', z'} I₁ I₂) :
    IndexedContainer.{u, u', max w z w', max z z'} I₁ I₃ where
  Shape i₃ := Σ s : C.Shape i₃, ∀ p : C.Pos i₃ s, D.Shape (C.next i₃ s p)
  Pos i₃ st := Σ p : C.Pos i₃ st.1, D.Pos (C.next i₃ st.1 p) (st.2 p)
  next i₃ st pq := D.next (C.next i₃ st.1 pq.1) (st.2 pq.1) pq.2
/-- Evaluation equivalence `(compIndexedContainer C D).Obj X i₃ ≃ C.Obj (D.Obj X) i₃`. -/
@[expose] def compIndexedContainerObjEquiv {I₁ : Type u} {I₂ : Type v} {I₃ : Type u'}
    (C : IndexedContainer.{v, u', w, z} I₂ I₃)
    (D : IndexedContainer.{u, v, w', z'} I₁ I₂) (X : I₁ → Type v') (i₃ : I₃) :
    (compIndexedContainer C D).Obj X i₃ ≃ C.Obj (D.Obj X) i₃ where
  toFun | ⟨⟨s, t⟩, val⟩ => ⟨s, fun p ↦ ⟨t p, fun q ↦ val ⟨p, q⟩⟩⟩
  invFun | ⟨s, g⟩ => ⟨⟨s, fun p ↦ (g p).1⟩, fun pq ↦ (g pq.1).2 pq.2⟩
  left_inv x := by rcases x with ⟨⟨s, t⟩, val⟩; rfl
  right_inv y := by rcases y with ⟨s, g⟩; rfl
@[simp, grind =] theorem compIndexedContainerObjEquiv_apply {I₁ : Type u} {I₂ : Type v}
    {I₃ : Type u'} (C : IndexedContainer.{v, u', w, z} I₂ I₃)
    (D : IndexedContainer.{u, v, w', z'} I₁ I₂) (X : I₁ → Type v') (i₃ : I₃)
    (x : (compIndexedContainer C D).Obj X i₃) :
    compIndexedContainerObjEquiv C D X i₃ x =
      ⟨x.1.1, fun p ↦ ⟨x.1.2 p, fun q ↦ x.2 ⟨p, q⟩⟩⟩ := by rcases x with ⟨⟨s, t⟩, val⟩; rfl
@[simp, grind =] theorem compIndexedContainerObjEquiv_symm_apply {I₁ : Type u} {I₂ : Type v}
    {I₃ : Type u'} (C : IndexedContainer.{v, u', w, z} I₂ I₃)
    (D : IndexedContainer.{u, v, w', z'} I₁ I₂) (X : I₁ → Type v') (i₃ : I₃)
    (y : C.Obj (D.Obj X) i₃) :
    (compIndexedContainerObjEquiv C D X i₃).symm y =
      ⟨⟨y.1, fun p ↦ (y.2 p).1⟩, fun pq ↦ (y.2 pq.1).2 pq.2⟩ := by rcases y with ⟨s, g⟩; rfl

theorem compIndexedContainerObjEquiv_naturality {I₁ : Type u} {I₂ : Type v} {I₃ : Type u'}
    (C : IndexedContainer.{v, u', w, z} I₂ I₃) (D : IndexedContainer.{u, v, w', z'} I₁ I₂)
    {X : I₁ → Type v'} {Y : I₁ → Type w'} (f : ∀ i₁ : I₁, X i₁ → Y i₁) (i₃ : I₃)
    (x : (compIndexedContainer C D).Obj X i₃) :
    compIndexedContainerObjEquiv C D Y i₃ ((compIndexedContainer C D).map f (j := i₃) x) =
      C.map (fun _ ↦ D.map f) (j := i₃) (compIndexedContainerObjEquiv C D X i₃ x) := by
  rcases x with ⟨⟨s, t⟩, val⟩; rfl

/-- An algebra for an indexed endocontainer `C : IndexedContainer I I`. -/
@[pp_with_univ]
structure IndexedAlgebra {I : Type u} (C : IndexedContainer.{u, u, w, z} I I) :
    Type (max u w z (u' + 1)) where
  /-- Underlying `I`-indexed carrier family. -/
  carrier : I → Type u'
  /-- Indexed algebra structure map `C.Obj carrier i → carrier i`. -/
  alg : ∀ i : I, C.Obj carrier i → carrier i

namespace IndexedAlgebra

variable {I : Type u} {C : IndexedContainer.{u, u, w, z} I I}

/-- A homomorphism between two `C`-algebras `A` and `B`. -/
@[ext, pp_with_univ]
structure Hom (A : IndexedAlgebra.{u, w, z, u'} C) (B : IndexedAlgebra.{u, w, z, v'} C) :
    Type (max u w z u' v') where
  /-- Componentwise map between `I`-indexed carriers. -/
  toFun : ∀ i : I, A.carrier i → B.carrier i
  map_alg : ∀ (i : I) (x : C.Obj A.carrier i),
    toFun i (A.alg i x) = B.alg i (C.map toFun (j := i) x)

theorem Hom.ext' {A : IndexedAlgebra.{u, w, z, u'} C} {B : IndexedAlgebra.{u, w, z, v'} C}
    {f g : Hom A B} (h : ∀ i (a : A.carrier i), f.toFun i a = g.toFun i a) : f = g :=
  Hom.ext (funext fun i ↦ funext (h i))

/-- Identity homomorphism on an indexed `C`-algebra `A`. -/
@[expose] def Hom.id (A : IndexedAlgebra.{u, w, z, u'} C) : Hom A A where
  toFun _ := _root_.id; map_alg i x := by simp

/-- Composition `g.comp f` of indexed `C`-algebra homomorphisms. -/
@[expose] def Hom.comp {A : IndexedAlgebra.{u, w, z, u'} C} {B : IndexedAlgebra.{u, w, z, v'} C}
    {D : IndexedAlgebra.{u, w, z, w'} C} (g : Hom B D) (f : Hom A B) : Hom A D where
  toFun i := g.toFun i ∘ f.toFun i
  map_alg i x := by
    change g.toFun i (f.toFun i (A.alg i x)) = D.alg i (C.map (fun i x ↦ g.toFun i (f.toFun i x)) x)
    rw [f.map_alg, g.map_alg, IndexedContainer.map_map]

section HomSimp
variable {A : IndexedAlgebra.{u, w, z, u'} C} {B : IndexedAlgebra.{u, w, z, v'} C}
  {D : IndexedAlgebra.{u, w, z, w'} C} {E : IndexedAlgebra.{u, w, z, z'} C}
@[simp, grind =] theorem Hom.id_toFun (A : IndexedAlgebra.{u, w, z, u'} C) (i : I)
    (a : A.carrier i) : (Hom.id A).toFun i a = a := rfl
@[simp, grind =] theorem Hom.comp_toFun (g : Hom B D) (f : Hom A B) (i : I) (a : A.carrier i) :
    (g.comp f).toFun i a = g.toFun i (f.toFun i a) := rfl
@[simp, grind =] theorem Hom.id_comp (f : Hom A B) : (Hom.id B).comp f = f :=
  Hom.ext' fun _ _ ↦ rfl
@[simp, grind =] theorem Hom.comp_id (f : Hom A B) : f.comp (Hom.id A) = f :=
  Hom.ext' fun _ _ ↦ rfl
@[simp, grind =] theorem Hom.comp_assoc (h : Hom D E) (g : Hom B D) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := Hom.ext' fun _ _ ↦ rfl
end HomSimp

/-- An isomorphism of indexed `C`-algebras consisting of mutually inverse homomorphisms. -/
@[ext, pp_with_univ]
structure Iso (A : IndexedAlgebra.{u, w, z, u'} C) (B : IndexedAlgebra.{u, w, z, v'} C) :
    Type (max u w z u' v') where
  /-- Forward indexed algebra homomorphism. -/
  hom : Hom A B
  /-- Inverse indexed algebra homomorphism. -/
  inv : Hom B A
  inv_comp_hom : inv.comp hom = Hom.id A
  hom_comp_inv : hom.comp inv = Hom.id B

/-- Componentwise carrier equivalence induced by an indexed algebra isomorphism. -/
@[expose] def Iso.toEquiv {A : IndexedAlgebra.{u, w, z, u'} C}
    {B : IndexedAlgebra.{u, w, z, v'} C} (e : Iso A B) (i : I) : A.carrier i ≃ B.carrier i where
  toFun := e.hom.toFun i; invFun := e.inv.toFun i
  left_inv a := congrFun (congrFun (congrArg Hom.toFun e.inv_comp_hom) i) a
  right_inv b := congrFun (congrFun (congrArg Hom.toFun e.hom_comp_inv) i) b

/-- Induced indexed `C`-algebra on `C.Obj A.carrier` with structure map `C.map A.alg`. -/
@[expose] def cObjAlgebra (A : IndexedAlgebra.{u, w, z, u'} C) :
    IndexedAlgebra.{u, w, z, max w z u'} C where
  carrier := C.Obj A.carrier; alg i x := C.map A.alg (j := i) x

end IndexedAlgebra

section IndexedInitial
variable {I : Type u} (C : IndexedContainer.{u, u, w, z} I I)

/-- Initial indexed `C`-algebra on `DWType C.Shape C.Pos C.next`. -/
@[expose] def initialDWAlgebra : IndexedAlgebra.{u, w, z, max u w z} C where
  carrier := DWType C.Shape C.Pos C.next; alg i x := DWType.mk i x.1 x.2

/-- Indexed structural catamorphism from `DWType C.Shape C.Pos C.next` into `A`. -/
@[expose] def indexedCata {C : IndexedContainer.{u, u, w, z} I I}
    (A : IndexedAlgebra.{u, w, z, u'} C) {i : I} :
    DWType C.Shape C.Pos C.next i → A.carrier i :=
  DWType.elim (fun i _ ↦ A.carrier i) (fun i s _ ih ↦ A.alg i ⟨s, ih⟩)
@[simp, grind =] theorem indexedCata_mk {C : IndexedContainer.{u, u, w, z} I I}
    (A : IndexedAlgebra.{u, w, z, u'} C) (i : I) (s : C.Shape i)
    (f : ∀ p : C.Pos i s, DWType C.Shape C.Pos C.next (C.next i s p)) :
    indexedCata A (DWType.mk i s f) = A.alg i ⟨s, fun p ↦ indexedCata A (f p)⟩ := rfl

/-- Canonical indexed homomorphism `initialDWAlgebra C ⟶ A` induced by `indexedCata A`. -/
@[expose] def indexedCataHom {C : IndexedContainer.{u, u, w, z} I I}
    (A : IndexedAlgebra.{u, w, z, u'} C) : IndexedAlgebra.Hom (initialDWAlgebra C) A where
  toFun _ := indexedCata A; map_alg i x := by cases x; rfl
@[simp, grind =] theorem indexedCataHom_toFun {C : IndexedContainer.{u, u, w, z} I I}
    (A : IndexedAlgebra.{u, w, z, u'} C) (i : I) (t : DWType C.Shape C.Pos C.next i) :
    (indexedCataHom A).toFun i t = indexedCata A t := rfl

theorem indexedCata_unique {C : IndexedContainer.{u, u, w, z} I I}
    {A : IndexedAlgebra.{u, w, z, u'} C}
    (f : IndexedAlgebra.Hom (initialDWAlgebra C) A) : f = indexedCataHom A := by
  refine IndexedAlgebra.Hom.ext' fun i t ↦ ?_
  induction t with
  | mk i s g ih =>
    have hstep := f.map_alg i ⟨s, g⟩
    change f.toFun i (DWType.mk i s g) = A.alg i ⟨s, fun p ↦ f.toFun (C.next i s p) (g p)⟩ at hstep
    rw [hstep, indexedCataHom_toFun, indexedCata_mk]; congr 2; funext p; exact ih p

instance instUniqueHomInitialDWAlgebra (A : IndexedAlgebra.{u, w, z, u'} C) :
    Unique (IndexedAlgebra.Hom (initialDWAlgebra C) A) where
  default := indexedCataHom A; uniq := indexedCata_unique

theorem indexedCata_fusion {C : IndexedContainer.{u, u, w, z} I I}
    {A : IndexedAlgebra.{u, w, z, u'} C} {B : IndexedAlgebra.{u, w, z, v'} C}
    (f : IndexedAlgebra.Hom A B) {i : I} (t : DWType C.Shape C.Pos C.next i) :
    f.toFun i (indexedCata A t) = indexedCata B t := by
  have h := indexedCata_unique (f.comp (indexedCataHom A))
  exact congrFun (congrFun (congrArg IndexedAlgebra.Hom.toFun h) i) t

/-- Concrete Lambek equivalence for the initial indexed `C`-algebra `DWType`. -/
@[expose] def indexedLambekEquiv (i : I) :
    C.Obj (DWType C.Shape C.Pos C.next) i ≃ DWType C.Shape C.Pos C.next i where
  toFun x := DWType.mk i x.1 x.2
  invFun t := ⟨DWType.node t, DWType.branches t⟩
  left_inv x := by cases x; rfl
  right_inv t := by cases t; rfl
@[simp, grind =] theorem indexedLambekEquiv_apply (i : I)
    (x : C.Obj (DWType C.Shape C.Pos C.next) i) :
    indexedLambekEquiv C i x = DWType.mk i x.1 x.2 := rfl
@[simp, grind =] theorem indexedLambekEquiv_symm_apply (i : I)
    (t : DWType C.Shape C.Pos C.next i) :
    (indexedLambekEquiv C i).symm t = ⟨DWType.node t, DWType.branches t⟩ := rfl

/-- Indexed algebra isomorphism `cObjAlgebra (initialDWAlgebra C) ≅ initialDWAlgebra C`. -/
@[expose] def indexedLambekIso :
    IndexedAlgebra.Iso (IndexedAlgebra.cObjAlgebra (initialDWAlgebra C)) (initialDWAlgebra C) where
  hom := { toFun i x := DWType.mk i x.1 x.2, map_alg _ _ := rfl }
  inv :=
    { toFun i t := (indexedLambekEquiv C i).symm t
      map_alg i x := by
        cases x with | mk s f =>
        simp only [IndexedAlgebra.cObjAlgebra, initialDWAlgebra, indexedLambekEquiv_symm_apply]
        congr 2; funext p
        exact ((indexedLambekEquiv C (C.next i s p)).right_inv (f p)).symm }
  inv_comp_hom := IndexedAlgebra.Hom.ext' fun i x ↦ by cases x; rfl
  hom_comp_inv := IndexedAlgebra.Hom.ext' fun i t ↦ by
    change indexedLambekEquiv C i ((indexedLambekEquiv C i).symm t) = t
    exact (indexedLambekEquiv C i).right_inv t

end IndexedInitial

/-- View a univariate `PFunctor` as a singleton-indexed `IndexedContainer`. -/
abbrev ofPFunctor (P : PFunctor.{u, u}) :
    IndexedContainer.{u, u, u, u} PUnit.{u + 1} PUnit.{u + 1} where
  Shape _ := P.A; Pos _ a := P.B a; next _ _ _ := PUnit.unit

/-- Equivalence between `DWType` over `ofPFunctor P` and `WType P.B`. -/
@[expose] def ofPFunctorDWTypeEquivWType (P : PFunctor.{u, u}) :
    DWType (ofPFunctor P).Shape (ofPFunctor P).Pos (ofPFunctor P).next PUnit.unit ≃ WType P.B :=
  DWType.equivWType P.B
@[simp, grind =] theorem ofPFunctorDWTypeEquivWType_mk (P : PFunctor.{u, u}) (a : P.A)
    (f : P.B a → DWType (ofPFunctor P).Shape (ofPFunctor P).Pos (ofPFunctor P).next PUnit.unit) :
    ofPFunctorDWTypeEquivWType P (DWType.mk PUnit.unit a f) =
      WType.mk a (fun b ↦ ofPFunctorDWTypeEquivWType P (f b)) := rfl
@[simp, grind =] theorem ofPFunctorDWTypeEquivWType_symm_mk (P : PFunctor.{u, u}) (a : P.A)
    (f : P.B a → WType P.B) :
    (ofPFunctorDWTypeEquivWType P).symm (WType.mk a f) =
      DWType.mk PUnit.unit a (fun b ↦ (ofPFunctorDWTypeEquivWType P).symm (f b)) := rfl

theorem ofPFunctor_indexedCata_eq_cata (P : PFunctor.{u, u}) (A : PFunctorAlgebra.{u, u, w} P)
    (t : DWType (ofPFunctor P).Shape (ofPFunctor P).Pos (ofPFunctor P).next PUnit.unit) :
    indexedCata (C := ofPFunctor P)
        { carrier := fun _ ↦ A.carrier, alg := fun _ x ↦ A.alg (.mk x.1 x.2) } t =
      cata A (ofPFunctorDWTypeEquivWType P t) := by
  let A_idx : IndexedAlgebra.{u, u, u, w} (ofPFunctor P) :=
    { carrier := fun _ ↦ A.carrier, alg := fun _ x ↦ A.alg (.mk x.1 x.2) }
  change indexedCata A_idx t = cata A (ofPFunctorDWTypeEquivWType P t)
  suffices h : ∀ (u₀ : PUnit.{u + 1})
      (s : DWType (ofPFunctor P).Shape (ofPFunctor P).Pos (ofPFunctor P).next u₀),
      match u₀ with
      | PUnit.unit => indexedCata A_idx s = cata A (ofPFunctorDWTypeEquivWType P s) from
    h PUnit.unit t
  intro u₀ s
  induction s with
  | mk u₁ a f ih =>
    cases u₁; dsimp only; rw [indexedCata_mk, ofPFunctorDWTypeEquivWType_mk, cata_mk]
    dsimp only [A_idx]; congr 2; funext b; exact ih b

section MuContainerClosure

section MuBase
variable {I : Type u} {J : Type v} (C : IndexedContainer.{max u v, v, w, z} (I ⊕ J) J)

/-- Recursive branch positions of `C` pointing into `J` via `Sum.inr`. -/
@[expose] def MuRecPos (j : J) (s : C.Shape j) : Type (max v z) :=
  Σ p : C.Pos j s, { j' : J // C.next j s p = Sum.inr j' }

/-- Shape tree of recursive `C`-nodes for the `μ`-fixed point container. -/
abbrev MuShape (j : J) : Type (max v w z) :=
  DWType C.Shape (MuRecPos C) (fun _ _ b ↦ b.2.1) j

/-- Leaf paths through a shape tree `t : MuShape C j` terminating at an `I`-index. -/
inductive MuPath : ∀ {j : J}, MuShape C j → Type (max u v w z) where
  | here {j : J} (s : C.Shape j) (f : ∀ b : MuRecPos C j s, MuShape C b.2.1)
      (p : C.Pos j s) (i : I) (hi : C.next j s p = Sum.inl i) : MuPath (DWType.mk j s f)
  | step {j : J} (s : C.Shape j) (f : ∀ b : MuRecPos C j s, MuShape C b.2.1)
      (b : MuRecPos C j s) (q : MuPath (f b)) : MuPath (DWType.mk j s f)

/-- Target index in `I` reached at the end of a `MuPath`. -/
@[expose] def muPathNext : ∀ {j : J} {t : MuShape C j}, MuPath C t → I
  | _, _, .here _ _ _ i _ => i | _, _, .step _ _ _ q => muPathNext q
@[simp, grind =] theorem muPathNext_here {j : J} (s : C.Shape j)
    (f : ∀ b : MuRecPos C j s, MuShape C b.2.1) (p : C.Pos j s) (i : I)
    (hi : C.next j s p = Sum.inl i) : muPathNext C (MuPath.here s f p i hi) = i := rfl
@[simp, grind =] theorem muPathNext_step {j : J} (s : C.Shape j)
    (f : ∀ b : MuRecPos C j s, MuShape C b.2.1) (b : MuRecPos C j s) (q : MuPath C (f b)) :
    muPathNext C (MuPath.step s f b q) = muPathNext C q := rfl

/-- Initial `μ`-fixed point closure turning `C : IndexedContainer (I ⊕ J) J` into `I ◁ J`. -/
@[expose] def muContainer : IndexedContainer.{u, v, max v w z, max u v w z} I J where
  Shape := MuShape C; Pos _ t := MuPath C t; next _ _ q := muPathNext C q

/-- Inductive fixed-point tree type `MuTree C X j` generated by `C` over `X`. -/
inductive MuTree (X : I → Type u') : J → Type (max u v w z u') where
  | mk (j : J) (s : C.Shape j)
      (leaf : ∀ (p : C.Pos j s) (i : I), C.next j s p = Sum.inl i → X i)
      (branch : ∀ (p : C.Pos j s) (j' : J), C.next j s p = Sum.inr j' → MuTree X j') : MuTree X j

/-- Functorial action on `MuTree C` induced by an `I`-indexed map `f : ∀ i, X i → Y i`. -/
@[expose] def MuTree.map {X : I → Type u'} {Y : I → Type v'}
    (f : ∀ i : I, X i → Y i) : ∀ {j : J}, MuTree C X j → MuTree C Y j
  | _, .mk j s leaf branch =>
    MuTree.mk j s (fun p i hi ↦ f i (leaf p i hi))
      (fun p j' hj' ↦ MuTree.map f (branch p j' hj'))

/-- Case-analysis eliminator on root `MuPath` constructors `.here` and `.step`. -/
@[expose] def muPathCasesOn {C : IndexedContainer.{max u v, v, w, z} (I ⊕ J) J} {X : I → Type u'}
    {j : J} {s : C.Shape j} {f : ∀ b : MuRecPos C j s, MuShape C b.2.1}
    (gLeaf : ∀ (p : C.Pos j s) (i : I), C.next j s p = Sum.inl i → X i)
    (gStep : ∀ (b : MuRecPos C j s) (q : MuPath C (f b)), X (muPathNext C q)) :
    ∀ q : MuPath C (DWType.mk j s f), X (muPathNext C q)
  | .here _ _ p i hi => gLeaf p i hi | .step _ _ b q => gStep b q

/-- Convert a `muContainer` extension element into a `MuTree`. -/
@[expose] def muContainerObjToMuTree (X : I → Type u') :
    ∀ {j : J} (t : MuShape C j), (∀ q : MuPath C t, X (muPathNext C q)) → MuTree C X j
  | j, .mk _ s f, val =>
    MuTree.mk j s (fun p i hi ↦ val (MuPath.here s f p i hi))
      (fun p j' hj' ↦ muContainerObjToMuTree X (f ⟨p, ⟨j', hj'⟩⟩)
        (fun q ↦ val (MuPath.step s f ⟨p, ⟨j', hj'⟩⟩ q)))

/-- Convert a `MuTree` into an element of `(muContainer C).Obj X j`. -/
@[expose] def muTreeToMuObj (X : I → Type u') :
    ∀ {j : J}, MuTree C X j → (muContainer C).Obj X j
  | j, .mk _ s leaf branch =>
    ⟨DWType.mk j s (fun b ↦ (muTreeToMuObj X (branch b.1 b.2.1 b.2.2)).1),
     muPathCasesOn leaf (fun b q ↦ (muTreeToMuObj X (branch b.1 b.2.1 b.2.2)).2 q)⟩

private theorem muObj_ext_step {C : IndexedContainer.{max u v, v, w, z} (I ⊕ J) J}
    {X : I → Type u'} {j : J} {s : C.Shape j} {f₁ f₂ : ∀ b : MuRecPos C j s, MuShape C b.2.1}
    (hf : f₁ = f₂) (leaf : ∀ (p : C.Pos j s) (i : I), C.next j s p = Sum.inl i → X i)
    (v₁ : ∀ (b : MuRecPos C j s) (q : MuPath C (f₁ b)), X (muPathNext C q))
    (v₂ : ∀ (b : MuRecPos C j s) (q : MuPath C (f₂ b)), X (muPathNext C q))
    (hv : ∀ b : MuRecPos C j s,
      (⟨f₁ b, v₁ b⟩ : (muContainer C).Obj X b.2.1) = ⟨f₂ b, v₂ b⟩) :
    (⟨DWType.mk j s f₁, muPathCasesOn leaf v₁⟩ : (muContainer C).Obj X j) =
      ⟨DWType.mk j s f₂, muPathCasesOn leaf v₂⟩ := by
  subst hf
  have hv' : v₁ = v₂ := funext fun b ↦ funext fun q ↦
    congrFun (eq_of_heq (Sigma.mk.inj (hv b)).2) q
  subst hv'; rfl

theorem muTreeToMuObj_muContainerObjToMuTree (X : I → Type u') :
    ∀ {j : J} (t : MuShape C j) (val : ∀ q : MuPath C t, X (muPathNext C q)),
      muTreeToMuObj C X (muContainerObjToMuTree C X t val) = ⟨t, val⟩
  | j, .mk _ s f, val => by
    have ih : ∀ b : MuRecPos C j s,
        muTreeToMuObj C X (muContainerObjToMuTree C X (f b) (fun q ↦ val (.step s f b q))) =
          ⟨f b, fun q ↦ val (.step s f b q)⟩ :=
      fun b ↦ muTreeToMuObj_muContainerObjToMuTree X (f b) _
    refine (muObj_ext_step (funext fun b ↦ congrArg Sigma.fst (ih b))
      (fun p i hi ↦ val (.here s f p i hi))
      (fun b q ↦ (muTreeToMuObj C X
        (muContainerObjToMuTree C X (f b) (fun q' ↦ val (.step s f b q')))).2 q)
      (fun b q ↦ val (.step s f b q)) ih).trans ?_
    congr 1; funext q; cases q <;> rfl

theorem muContainerObjToMuTree_muTreeToMuObj (X : I → Type u') :
    ∀ {j : J} (m : MuTree C X j),
      muContainerObjToMuTree C X (muTreeToMuObj C X m).1 (muTreeToMuObj C X m).2 = m
  | _, .mk j s leaf branch => by
    simp only [muTreeToMuObj, muContainerObjToMuTree, muPathCasesOn]
    congr 1; funext p j' hj'; exact muContainerObjToMuTree_muTreeToMuObj X (branch p j' hj')

/-- Evaluation equivalence `(muContainer C).Obj X j ≃ MuTree C X j`. -/
@[expose] def muContainerObjEquiv (X : I → Type u') (j : J) :
    (muContainer C).Obj X j ≃ MuTree C X j where
  toFun x := muContainerObjToMuTree C X x.1 x.2
  invFun m := muTreeToMuObj C X m
  left_inv x := by rcases x with ⟨t, val⟩; exact muTreeToMuObj_muContainerObjToMuTree C X t val
  right_inv m := muContainerObjToMuTree_muTreeToMuObj C X m
@[simp, grind =] theorem muContainerObjEquiv_apply (X : I → Type u') {j : J} (s : C.Shape j)
    (f : ∀ b : MuRecPos C j s, MuShape C b.2.1)
    (val : ∀ q : MuPath C (DWType.mk j s f), X (muPathNext C q)) :
    muContainerObjEquiv C X j ⟨DWType.mk j s f, val⟩ =
      MuTree.mk j s (fun p i hi ↦ val (MuPath.here s f p i hi))
        (fun p j' hj' ↦ muContainerObjEquiv C X j'
          ⟨f ⟨p, ⟨j', hj'⟩⟩, fun q ↦ val (MuPath.step s f ⟨p, ⟨j', hj'⟩⟩ q)⟩) := rfl
@[simp, grind =] theorem muContainerObjEquiv_symm_mk (X : I → Type u') (j : J) (s : C.Shape j)
    (leaf : ∀ (p : C.Pos j s) (i : I), C.next j s p = Sum.inl i → X i)
    (branch : ∀ (p : C.Pos j s) (j' : J), C.next j s p = Sum.inr j' → MuTree C X j') :
    (muContainerObjEquiv C X j).symm (MuTree.mk j s leaf branch) =
      ⟨DWType.mk j s (fun b ↦ ((muContainerObjEquiv C X b.2.1).symm (branch b.1 b.2.1 b.2.2)).1),
       muPathCasesOn leaf (fun b q ↦
         ((muContainerObjEquiv C X b.2.1).symm (branch b.1 b.2.1 b.2.2)).2 q)⟩ := rfl

private theorem muContainerObjEquiv_naturality_aux
    {C : IndexedContainer.{max u v, v, w, z} (I ⊕ J) J}
    {X : I → Type u'} {Y : I → Type v'} (f : ∀ i : I, X i → Y i) :
    ∀ {j : J} (t : MuShape C j) (val : ∀ q : MuPath C t, X (muPathNext C q)),
      muContainerObjEquiv C Y j ((muContainer C).map f (j := j) ⟨t, val⟩) =
        MuTree.map C f (muContainerObjEquiv C X j ⟨t, val⟩)
  | j, .mk _ s g, val => by
    change MuTree.mk j s (fun p i hi ↦ f i (val (.here s g p i hi)))
        (fun p j' hj' ↦ muContainerObjToMuTree C Y (g ⟨p, ⟨j', hj'⟩⟩)
          (fun q ↦ f _ (val (.step s g ⟨p, ⟨j', hj'⟩⟩ q)))) =
      MuTree.mk j s (fun p i hi ↦ f i (val (.here s g p i hi)))
        (fun p j' hj' ↦ MuTree.map C f (muContainerObjToMuTree C X (g ⟨p, ⟨j', hj'⟩⟩)
          (fun q ↦ val (.step s g ⟨p, ⟨j', hj'⟩⟩ q))))
    congr 1; funext p j' hj'; exact muContainerObjEquiv_naturality_aux f (g ⟨p, ⟨j', hj'⟩⟩) _

theorem muContainerObjEquiv_naturality {X : I → Type u'} {Y : I → Type v'}
    (f : ∀ i : I, X i → Y i) {j : J} (x : (muContainer C).Obj X j) :
    muContainerObjEquiv C Y j ((muContainer C).map f (j := j) x) =
      MuTree.map C f (muContainerObjEquiv C X j x) := by
  rcases x with ⟨t, val⟩; exact muContainerObjEquiv_naturality_aux f t val

end MuBase

section MuLambek
variable {I : Type u} {J : Type v}

/-- Combine leaf and branch handlers into `Sum.elim X T k`. -/
@[expose] def muChildToSum {X : I → Type u'} {T : J → Type u'} :
    ∀ (k : I ⊕ J), (∀ i, k = Sum.inl i → X i) → (∀ j', k = Sum.inr j' → T j') → Sum.elim X T k
  | Sum.inl i, l, _ => l i rfl | Sum.inr j', _, b => b j' rfl
/-- Project leaf component out of `Sum.elim X T k` when `k = Sum.inl i`. -/
@[expose] def muSumToLeaf {X : I → Type u'} {T : J → Type u'} :
    ∀ (k : I ⊕ J), Sum.elim X T k → ∀ i, k = Sum.inl i → X i
  | Sum.inl _, x, _, h => by cases h; exact x | Sum.inr _, _, _, h => by cases h
/-- Project branch component out of `Sum.elim X T k` when `k = Sum.inr j'`. -/
@[expose] def muSumToBranch {X : I → Type u'} {T : J → Type u'} :
    ∀ (k : I ⊕ J), Sum.elim X T k → ∀ j', k = Sum.inr j' → T j'
  | Sum.inr _, t, _, h => by cases h; exact t | Sum.inl _, _, _, h => by cases h
private theorem muChildToSum_muSum {X : I → Type u'} {T : J → Type u'}
    (k : I ⊕ J) (v : Sum.elim X T k) :
    muChildToSum k (muSumToLeaf k v) (muSumToBranch k v) = v := by cases k <;> rfl
private theorem muSumToLeaf_muChildToSum {X : I → Type u'} {T : J → Type u'} (k : I ⊕ J)
    (l : ∀ i, k = Sum.inl i → X i) (b : ∀ j', k = Sum.inr j' → T j') (i : I) (hi : k = Sum.inl i) :
    muSumToLeaf k (muChildToSum k l b) i hi = l i hi := by subst hi; rfl
private theorem muSumToBranch_muChildToSum {X : I → Type u'} {T : J → Type u'} (k : I ⊕ J)
    (l : ∀ i, k = Sum.inl i → X i) (b : ∀ j', k = Sum.inr j' → T j') (j' : J)
    (hj' : k = Sum.inr j') : muSumToBranch k (muChildToSum k l b) j' hj' = b j' hj' := by
  subst hj'; rfl

/-- Lambek equivalence for the inductive fixed point `MuTree C X`. -/
@[expose] def muTreeLambekEquiv (C : IndexedContainer.{max u v, v, w, z} (I ⊕ J) J)
    (X : I → Type u') (j : J) :
    C.Obj (Sum.elim (fun i ↦ ULift.{max u v w z} (X i)) (MuTree C X)) j ≃ MuTree C X j where
  toFun x := MuTree.mk j x.1 (fun p i hi ↦ (muSumToLeaf (C.next j x.1 p) (x.2 p) i hi).down)
    (fun p j' hj' ↦ muSumToBranch (C.next j x.1 p) (x.2 p) j' hj')
  invFun | .mk _ s leaf branch => ⟨s, fun p ↦ muChildToSum (C.next j s p)
    (fun i hi ↦ ULift.up (leaf p i hi)) (fun j' hj' ↦ branch p j' hj')⟩
  left_inv x := by
    rcases x with ⟨s, g⟩; dsimp only; congr 1; funext p; exact muChildToSum_muSum _ _
  right_inv m := by
    rcases m with ⟨_, s, leaf, branch⟩; dsimp only; congr 1
    · funext p i hi; exact congrArg ULift.down (muSumToLeaf_muChildToSum _ _ _ i hi)
    · funext p j' hj'; exact muSumToBranch_muChildToSum _ _ _ j' hj'

end MuLambek

private theorem mvPFunctor_w_dest_mk_coherent {n : ℕ} (P : MvPFunctor.{u} (n + 1))
    (α : TypeVec.{u} n) (x : P (α.append1 (P.W α))) : P.wDest' (P.wMk' x) = x :=
  P.wDest'_wMk' x
private theorem freeMonad_equivWType_coherent (P : PFunctor.{u, v}) (C : Type w)
    (t : PFunctor.Free P C) : PFunctor.Free.ofWType (PFunctor.Free.toWType t) = t :=
  (PFunctor.Free.equivWType P C).left_inv t

end MuContainerClosure

end IndexedContainers

section WellFoundedSubtreeAndExtensionalInduction

section SubtreeAndExtensional

variable {P : PFunctor.{u, v}}

/-- Direct child relation `x` is a direct subtree of `y` in `WType P.B`. -/
def DirectSubtree (x y : WType P.B) : Prop := WType.IsChild x y
@[grind =] theorem directSubtree_iff (x y : WType P.B) :
    DirectSubtree x y ↔ ∃ i : P.B (PaperLib.WType.node y), PaperLib.WType.branches y i = x := by
  cases y; exact WType.isChild_mk_iff x _ _
theorem directSubtree_mk_iff (x : WType P.B) (a : P.A) (f : P.B a → WType P.B) :
    DirectSubtree x (WType.mk a f) ↔ ∃ i : P.B a, f i = x := WType.isChild_mk_iff x a f

/-- Transitive closure of `DirectSubtree` (`x` is a proper subtree of `y`). -/
def ProperSubtree (x y : WType P.B) : Prop := Relation.TransGen (WType.IsChild (β := P.B)) x y
@[simp, grind =] theorem properSubtree_iff (x y : WType P.B) :
    ProperSubtree x y ↔ Relation.TransGen (DirectSubtree (P := P)) x y := Iff.rfl
theorem properSubtree_single {x y : WType P.B} (h : DirectSubtree x y) : ProperSubtree x y :=
  Relation.TransGen.single h
theorem properSubtree_tail {x y z : WType P.B} (hxy : ProperSubtree x y) (hyz : DirectSubtree y z) :
    ProperSubtree x z := Relation.TransGen.tail hxy hyz
theorem properSubtree_trans {x y z : WType P.B} (hxy : ProperSubtree x y)
    (hyz : ProperSubtree y z) : ProperSubtree x z := Relation.TransGen.trans hxy hyz
theorem wellFounded_properSubtree (P : PFunctor.{u, v}) : WellFounded (ProperSubtree (P := P)) :=
  WType.wellFounded_transGen_isChild
theorem properSubtree_induction {Q : WType P.B → Prop}
    (ih : ∀ w₀ : WType P.B, (∀ z : WType P.B, ProperSubtree z w₀ → Q z) → Q w₀)
    (w₀ : WType P.B) : Q w₀ := (wellFounded_properSubtree P).induction w₀ ih

/-- Strict plump order on `WType P.B`. -/
def PlumpLt (x y : WType P.B) : Prop := WType.PlumpLt x y
/-- Non-strict plump order on `WType P.B`. -/
def PlumpLe (x y : WType P.B) : Prop := WType.PlumpLe x y
@[grind =] theorem plumpLt_mk_iff (t : WType P.B) (a : P.A) (f : P.B a → WType P.B) :
    PlumpLt t (WType.mk a f) ↔ ∃ i : P.B a, PlumpLe t (f i) := WType.plumpLt_mk_iff t a f
@[grind =] theorem plumpLe_mk_iff (a : P.A) (f : P.B a → WType P.B) (t : WType P.B) :
    PlumpLe (WType.mk a f) t ↔ ∀ i : P.B a, PlumpLt (f i) t := WType.plumpLe_mk_iff a f t
theorem wellFounded_plumpLt (P : PFunctor.{u, v}) : WellFounded (PlumpLt (P := P)) :=
  WType.wellFounded_plumpLt
theorem properSubtree_sub_plumpLt {x y : WType P.B} (h : ProperSubtree x y) : PlumpLt x y :=
  WType.transGen_isChild_subrelation_plumpLt h
theorem wellFounded_properSubtree_of_plumpLt (P : PFunctor.{u, v}) :
    WellFounded (ProperSubtree (P := P)) :=
  (wellFounded_plumpLt P).mono fun _ _ h ↦ properSubtree_sub_plumpLt h
theorem plumpLt_induction {Q : WType P.B → Prop}
    (ih : ∀ w₀ : WType P.B, (∀ z : WType P.B, PlumpLt z w₀ → Q z) → Q w₀)
    (w₀ : WType P.B) : Q w₀ := (wellFounded_plumpLt P).induction w₀ ih

/-- Type of unlabeled branching-structure tree isomorphisms between `x` and `y` in `WType P.B`
(identifying child branching arities recursively without constraining root labels). -/
def TreeIso (x y : WType P.B) : Type (max u v) := WType.Iso x y
/-- Construct a `TreeIso x y` from a branch-index bijection and recursive branch isomorphisms. -/
def TreeIso.mk {x y : WType P.B}
    (e : P.B (PaperLib.WType.node x) ≃ P.B (PaperLib.WType.node y))
    (h : ∀ i : P.B (PaperLib.WType.node x),
      TreeIso (PaperLib.WType.branches x i) (PaperLib.WType.branches y (e i))) :
    TreeIso x y := by cases x; cases y; exact WType.Iso.mkIso e h
/-- Root branching bijection extracted from `p : TreeIso x y`. -/
noncomputable def TreeIso.indexEquiv : ∀ {x y : WType P.B}, TreeIso x y →
    (P.B (PaperLib.WType.node x) ≃ P.B (PaperLib.WType.node y))
  | .mk _ _, .mk _ _, p => WType.Iso.indexEquiv p
/-- Subtree isomorphism on branch `i` extracted from `p : TreeIso x y`. -/
noncomputable def TreeIso.childIso : ∀ {x y : WType P.B} (p : TreeIso x y)
    (i : P.B (PaperLib.WType.node x)),
    TreeIso (PaperLib.WType.branches x i) (PaperLib.WType.branches y (p.indexEquiv i))
  | .mk _ _, .mk _ _, p, i => WType.Iso.childIso p i
theorem TreeIso.ext {x y : WType P.B} {p q : TreeIso x y} (h₁ : p.indexEquiv = q.indexEquiv)
    (h₂ : ∀ i : P.B (PaperLib.WType.node x), HEq (p.childIso i) (q.childIso i)) : p = q := by
  cases x; cases y; exact WType.Iso.ext h₁ h₂
@[simp, grind =] theorem TreeIso.indexEquiv_mk {x y : WType P.B}
    (e : P.B (PaperLib.WType.node x) ≃ P.B (PaperLib.WType.node y))
    (h : ∀ i : P.B (PaperLib.WType.node x),
      TreeIso (PaperLib.WType.branches x i) (PaperLib.WType.branches y (e i))) :
    (TreeIso.mk e h).indexEquiv = e := by
  cases x with | mk a f => cases y with | mk b g =>
    exact WType.Iso.indexEquiv_mkIso (x := WType.mk a f) (y := WType.mk b g) e h
theorem TreeIso.mk_eta {x y : WType P.B} (p : TreeIso x y) :
    TreeIso.mk p.indexEquiv p.childIso = p := by cases x; cases y; exact WType.Iso.mkIso_eta p
/-- Reflexive tree isomorphism on `x`. -/
def TreeIso.refl (x : WType P.B) : TreeIso x x := WType.Iso.refl x
/-- Symmetry of `TreeIso`. -/
def TreeIso.symm {x y : WType P.B} (p : TreeIso x y) : TreeIso y x := WType.Iso.symm p
/-- Transitivity of `TreeIso`. -/
def TreeIso.trans {x y z : WType P.B} (p : TreeIso x y) (q : TreeIso y z) : TreeIso x z :=
  WType.Iso.trans p q

/-- Tree bisimulation relation on `WType P.B`. -/
def TreeBisim (x y : WType P.B) : Prop := WType.Bisim x y
@[grind =] theorem treeBisim_mk_iff (a : P.A) (f : P.B a → WType P.B) (b : P.A)
    (g : P.B b → WType P.B) : TreeBisim (WType.mk a f) (WType.mk b g) ↔
      (∀ i : P.B a, ∃ j : P.B b, TreeBisim (f i) (g j)) ∧
      (∀ j : P.B b, ∃ i : P.B a, TreeBisim (f i) (g j)) := WType.bisim_mk_iff a f b g
theorem treeBisim_refl (x : WType P.B) : TreeBisim x x := WType.Bisim.refl x
theorem treeBisim_symm {x y : WType P.B} (h : TreeBisim x y) : TreeBisim y x := WType.Bisim.symm h
theorem treeBisim_trans {x y z : WType P.B} (hxy : TreeBisim x y) (hyz : TreeBisim y z) :
    TreeBisim x z := WType.Bisim.trans hxy hyz
/-- Setoid on `WType P.B` induced by `TreeBisim`. -/
def treeBisimSetoid (P : PFunctor.{u, v}) : Setoid (WType P.B) := WType.bisimSetoid P.B
@[simp, grind =] theorem treeBisimSetoid_rel_iff (x y : WType P.B) :
    (treeBisimSetoid P).r x y ↔ TreeBisim x y := Iff.rfl
theorem treeBisim_of_iso {x y : WType P.B} (p : TreeIso x y) : TreeBisim x y := WType.Iso.bisim p

/-- Extensionality predicate on `WType P.B` (hereditary distinctness of sibling branches). -/
def IsExtensionalTree (w₀ : WType P.B) : Prop := WType.IsExtensional w₀
theorem isExtensionalTree_mk_iff (a : P.A) (f : P.B a → WType P.B) :
    IsExtensionalTree (WType.mk a f) ↔ (∀ i : P.B a, IsExtensionalTree (f i)) ∧
      (∀ i₁ i₂ : P.B a, Nonempty (TreeIso (f i₁) (f i₂)) → i₁ = i₂) := by
  rw [IsExtensionalTree, WType.isExtensional_mk_iff, and_comm]
  exact and_congr_right fun hch ↦ WType.isChildEmbedding_iff_forall_iso_imp_eq hch
theorem isExtensionalTree_iff (w₀ : WType P.B) :
    IsExtensionalTree w₀ ↔
      (∀ i : P.B (PaperLib.WType.node w₀),
        IsExtensionalTree (PaperLib.WType.branches w₀ i)) ∧
      (∀ i₁ i₂ : P.B (PaperLib.WType.node w₀),
        Nonempty (TreeIso (PaperLib.WType.branches w₀ i₁)
          (PaperLib.WType.branches w₀ i₂)) → i₁ = i₂) := by
  cases w₀; exact isExtensionalTree_mk_iff _ _
theorem isExtensionalTree_of_iso {x y : WType P.B} (hx : IsExtensionalTree x)
    (p : TreeIso x y) : IsExtensionalTree y := WType.IsExtensional.of_iso hx p
theorem isExtensionalTree_subsingleton_iso {x y : WType P.B}
    (hx : IsExtensionalTree x) (hy : IsExtensionalTree y) : Subsingleton (TreeIso x y) :=
  WType.IsExtensional.subsingleton_iso hx hy
theorem treeBisim_nonempty_iso_of_isExtensional {x y : WType P.B}
    (hx : IsExtensionalTree x) (hy : IsExtensionalTree y) (h : TreeBisim x y) :
    Nonempty (TreeIso x y) := WType.IsExtensional.nonempty_iso_of_bisim hx hy h
theorem treeBisim_iff_nonempty_iso_of_isExtensional {x y : WType P.B}
    (hx : IsExtensionalTree x) (hy : IsExtensionalTree y) :
    TreeBisim x y ↔ Nonempty (TreeIso x y) := WType.IsExtensional.bisim_iff_nonempty_iso hx hy

/-- Bisimulation-invariant inductive congruence for catamorphisms. -/
theorem cata_bisim_congruence (A : PFunctorAlgebra.{u, v, w} P)
    (R : A.carrier → A.carrier → Prop)
    (hR : ∀ (a : P.A) (f : P.B a → A.carrier) (b : P.A) (g : P.B b → A.carrier),
      (∀ i : P.B a, ∃ j : P.B b, R (f i) (g j)) →
      (∀ j : P.B b, ∃ i : P.B a, R (f i) (g j)) → R (A.alg (.mk a f)) (A.alg (.mk b g)))
    {x y : WType P.B} (hxy : TreeBisim x y) : R (cata A x) (cata A y) := by
  induction x generalizing y with | mk a f ih => cases y with | mk b g =>
    obtain ⟨h₁, h₂⟩ := (treeBisim_mk_iff a f b g).mp hxy
    simp only [cata_mk]
    exact hR a (fun i ↦ cata A (f i)) b (fun j ↦ cata A (g j))
      (fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, ih i hij⟩) (fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, ih i hij⟩)
theorem wType_bisim_quotient_mk_congr (a : P.A) (f : P.B a → WType P.B) (b : P.A)
    (g : P.B b → WType P.B)
    (h₁ : ∀ i : P.B a, ∃ j : P.B b,
      Quotient.mk (treeBisimSetoid P) (f i) = Quotient.mk (treeBisimSetoid P) (g j))
    (h₂ : ∀ j : P.B b, ∃ i : P.B a,
      Quotient.mk (treeBisimSetoid P) (f i) = Quotient.mk (treeBisimSetoid P) (g j)) :
    Quotient.mk (treeBisimSetoid P) (WType.mk a f) =
      Quotient.mk (treeBisimSetoid P) (WType.mk b g) :=
  Quotient.sound ((treeBisimSetoid_rel_iff _ _).mpr ((treeBisim_mk_iff a f b g).mpr
    ⟨fun i ↦ let ⟨j, h⟩ := h₁ i; ⟨j, (treeBisimSetoid_rel_iff _ _).mp (Quotient.exact h)⟩,
     fun j ↦ let ⟨i, h⟩ := h₂ j; ⟨i, (treeBisimSetoid_rel_iff _ _).mp (Quotient.exact h)⟩⟩))
theorem wType_bisim_quotient_induction (Q : Quotient (treeBisimSetoid P) → Prop)
    (ih : ∀ (a : P.A) (f : P.B a → WType P.B),
      (∀ i : P.B a, Q (Quotient.mk (treeBisimSetoid P) (f i))) →
      Q (Quotient.mk (treeBisimSetoid P) (WType.mk a f))) :
    ∀ q : Quotient (treeBisimSetoid P), Q q :=
  Quotient.ind fun t ↦ by induction t with | mk a f h => exact ih a f h

/-- Combined well-founded subtree and extensional bisimulation induction theorem for `WType`. -/
theorem wType_wellFoundedSubtree_extensionalInduction (P : PFunctor.{u, v}) :
    WellFounded (ProperSubtree (P := P)) ∧ WellFounded (PlumpLt (P := P)) ∧
    (∀ {x y : WType P.B}, ProperSubtree x y → PlumpLt x y) ∧
    (∀ {x y : WType P.B}, IsExtensionalTree x → IsExtensionalTree y →
      (TreeBisim x y ↔ Nonempty (TreeIso x y))) ∧
    (∀ (A : PFunctorAlgebra.{u, v, w} P) (R : A.carrier → A.carrier → Prop),
      (∀ (a : P.A) (f : P.B a → A.carrier) (b : P.A) (g : P.B b → A.carrier),
        (∀ i : P.B a, ∃ j : P.B b, R (f i) (g j)) →
        (∀ j : P.B b, ∃ i : P.B a, R (f i) (g j)) → R (A.alg (.mk a f)) (A.alg (.mk b g))) →
      ∀ {x y : WType P.B}, TreeBisim x y → R (cata A x) (cata A y)) :=
  ⟨wellFounded_properSubtree P, wellFounded_plumpLt P, fun h ↦ properSubtree_sub_plumpLt h,
   fun hx hy ↦ treeBisim_iff_nonempty_iso_of_isExtensional hx hy,
   fun A R hR _ _ hxy ↦ cata_bisim_congruence A R hR hxy⟩

end SubtreeAndExtensional

section NonVacuityWitnesses
/-- Branch arity family for the natural-number polynomial container. -/
abbrev natArity : Bool → Type | false => PEmpty | true => PUnit
/-- Polynomial container for Peano natural numbers. -/
abbrev natContainer : PFunctor.{0, 0} := ⟨Bool, natArity⟩
/-- Standard Peano algebra on `ℕ` over `natContainer`. -/
abbrev natAlgebra : PFunctorAlgebra.{0, 0, 0} natContainer where
  carrier := ℕ; alg | ⟨false, _⟩ => 0 | ⟨true, f⟩ => f PUnit.unit + 1
/-- Embed `n : ℕ` into `WType natArity`. -/
@[expose] def natToW : ℕ → WType natArity
  | 0 => WType.mk false PEmpty.elim | n + 1 => WType.mk true (fun _ ↦ natToW n)
/-- Canonical equivalence between `WType natContainer.B` and `ℕ`. -/
@[expose] def natContainerEquiv : WType natContainer.B ≃ ℕ where
  toFun := cata natAlgebra; invFun := natToW
  left_inv t := by
    induction t with | mk b f ih =>
      cases b
      · change natToW 0 = WType.mk false f; exact congrArg (WType.mk false) (funext fun e ↦ e.elim)
      · change natToW (cata natAlgebra (f PUnit.unit) + 1) = WType.mk true f
        exact congrArg (WType.mk true) (funext fun u ↦ by cases u; exact ih PUnit.unit)
  right_inv n := by induction n with | zero => rfl | succ n ih => exact congrArg (· + 1) ih
/-- Arithmetic expression node constructors for a binary-tree container witness. -/
inductive BinExprOp : Type where | lit (n : ℕ) | add | mul
/-- Arity family of `BinExprOp`. -/
abbrev binExprArity : BinExprOp → Type | .lit _ => PEmpty | .add => Fin 2 | .mul => Fin 2
/-- Polynomial container of binary arithmetic expressions. -/
abbrev binExprContainer : PFunctor.{0, 0} := ⟨BinExprOp, binExprArity⟩
/-- Evaluation `binExprContainer`-algebra on `ℕ`. -/
abbrev binExprEvalAlg : PFunctorAlgebra.{0, 0, 0} binExprContainer where
  carrier := ℕ; alg | ⟨.lit n, _⟩ => n | ⟨.add, f⟩ => f 0 + f 1 | ⟨.mul, f⟩ => f 0 * f 1
/-- Leaf expression literal `n` in `WType binExprContainer.B`. -/
@[expose] def exprLit (n : ℕ) : WType binExprContainer.B := WType.mk (.lit n) PEmpty.elim
/-- Addition node in `WType binExprContainer.B`. -/
@[expose] def exprAdd (l r : WType binExprContainer.B) : WType binExprContainer.B :=
  WType.mk .add (fun i : Fin 2 ↦ if i = 0 then l else r)
/-- Multiplication node in `WType binExprContainer.B`. -/
@[expose] def exprMul (l r : WType binExprContainer.B) : WType binExprContainer.B :=
  WType.mk .mul (fun i : Fin 2 ↦ if i = 0 then l else r)
/-- Sample arithmetic expression `(2 + 3) * 4`. -/
@[expose] def sampleExpr : WType binExprContainer.B :=
  exprMul (exprAdd (exprLit 2) (exprLit 3)) (exprLit 4)
theorem cata_sampleExpr_eval : cata binExprEvalAlg sampleExpr = 20 := rfl
/-- Paramorphism step counting total nodes in a binary expression tree. -/
@[expose] def exprNodeCountStep : PFunctor.Obj binExprContainer (WType binExprContainer.B × ℕ) → ℕ
  | ⟨.lit _, _⟩ => 1 | ⟨.add, f⟩ => 1 + (f 0).2 + (f 1).2 | ⟨.mul, f⟩ => 1 + (f 0).2 + (f 1).2
theorem para_sampleExpr_and_subtree :
    para exprNodeCountStep sampleExpr = 5 ∧ ProperSubtree (exprLit 2) sampleExpr :=
  ⟨rfl, @properSubtree_tail binExprContainer (exprLit 2) (exprAdd (exprLit 2) (exprLit 3))
    sampleExpr (properSubtree_single
      ((directSubtree_mk_iff (P := binExprContainer) (exprLit 2) .add _).mpr ⟨0, rfl⟩))
    ((directSubtree_mk_iff (P := binExprContainer)
      (exprAdd (exprLit 2) (exprLit 3)) .mul _).mpr ⟨0, rfl⟩)⟩
private theorem directSubtree_sampleExpr_witness :
    DirectSubtree (exprAdd (exprLit 2) (exprLit 3)) sampleExpr :=
  (directSubtree_mk_iff (P := binExprContainer) (exprAdd (exprLit 2) (exprLit 3)) .mul _).mpr
    ⟨0, rfl⟩
/-- Polynomial container of finitely-branching unlabeled rose trees (`ℕ`, `Fin`). -/
abbrev finContainer : PFunctor.{0, 0} := ⟨ℕ, Fin⟩
/-- Leaf tree of arity `0` in `WType finContainer.B`. -/
@[expose] def finLeafTree : WType finContainer.B := WType.mk 0 Fin.elim0
/-- Unary tree of arity `1` pointing to `finLeafTree`. -/
@[expose] def finUnaryTree : WType finContainer.B := WType.mk 1 (fun _ ↦ finLeafTree)
/-- Binary tree of arity `2` with distinct-arity branches `finLeafTree` and `finUnaryTree`. -/
@[expose] def finDistinctPairTree : WType finContainer.B :=
  WType.mk 2 (fun i : Fin 2 ↦ if i = 0 then finLeafTree else finUnaryTree)
theorem isExtensionalTree_finLeafTree : IsExtensionalTree finLeafTree :=
  (isExtensionalTree_mk_iff _ _).mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
theorem isExtensionalTree_finUnaryTree : IsExtensionalTree finUnaryTree :=
  (isExtensionalTree_mk_iff _ _).mpr
    ⟨fun _ ↦ isExtensionalTree_finLeafTree, fun i j _ ↦ Subsingleton.elim i j⟩
theorem isExtensionalTree_finDistinctPairTree : IsExtensionalTree finDistinctPairTree := by
  refine (isExtensionalTree_mk_iff _ _).mpr ⟨fun i ↦ ?_, fun i₁ i₂ ⟨p⟩ ↦ ?_⟩
  · fin_cases i
    · simpa using isExtensionalTree_finLeafTree
    · simpa using isExtensionalTree_finUnaryTree
  · fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact False.elim (Fin.elim0 (p.indexEquiv.symm ⟨0, Nat.zero_lt_one⟩))
    · exact False.elim (Fin.elim0 (p.indexEquiv ⟨0, Nat.zero_lt_one⟩))
    · rfl
theorem not_isExtensionalTree_finStar2 :
    ¬ IsExtensionalTree (WType.mk (β := finContainer.B) 2 fun _ ↦ finLeafTree) := fun h ↦ by
  have hinj := ((isExtensionalTree_mk_iff _ _).mp h).2 0 1 ⟨TreeIso.refl finLeafTree⟩
  exact (by decide : (0 : Fin 2) ≠ 1) hinj
theorem finStar_bisim_not_iso :
    ∃ x y : WType finContainer.B, TreeBisim x y ∧ ¬ Nonempty (TreeIso x y) :=
  ⟨WType.finStar1, WType.finStar2, WType.bisim_finStar1_finStar2,
    WType.not_nonempty_iso_finStar1_finStar2⟩
theorem finStarTwo_branches_eq_leaf (i : Fin 2) :
    PaperLib.WType.branches (β := Fin) (WType.mk 2 (fun _ ↦ WType.mk 0 Fin.elim0)) i =
      WType.mk 0 Fin.elim0 := by fin_cases i <;> rfl

end NonVacuityWitnesses

end WellFoundedSubtreeAndExtensionalInduction

end PaperLib.Data.ThueMorseMannaWType
