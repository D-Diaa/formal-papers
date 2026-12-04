module

public import Mathlib.ModelTheory.Topology.Types
public import PaperLib.ModelTheory.Classification.Basic

import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality

/-!
# Definable-Set Homomorphisms, Cylinders, Existential Projections, and Stone Clopens

This module develops the Boolean-algebraic infrastructure on `FirstOrder.Language.DefinableSet`
used throughout the theory of Keisler measures:

1. **Parameter monotonicity, reindexing, and cylinders** (`mono`, `monoHom`, `relabel`,
   `relabelHom`, `cylLeft`, `cylLeftHom`, `cylRight`, `cylRightHom`): bounded lattice homomorphisms
   embedding `L.DefinableSet A α` under parameter expansion `A ⊆ B`, variable reindexing `α → β`,
   and coordinate cylinders `φ(x) ∧ y = y`, `x = x ∧ ψ(y)`, together with Boolean independence
   `cylLeft β D ⊓ cylRight α E = ⊥ ↔ D = ⊥ ∨ E = ⊥`.
2. **Existential projections and definable-map preimages** (`existsRight`, `existsLeft`,
   `preimage`, `preimageHom`): existential quantifier projections `∃ y, θ(x, y)` and
   `∃ x, θ(x, y)` and pullback homomorphisms along definable maps `f : (α → M) → (β → M)`.
3. **Automorphism action on global definable sets** (`mapEquiv`, `mapEquivHom`): pushforward along
   `σ : M ≃[L] M`, fixing `A`-definable sets when `σ.FixesPointwise A`.
4. **Stone clopen correspondence with complete types** (`ofFormula`, `memCompleteType`, `typeSet`):
   Boolean isomorphism between `L.DefinableSet A α` and the clopen subsets of
   `(L[[A]].completeTheory M).CompleteType α`.

## Main definitions

- `PaperLib.FirstOrder.Language.DefinableSet.mono`,
  `PaperLib.FirstOrder.Language.DefinableSet.monoHom`,
  `PaperLib.FirstOrder.Language.DefinableSet.relabel`,
  `PaperLib.FirstOrder.Language.DefinableSet.relabelHom`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylLeft`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylLeftHom`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylRight`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylRightHom`
- `PaperLib.FirstOrder.Language.DefinableSet.existsRight`,
  `PaperLib.FirstOrder.Language.DefinableSet.existsLeft`,
  `PaperLib.FirstOrder.Language.DefinableSet.preimage`,
  `PaperLib.FirstOrder.Language.DefinableSet.preimageHom`,
  `PaperLib.FirstOrder.Language.DefinableSet.mapEquiv`,
  `PaperLib.FirstOrder.Language.DefinableSet.mapEquivHom`
- `PaperLib.FirstOrder.Language.DefinableSet.ofFormula`,
  `PaperLib.FirstOrder.Language.DefinableSet.ofFiber`,
  `PaperLib.FirstOrder.Language.DefinableSet.ofFiberOver`,
  `PaperLib.FirstOrder.Language.DefinableSet.memCompleteType`,
  `PaperLib.FirstOrder.Language.DefinableSet.typeSet`

## Main results

- `PaperLib.FirstOrder.Language.DefinableSet.ext`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylLeft_inf_cylRight_eq_bot_iff`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylLeftHom_injective`,
  `PaperLib.FirstOrder.Language.DefinableSet.cylRightHom_injective`
- `PaperLib.FirstOrder.Language.DefinableSet.isClopen_typeSet`,
  `PaperLib.FirstOrder.Language.DefinableSet.typeSet_injective`,
  `PaperLib.FirstOrder.Language.DefinableSet.isClopen_iff_exists_typeSet`

## References

- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University Press,
  2015, doi:10.1017/CBO9781107415133.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993, doi:10.1017/CBO9780511551574.
-/

public section

universe u v w u₁ u₂ u₃

open FirstOrder FirstOrder.Language Set

namespace PaperLib.FirstOrder.Language

namespace DefinableSet

section Operations

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {A B : Set M} {α : Type u₁} {β : Type u₂} {γ : Type u₃}

/-- Extensionality for definable sets. -/
theorem ext {D E : L.DefinableSet A α} (h : ∀ x : α → M, x ∈ D ↔ x ∈ E) : D = E :=
  Subtype.ext (Set.ext h)

scoped[PaperLib.FirstOrder] attribute [ext] PaperLib.FirstOrder.Language.DefinableSet.ext

open scoped PaperLib.FirstOrder

/-- Inclusion of `A`-definable sets into `B`-definable sets when `A ⊆ B`. -/
@[expose] def mono (hAB : A ⊆ B) (D : L.DefinableSet A α) : L.DefinableSet B α :=
  ⟨D.1, D.2.mono hAB⟩

/-- Definitional equality for `DefinableSet.mono`. -/
theorem mono_def (hAB : A ⊆ B) (D : L.DefinableSet A α) :
    (mono hAB D : Set (α → M)) = (D : Set (α → M)) := rfl

/-- Membership in `DefinableSet.mono`. -/
@[simp, grind =]
theorem mem_mono_iff (hAB : A ⊆ B) (D : L.DefinableSet A α) (x : α → M) :
    x ∈ mono hAB D ↔ x ∈ D := Iff.rfl

/-- Inclusion of `A`-definable sets into `B`-definable sets as a bounded lattice homomorphism. -/
def monoHom (hAB : A ⊆ B) : BoundedLatticeHom (L.DefinableSet A α) (L.DefinableSet B α) where
  toFun := mono hAB
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of `DefinableSet.monoHom`. -/
@[simp, grind =]
theorem monoHom_apply (hAB : A ⊆ B) (D : L.DefinableSet A α) :
    monoHom hAB D = mono hAB D := by rfl

/-- `DefinableSet.monoHom` is injective. -/
theorem monoHom_injective (hAB : A ⊆ B) : Function.Injective (monoHom (L := L) (α := α) hAB) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using congrArg (fun S : L.DefinableSet B α ↦ x ∈ S) h

/-- Pullback of a definable set along a variable reindexing map `f : α → β`. -/
@[expose] def relabel (f : α → β) (D : L.DefinableSet A α) : L.DefinableSet A β :=
  ⟨(fun g : β → M ↦ g ∘ f) ⁻¹' (D : Set (α → M)), D.2.preimage_comp f⟩

/-- Definitional equality for `DefinableSet.relabel`. -/
theorem relabel_def (f : α → β) (D : L.DefinableSet A α) :
    (relabel f D : Set (β → M)) = (fun g : β → M ↦ g ∘ f) ⁻¹' (D : Set (α → M)) := rfl

/-- Membership in `DefinableSet.relabel`. -/
@[simp, grind =]
theorem mem_relabel_iff (f : α → β) (D : L.DefinableSet A α) (x : β → M) :
    x ∈ relabel f D ↔ x ∘ f ∈ D := Iff.rfl

/-- Variable reindexing as a bounded lattice homomorphism on `L.DefinableSet`. -/
def relabelHom (f : α → β) : BoundedLatticeHom (L.DefinableSet A α) (L.DefinableSet A β) where
  toFun := relabel f
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of `DefinableSet.relabelHom`. -/
@[simp, grind =]
theorem relabelHom_apply (f : α → β) (D : L.DefinableSet A α) :
    relabelHom f D = relabel f D := by rfl

/-- Left cylinder `φ(x) ∧ y = y` embedding `L.DefinableSet A α` into `L.DefinableSet A (α ⊕ β)`. -/
@[expose] def cylLeft (β : Type u₂) (D : L.DefinableSet A α) : L.DefinableSet A (α ⊕ β) :=
  relabel Sum.inl D

/-- Definitional equality for `DefinableSet.cylLeft`. -/
theorem cylLeft_def (β : Type u₂) (D : L.DefinableSet A α) :
    cylLeft β D = relabel Sum.inl D := rfl

/-- Membership in `DefinableSet.cylLeft`. -/
@[simp, grind =]
theorem mem_cylLeft_iff (D : L.DefinableSet A α) (w : α ⊕ β → M) :
    w ∈ cylLeft β D ↔ w ∘ Sum.inl ∈ D := Iff.rfl

/-- Left cylinder embedding as a bounded lattice homomorphism. -/
def cylLeftHom (A : Set M) (α : Type u₁) (β : Type u₂) :
    BoundedLatticeHom (L.DefinableSet A α) (L.DefinableSet A (α ⊕ β)) :=
  relabelHom Sum.inl

/-- Evaluation of `DefinableSet.cylLeftHom`. -/
@[simp, grind =]
theorem cylLeftHom_apply (D : L.DefinableSet A α) :
    cylLeftHom A α β D = cylLeft β D := by rfl

/-- Right cylinder `x = x ∧ ψ(y)` embedding `L.DefinableSet A β` into `L.DefinableSet A (α ⊕ β)`. -/
@[expose] def cylRight (α : Type u₁) (E : L.DefinableSet A β) : L.DefinableSet A (α ⊕ β) :=
  relabel Sum.inr E

/-- Definitional equality for `DefinableSet.cylRight`. -/
theorem cylRight_def (α : Type u₁) (E : L.DefinableSet A β) :
    cylRight α E = relabel Sum.inr E := rfl

/-- Membership in `DefinableSet.cylRight`. -/
@[simp, grind =]
theorem mem_cylRight_iff (E : L.DefinableSet A β) (w : α ⊕ β → M) :
    w ∈ cylRight α E ↔ w ∘ Sum.inr ∈ E := Iff.rfl

/-- Right cylinder embedding as a bounded lattice homomorphism. -/
def cylRightHom (A : Set M) (α : Type u₁) (β : Type u₂) :
    BoundedLatticeHom (L.DefinableSet A β) (L.DefinableSet A (α ⊕ β)) :=
  relabelHom Sum.inr

/-- Evaluation of `DefinableSet.cylRightHom`. -/
@[simp, grind =]
theorem cylRightHom_apply (E : L.DefinableSet A β) :
    cylRightHom A α β E = cylRight α E := by rfl

/-- `cylLeft` and `cylRight` are Boolean-independent:
`cylLeft β D ⊓ cylRight α E = ⊥ ↔ D = ⊥ ∨ E = ⊥`. -/
theorem cylLeft_inf_cylRight_eq_bot_iff {D : L.DefinableSet A α} {E : L.DefinableSet A β} :
    cylLeft β D ⊓ cylRight α E = ⊥ ↔ D = ⊥ ∨ E = ⊥ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hD : (D : Set (α → M)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hne.1 (Subtype.ext h0)
    have hE : (E : Set (β → M)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hne.2 (Subtype.ext h0)
    obtain ⟨a, ha⟩ := hD
    obtain ⟨b, hb⟩ := hE
    have hmem : Sum.elim a b ∈ cylLeft β D ⊓ cylRight α E := ⟨ha, hb⟩
    rw [h] at hmem
    exact FirstOrder.Language.DefinableSet.notMem_bot hmem
  · rintro (rfl | rfl)
    · ext w; simp
    · ext w; simp

/-- When `M` is nonempty, `cylLeftHom` is injective. -/
theorem cylLeftHom_injective [Nonempty M] :
    Function.Injective (cylLeftHom (L := L) A α β) := fun _ _ h ↦ by
  ext a
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have hmem := congrArg (fun S : L.DefinableSet A (α ⊕ β) ↦
    Sum.elim a (fun _ : β ↦ m₀) ∈ S) h
  simpa using hmem

/-- When `M` is nonempty, `cylRightHom` is injective. -/
theorem cylRightHom_injective [Nonempty M] :
    Function.Injective (cylRightHom (L := L) A α β) := fun _ _ h ↦ by
  ext b
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have hmem := congrArg (fun S : L.DefinableSet A (α ⊕ β) ↦
    Sum.elim (fun _ : α ↦ m₀) b ∈ S) h
  simpa using hmem

/-- Existential projection `∃ y, θ(x, y)` of an `A`-definable set in `α ⊕ β` (for finite `β`). -/
@[expose] def existsRight [Finite β] (S : L.DefinableSet A (α ⊕ β)) : L.DefinableSet A α :=
  ⟨{a : α → M | ∃ b : β → M, Sum.elim a b ∈ S}, S.2.exists_of_finite⟩

/-- Membership in `DefinableSet.existsRight`. -/
@[grind =]
theorem mem_existsRight_iff [Finite β] (S : L.DefinableSet A (α ⊕ β)) (a : α → M) :
    a ∈ existsRight S ↔ ∃ b : β → M, Sum.elim a b ∈ S := Iff.rfl

/-- Every `S : L.DefinableSet A (α ⊕ β)` is contained in `cylLeft β (existsRight S)`. -/
theorem le_cylLeft_existsRight [Finite β] (S : L.DefinableSet A (α ⊕ β)) :
    S ≤ cylLeft β (existsRight S) := fun w hw ↦
  ⟨w ∘ Sum.inr, by simpa only [Sum.elim_comp_inl_inr] using hw⟩

/-- If `S ≤ cylLeft β D`, then `existsRight S ≤ D`. -/
theorem existsRight_le_of_le_cylLeft [Finite β] {S : L.DefinableSet A (α ⊕ β)}
    {D : L.DefinableSet A α} (h : S ≤ cylLeft β D) : existsRight S ≤ D := by
  rintro a ⟨b, hab⟩
  simpa using h hab

/-- Existential projection `∃ x, θ(x, y)` of an `A`-definable set in `α ⊕ β` (for finite `α`). -/
def existsLeft [Finite α] (S : L.DefinableSet A (α ⊕ β)) : L.DefinableSet A β :=
  ⟨{b : β → M | ∃ a : α → M, Sum.elim a b ∈ S}, by
    have hswap : A.Definable L (relabel Sum.swap S : Set ((β ⊕ α) → M)) := (relabel Sum.swap S).2
    convert hswap.exists_of_finite using 1
    ext b
    simp only [mem_ofPred_eq]
    refine exists_congr fun a ↦ ?_
    change Sum.elim a b ∈ (S : Set (α ⊕ β → M)) ↔ Sum.elim b a ∘ Sum.swap ∈ (S : Set (α ⊕ β → M))
    rw [show Sum.elim b a ∘ Sum.swap = Sum.elim a b by ext (i | j) <;> rfl]⟩

/-- Membership in `DefinableSet.existsLeft`. -/
@[grind =]
theorem mem_existsLeft_iff [Finite α] (S : L.DefinableSet A (α ⊕ β)) (b : β → M) :
    b ∈ existsLeft S ↔ ∃ a : α → M, Sum.elim a b ∈ S := Iff.rfl

/-- Every `S : L.DefinableSet A (α ⊕ β)` is contained in `cylRight α (existsLeft S)`. -/
theorem le_cylRight_existsLeft [Finite α] (S : L.DefinableSet A (α ⊕ β)) :
    S ≤ cylRight α (existsLeft S) := fun w hw ↦
  ⟨w ∘ Sum.inl, by simpa only [Sum.elim_comp_inl_inr] using hw⟩

/-- If `S ≤ cylRight α E`, then `existsLeft S ≤ E`. -/
theorem existsLeft_le_of_le_cylRight [Finite α] {S : L.DefinableSet A (α ⊕ β)}
    {E : L.DefinableSet A β} (h : S ≤ cylRight α E) : existsLeft S ≤ E := by
  rintro b ⟨a, hab⟩
  simpa using h hab

/-- Preimage of a definable set `E : L.DefinableSet A β` under an `A`-definable map
`f : (α → M) → (β → M)` (with `[Finite β]`). -/
@[expose] def preimage [Finite β] {f : (α → M) → (β → M)} (hf : A.DefinableMap L f)
    (E : L.DefinableSet A β) : L.DefinableSet A α :=
  ⟨f ⁻¹' (E : Set (β → M)), E.2.preimage_map hf⟩

/-- Membership in `DefinableSet.preimage`. -/
@[simp, grind =]
theorem mem_preimage_iff [Finite β] {f : (α → M) → (β → M)} (hf : A.DefinableMap L f)
    (E : L.DefinableSet A β) (a : α → M) : a ∈ preimage hf E ↔ f a ∈ E := Iff.rfl

/-- Preimage under a definable map as a bounded lattice homomorphism. -/
def preimageHom [Finite β] {f : (α → M) → (β → M)} (hf : A.DefinableMap L f) :
    BoundedLatticeHom (L.DefinableSet A β) (L.DefinableSet A α) where
  toFun := preimage hf
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of `DefinableSet.preimageHom`. -/
@[simp, grind =]
theorem preimageHom_apply [Finite β] {f : (α → M) → (β → M)} (hf : A.DefinableMap L f)
    (E : L.DefinableSet A β) : preimageHom hf E = preimage hf E := by rfl

/-- The definable set cut out by an `L[[A]]`-formula `φ : L[[A]].Formula α`. -/
@[expose] def ofFormula (φ : L[[A]].Formula α) : L.DefinableSet A α :=
  ⟨Set.ofPred φ.Realize, ⟨φ, rfl⟩⟩

/-- Membership in `DefinableSet.ofFormula`. -/
@[simp, grind =]
theorem mem_ofFormula_iff (φ : L[[A]].Formula α) (a : α → M) :
    a ∈ ofFormula (L := L) (A := A) φ ↔ φ.Realize a := Iff.rfl

/-- The global definable set cut out by a parameter fiber `φ.fiber M b`. -/
@[expose] def ofFiber (φ : L.Formula (α ⊕ β)) (b : β → M) : L.DefinableSet (Set.univ : Set M) α :=
  ⟨φ.fiber M b, φ.definable_fiber b⟩

/-- Membership in `DefinableSet.ofFiber`. -/
@[simp, grind =]
theorem mem_ofFiber_iff (φ : L.Formula (α ⊕ β)) (b : β → M) (a : α → M) :
    a ∈ ofFiber (L := L) φ b ↔ φ.Realize (Sum.elim a b) := Iff.rfl

/-- The `A`-definable set cut out by a parameter fiber `φ.fiber M b` when `b` takes values in
`A`. -/
@[expose] def ofFiberOver (φ : L.Formula (α ⊕ β)) {b : β → M} (hb : ∀ j, b j ∈ A) :
    L.DefinableSet A α :=
  ⟨φ.fiber M b, φ.definable_fiber_of_mem hb⟩

/-- Membership in `DefinableSet.ofFiberOver`. -/
@[simp, grind =]
theorem mem_ofFiberOver_iff (φ : L.Formula (α ⊕ β)) {b : β → M} (hb : ∀ j, b j ∈ A) (a : α → M) :
    a ∈ ofFiberOver (L := L) (A := A) φ hb ↔ φ.Realize (Sum.elim a b) := Iff.rfl

/-- Image of a global definable set under an `L`-automorphism `σ : M ≃[L] M`. -/
def mapEquiv (σ : M ≃[L] M) (D : L.DefinableSet (Set.univ : Set M) α) :
    L.DefinableSet (Set.univ : Set M) α :=
  ⟨(fun a : α → M ↦ σ.symm ∘ a) ⁻¹' (D : Set (α → M)), by
    rcases D.2 with ⟨φ, hφ⟩
    let σ' : ↥(Set.univ : Set M) → ↥(Set.univ : Set M) := fun x ↦ ⟨σ x.1, Set.mem_univ _⟩
    let ψ : L[[(Set.univ : Set M)]].Formula α := (L.lhomWithConstantsMap σ').onFormula φ
    refine ⟨ψ, ?_⟩
    ext a
    change (σ.symm ∘ a) ∈ D.1 ↔ ψ.Realize a
    rw [hφ, Set.mem_ofPred_eq]
    have hcomp : ∀ (k : ℕ) (θ : L[[(Set.univ : Set M)]].BoundedFormula α k)
        (v : α → M) (xs : Fin k → M),
        ((L.lhomWithConstantsMap σ').onBoundedFormula θ).Realize (σ ∘ v) (σ ∘ xs) ↔
          θ.Realize v xs := by
      have hterm : ∀ (k : ℕ) (t : L[[(Set.univ : Set M)]].Term (α ⊕ Fin k))
          (v : α → M) (xs : Fin k → M),
          ((L.lhomWithConstantsMap σ').onTerm t).realize (Sum.elim (σ ∘ v) (σ ∘ xs)) =
            σ (t.realize (Sum.elim v xs)) := by
        intro k t
        induction t with
        | var z => intro v xs; cases z <;> rfl
        | @func n g ts ih =>
          intro v xs
          cases g with
          | inl g =>
            change Structure.funMap g (fun i ↦ _) = σ (Structure.funMap g _)
            have hfn : (fun i ↦ ((L.lhomWithConstantsMap σ').onTerm (ts i)).realize
                (Sum.elim (σ ∘ v) (σ ∘ xs))) =
                σ ∘ (fun i ↦ (ts i).realize (Sum.elim v xs)) := funext fun i ↦ ih i v xs
            rw [hfn]
            exact (σ.map_fun g _).symm
          | inr c =>
            cases n with
            | zero =>
              exact (withConstants_funMap_sumInr (L := L) (α := (Set.univ : Set M))
                (a := σ' c)).trans
                (congrArg σ (withConstants_funMap_sumInr (L := L) (α := (Set.univ : Set M))
                  (a := c)).symm)
            | succ _ => exact isEmptyElim c
      intro k θ
      induction θ with
      | falsum => intro _ _; exact Iff.rfl
      | equal t₁ t₂ =>
        intro v xs
        change ((L.lhomWithConstantsMap σ').onTerm t₁).realize _ =
          ((L.lhomWithConstantsMap σ').onTerm t₂).realize _ ↔ t₁.realize _ = t₂.realize _
        rw [hterm, hterm, σ.injective.eq_iff]
      | rel R ts =>
        intro v xs
        cases R with
        | inl R =>
          change Structure.RelMap R (fun i ↦ ((L.lhomWithConstantsMap σ').onTerm (ts i)).realize
              (Sum.elim (σ ∘ v) (σ ∘ xs))) ↔ Structure.RelMap R (fun i ↦ (ts i).realize _)
          have hfn : (fun i ↦ ((L.lhomWithConstantsMap σ').onTerm (ts i)).realize
              (Sum.elim (σ ∘ v) (σ ∘ xs))) =
              σ ∘ (fun i ↦ (ts i).realize (Sum.elim v xs)) := funext fun i ↦ hterm _ (ts i) v xs
          rw [hfn]
          exact σ.map_rel R _
        | inr r => exact isEmptyElim r
      | imp θ₁ θ₂ ih₁ ih₂ =>
        intro v xs
        simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp, ih₁, ih₂]
      | all θ ih =>
        intro v xs
        simp only [LHom.onBoundedFormula, BoundedFormula.realize_all]
        refine σ.toEquiv.symm.forall_congr' fun x ↦ ?_
        convert ih v (Fin.snoc xs x) using 2
        ext i; exact Fin.lastCases (by simp; rfl) (fun _ ↦ by simp) i
    have h0 := hcomp 0 φ (σ.symm ∘ a) default
    have h1 : σ ∘ (σ.symm ∘ a) = a := by ext i; simp
    have h2 : σ ∘ (default : Fin 0 → M) = default := funext finZeroElim
    rw [h1, h2] at h0
    exact h0.symm⟩

/-- Membership in `DefinableSet.mapEquiv`. -/
@[simp, grind =]
theorem mem_mapEquiv_iff (σ : M ≃[L] M) (D : L.DefinableSet (Set.univ : Set M) α) (a : α → M) :
    a ∈ mapEquiv σ D ↔ σ.symm ∘ a ∈ D := Iff.rfl

/-- Automorphism pushforward on global definable sets as a bounded lattice homomorphism. -/
def mapEquivHom (σ : M ≃[L] M) :
    BoundedLatticeHom (L.DefinableSet (Set.univ : Set M) α)
      (L.DefinableSet (Set.univ : Set M) α) where
  toFun := mapEquiv σ
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of `DefinableSet.mapEquivHom`. -/
@[simp, grind =]
theorem mapEquivHom_apply (σ : M ≃[L] M) (D : L.DefinableSet (Set.univ : Set M) α) :
    mapEquivHom σ D = mapEquiv σ D := by rfl

/-- If `σ` fixes `A` pointwise, `mapEquiv σ` leaves every `A`-definable set invariant. -/
theorem mapEquiv_mono_of_fixesPointwise {σ : M ≃[L] M} (hσ : σ.FixesPointwise A)
    (D : L.DefinableSet A α) :
    mapEquiv σ (mono (Set.subset_univ A) D) = mono (Set.subset_univ A) D := by
  rcases D.2 with ⟨φ, hφ⟩
  ext a
  simp only [mem_mapEquiv_iff, mem_mono_iff]
  have hmem : ∀ x : α → M, x ∈ D ↔ φ.Realize x := fun x ↦ by
    change x ∈ D.1 ↔ φ.Realize x
    rw [hφ, Set.mem_ofPred_eq]
  rw [hmem (σ.symm ∘ a), hmem a]
  exact hσ.symm.realize_formula_iff φ a

/-- Whether a complete type `p : (L[[A]].completeTheory M).CompleteType α` belongs to the clopen
subset `[D]` associated with an `A`-definable set `D : L.DefinableSet A α`. -/
@[expose] def memCompleteType (D : L.DefinableSet A α)
    (p : (L[[A]].completeTheory M).CompleteType α) : Prop :=
  ∃ φ : L[[A]].Formula α, (D : Set (α → M)) = Set.ofPred φ.Realize ∧
    Formula.equivSentence φ ∈ p

/-- Two `L[[A]]`-formulas defining the same subset of `α → M` agree on every complete type over
`L[[A]].completeTheory M`. -/
theorem completeType_mem_iff_of_realize_iff [Nonempty M]
    {φ ψ : L[[A]].Formula α} (h : ∀ a : α → M, φ.Realize a ↔ ψ.Realize a)
    (p : (L[[A]].completeTheory M).CompleteType α) :
    Formula.equivSentence φ ∈ p ↔ Formula.equivSentence ψ ∈ p := by
  classical
  have himp : ∀ {θ₁ θ₂ : L[[A]].Formula α}, (∀ a : α → M, θ₁.Realize a → θ₂.Realize a) →
      Formula.equivSentence θ₁ ∈ p → Formula.equivSentence θ₂ ∈ p := by
    intro θ₁ θ₂ h12 h1
    obtain ⟨N, aN, haN⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
    let χ : L[[A]].Formula α := θ₁.imp θ₂
    let S := χ.freeVarFinset
    let χ' : L[[A]].Formula (Empty ⊕ ↥S) := χ.restrictFreeVar Sum.inr
    let σ : L[[A]].Sentence := χ'.iAlls ↥S
    have hM_σ : M ⊨ σ := by
      rw [Sentence.Realize, Formula.realize_iAlls]
      intro u
      obtain ⟨m₀⟩ := ‹Nonempty M›
      let a : α → M := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else m₀
      have hreal : χ'.Realize (fun z ↦ Sum.elim default u z) ↔ χ.Realize a := by
        refine BoundedFormula.realize_restrictFreeVar (φ := χ) (f := Sum.inr)
          (v := fun z ↦ Sum.elim default u z) (v' := a) ?_
        rintro ⟨i, hi⟩
        have hiS : i ∈ S := hi
        simp [a, hiS]
      rw [hreal]
      exact h12 a
    have hN_σ : N ⊨ σ :=
      Theory.realize_sentence_of_mem (L[[A]].completeTheory M)
        (FirstOrder.Language.mem_completeTheory.mpr hM_σ)
    rw [Sentence.Realize, Formula.realize_iAlls] at hN_σ
    have hχN : χ.Realize aN := by
      have hreal : χ'.Realize (fun z ↦ Sum.elim default (fun x : ↥S ↦ aN x.1) z) ↔ χ.Realize aN :=
        BoundedFormula.realize_restrictFreeVar (φ := χ) (f := Sum.inr)
          (v := fun z ↦ Sum.elim default (fun x : ↥S ↦ aN x.1) z) (v' := aN) (fun _ ↦ rfl)
      exact hreal.mp (hN_σ fun x : ↥S ↦ aN x.1)
    rw [← haN, Theory.CompleteType.formula_mem_typeOf] at h1 ⊢
    exact hχN h1
  exact ⟨himp fun a ↦ (h a).mp, himp fun a ↦ (h a).mpr⟩

/-- For any defining formula `φ` of `D`, `memCompleteType D p ↔ Formula.equivSentence φ ∈ p`. -/
theorem memCompleteType_iff_of_eq [Nonempty M] {D : L.DefinableSet A α} {φ : L[[A]].Formula α}
    (hφ : (D : Set (α → M)) = Set.ofPred φ.Realize)
    (p : (L[[A]].completeTheory M).CompleteType α) :
    memCompleteType D p ↔ Formula.equivSentence φ ∈ p := by
  constructor
  · rintro ⟨ψ, hψ, hψp⟩
    refine (completeType_mem_iff_of_realize_iff (fun a ↦ ?_) p).mp hψp
    have := Set.ext_iff.mp (hψ.symm.trans hφ) a
    simpa only [Set.mem_ofPred_eq] using this
  · exact fun hp ↦ ⟨φ, hφ, hp⟩

/-- `ofFormula φ` satisfies `memCompleteType _ p ↔ Formula.equivSentence φ ∈ p`. -/
@[simp, grind =]
theorem memCompleteType_ofFormula [Nonempty M] (φ : L[[A]].Formula α)
    (p : (L[[A]].completeTheory M).CompleteType α) :
    memCompleteType (ofFormula (L := L) (A := A) φ) p ↔ Formula.equivSentence φ ∈ p :=
  memCompleteType_iff_of_eq rfl p

/-- The clopen subset `[D] ⊆ (L[[A]].completeTheory M).CompleteType α` of types containing `D`. -/
@[expose] def typeSet (D : L.DefinableSet A α) : Set ((L[[A]].completeTheory M).CompleteType α) :=
  {p | memCompleteType D p}

/-- Membership in `DefinableSet.typeSet`. -/
@[simp, grind =]
theorem mem_typeSet_iff (D : L.DefinableSet A α) (p : (L[[A]].completeTheory M).CompleteType α) :
    p ∈ typeSet D ↔ memCompleteType D p := Iff.rfl

/-- `typeSet D` equals `typesWith (Formula.equivSentence φ)` for any defining formula `φ` of `D`. -/
theorem typeSet_eq_typesWith [Nonempty M] {D : L.DefinableSet A α} {φ : L[[A]].Formula α}
    (hφ : (D : Set (α → M)) = Set.ofPred φ.Realize) :
    typeSet D = (L[[A]].completeTheory M).typesWith (Formula.equivSentence φ) := by
  ext p
  exact memCompleteType_iff_of_eq hφ p

/-- Every `typeSet D` is clopen in `(L[[A]].completeTheory M).CompleteType α`. -/
theorem isClopen_typeSet [Nonempty M] (D : L.DefinableSet A α) : IsClopen (typeSet D) := by
  rcases D.2 with ⟨φ, hφ⟩
  rw [typeSet_eq_typesWith hφ]
  exact CompleteType.isClopen_typesWith _

/-- Every `typeSet D` is open in `(L[[A]].completeTheory M).CompleteType α`. -/
theorem isOpen_typeSet [Nonempty M] (D : L.DefinableSet A α) : IsOpen (typeSet D) :=
  (isClopen_typeSet D).isOpen

/-- Every `typeSet D` is closed in `(L[[A]].completeTheory M).CompleteType α`. -/
theorem isClosed_typeSet [Nonempty M] (D : L.DefinableSet A α) : IsClosed (typeSet D) :=
  (isClopen_typeSet D).isClosed

/-- `typeSet ⊥ = ∅`. -/
@[simp]
theorem typeSet_bot [Nonempty M] :
    typeSet (⊥ : L.DefinableSet A α) = ∅ := by
  rw [typeSet_eq_typesWith (φ := ⊥) (by ext; simp)]
  exact Theory.CompleteType.typesWith_bot

/-- `typeSet ⊤ = Set.univ`. -/
@[simp]
theorem typeSet_top [Nonempty M] :
    typeSet (⊤ : L.DefinableSet A α) = Set.univ := by
  rw [typeSet_eq_typesWith (φ := ⊤) (by ext; simp)]
  exact Theory.CompleteType.typesWith_top

/-- `typeSet` preserves complements. -/
@[simp]
theorem typeSet_compl [Nonempty M] (D : L.DefinableSet A α) :
    typeSet Dᶜ = (typeSet D)ᶜ := by
  rcases D.2 with ⟨φ, hφ⟩
  have hφc : ((Dᶜ : L.DefinableSet A α) : Set (α → M)) = Set.ofPred (Formula.Realize (∼φ)) := by
    ext a
    change a ∉ D.1 ↔ ¬ φ.Realize a
    rw [hφ, Set.mem_ofPred_eq]
  rw [typeSet_eq_typesWith hφc, typeSet_eq_typesWith hφ]
  ext p
  simp only [Theory.CompleteType.mem_typesWith_iff, Set.mem_compl_iff]
  change (Formula.equivSentence φ).not ∈ p ↔ Formula.equivSentence φ ∉ p
  exact p.not_mem_iff _

/-- `typeSet` preserves binary intersections. -/
@[simp]
theorem typeSet_inf [Nonempty M] (D E : L.DefinableSet A α) :
    typeSet (D ⊓ E) = typeSet D ∩ typeSet E := by
  rcases D.2 with ⟨φ, hφ⟩
  rcases E.2 with ⟨ψ, hψ⟩
  have hinf : ((D ⊓ E : L.DefinableSet A α) : Set (α → M)) =
      Set.ofPred (Formula.Realize (φ ⊓ ψ)) := by
    ext a
    simp only [FirstOrder.Language.DefinableSet.coe_inf, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Formula.realize_inf]
    exact and_congr (Set.ext_iff.mp hφ a) (Set.ext_iff.mp hψ a)
  rw [typeSet_eq_typesWith hinf, typeSet_eq_typesWith hφ, typeSet_eq_typesWith hψ]
  exact Theory.CompleteType.typesWith_inf _ _

/-- `typeSet` preserves binary unions. -/
@[simp]
theorem typeSet_sup [Nonempty M] (D E : L.DefinableSet A α) :
    typeSet (D ⊔ E) = typeSet D ∪ typeSet E := by
  have h := typeSet_compl (Dᶜ ⊓ Eᶜ)
  rw [compl_inf, compl_compl, compl_compl, typeSet_inf, typeSet_compl, typeSet_compl,
    Set.compl_inter, compl_compl, compl_compl] at h
  exact h

/-- `typeSet` is monotone. -/
theorem typeSet_mono [Nonempty M] {D E : L.DefinableSet A α} (h : D ≤ E) :
    typeSet D ⊆ typeSet E := by
  intro p hp
  have hinf : D ⊓ E = D := inf_eq_left.mpr h
  rw [← hinf, typeSet_inf] at hp
  exact hp.2

/-- Realization equivalence: `p = typeOf a` satisfies `memCompleteType D p ↔ a ∈ D`. -/
@[simp]
theorem memCompleteType_typeOf [Nonempty M] (D : L.DefinableSet A α) (a : α → M) :
    memCompleteType D ((L[[A]].completeTheory M).typeOf a) ↔ a ∈ D := by
  rcases D.2 with ⟨φ, hφ⟩
  rw [memCompleteType_iff_of_eq hφ, Theory.CompleteType.formula_mem_typeOf]
  have := Set.ext_iff.mp hφ a
  exact (Set.mem_ofPred_eq ▸ this).symm

/-- `typeSet D = ∅ ↔ D = ⊥`. -/
theorem typeSet_eq_empty_iff [Nonempty M] {D : L.DefinableSet A α} :
    typeSet D = ∅ ↔ D = ⊥ := by
  constructor
  · intro h
    ext a
    simp only [FirstOrder.Language.DefinableSet.notMem_bot, iff_false]
    intro ha
    have hp : (L[[A]].completeTheory M).typeOf a ∈ typeSet D :=
      (memCompleteType_typeOf D a).mpr ha
    rw [h] at hp
    exact hp
  · rintro rfl; exact typeSet_bot

/-- `typeSet` is an order embedding (hence injective). -/
theorem typeSet_subset_iff [Nonempty M] {D E : L.DefinableSet A α} :
    typeSet D ⊆ typeSet E ↔ D ≤ E := by
  constructor
  · intro h a ha
    have hp : (L[[A]].completeTheory M).typeOf a ∈ typeSet D :=
      (memCompleteType_typeOf D a).mpr ha
    exact (memCompleteType_typeOf E a).mp (h hp)
  · exact typeSet_mono

/-- The Stone map `D ↦ typeSet D` is injective on `L.DefinableSet A α`. -/
theorem typeSet_injective [Nonempty M] :
    Function.Injective (typeSet (L := L) (M := M) (A := A) (α := α)) := fun _ _ h ↦
  le_antisymm (typeSet_subset_iff.mp h.subset) (typeSet_subset_iff.mp h.symm.subset)

/-- Every basic clopen `typesWith φ` equals `typeSet (ofFormula (Formula.equivSentence.symm φ))`. -/
theorem typesWith_eq_typeSet [Nonempty M] (φ : L[[A]][[α]].Sentence) :
    (L[[A]].completeTheory M).typesWith φ =
      typeSet (ofFormula (L := L) (A := A) (Formula.equivSentence.symm φ)) := by
  ext p
  simp [Theory.CompleteType.mem_typesWith_iff]

/-- A subset of `(L[[A]].completeTheory M).CompleteType α` is clopen iff it equals `typeSet D` for
a unique `A`-definable set `D : L.DefinableSet A α`. -/
theorem isClopen_iff_exists_typeSet [Nonempty M]
    {U : Set ((L[[A]].completeTheory M).CompleteType α)} :
    IsClopen U ↔ ∃ D : L.DefinableSet A α, U = typeSet D := by
  rw [Theory.CompleteType.isClopen_iff_exists_sentence]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨ofFormula (Formula.equivSentence.symm φ), typesWith_eq_typeSet φ⟩
  · rintro ⟨D, rfl⟩
    rcases D.2 with ⟨φ, hφ⟩
    exact ⟨Formula.equivSentence φ, typeSet_eq_typesWith hφ⟩

end Operations

end DefinableSet

end PaperLib.FirstOrder.Language
