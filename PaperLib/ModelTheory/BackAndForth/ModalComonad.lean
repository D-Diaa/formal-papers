module

public import Mathlib.Data.Fin.VecNotation
public import PaperLib.CategoryTheory.Monad.KleisliComonad
public import PaperLib.CategoryTheory.MorphismProperty.FactorizationSystem
public import PaperLib.ModelTheory.BackAndForth.RelationalCategory

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# The Modal Game Comonad `M_k`

This module defines the pointed modal signature `FirstOrder.Language.modalLanguage` (a single root
constant symbol, unary proposition symbols indexed by `P`, and a single binary accessibility
relation), constructs the `k`-step modal game comonad `FirstOrder.Language.modalComonad` (`M_k`)
on `Struc.{w} (modalLanguage P)` in Kleisli and endofunctor form, proves that `modalComonad`
preserves strong injective homomorphisms and lifts the surjective–strong-injective proper
factorisation system to `(modalComonad P k).Coalgebra`, establishes the rooted tree partial order
`FirstOrder.Language.ModalCoalgebra.Le` on modal coalgebras, and exhibits a concrete two-state
Kripke frame witness.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.modalLanguage`, `FirstOrder.Language.modalLanguage.rootConst`,
  `FirstOrder.Language.modalLanguage.edgeRel`, `FirstOrder.Language.modalLanguage.propRel`,
  `FirstOrder.Language.modalLanguage.instIsRelationalWithConstants`,
  `FirstOrder.Language.modalLanguage.instFiniteRelations`: the pointed modal signature over a
  type `P` of atomic propositions.
- `FirstOrder.Language.modalRoot`, `FirstOrder.Language.modalEdge`,
  `FirstOrder.Language.modalProp`: semantic accessors for the root constant, accessibility edge,
  and atomic propositions in a `(modalLanguage P)`-structure.
- `FirstOrder.Language.ModalPath`, `FirstOrder.Language.ModalCarr`,
  `FirstOrder.Language.modalCounitFun`, `FirstOrder.Language.modalStructure`,
  `FirstOrder.Language.modalObj`, `FirstOrder.Language.modalCounit`,
  `FirstOrder.Language.modalCoextFun`, `FirstOrder.Language.modalCoext`,
  `FirstOrder.Language.modalKleisliComonad`, `FirstOrder.Language.modalComonad`: the `k`-step
  modal game comonad `M_k` on `Struc.{w} (modalLanguage P)`.
- `FirstOrder.Language.modalComonad_preserves_strongInjective`,
  `FirstOrder.Language.isProperFactorizationSystem_modalCoalgebra`: preservation of strong
  injective homomorphisms and the lifted proper factorisation system on
  `(modalComonad P k).Coalgebra`.
- `FirstOrder.Language.ModalCoalgebra.toList`, `FirstOrder.Language.ModalCoalgebra.IsNonRoot`,
  `FirstOrder.Language.ModalCoalgebra.Le`, `FirstOrder.Language.ModalCoalgebra.le_refl`,
  `FirstOrder.Language.ModalCoalgebra.le_trans`,
  `FirstOrder.Language.ModalCoalgebra.le_antisymm`,
  `FirstOrder.Language.ModalCoalgebra.mem_iff_le`,
  `FirstOrder.Language.ModalCoalgebra.root_le`,
  `FirstOrder.Language.ModalCoalgebra.le_total_of_le`,
  `FirstOrder.Language.ModalCoalgebra.le_of_edge`: the rooted tree partial order on modal
  coalgebras.
- `FirstOrder.Language.modalComonad_kripke_witness`: concrete non-vacuity witness on a two-state
  Kripke frame.
-/

@[expose] public section

open CategoryTheory

namespace FirstOrder.Language

universe u v w w₁ w₂

/-! ### Private list and factorisation helpers -/

section PrivateHelpers

private lemma list_take_succ_ne_nil {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) ≠ [] := by
  intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega

private lemma list_take_succ_length_le {α : Type*} {l : List α} {i k : ℕ} (hlen : l.length ≤ k) :
    (l.take (i + 1)).length ≤ k := by
  rw [List.length_take]; omega

private lemma list_take_succ_getLast {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).getLast (list_take_succ_ne_nil hi) = l[i] := by
  rw [List.getLast_eq_getElem]
  have hlen : (l.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  simp [hlen]

private lemma list_take_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {m : ℕ} (hm : m ≤ l₁.length) : l₂.take m = l₁.take m := by
  obtain ⟨r, rfl⟩ := h; rw [List.take_append_of_le_length hm]

private lemma list_prefix_of_map_prefix {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : l₁.map f <+: l₂.map f) : l₁ <+: l₂ := by
  obtain ⟨r, hr⟩ := h
  have htake : (l₂.take l₁.length).map f = l₁.map f := by
    rw [List.map_take, ← hr, List.take_left' (by simp)]
  rw [← List.map_injective_iff.mpr hf htake]; exact List.take_prefix l₁.length l₂

private lemma list_prefix_or_prefix_of_prefixes {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  have htake : ∀ {x : List α}, x <+: l → x = l.take x.length := by rintro x ⟨_, rfl⟩; simp
  rw [htake h₁, htake h₂]
  rcases le_total l₁.length l₂.length with hle | hle
  · left; rw [← Nat.min_eq_left hle, ← List.take_take]; exact List.take_prefix _ _
  · right; rw [← Nat.min_eq_left hle, ← List.take_take]; exact List.take_prefix _ _

private lemma list_eq_of_prefix_of_length_eq {α : Type*} {l₁ l₂ : List α}
    (h : l₁ <+: l₂) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  obtain ⟨r, rfl⟩ := h
  simp [List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hlen; omega : r.length = 0)]

private lemma fin2_eta {α : Type*} (s : Fin 2 → α) : ![s 0, s 1] = s := by
  funext i; fin_cases i <;> rfl

private lemma fin1_eta {α : Type*} (s : Fin 1 → α) : ![s 0] = s := by
  funext i; fin_cases i; rfl

private theorem isProperFactorizationSystem_struc_aux (L : Language.{u, v}) :
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization
      (surjectiveHom.{u, v, w} L) (strongInjectiveHom.{u, v, w} L) := by
  have : (surjectiveHom.{u, v, w} L).IsStableUnderComposition :=
    { comp_mem := fun _ _ hf hg ↦ surjectiveHom_comp hf hg }
  have : (strongInjectiveHom.{u, v, w} L).IsStableUnderComposition :=
    { comp_mem := fun _ _ hf hg ↦ strongInjectiveHom_comp hf hg }
  have : MorphismProperty.HasFactorization
      (surjectiveHom.{u, v, w} L) (strongInjectiveHom.{u, v, w} L) :=
    { nonempty_mapFactorizationData := fun {A B} f ↦
        ⟨{ Z := imageStruc f
           i := imageFactorE f
           p := imageFactorM f
           fac := imageFactorE_comp_imageFactorM f
           hi := surjectiveHom_imageFactorE f
           hp := strongInjectiveHom_imageFactorM f }⟩ }
  rw [PaperLib.CategoryTheory.MorphismProperty.isProperFactorization_iff]
  refine ⟨MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le
      (surjectiveHom.{u, v, w} L) (strongInjectiveHom.{u, v, w} L)
      (fun _ _ f hf ↦ by have : IsIso f := hf; exact surjectiveHom_of_isIso f)
      (fun _ _ f hf ↦ by have : IsIso f := hf; exact strongInjectiveHom_of_isIso f)
      (fun i p hi hp ↦ (hasUniqueLiftingProperty_iff i p).mpr
        (fun {u v} hsq ↦ existsUnique_lift_surjective_strongInjective hi hp u v hsq)),
    fun _ _ _ he ↦ epi_of_surjectiveHom he,
    fun _ _ _ hm ↦ mono_of_strongInjectiveHom hm⟩

end PrivateHelpers

/-! ### Pointed modal signature `modalLanguage` -/

section ModalLanguage

/-- The pointed modal signature over a type `P` of atomic propositions: a single constant symbol
(root), no positive-arity function symbols, unary relation symbols indexed by `P`, and a single
binary accessibility relation symbol. -/
def modalLanguage (P : Type u) : Language.{0, u} where
  Functions
    | 0 => PUnit
    | _ + 1 => PEmpty
  Relations
    | 1 => P
    | 2 => PUnit.{u + 1}
    | 0 => PEmpty.{u + 1}
    | _ + 3 => PEmpty.{u + 1}

/-- The distinguished root constant symbol of `modalLanguage P`. -/
def modalLanguage.rootConst (P : Type u) : (modalLanguage P).Constants :=
  PUnit.unit

/-- The distinguished binary accessibility relation symbol of `modalLanguage P`. -/
def modalLanguage.edgeRel (P : Type u) : (modalLanguage P).Relations 2 :=
  PUnit.unit

/-- The unary relation symbol of `modalLanguage P` corresponding to atomic proposition `p : P`. -/
def modalLanguage.propRel {P : Type u} (p : P) : (modalLanguage P).Relations 1 :=
  p

/-- `modalLanguage P` is relational with constants. -/
instance modalLanguage.instIsRelationalWithConstants (P : Type u) :
    (modalLanguage P).IsRelationalWithConstants where
  isEmpty_functions_succ _ := inferInstanceAs (IsEmpty PEmpty)

/-- Equivalence between all relation symbols of `modalLanguage P` and `Option P`, sending the
binary accessibility relation to `none` and each unary proposition `p` to `some p`. -/
def modalLanguageRelationsEquiv (P : Type u) :
    (Σ n, (modalLanguage P).Relations n) ≃ Option P where
  toFun
    | ⟨0, R⟩ => PEmpty.elim R
    | ⟨1, p⟩ => some p
    | ⟨2, PUnit.unit⟩ => none
    | ⟨_ + 3, R⟩ => PEmpty.elim R
  invFun
    | none => ⟨2, PUnit.unit⟩
    | some p => ⟨1, p⟩
  left_inv := by
    rintro ⟨_ | _ | _ | n, R⟩
    · exact PEmpty.elim R
    · rfl
    · cases R
      rfl
    · exact PEmpty.elim R
  right_inv := by
    rintro (_ | p) <;> rfl

/-- Nullary function symbols of `modalLanguage P`. -/
theorem modalLanguage_functions_zero (P : Type u) :
    (modalLanguage P).Functions 0 = PUnit := rfl

/-- Positive-arity function symbols of `modalLanguage P`. -/
theorem modalLanguage_functions_succ (P : Type u) (n : ℕ) :
    (modalLanguage P).Functions (n + 1) = PEmpty := rfl

/-- Unary relation symbols of `modalLanguage P`. -/
theorem modalLanguage_relations_one (P : Type u) :
    (modalLanguage P).Relations 1 = P := rfl

/-- Binary relation symbols of `modalLanguage P`. -/
theorem modalLanguage_relations_two (P : Type u) :
    (modalLanguage P).Relations 2 = PUnit.{u + 1} := rfl

/-- Nullary relation symbols of `modalLanguage P`. -/
theorem modalLanguage_relations_zero (P : Type u) :
    (modalLanguage P).Relations 0 = PEmpty.{u + 1} := rfl

/-- Relation symbols of arity `≥ 3` of `modalLanguage P`. -/
theorem modalLanguage_relations_add_three (P : Type u) (n : ℕ) :
    (modalLanguage P).Relations (n + 3) = PEmpty.{u + 1} := rfl

/-- `modalLanguage P` has a single constant symbol (`Subsingleton`). -/
instance modalLanguage.instSubsingletonConstants (P : Type u) :
    Subsingleton (modalLanguage P).Constants :=
  inferInstanceAs (Subsingleton PUnit)

/-- `modalLanguage P` has finitely many constant symbols. -/
instance modalLanguage.instFiniteConstants (P : Type u) :
    Finite (modalLanguage P).Constants :=
  inferInstanceAs (Finite PUnit)

/-- If `P` is finite, then `modalLanguage P` has finitely many relation symbols. -/
instance modalLanguage.instFiniteRelations (P : Type u) [Finite P] :
    Finite (Σ n, (modalLanguage P).Relations n) :=
  Finite.of_equiv (Option P) (modalLanguageRelationsEquiv P).symm

/-- The root element `c₀^A` of a `(modalLanguage P)`-structure `A`. -/
def modalRoot {P : Type u} {A : Type w} [(modalLanguage P).Structure A] : A :=
  Structure.funMap (L := modalLanguage P) (modalLanguage.rootConst P) Fin.elim0

/-- Explicit formula for `modalRoot`. -/
theorem modalRoot_def {P : Type u} {A : Type w} [(modalLanguage P).Structure A] :
    modalRoot (P := P) (A := A) =
      Structure.funMap (L := modalLanguage P) (modalLanguage.rootConst P) Fin.elim0 :=
  rfl

/-- The binary accessibility edge relation `E^A(x, y)` in a `(modalLanguage P)`-structure `A`. -/
def modalEdge {P : Type u} {A : Type w} [(modalLanguage P).Structure A]
    (x y : A) : Prop :=
  Structure.RelMap (L := modalLanguage P) (modalLanguage.edgeRel P) ![x, y]

/-- Explicit formula for `modalEdge`. -/
theorem modalEdge_def {P : Type u} {A : Type w} [(modalLanguage P).Structure A] :
    modalEdge (P := P) (A := A) = fun x y ↦
      Structure.RelMap (L := modalLanguage P) (modalLanguage.edgeRel P) ![x, y] :=
  rfl

/-- Characterization of `modalEdge`. -/
@[simp] theorem modalEdge_iff {P : Type u} {A : Type w} [(modalLanguage P).Structure A]
    (x y : A) :
    modalEdge (P := P) x y ↔
      Structure.RelMap (L := modalLanguage P) (modalLanguage.edgeRel P) ![x, y] :=
  Iff.rfl

/-- The unary atomic proposition `p^A(x)` in a `(modalLanguage P)`-structure `A`. -/
def modalProp {P : Type u} {A : Type w} [(modalLanguage P).Structure A]
    (p : P) (x : A) : Prop :=
  Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p) ![x]

/-- Explicit formula for `modalProp`. -/
theorem modalProp_def {P : Type u} {A : Type w} [(modalLanguage P).Structure A] :
    modalProp (P := P) (A := A) = fun p x ↦
      Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p) ![x] :=
  rfl

/-- Characterization of `modalProp`. -/
@[simp] theorem modalProp_iff {P : Type u} {A : Type w} [(modalLanguage P).Structure A]
    (p : P) (x : A) :
    modalProp (P := P) p x ↔
      Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p) ![x] :=
  Iff.rfl

/-- Every morphism in `Struc (modalLanguage P)` preserves `modalRoot`. -/
theorem modalHom_root {P : Type u} {A B : Struc.{w} (modalLanguage P)} (f : A ⟶ B) :
    f (modalRoot (P := P) (A := A)) = modalRoot (P := P) (A := B) := by
  have h := (Struc.toHom f).map_fun (modalLanguage.rootConst P) Fin.elim0
  have hz : (f ∘ Fin.elim0 : Fin 0 → B) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [hz] at h
  exact h

/-- Every morphism in `Struc (modalLanguage P)` preserves `modalEdge`. -/
theorem modalHom_edge {P : Type u} {A B : Struc.{w} (modalLanguage P)} (f : A ⟶ B)
    {x y : A} (h : modalEdge (P := P) x y) :
    modalEdge (P := P) (f x) (f y) := by
  have h' := (Struc.toHom f).map_rel (modalLanguage.edgeRel P) ![x, y] h
  have heq : (f ∘ ![x, y] : Fin 2 → B) = ![f x, f y] := by
    funext i
    fin_cases i <;> rfl
  rwa [heq] at h'

/-- Every morphism in `Struc (modalLanguage P)` preserves `modalProp`. -/
theorem modalHom_prop {P : Type u} {A B : Struc.{w} (modalLanguage P)} (f : A ⟶ B)
    (p : P) {x : A} (h : modalProp (P := P) p x) :
    modalProp (P := P) p (f x) := by
  have h' := (Struc.toHom f).map_rel (modalLanguage.propRel p) ![x] h
  have heq : (f ∘ ![x] : Fin 1 → B) = ![f x] := by
    funext i
    fin_cases i
    rfl
  rwa [heq] at h'

end ModalLanguage

/-! ### Modal paths, carrier, counit, and `modalComonad` (`M_k`) -/

section ModalComonad

/-- Nonempty root-anchored paths of length at most `k` in a `(modalLanguage P)`-structure `A`:
lists `l = [a₁, ..., aₙ]` with `1 ≤ n ≤ k`, an edge from `c₀^A` to `a₁`, and edges between
consecutive entries `aᵢ` and `aᵢ₊₁`. -/
abbrev ModalPath (P : Type u) (k : ℕ) (A : Type w) [(modalLanguage P).Structure A] : Type w :=
  { l : List A //
    l ≠ [] ∧
    l.length ≤ k ∧
    (∀ h : 0 < l.length, modalEdge (P := P) (modalRoot (P := P) (A := A)) (l[0]'h)) ∧
    (∀ (i : ℕ) (hi : i + 1 < l.length),
      modalEdge (P := P) (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)) }

/-- Unfolding identity for `ModalPath`. -/
theorem modalPath_def (P : Type u) (k : ℕ) (A : Type w) [(modalLanguage P).Structure A] :
    ModalPath P k A =
      { l : List A //
        l ≠ [] ∧
        l.length ≤ k ∧
        (∀ h : 0 < l.length, modalEdge (P := P) (modalRoot (P := P) (A := A)) (l[0]'h)) ∧
        (∀ (i : ℕ) (hi : i + 1 < l.length),
          modalEdge (P := P) (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)) } :=
  rfl

/-- Carrier of the `k`-step modal game comonad applied to a `(modalLanguage P)`-structure `A`:
root-anchored paths of length `1 ≤ n ≤ k` together with a fresh root `Sum.inr PUnit.unit`. -/
abbrev ModalCarr (P : Type u) (k : ℕ) (A : Type w) [(modalLanguage P).Structure A] : Type w :=
  ModalPath P k A ⊕ PUnit

/-- Unfolding identity for `ModalCarr`. -/
theorem modalCarr_def (P : Type u) (k : ℕ) (A : Type w) [(modalLanguage P).Structure A] :
    ModalCarr P k A = (ModalPath P k A ⊕ PUnit) :=
  rfl

/-- Underlying counit map `M_k(A) → A`, sending the fresh root to `c₀^A` and each path to its
final vertex. -/
def modalCounitFun {P : Type u} {k : ℕ} {A : Type w} [(modalLanguage P).Structure A] :
    ModalCarr P k A → A
  | Sum.inl l => l.1.getLast l.2.1
  | Sum.inr PUnit.unit => modalRoot (P := P) (A := A)

/-- Explicit formula for `modalCounitFun`. -/
theorem modalCounitFun_def {P : Type u} {k : ℕ} {A : Type w} [(modalLanguage P).Structure A] :
    modalCounitFun (P := P) (k := k) (A := A) = fun x ↦
      match x with
      | Sum.inl l => l.1.getLast l.2.1
      | Sum.inr PUnit.unit => modalRoot (P := P) (A := A) :=
  rfl

/-- Evaluation of `modalCounitFun` on a nonempty root-anchored path. -/
@[simp] theorem modalCounitFun_inl {P : Type u} {k : ℕ} {A : Type w}
    [(modalLanguage P).Structure A] (l : ModalPath P k A) :
    modalCounitFun (P := P) (k := k) (Sum.inl l) = l.1.getLast l.2.1 :=
  rfl

/-- Evaluation of `modalCounitFun` on the root element. -/
@[simp] theorem modalCounitFun_inr {P : Type u} {k : ℕ} {A : Type w}
    [(modalLanguage P).Structure A] :
    modalCounitFun (P := P) (k := k) (A := A) (Sum.inr PUnit.unit) =
      modalRoot (P := P) (A := A) :=
  rfl

/-- The `(modalLanguage P)`-structure on `ModalCarr P k A`: the root constant is
`Sum.inr PUnit.unit`, an accessibility edge goes from the root to every length-`1` path and from
each path to its one-step extensions, and each atomic proposition `p` is pulled back along
`modalCounitFun`. -/
@[instance_reducible]
def modalStructure (P : Type u) (k : ℕ) (A : Type w) [(modalLanguage P).Structure A] :
    (modalLanguage P).Structure (ModalCarr P k A) where
  funMap {n} f _ :=
    match n, f with
    | 0, PUnit.unit => Sum.inr PUnit.unit
    | _ + 1, f => PEmpty.elim f
  RelMap {n} R s :=
    match n, R with
    | 0, R => PEmpty.elim R
    | 1, p =>
      Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p)
        (modalCounitFun (P := P) (k := k) ∘ s)
    | 2, PUnit.unit =>
      (s 0 = Sum.inr PUnit.unit ∧
        ∃ l' : ModalPath P k A, s 1 = Sum.inl l' ∧ l'.1.length = 1) ∨
      (∃ l l' : ModalPath P k A,
        s 0 = Sum.inl l ∧ s 1 = Sum.inl l' ∧ l.1 <+: l'.1 ∧ l'.1.length = l.1.length + 1)
    | _ + 3, R => PEmpty.elim R

attribute [local instance] modalStructure

/-- Constant interpretation in `modalStructure`. -/
@[simp] theorem modalStructure_funMap_zero (P : Type u) (k : ℕ) (A : Type w)
    [(modalLanguage P).Structure A] (x : Fin 0 → ModalCarr P k A) :
    @Structure.funMap (modalLanguage P) (ModalCarr P k A) (modalStructure P k A) 0
      (modalLanguage.rootConst P) x = Sum.inr PUnit.unit :=
  rfl

/-- Unary proposition interpretation in `modalStructure`. -/
@[simp] theorem modalStructure_relMap_prop (P : Type u) (k : ℕ) (A : Type w)
    [(modalLanguage P).Structure A] (p : P) (s : Fin 1 → ModalCarr P k A) :
    @Structure.RelMap (modalLanguage P) (ModalCarr P k A) (modalStructure P k A) 1
      (modalLanguage.propRel p) s ↔
      Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p)
        (modalCounitFun (P := P) (k := k) ∘ s) :=
  Iff.rfl

/-- Accessibility edge interpretation in `modalStructure`. -/
@[simp] theorem modalStructure_relMap_edge (P : Type u) (k : ℕ) (A : Type w)
    [(modalLanguage P).Structure A] (s : Fin 2 → ModalCarr P k A) :
    @Structure.RelMap (modalLanguage P) (ModalCarr P k A) (modalStructure P k A) 2
      (modalLanguage.edgeRel P) s ↔
      (s 0 = Sum.inr PUnit.unit ∧
        ∃ l' : ModalPath P k A, s 1 = Sum.inl l' ∧ l'.1.length = 1) ∨
      (∃ l l' : ModalPath P k A,
        s 0 = Sum.inl l ∧ s 1 = Sum.inl l' ∧ l.1 <+: l'.1 ∧ l'.1.length = l.1.length + 1) :=
  Iff.rfl

/-- Bundled `(modalLanguage P)`-structure `M_k(A)` in `Struc.{w} (modalLanguage P)`. -/
def modalObj (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    Struc.{w} (modalLanguage P) :=
  { carrier := ModalCarr P k A.carrier, str := modalStructure P k A.carrier }

/-- Underlying carrier of `modalObj P k A`. -/
theorem modalObj_carrier (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    (modalObj P k A).carrier = ModalCarr P k A.carrier :=
  rfl

/-- Constant interpretation in `modalObj P k A`. -/
@[simp] theorem modalObj_funMap_zero (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P))
    (c : (modalLanguage P).Constants) (x : Fin 0 → modalObj P k A) :
    Structure.funMap (L := modalLanguage P) (M := modalObj P k A) c x =
      (Sum.inr PUnit.unit : ModalCarr P k A.carrier) :=
  rfl

/-- Unary proposition interpretation in `modalObj P k A`. -/
@[simp] theorem modalObj_relMap_prop (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P))
    (p : P) (s : Fin 1 → modalObj P k A) :
    Structure.RelMap (L := modalLanguage P) (M := modalObj P k A)
      (modalLanguage.propRel p) s ↔
      Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p)
        (modalCounitFun (P := P) (k := k) ∘ s) :=
  Iff.rfl

/-- Accessibility edge interpretation in `modalObj P k A`. -/
@[simp] theorem modalObj_relMap_edge (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P))
    (s : Fin 2 → modalObj P k A) :
    Structure.RelMap (L := modalLanguage P) (M := modalObj P k A)
      (modalLanguage.edgeRel P) s ↔
      (s 0 = Sum.inr PUnit.unit ∧
        ∃ l' : ModalPath P k A.carrier, s 1 = Sum.inl l' ∧ l'.1.length = 1) ∨
      (∃ l l' : ModalPath P k A.carrier,
        s 0 = Sum.inl l ∧ s 1 = Sum.inl l' ∧ l.1 <+: l'.1 ∧ l'.1.length = l.1.length + 1) :=
  Iff.rfl

/-- The counit morphism `ε_A : modalObj P k A ⟶ A` in `Struc.{w} (modalLanguage P)`. -/
def modalCounit (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    modalObj P k A ⟶ A :=
  Struc.ofHom
    { toFun := modalCounitFun
      map_fun' := fun {n} f x ↦ by
        match n, f with
        | 0, PUnit.unit =>
          change modalRoot (P := P) (A := A) =
            Structure.funMap (L := modalLanguage P) (modalLanguage.rootConst P) _
          rw [modalRoot_def]
          congr 1
          funext i
          exact i.elim0
        | _ + 1, f => exact PEmpty.elim f
      map_rel' := fun {n} R s hs ↦ by
        match n, R with
        | 0, R => exact PEmpty.elim R
        | 1, p => exact hs
        | 2, PUnit.unit =>
          have hs' := (modalObj_relMap_edge P k A s).mp hs
          let s' : Fin 2 → ModalCarr P k A.carrier := s
          change Structure.RelMap (L := modalLanguage P) (modalLanguage.edgeRel P)
            (modalCounitFun (P := P) (k := k) ∘ s')
          rw [← fin2_eta (modalCounitFun (P := P) (k := k) ∘ s'), ← modalEdge_iff]
          dsimp only [Function.comp_apply]
          rcases hs' with ⟨hs0, l', hs1, hlen⟩ | ⟨l, l', hs0, hs1, hpre, hlen⟩
          · rw [show s' 0 = Sum.inr PUnit.unit from hs0, show s' 1 = Sum.inl l' from hs1,
              modalCounitFun_inr, modalCounitFun_inl]
            have h0 : 0 < l'.1.length := by omega
            have hlast : l'.1.getLast l'.2.1 = l'.1[0]'h0 := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [hlast]
            exact l'.2.2.2.1 h0
          · rw [show s' 0 = Sum.inl l from hs0, show s' 1 = Sum.inl l' from hs1,
              modalCounitFun_inl, modalCounitFun_inl]
            have hpos : 0 < l.1.length := List.length_pos_of_ne_nil l.2.1
            have hi : l.1.length - 1 + 1 < l'.1.length := by omega
            have hlast₁ : l.1.getLast l.2.1 = l'.1[l.1.length - 1]'(Nat.lt_of_succ_lt hi) := by
              rw [List.getLast_eq_getElem]
              obtain ⟨r, hr⟩ := hpre
              have hlt : l.1.length - 1 < l.1.length := by omega
              have hlt' : l.1.length - 1 < (l.1 ++ r).length := by
                rw [List.length_append]
                omega
              have happ := List.getElem_append_left hlt (bs := r) (h' := hlt')
              simpa [hr] using happ.symm
            have hlast₂ : l'.1.getLast l'.2.1 = l'.1[l.1.length - 1 + 1]'hi := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [hlast₁, hlast₂]
            exact l'.2.2.2.2 (l.1.length - 1) hi
        | _ + 3, R => exact PEmpty.elim R }

/-- Evaluation of `modalCounit P k A`. -/
@[simp] theorem modalCounit_apply (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P))
    (x : modalObj P k A) :
    modalCounit P k A x = modalCounitFun x :=
  rfl

/-- The `(i + 1)`-element prefix of a root-anchored path `w` for `i < w.1.length`. -/
def modalPathTake {P : Type u} {k : ℕ} {A : Type w} [(modalLanguage P).Structure A]
    (w : ModalPath P k A) {i : ℕ} (hi : i < w.1.length) : ModalPath P k A :=
  ⟨w.1.take (i + 1),
    by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      omega,
    by
      rw [List.length_take]
      exact Nat.le_trans (Nat.min_le_right _ _) w.2.2.1,
    fun h0 ↦ by
      have h0' : 0 < w.1.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
      simpa only [List.getElem_take] using w.2.2.2.1 h0',
    fun j hj ↦ by
      have hjw : j + 1 < w.1.length := by
        rw [List.length_take] at hj
        omega
      simpa only [List.getElem_take] using w.2.2.2.2 j hjw⟩

/-- Underlying list of `modalPathTake w hi`. -/
@[simp] theorem modalPathTake_val {P : Type u} {k : ℕ} {A : Type w}
    [(modalLanguage P).Structure A] (w : ModalPath P k A) {i : ℕ} (hi : i < w.1.length) :
    (modalPathTake w hi).1 = w.1.take (i + 1) :=
  rfl

/-- Coextension word built from a function `f : ModalCarr P k A → B` on a root-anchored path `w`. -/
def modalCoextList {P : Type u} {k : ℕ} {A : Type w₁} [(modalLanguage P).Structure A]
    {B : Type w₂} (f : ModalCarr P k A → B) (w : ModalPath P k A) : List B :=
  List.ofFn (fun i : Fin w.1.length ↦ f (Sum.inl (modalPathTake w i.2)))

/-- Explicit formula for `modalCoextList`. -/
theorem modalCoextList_def {P : Type u} {k : ℕ} {A : Type w₁} [(modalLanguage P).Structure A]
    {B : Type w₂} (f : ModalCarr P k A → B) :
    modalCoextList f = fun w : ModalPath P k A ↦
      List.ofFn (fun i : Fin w.1.length ↦ f (Sum.inl (modalPathTake w i.2))) :=
  rfl

/-- Length of `modalCoextList f w` equals `w.1.length`. -/
@[simp] theorem modalCoextList_length {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂}
    (f : ModalCarr P k A → B) (w : ModalPath P k A) :
    (modalCoextList f w).length = w.1.length := by
  simp [modalCoextList]

/-- Entry at index `i` of `modalCoextList f w`. -/
@[simp] theorem modalCoextList_getElem {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂} (f : ModalCarr P k A → B)
    (w : ModalPath P k A) (i : ℕ) (hi : i < (modalCoextList f w).length) :
    (modalCoextList f w)[i] =
      f (Sum.inl (modalPathTake w (i := i) (by simpa using hi))) := by
  simp [modalCoextList]

/-- `modalCoextList f w` is nonempty. -/
theorem modalCoextList_ne_nil {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂}
    (f : ModalCarr P k A → B) (w : ModalPath P k A) :
    modalCoextList f w ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [modalCoextList_length] at this
  exact w.2.1 (List.eq_nil_of_length_eq_zero this)

/-- `modalCoextList f w` has length at most `k`. -/
theorem modalCoextList_length_le {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂}
    (f : ModalCarr P k A → B) (w : ModalPath P k A) :
    (modalCoextList f w).length ≤ k := by
  rw [modalCoextList_length]
  exact w.2.2.1

/-- Taking the `(i + 1)`-prefix of `modalCoextList f w` commutes with `modalPathTake`. -/
theorem modalCoextList_take {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂}
    (f : ModalCarr P k A → B) (w : ModalPath P k A) {i : ℕ} (hi : i < w.1.length) :
    (modalCoextList f w).take (i + 1) = modalCoextList f (modalPathTake w hi) := by
  apply List.ext_getElem
  · simp only [modalCoextList, modalPathTake, List.length_take, List.length_ofFn,
      Nat.min_eq_left (Nat.succ_le_of_lt hi)]
  · intro j hj₁ hj₂
    have hj : j < i + 1 := by
      have : j < min (i + 1) w.1.length := by simpa [modalCoextList] using hj₁
      omega
    simp only [modalCoextList, List.getElem_take, List.getElem_ofFn]
    congr 1
    apply congrArg Sum.inl
    apply Subtype.ext
    dsimp only [modalPathTake]
    rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)]

/-- `modalCoextList f` is monotone with respect to list prefixes. -/
theorem modalCoextList_prefix {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂}
    (f : ModalCarr P k A → B) {w₁ w₂ : ModalPath P k A} (h : w₁.1 <+: w₂.1) :
    modalCoextList f w₁ <+: modalCoextList f w₂ := by
  have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2.1
  have hle : w₁.1.length ≤ w₂.1.length := h.length_le
  have hlt : w₁.1.length - 1 < w₂.1.length := by omega
  have heq : modalCoextList f w₁ = (modalCoextList f w₂).take w₁.1.length := by
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    rw [← hsub, modalCoextList_take f w₂ hlt]
    congr 1
    apply Subtype.ext
    dsimp only [modalPathTake]
    rw [hsub, list_take_eq_of_prefix h (le_refl _), List.take_length]
  rw [heq]
  exact List.take_prefix _ _

private lemma modalCoextList_getLast {P : Type u} {k : ℕ} {A : Type w₁}
    [(modalLanguage P).Structure A] {B : Type w₂}
    (f : ModalCarr P k A → B) (w : ModalPath P k A) :
    (modalCoextList f w).getLast (modalCoextList_ne_nil f w) = f (Sum.inl w) := by
  rw [List.getLast_eq_getElem]
  have hpos : 0 < w.1.length := List.length_pos_of_ne_nil w.2.1
  simp only [modalCoextList, List.getElem_ofFn, List.length_ofFn]
  congr 1
  apply congrArg Sum.inl
  apply Subtype.ext
  dsimp only [modalPathTake]
  have hsub : w.1.length - 1 + 1 = w.1.length := Nat.sub_add_cancel hpos
  rw [hsub, List.take_length]

/-- Coextension path `modalCoextPath f w : ModalPath P k B` induced by a morphism
`f : modalObj P k A ⟶ B`. -/
def modalCoextPath {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) (w : ModalPath P k A) : ModalPath P k B :=
  ⟨modalCoextList f w,
    modalCoextList_ne_nil f w,
    modalCoextList_length_le f w,
    fun h0 ↦ by
      have hpos : 0 < w.1.length := List.length_pos_of_ne_nil w.2.1
      simp only [modalCoextList, List.getElem_ofFn]
      have hedge : modalEdge (P := P) (A := modalObj P k A)
          (Sum.inr PUnit.unit) (Sum.inl (modalPathTake w hpos)) := by
        left
        refine ⟨rfl, modalPathTake w hpos, rfl, ?_⟩
        dsimp only [modalPathTake]
        rw [List.length_take]
        omega
      have hf := modalHom_edge f hedge
      have hroot : f (Sum.inr PUnit.unit) = modalRoot (P := P) (A := B) := modalHom_root f
      rwa [hroot] at hf,
    fun i hi ↦ by
      have hiw : i + 1 < w.1.length := by simpa [modalCoextList] using hi
      have hi0 : i < w.1.length := Nat.lt_of_succ_lt hiw
      simp only [modalCoextList, List.getElem_ofFn]
      have hedge : modalEdge (P := P) (A := modalObj P k A)
          (Sum.inl (modalPathTake w hi0)) (Sum.inl (modalPathTake w hiw)) := by
        right
        refine ⟨modalPathTake w hi0, modalPathTake w hiw, rfl, rfl, ?_, ?_⟩
        · dsimp only [modalPathTake]
          have : w.1.take (i + 1) = (w.1.take (i + 2)).take (i + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [this]
          exact List.take_prefix _ _
        · dsimp only [modalPathTake]
          rw [List.length_take, List.length_take]
          omega
      exact modalHom_edge f hedge⟩

/-- Underlying list of `modalCoextPath f w`. -/
@[simp] theorem modalCoextPath_val {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) (w : ModalPath P k A) :
    (modalCoextPath f w).1 = modalCoextList f w :=
  rfl

/-- Underlying coextension function `f* : ModalCarr P k A → ModalCarr P k B` induced by a
co-Kleisli morphism `f : modalObj P k A ⟶ B`. -/
def modalCoextFun {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) : ModalCarr P k A → ModalCarr P k B
  | Sum.inl w => Sum.inl (modalCoextPath f w)
  | Sum.inr PUnit.unit => Sum.inr PUnit.unit

/-- Explicit formula for `modalCoextFun`. -/
theorem modalCoextFun_def {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) :
    modalCoextFun f = fun x ↦
      match x with
      | Sum.inl w => Sum.inl (modalCoextPath f w)
      | Sum.inr PUnit.unit => Sum.inr PUnit.unit :=
  rfl

/-- Evaluation of `modalCoextFun f` on the root element. -/
@[simp] theorem modalCoextFun_inr {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) :
    modalCoextFun f (Sum.inr PUnit.unit) = Sum.inr PUnit.unit :=
  rfl

/-- Evaluation of `modalCoextFun f` on a root-anchored path. -/
@[simp] theorem modalCoextFun_inl {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) (w : ModalPath P k A) :
    modalCoextFun f (Sum.inl w) = Sum.inl (modalCoextPath f w) :=
  rfl

/-- Postcomposing `modalCoextFun f` with `modalCounitFun` recovers `f`. -/
theorem modalCounitFun_modalCoextFun {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) (x : modalObj P k A) :
    modalCounitFun (modalCoextFun f x) = f x := by
  cases x with
  | inl w => exact modalCoextList_getLast f w
  | inr u =>
    cases u
    exact (modalHom_root f).symm

/-- Coextension morphism `modalCoext f : modalObj P k A ⟶ modalObj P k B` induced by a
co-Kleisli morphism `f : modalObj P k A ⟶ B`. -/
def modalCoext {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) : modalObj P k A ⟶ modalObj P k B :=
  Struc.ofHom
    { toFun := modalCoextFun f
      map_fun' := fun {n} F x ↦ by
        match n, F with
        | 0, PUnit.unit => rfl
        | _ + 1, F => exact PEmpty.elim F
      map_rel' := fun {n} R s hs ↦ by
        match n, R with
        | 0, R => exact PEmpty.elim R
        | 1, p =>
          let p' : P := p
          have hfun : (modalCounitFun (P := P) (k := k) ∘ modalCoextFun f ∘ s) = (f ∘ s) := by
            funext i
            exact modalCounitFun_modalCoextFun f (s i)
          change Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p')
            (modalCounitFun (P := P) (k := k) ∘ modalCoextFun f ∘ s)
          rw [hfun]
          exact (Struc.toHom f).map_rel (modalLanguage.propRel p') s hs
        | 2, PUnit.unit =>
          have hs' := (modalObj_relMap_edge P k A s).mp hs
          let s' : Fin 2 → ModalCarr P k A.carrier := s
          let hf : ModalCarr P k A.carrier → B.carrier := fun y ↦ f y
          refine (modalObj_relMap_edge P k B (fun i ↦ modalCoextFun f (s' i))).mpr ?_
          rcases hs' with ⟨hs0, l', hs1, hlen⟩ | ⟨l, l', hs0, hs1, hpre, hlen⟩
          · left
            refine ⟨by change modalCoextFun f (s' 0) = _
                       rw [show s' 0 = Sum.inr PUnit.unit from hs0]; rfl,
              modalCoextPath f l',
              by change modalCoextFun f (s' 1) = _
                 rw [show s' 1 = Sum.inl l' from hs1]; rfl, ?_⟩
            rw [modalCoextPath_val, modalCoextList_length hf l']
            exact hlen
          · right
            refine ⟨modalCoextPath f l, modalCoextPath f l',
              by change modalCoextFun f (s' 0) = _
                 rw [show s' 0 = Sum.inl l from hs0]; rfl,
              by change modalCoextFun f (s' 1) = _
                 rw [show s' 1 = Sum.inl l' from hs1]; rfl,
              modalCoextList_prefix f hpre, ?_⟩
            rw [modalCoextPath_val, modalCoextPath_val, modalCoextList_length hf l',
              modalCoextList_length hf l]
            exact hlen
        | _ + 3, R => exact PEmpty.elim R }

/-- Evaluation of `modalCoext f`. -/
@[simp] theorem modalCoext_apply {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (f : modalObj P k A ⟶ B) (x : modalObj P k A) :
    modalCoext f x = modalCoextFun f x :=
  Struc.ofHom_apply _ x

/-- The `k`-step modal game comonad in Kleisli (coextension) form on
`Struc.{w} (modalLanguage P)`. -/
noncomputable def modalKleisliComonad (P : Type u) (k : ℕ) :
    KleisliComonad (Struc.{w} (modalLanguage P)) where
  obj := modalObj P k
  counit := modalCounit P k
  coext := modalCoext
  coext_counit A := by
    apply Struc.hom_ext
    intro x
    cases x with
    | inr u => cases u; rfl
    | inl w =>
      let hc : ModalCarr P k A.carrier → A.carrier := fun y ↦ modalCounit P k A y
      apply congrArg Sum.inl
      apply Subtype.ext
      apply List.ext_getElem
      · exact modalCoextList_length hc w
      · intro i hi₁ hi₂
        change (modalCoextList hc w)[i] = w.1[i]
        simp only [modalCoextList, List.getElem_ofFn, hc]
        exact list_take_succ_getLast hi₂
  coext_comp_counit {A B} f := by
    apply Struc.hom_ext
    intro x
    exact modalCounitFun_modalCoextFun f x
  coext_comp {A B D} f g := by
    apply Struc.hom_ext
    intro x
    cases x with
    | inr u => cases u; rfl
    | inl w =>
      let hf : ModalCarr P k A.carrier → B.carrier := fun y ↦ f y
      let hg : ModalCarr P k B.carrier → D.carrier := fun y ↦ g y
      let hfg : ModalCarr P k A.carrier → D.carrier := fun y ↦ (modalCoext f ≫ g) y
      have hlen1 : (modalCoextList hfg w).length = w.1.length := modalCoextList_length hfg w
      have hlen2 : (modalCoextList hg (modalCoextPath f w)).length = w.1.length := by
        rw [modalCoextList_length, modalCoextPath_val]
        exact modalCoextList_length hf w
      apply congrArg Sum.inl
      apply Subtype.ext
      apply List.ext_getElem
      · exact hlen1.trans hlen2.symm
      · intro i hi₁ hi₂
        have hi : i < w.1.length := by
          change i < (modalCoextList hfg w).length at hi₁
          rwa [modalCoextList_length] at hi₁
        change (modalCoextList hfg w)[i] =
          (modalCoextList hg (modalCoextPath f w))[i]
        simp only [modalCoextList, List.getElem_ofFn, hfg]
        apply congrArg (fun z ↦ g z)
        apply congrArg Sum.inl
        apply Subtype.ext
        exact (modalCoextList_take hf w hi).symm

/-- Object action of `modalKleisliComonad P k`. -/
@[simp] theorem modalKleisliComonad_obj (P : Type u) (k : ℕ)
    (A : Struc.{w} (modalLanguage P)) :
    (modalKleisliComonad P k).obj A = modalObj P k A :=
  rfl

/-- Counit component of `modalKleisliComonad P k`. -/
@[simp] theorem modalKleisliComonad_counit (P : Type u) (k : ℕ)
    (A : Struc.{w} (modalLanguage P)) :
    (modalKleisliComonad P k).counit A = modalCounit P k A :=
  rfl

/-- Coextension operator of `modalKleisliComonad P k`. -/
@[simp] theorem modalKleisliComonad_coext (P : Type u) (k : ℕ)
    {A B : Struc.{w} (modalLanguage P)} (f : modalObj P k A ⟶ B) :
    (modalKleisliComonad P k).coext f = modalCoext f :=
  rfl

/-- The `k`-step modal game comonad `M_k` on `Struc.{w} (modalLanguage P)`. -/
noncomputable def modalComonad (P : Type u) (k : ℕ) :
    Comonad (Struc.{w} (modalLanguage P)) :=
  (modalKleisliComonad.{u, w} P k).toComonad

/-- Unfolding identity for `modalComonad`. -/
theorem modalComonad_def (P : Type u) (k : ℕ) :
    modalComonad.{u, w} P k = (modalKleisliComonad.{u, w} P k).toComonad :=
  rfl

/-- Object action of `modalComonad P k`. -/
@[simp] theorem modalComonad_obj (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    (modalComonad P k).obj A = modalObj P k A :=
  rfl

/-- Counit component of `modalComonad P k`. -/
@[simp] theorem modalComonad_ε (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    (modalComonad P k).ε.app A = modalCounit P k A :=
  rfl

/-- Comultiplication component of `modalComonad P k`. -/
@[simp] theorem modalComonad_δ (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    (modalComonad P k).δ.app A = modalCoext (𝟙 (modalObj P k A)) :=
  rfl

/-- Counit evaluation of `modalComonad P k` on a root-anchored path. -/
theorem modalComonad_ε_inl (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P))
    (w : ModalPath P k A) :
    (modalComonad P k).ε.app A (Sum.inl w : ModalCarr P k A) = w.1.getLast w.2.1 :=
  rfl

/-- Counit evaluation of `modalComonad P k` on the root element. -/
theorem modalComonad_ε_inr (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    (modalComonad P k).ε.app A (Sum.inr PUnit.unit : ModalCarr P k A) =
      modalRoot (P := P) (A := A) :=
  rfl

/-- Morphism action of `modalComonad P k` on the root element. -/
theorem modalComonad_map_inr (P : Type u) (k : ℕ)
    {A B : Struc.{w} (modalLanguage P)} (m : A ⟶ B) :
    (modalComonad P k).map m (Sum.inr PUnit.unit : ModalCarr P k A) =
      (Sum.inr PUnit.unit : ModalCarr P k B) :=
  rfl

/-- Map a root-anchored path in `A` along a `(modalLanguage P)`-homomorphism `m : A ⟶ B`. -/
def modalPathMap {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (m : A ⟶ B) (w : ModalPath P k A) : ModalPath P k B :=
  ⟨w.1.map m,
    by simpa using w.2.1,
    by simpa using w.2.2.1,
    fun h0 ↦ by
      have h0' : 0 < w.1.length := by simpa using h0
      simp only [List.getElem_map]
      rw [← modalHom_root m]
      exact modalHom_edge m (w.2.2.2.1 h0'),
    fun i hi ↦ by
      have hi' : i + 1 < w.1.length := by simpa using hi
      simp only [List.getElem_map]
      exact modalHom_edge m (w.2.2.2.2 i hi')⟩

/-- Underlying list of `modalPathMap m w`. -/
@[simp] theorem modalPathMap_val {P : Type u} {k : ℕ} {A B : Struc.{w} (modalLanguage P)}
    (m : A ⟶ B) (w : ModalPath P k A) :
    (modalPathMap m w).1 = w.1.map m :=
  rfl

/-- Morphism action of `modalComonad P k` on a root-anchored path maps vertices entrywise by `m`. -/
theorem modalComonad_map_inl (P : Type u) (k : ℕ)
    {A B : Struc.{w} (modalLanguage P)} (m : A ⟶ B) (w : ModalPath P k A) :
    (modalComonad P k).map m (Sum.inl w : ModalCarr P k A) =
      (Sum.inl (modalPathMap m w) : ModalCarr P k B) := by
  change modalCoext (modalCounit P k A ≫ m) (Sum.inl w) = _
  apply congrArg Sum.inl
  apply Subtype.ext
  apply List.ext_getElem
  · exact Eq.trans (modalCoextList_length (modalCounit P k A ≫ m) w)
      (by rw [modalPathMap_val, List.length_map])
  · intro i hi₁ hi₂
    have hi : i < w.1.length := by
      rw [modalPathMap_val, List.length_map] at hi₂
      exact hi₂
    simp only [modalCoextPath_val, modalCoextList, modalPathMap_val, List.getElem_ofFn,
      List.getElem_map]
    exact congrArg m (list_take_succ_getLast hi)

/-- Comultiplication evaluation of `modalComonad P k` on the root element. -/
theorem modalComonad_δ_inr (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P)) :
    (modalComonad P k).δ.app A (Sum.inr PUnit.unit : ModalCarr P k A) =
      (Sum.inr PUnit.unit : ModalCarr P k (modalObj P k A)) :=
  rfl

/-- Comultiplication evaluation of `modalComonad P k` on a root-anchored path lists all nonempty
prefixes of the path. -/
theorem modalComonad_δ_inl (P : Type u) (k : ℕ) (A : Struc.{w} (modalLanguage P))
    (w : ModalPath P k A) :
    (modalComonad P k).δ.app A (Sum.inl w : ModalCarr P k A) =
      (Sum.inl (modalCoextPath (𝟙 (modalObj P k A)) w) : ModalCarr P k (modalObj P k A)) :=
  rfl

/-- The modal game comonad `modalComonad P k` preserves strong injective homomorphisms. -/
theorem modalComonad_preserves_strongInjective (P : Type u) (k : ℕ)
    {A B : Struc.{w} (modalLanguage P)} {m : A ⟶ B}
    (hm : strongInjectiveHom (modalLanguage P) m) :
    strongInjectiveHom (modalLanguage P) ((modalComonad P k).map m) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    cases x₁ with
    | inr u₁ =>
      cases u₁
      cases x₂ with
      | inr u₂ =>
        cases u₂
        rfl
      | inl w₂ =>
        simp only [modalComonad_map_inr, modalComonad_map_inl, reduceCtorEq] at h
    | inl w₁ =>
      cases x₂ with
      | inr u₂ =>
        cases u₂
        simp only [modalComonad_map_inl, modalComonad_map_inr, reduceCtorEq] at h
      | inl w₂ =>
        rw [modalComonad_map_inl, modalComonad_map_inl] at h
        have hl : w₁.1.map m = w₂.1.map m := congrArg Subtype.val (Sum.inl.inj h)
        have heq : w₁ = w₂ := Subtype.ext (List.map_injective_iff.mpr hm.1 hl)
        rw [heq]
  · intro n R s hs
    match n, R with
    | 0, R => exact PEmpty.elim R
    | 1, p =>
      apply hm.2 (modalLanguage.propRel p) (modalCounitFun ∘ s)
      have hcomp : m ∘ modalCounitFun ∘ s = modalCounitFun ∘ (modalComonad P k).map m ∘ s := by
        funext i
        have hnat := ConcreteCategory.congr_hom ((modalComonad P k).ε.naturality m) (s i)
        simp only [CategoryTheory.comp_apply, Functor.id_map] at hnat
        exact hnat.symm
      rw [hcomp]
      exact hs
    | 2, PUnit.unit =>
      rcases hs with ⟨h0, u', h1, hlen⟩ | ⟨u₁, u₂, h0, h1, hpre, hlen⟩
      · left
        cases hs0 : s 0 with
        | inl w₀ =>
          simp only [Function.comp_apply, hs0, modalComonad_map_inl, reduceCtorEq] at h0
        | inr u₀ =>
          cases u₀
          cases hs1 : s 1 with
          | inr u₁ =>
            cases u₁
            simp only [Function.comp_apply, hs1, modalComonad_map_inr, reduceCtorEq] at h1
          | inl w₁ =>
            rw [Function.comp_apply, hs1, modalComonad_map_inl] at h1
            refine ⟨rfl, w₁, rfl, ?_⟩
            have hval : w₁.1.map m = u'.1 := congrArg Subtype.val (Sum.inl.inj h1)
            simpa [← hval] using hlen
      · right
        cases hs0 : s 0 with
        | inr u₀ =>
          cases u₀
          simp only [Function.comp_apply, hs0, modalComonad_map_inr, reduceCtorEq] at h0
        | inl w₁ =>
          cases hs1 : s 1 with
          | inr u₁ =>
            cases u₁
            simp only [Function.comp_apply, hs1, modalComonad_map_inr, reduceCtorEq] at h1
          | inl w₂ =>
            rw [Function.comp_apply, hs0, modalComonad_map_inl] at h0
            rw [Function.comp_apply, hs1, modalComonad_map_inl] at h1
            have hv₁ : w₁.1.map m = u₁.1 := congrArg Subtype.val (Sum.inl.inj h0)
            have hv₂ : w₂.1.map m = u₂.1 := congrArg Subtype.val (Sum.inl.inj h1)
            rw [← hv₁, ← hv₂] at hpre hlen
            refine ⟨w₁, w₂, rfl, rfl, list_prefix_of_map_prefix hm.1 hpre, ?_⟩
            simpa using hlen
    | _ + 3, R => exact PEmpty.elim R

/-- The surjective–strong-injective proper factorisation system on `Struc.{w} (modalLanguage P)`
lifts to the Eilenberg–Moore category `(modalComonad P k).Coalgebra`. -/
theorem isProperFactorizationSystem_modalCoalgebra (P : Type u) (k : ℕ) :
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization
      ((surjectiveHom.{0, u, w} (modalLanguage P)).inverseImage
        (modalComonad.{u, w} P k).forget)
      ((strongInjectiveHom.{0, u, w} (modalLanguage P)).inverseImage
        (modalComonad.{u, w} P k).forget) := by
  have := isProperFactorizationSystem_struc_aux.{0, u, w} (modalLanguage P)
  exact Comonad.isProperFactorization_coalgebra
    (fun _ _ _ hm ↦ modalComonad_preserves_strongInjective P k hm)

end ModalComonad

/-! ### Rooted tree partial order on `(modalComonad P k).Coalgebra` -/

namespace ModalCoalgebra

variable {P : Type u} {k : ℕ}

/-- Forget the sum tag of a `ModalCarr P k A` element, sending the root `Sum.inr PUnit.unit` to
the empty list `[]` and each path `Sum.inl w` to its underlying nonempty list `w.1`. -/
def toList {A : Type w} [(modalLanguage P).Structure A] : ModalCarr P k A → List A
  | Sum.inl w => w.1
  | Sum.inr PUnit.unit => []

/-- Evaluation of `ModalCoalgebra.toList` on a path. -/
@[simp] theorem toList_inl {A : Type w} [(modalLanguage P).Structure A] (w : ModalPath P k A) :
    toList (Sum.inl w) = w.1 :=
  rfl

/-- Evaluation of `ModalCoalgebra.toList` on the root. -/
@[simp] theorem toList_inr {A : Type w} [(modalLanguage P).Structure A] :
    toList (P := P) (k := k) (A := A) (Sum.inr PUnit.unit) = [] :=
  rfl

/-- `ModalCoalgebra.toList` is injective because every `ModalPath` is nonempty. -/
theorem toList_injective {A : Type w} [(modalLanguage P).Structure A] :
    Function.Injective (toList (P := P) (k := k) (A := A)) := by
  intro x y h
  cases x with
  | inr u₁ =>
    cases u₁
    cases y with
    | inr u₂ =>
      cases u₂
      rfl
    | inl w₂ =>
      exact (w₂.2.1 h.symm).elim
  | inl w₁ =>
    cases y with
    | inr u₂ =>
      cases u₂
      exact (w₁.2.1 h).elim
    | inl w₂ =>
      exact congrArg Sum.inl (Subtype.ext h)

/-- An element `x` of a `(modalComonad P k)`-coalgebra `α` is non-root when `α.a x` is a
nonempty path (`Sum.inl`) rather than the root (`Sum.inr PUnit.unit`). -/
def IsNonRoot (α : (modalComonad.{u, w} P k).Coalgebra) (x : α.A) : Prop :=
  (α.a x : ModalCarr P k α.A).isLeft

/-- Unfolding identity for `ModalCoalgebra.IsNonRoot`. -/
theorem isNonRoot_def (α : (modalComonad.{u, w} P k).Coalgebra) :
    IsNonRoot α = fun x ↦ (α.a x : ModalCarr P k α.A).isLeft = true :=
  rfl

/-- Characterization of `ModalCoalgebra.IsNonRoot` via `Sum.inl`. -/
@[simp] theorem isNonRoot_iff (α : (modalComonad.{u, w} P k).Coalgebra) (x : α.A) :
    IsNonRoot α x ↔ ∃ w : ModalPath P k α.A, (α.a x : ModalCarr P k α.A) = Sum.inl w := by
  change (α.a x : ModalCarr P k α.A).isLeft = true ↔ _
  cases hx : (α.a x : ModalCarr P k α.A) with
  | inl w => exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ rfl⟩
  | inr u =>
    cases u
    refine ⟨fun h ↦ Bool.noConfusion h, fun ⟨w, hw⟩ ↦ ?_⟩
    cases hw

/-- The rooted tree partial order on a `(modalComonad P k)`-coalgebra `α`: `Le α x y` holds when
the path list `toList (α.a x)` is a prefix of `toList (α.a y)`. -/
def Le (α : (modalComonad.{u, w} P k).Coalgebra) (x y : α.A) : Prop :=
  toList (α.a x : ModalCarr P k α.A) <+: toList (α.a y : ModalCarr P k α.A)

/-- Unfolding identity for `ModalCoalgebra.Le`. -/
theorem le_def (α : (modalComonad.{u, w} P k).Coalgebra) :
    Le α = fun x y ↦ toList (α.a x : ModalCarr P k α.A) <+: toList (α.a y : ModalCarr P k α.A) :=
  rfl

/-- Characterization of `ModalCoalgebra.Le`. -/
@[simp] theorem le_iff (α : (modalComonad.{u, w} P k).Coalgebra) (x y : α.A) :
    Le α x y ↔ toList (α.a x : ModalCarr P k α.A) <+: toList (α.a y : ModalCarr P k α.A) :=
  Iff.rfl

/-- The coalgebra structure map `α.a` is injective (since `α.a ≫ ε = 𝟙`). -/
theorem a_injective (α : (modalComonad.{u, w} P k).Coalgebra) :
    Function.Injective α.a := by
  intro x y h
  have hx := ConcreteCategory.congr_hom α.counit x
  have hy := ConcreteCategory.congr_hom α.counit y
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hx hy
  rw [← hx, ← hy, h]

/-- Counit identity on a path: if `α.a y = Sum.inl w`, then `w.1.getLast w.2.1 = y`. -/
theorem getLast_eq (α : (modalComonad.{u, w} P k).Coalgebra) {y : α.A} {w : ModalPath P k α.A}
    (hy : (α.a y : ModalCarr P k α.A) = Sum.inl w) :
    w.1.getLast w.2.1 = y := by
  have hc := ConcreteCategory.congr_hom α.counit y
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hc
  change (modalComonad P k).ε.app α.A (α.a y : ModalCarr P k α.A) = y at hc
  rw [hy, modalComonad_ε_inl] at hc
  exact hc

/-- Counit identity on the root: if `α.a x = Sum.inr PUnit.unit`, then `x = modalRoot`. -/
theorem eq_root_of_a_inr (α : (modalComonad.{u, w} P k).Coalgebra) {x : α.A}
    (hx : (α.a x : ModalCarr P k α.A) = Sum.inr PUnit.unit) :
    x = modalRoot (P := P) (A := α.A) := by
  have hc := ConcreteCategory.congr_hom α.counit x
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hc
  change (modalComonad P k).ε.app α.A (α.a x : ModalCarr P k α.A) = x at hc
  rw [hx, modalComonad_ε_inr] at hc
  exact hc.symm

/-- The structure map `α.a` sends the root `modalRoot` to `Sum.inr PUnit.unit`. -/
theorem a_root (α : (modalComonad.{u, w} P k).Coalgebra) :
    (α.a (modalRoot (P := P) (A := α.A)) : ModalCarr P k α.A) = Sum.inr PUnit.unit :=
  modalHom_root α.a

/-- An element of `α.A` fails to be non-root if and only if it equals `modalRoot`. -/
theorem not_isNonRoot_iff_eq_root (α : (modalComonad.{u, w} P k).Coalgebra) (x : α.A) :
    ¬ IsNonRoot α x ↔ x = modalRoot (P := P) (A := α.A) := by
  constructor
  · intro h
    cases hx : (α.a x : ModalCarr P k α.A) with
    | inl w => exact (h ((isNonRoot_iff α x).mpr ⟨w, hx⟩)).elim
    | inr u =>
      cases u
      exact eq_root_of_a_inr α hx
  · rintro rfl
    rw [isNonRoot_iff, a_root]
    rintro ⟨w, hw⟩
    cases hw

/-- Coassociativity on paths: if `α.a y = Sum.inl w`, then for every `i < w.1.length`,
`α.a w.1[i]` is the `(i + 1)`-element prefix of `w`. -/
theorem a_getElem (α : (modalComonad.{u, w} P k).Coalgebra) {y : α.A} {w : ModalPath P k α.A}
    (hy : (α.a y : ModalCarr P k α.A) = Sum.inl w) {i : ℕ} (hi : i < w.1.length) :
    toList (α.a w.1[i] : ModalCarr P k α.A) = w.1.take (i + 1) ∧ IsNonRoot α w.1[i] := by
  have hca := ConcreteCategory.congr_hom α.coassoc y
  simp only [CategoryTheory.comp_apply] at hca
  change (modalComonad P k).δ.app α.A (α.a y : ModalCarr P k α.A) =
    (modalComonad P k).map α.a (α.a y : ModalCarr P k α.A) at hca
  rw [hy, modalComonad_δ_inl, modalComonad_map_inl] at hca
  have hpath : modalCoextPath (𝟙 (modalObj P k α.A)) w = modalPathMap α.a w :=
    Sum.inl.inj hca
  have hlist : (modalCoextPath (𝟙 (modalObj P k α.A)) w).1 = (modalPathMap α.a w).1 :=
    congrArg Subtype.val hpath
  have hi₁ : i < (modalCoextPath (𝟙 (modalObj P k α.A)) w).1.length := by
    rw [modalCoextPath_val, modalCoextList_length (fun y : ModalCarr P k α.A.carrier ↦
      (𝟙 (modalObj P k α.A)) y) w]
    exact hi
  have hi₂ : i < (modalPathMap α.a w).1.length := by
    rw [modalPathMap_val, List.length_map]
    exact hi
  have hget : (modalCoextPath (𝟙 (modalObj P k α.A)) w).1[i]'hi₁ =
      (modalPathMap α.a w).1[i]'hi₂ := by
    simp only [hlist]
    rfl
  simp only [modalCoextPath_val, modalCoextList, modalPathMap_val, List.getElem_ofFn,
    List.getElem_map] at hget
  have hval : (α.a w.1[i] : ModalCarr P k α.A) = Sum.inl (modalPathTake w hi) := hget.symm
  refine ⟨by rw [hval]; rfl, (isNonRoot_iff α w.1[i]).mpr ⟨modalPathTake w hi, hval⟩⟩

/-- Every root-anchored path occurring in the image of `α.a` has no duplicate vertices. -/
theorem nodup_of_a_inl (α : (modalComonad.{u, w} P k).Coalgebra) {y : α.A} {w : ModalPath P k α.A}
    (hy : (α.a y : ModalCarr P k α.A) = Sum.inl w) :
    w.1.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have ha : toList (α.a w.1[i] : ModalCarr P k α.A) = toList (α.a w.1[j] : ModalCarr P k α.A) :=
    congrArg (fun z ↦ toList (α.a z : ModalCarr P k α.A)) hij
  rw [(a_getElem α hy hi).1, (a_getElem α hy hj).1] at ha
  have hlen_eq : (w.1.take (i + 1)).length = (w.1.take (j + 1)).length :=
    congrArg List.length ha
  simp only [List.length_take] at hlen_eq
  rw [Nat.min_eq_left hi, Nat.min_eq_left hj] at hlen_eq
  exact Fin.ext (Nat.succ_inj.mp hlen_eq)

/-- `ModalCoalgebra.Le α` is reflexive on all elements of `α.A`. -/
theorem le_refl (α : (modalComonad.{u, w} P k).Coalgebra) (x : α.A) :
    Le α x x :=
  List.prefix_refl _

/-- `ModalCoalgebra.Le α` is transitive. -/
theorem le_trans {α : (modalComonad.{u, w} P k).Coalgebra} {x y z : α.A}
    (hxy : Le α x y) (hyz : Le α y z) : Le α x z :=
  hxy.trans hyz

/-- `ModalCoalgebra.Le α` is antisymmetric. -/
theorem le_antisymm {α : (modalComonad.{u, w} P k).Coalgebra} {x y : α.A}
    (hxy : Le α x y) (hyx : Le α y x) : x = y := by
  have hlen : (toList (α.a x : ModalCarr P k α.A)).length =
      (toList (α.a y : ModalCarr P k α.A)).length :=
    Nat.le_antisymm hxy.length_le hyx.length_le
  have hlist : toList (α.a x : ModalCarr P k α.A) = toList (α.a y : ModalCarr P k α.A) :=
    list_eq_of_prefix_of_length_eq hxy hlen
  exact a_injective α (toList_injective hlist)

/-- The root element `modalRoot` is the least element for `ModalCoalgebra.Le α`. -/
theorem root_le (α : (modalComonad.{u, w} P k).Coalgebra) (y : α.A) :
    Le α (modalRoot (P := P) (A := α.A)) y := by
  rw [le_iff, a_root, toList_inr]
  exact List.nil_prefix

/-- Tree property: predecessors of any element `z` in `Le α` are linearly ordered. -/
theorem le_total_of_le {α : (modalComonad.{u, w} P k).Coalgebra} {x y z : α.A}
    (hxz : Le α x z) (hyz : Le α y z) : Le α x y ∨ Le α y x :=
  list_prefix_or_prefix_of_prefixes hxz hyz

/-- Membership in the path `w.1` of `y` coincides precisely with being a non-root predecessor of
`y` in `ModalCoalgebra.Le α`. -/
theorem mem_iff_le (α : (modalComonad.{u, w} P k).Coalgebra) {x y : α.A} {w : ModalPath P k α.A}
    (hy : (α.a y : ModalCarr P k α.A) = Sum.inl w) :
    x ∈ w.1 ↔ IsNonRoot α x ∧ Le α x y := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨htake, hnr⟩ := a_getElem α hy hi
    refine ⟨hnr, ?_⟩
    rw [le_iff, htake, hy, toList_inl]
    exact List.take_prefix (i + 1) w.1
  · rintro ⟨hnr, hle⟩
    obtain ⟨w₁, hx⟩ := (isNonRoot_iff α x).mp hnr
    rw [le_iff, hx, hy, toList_inl, toList_inl] at hle
    have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2.1
    have hlt : w₁.1.length - 1 < w.1.length := by
      have := hle.length_le
      omega
    have htake := (a_getElem α hy hlt).1
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    rw [hsub, list_take_eq_of_prefix hle (Nat.le_refl _), List.take_length] at htake
    have ha : (α.a w.1[w₁.1.length - 1] : ModalCarr P k α.A) = (α.a x : ModalCarr P k α.A) :=
      toList_injective (by rw [htake, hx, toList_inl])
    have heq : w.1[w₁.1.length - 1] = x := a_injective α ha
    rw [← heq]
    exact List.getElem_mem hlt

/-- Every accessibility edge in a modal coalgebra `α` strictly steps upward by one level in
`ModalCoalgebra.Le α`. -/
theorem le_of_edge (α : (modalComonad.{u, w} P k).Coalgebra) {x y : α.A}
    (h : modalEdge (P := P) x y) :
    Le α x y ∧
      (toList (α.a y : ModalCarr P k α.A)).length =
        (toList (α.a x : ModalCarr P k α.A)).length + 1 := by
  have hf := modalHom_edge α.a h
  rcases hf with ⟨h0, l', h1, hlen⟩ | ⟨l, l', h0, h1, hpre, hlen⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [le_iff]
    change toList (α.a x : ModalCarr P k α.A) <+: toList (α.a y : ModalCarr P k α.A) ∧
      (toList (α.a y : ModalCarr P k α.A)).length =
        (toList (α.a x : ModalCarr P k α.A)).length + 1
    rw [h0, h1, toList_inr, toList_inl]
    exact ⟨List.nil_prefix, by simpa using hlen⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [le_iff]
    change toList (α.a x : ModalCarr P k α.A) <+: toList (α.a y : ModalCarr P k α.A) ∧
      (toList (α.a y : ModalCarr P k α.A)).length =
        (toList (α.a x : ModalCarr P k α.A)).length + 1
    rw [h0, h1, toList_inl, toList_inl]
    exact ⟨hpre, hlen⟩

/-- Action of a coalgebra morphism `f : α ⟶ β` on `β.a (f.f x)`. -/
theorem hom_a_apply {α β : (modalComonad.{u, w} P k).Coalgebra} (f : α ⟶ β) (x : α.A) :
    (β.a (f.f x) : ModalCarr P k β.A) =
      (modalComonad P k).map f.f (α.a x : ModalCarr P k α.A) := by
  have h := ConcreteCategory.congr_hom f.h x
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

/-- Every coalgebra morphism maps a path `w` at `x` to `modalPathMap f.f w` at `f.f x`. -/
theorem hom_a_inl {α β : (modalComonad.{u, w} P k).Coalgebra} (f : α ⟶ β) {x : α.A}
    {w : ModalPath P k α.A} (hx : (α.a x : ModalCarr P k α.A) = Sum.inl w) :
    (β.a (f.f x) : ModalCarr P k β.A) = Sum.inl (modalPathMap f.f w) := by
  rw [hom_a_apply, hx, modalComonad_map_inl]

/-- Every coalgebra morphism preserves the root (`Sum.inr PUnit.unit`). -/
theorem hom_a_inr {α β : (modalComonad.{u, w} P k).Coalgebra} (f : α ⟶ β) {x : α.A}
    (hx : (α.a x : ModalCarr P k α.A) = Sum.inr PUnit.unit) :
    (β.a (f.f x) : ModalCarr P k β.A) = Sum.inr PUnit.unit := by
  rw [hom_a_apply, hx, modalComonad_map_inr]

/-- Every coalgebra morphism both preserves and reflects `IsNonRoot`. -/
theorem hom_isNonRoot_iff {α β : (modalComonad.{u, w} P k).Coalgebra}
    (f : α ⟶ β) (x : α.A) :
    IsNonRoot β (f.f x) ↔ IsNonRoot α x := by
  cases hx : (α.a x : ModalCarr P k α.A) with
  | inl w =>
    rw [isNonRoot_iff, isNonRoot_iff, hom_a_inl f hx, hx]
    exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ ⟨modalPathMap f.f w, rfl⟩⟩
  | inr u =>
    cases u
    rw [isNonRoot_iff, isNonRoot_iff, hom_a_inr f hx, hx]
    constructor <;> rintro ⟨w, hw⟩ <;> cases hw

/-- Every coalgebra morphism is monotone with respect to `ModalCoalgebra.Le`. -/
theorem hom_le_of_le {α β : (modalComonad.{u, w} P k).Coalgebra} (f : α ⟶ β) {x y : α.A}
    (h : Le α x y) : Le β (f.f x) (f.f y) := by
  have hmap : ∀ z : α.A,
      toList (β.a (f.f z) : ModalCarr P k β.A) =
        (toList (α.a z : ModalCarr P k α.A)).map f.f := by
    intro z
    cases hz : (α.a z : ModalCarr P k α.A) with
    | inr u =>
      cases u
      rw [hom_a_inr f hz]
      rfl
    | inl w =>
      rw [hom_a_inl f hz]
      rfl
  rw [le_iff, hmap x, hmap y]
  exact h.map f.f

end ModalCoalgebra

/-! ### Concrete non-vacuity witness on a two-state Kripke frame -/

section Witness

@[instance_reducible] private def twoStateStr : (modalLanguage PUnit.{1}).Structure Bool where
  funMap {n} f _ :=
    match n, f with
    | 0, PUnit.unit => false
    | _ + 1, f => PEmpty.elim f
  RelMap {n} R x :=
    match n, R with
    | 0, R => PEmpty.elim R
    | 1, PUnit.unit => x 0 = true
    | 2, PUnit.unit => x 0 ≠ x 1
    | _ + 3, R => PEmpty.elim R

/-- Concrete non-vacuity witness on a two-state Kripke frame (`Bool` with root `false`, symmetric
toggle edge `x ≠ y`, and unary proposition holding at `true`): the cofree `(modalComonad PUnit 2)`
coalgebra contains a strictly ascending 3-element chain `r < x < y` along accessibility edges with
atomic proposition true at `x` and false at `y`. -/
theorem modalComonad_kripke_witness :
    ∃ (A : Struc.{0} (modalLanguage PUnit.{1}))
      (r x y : ((modalComonad PUnit.{1} 2).cofree.obj A).A),
      r ≠ x ∧ x ≠ y ∧
      ModalCoalgebra.Le ((modalComonad PUnit.{1} 2).cofree.obj A) r x ∧
      ModalCoalgebra.Le ((modalComonad PUnit.{1} 2).cofree.obj A) x y ∧
      ¬ ModalCoalgebra.Le ((modalComonad PUnit.{1} 2).cofree.obj A) y x ∧
      modalEdge (P := PUnit.{1}) r x ∧
      modalEdge (P := PUnit.{1}) x y ∧
      modalProp (P := PUnit.{1}) PUnit.unit x ∧
      ¬ modalProp (P := PUnit.{1}) PUnit.unit y := by
  let : (modalLanguage PUnit.{1}).Structure Bool := twoStateStr
  let α := (modalComonad PUnit.{1} 2).cofree.obj (Struc.of Bool)
  let r : α.A := (Sum.inr PUnit.unit : ModalCarr PUnit.{1} 2 Bool)
  let w₁ : ModalPath PUnit.{1} 2 Bool :=
    ⟨[true], by simp, by simp,
      fun _ ↦ by
        change (false : Bool) ≠ true
        decide,
      fun i hi ↦ by simp at hi⟩
  let w₂ : ModalPath PUnit.{1} 2 Bool :=
    ⟨[true, false], by simp, by simp,
      fun _ ↦ by
        change (false : Bool) ≠ true
        decide,
      fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        change (true : Bool) ≠ false
        decide⟩
  let x : α.A := (Sum.inl w₁ : ModalCarr PUnit.{1} 2 Bool)
  let y : α.A := (Sum.inl w₂ : ModalCarr PUnit.{1} 2 Bool)
  have hrx_ne : r ≠ x := by
    intro h
    have h' : (Sum.inr PUnit.unit : ModalCarr PUnit.{1} 2 Bool) = Sum.inl w₁ := h
    cases h'
  have hxy_ne : x ≠ y := by
    intro h
    have hval : w₁ = w₂ := Sum.inl.inj h
    have hl : w₁.1 = w₂.1 := congrArg Subtype.val hval
    simp [w₁, w₂] at hl
  have hrx_edge : modalEdge (P := PUnit.{1}) r x := by
    left
    exact ⟨rfl, w₁, rfl, rfl⟩
  have hxy_edge : modalEdge (P := PUnit.{1}) x y := by
    right
    refine ⟨w₁, w₂, rfl, rfl, ⟨[false], rfl⟩, rfl⟩
  have hle_rx : ModalCoalgebra.Le α r x := (ModalCoalgebra.le_of_edge α hrx_edge).1
  have hle_xy : ModalCoalgebra.Le α x y := (ModalCoalgebra.le_of_edge α hxy_edge).1
  have hnot_yx : ¬ ModalCoalgebra.Le α y x := fun hyx ↦
    hxy_ne (ModalCoalgebra.le_antisymm hle_xy hyx)
  have hpx : modalProp (P := PUnit.{1}) PUnit.unit x := by
    rw [modalProp_iff]
    change (true : Bool) = true
    rfl
  have hnpy : ¬ modalProp (P := PUnit.{1}) PUnit.unit y := by
    rw [modalProp_iff]
    change (false : Bool) ≠ true
    decide
  exact ⟨Struc.of Bool, r, x, y, hrx_ne, hxy_ne, hle_rx, hle_xy, hnot_yx,
    hrx_edge, hxy_edge, hpx, hnpy⟩

end Witness

end FirstOrder.Language
