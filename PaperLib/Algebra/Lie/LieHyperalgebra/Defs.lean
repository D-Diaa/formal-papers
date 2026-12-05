module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.Lie.Basic

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# General Hyperrings, Hypervector Spaces, and Lie Hyperalgebras

This module develops the multivalued ring, module, vector space, and Lie algebra hierarchy
underlying Lie hyperalgebras over general hyperfields: set-valued multiplication (`HyperMul`) and
set-list hyperoperations (`haddListSet`, `hmulListSet`), `GeneralHyperring` and `GeneralHyperfield`
with `DiscreteHyper` and `OfKrasner` embeddings, `HyperSMul` / `HyperModule` / `HyperVectorSpace`,
and `HyperBracket` / `LieHyperalgebra` / `derivedHyperSet` with a genuinely multivalued witness
over Krasner's rational quotient hyperfield `ℚ / ℚˣ`.

## Main declarations
- `HyperMul`, `hmulLeft`, `hmulRight`, `hmulSet`, `hmulList`, `haddListSet`, `hmulListSet`:
  set-valued multiplication and right-associated set-list hypersums and hyperproducts.
- `GeneralHyperring`, `GeneralHyperfield`, `OfKrasner`: general hyperrings, general hyperfields,
  and the wrapper lifting `KrasnerHyperring` / `KrasnerHyperfield` into the general hierarchy.
- `HyperSMul`, `hsmulLeft`, `hsmulRight`, `hsmulSet`, `HyperModule`, `HyperVectorSpace`:
  set-valued scalar multiplication, hypermodules, and hypervector spaces.
- `HyperBracket`, `hbracketLeft`, `hbracketRight`, `hbracketSet`, `LieHyperalgebra`,
  `derivedHyperSet`, `exists_multivalued_lieHyperalgebra`: Lie hyperalgebras, derived bracket
  subsets, and genuinely multivalued inhabitation witness.
-/

public section

namespace PaperLib

/-! ### Section 1: Set-Valued Multiplication and Set-List Hyperoperations -/

private lemma biUnion_hopSet_distrib {α δ : Type*}
    (hop₁ : α → α → Set α) (hop₂ : δ → δ → Set δ) (φ φ₁ φ₂ : α → Set δ)
    (h : ∀ a b, (⋃ u ∈ hop₁ a b, φ u) = Hyperop.hopSet hop₂ (φ₁ a) (φ₂ b)) (A B : Set α) :
    (⋃ u ∈ Hyperop.hopSet hop₁ A B, φ u) =
      Hyperop.hopSet hop₂ (⋃ a ∈ A, φ₁ a) (⋃ b ∈ B, φ₂ b) := by
  ext z; simp only [Set.mem_iUnion, Hyperop.mem_hopSet_iff]
  refine ⟨fun ⟨u, ⟨a, ha, b, hb, hu⟩, hzu⟩ ↦ ?_, fun ⟨p, ⟨a, ha, hp⟩, q, ⟨b, hb, hq⟩, hzp⟩ ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, hzp⟩ := Hyperop.mem_hopSet_iff.mp (h a b ▸ Set.mem_biUnion hu hzu)
    exact ⟨p, ⟨a, ha, hp⟩, q, ⟨b, hb, hq⟩, hzp⟩
  · obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.mp
      ((h a b).symm ▸ Hyperop.mem_hopSet_iff.mpr ⟨p, hp, q, hq, hzp⟩)
    exact ⟨u, ⟨a, ha, b, hb, hu⟩, hzu⟩

private lemma biUnion_const_of_nonempty {α β : Type*} {S : Set α} (hS : S.Nonempty) (c : β) :
    (⋃ _ ∈ S, ({c} : Set β)) = {c} := by
  rcases hS with ⟨s₀, hs₀⟩; ext z; simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ ⟨s₀, hs₀, hz⟩⟩

/-- Typeclass equipping a carrier `R` with a set-valued binary hypermultiplication. -/
class HyperMul (R : Type*) where
  /-- The binary hypermultiplication `a · b ⊆ R` on `R`. -/
  hmul : R → R → Set R

section HyperMulLiftings
variable {R : Type*} [HyperMul R]

/-- Left element-to-set hypermultiplication `a · B = ⋃ b ∈ B, hmul a b`. -/
@[expose] def hmulLeft (a : R) (B : Set R) : Set R := Hyperop.hopLeft HyperMul.hmul a B

lemma hmulLeft_def (a : R) (B : Set R) : hmulLeft a B = Hyperop.hopLeft HyperMul.hmul a B := rfl

/-- Right set-to-element hypermultiplication `A · b = ⋃ a ∈ A, hmul a b`. -/
@[expose] def hmulRight (A : Set R) (b : R) : Set R := Hyperop.hopRight HyperMul.hmul A b

lemma hmulRight_def (A : Set R) (b : R) : hmulRight A b = Hyperop.hopRight HyperMul.hmul A b := rfl

/-- Setwise hypermultiplication `A · B = ⋃ a ∈ A, ⋃ b ∈ B, hmul a b`. -/
@[expose] def hmulSet (A B : Set R) : Set R := Hyperop.hopSet HyperMul.hmul A B

lemma hmulSet_def (A B : Set R) : hmulSet A B = Hyperop.hopSet HyperMul.hmul A B := rfl

@[grind =] lemma mem_hmulLeft_iff {a z : R} {B : Set R} :
    z ∈ hmulLeft a B ↔ ∃ b ∈ B, z ∈ HyperMul.hmul a b := Hyperop.mem_hopLeft_iff

@[grind =] lemma mem_hmulRight_iff {A : Set R} {b z : R} :
    z ∈ hmulRight A b ↔ ∃ a ∈ A, z ∈ HyperMul.hmul a b := Hyperop.mem_hopRight_iff

@[grind =] lemma mem_hmulSet_iff {A B : Set R} {z : R} :
    z ∈ hmulSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ HyperMul.hmul a b := Hyperop.mem_hopSet_iff

@[simp] lemma hmulLeft_empty (a : R) : hmulLeft a ∅ = ∅ := Hyperop.hopLeft_empty _ a

@[simp] lemma hmulRight_empty (b : R) : hmulRight ∅ b = ∅ := Hyperop.hopRight_empty _ b

@[simp] lemma hmulSet_empty_left (B : Set R) : hmulSet ∅ B = ∅ := Hyperop.hopSet_empty_left _ B

@[simp] lemma hmulSet_empty_right (A : Set R) : hmulSet A ∅ = ∅ := Hyperop.hopSet_empty_right _ A

@[simp, grind =] lemma hmulSet_singleton_left (a : R) (B : Set R) :
    hmulSet {a} B = hmulLeft a B := Hyperop.hopSet_singleton_left _ a B

@[simp, grind =] lemma hmulSet_singleton_right (A : Set R) (b : R) :
    hmulSet A {b} = hmulRight A b := Hyperop.hopSet_singleton_right _ A b

@[simp, grind =] lemma hmulLeft_singleton (a b : R) :
    hmulLeft a {b} = HyperMul.hmul a b := Hyperop.hopLeft_singleton _ a b

@[simp, grind =] lemma hmulRight_singleton (a b : R) :
    hmulRight {a} b = HyperMul.hmul a b := Hyperop.hopRight_singleton _ a b

lemma hmulSet_singleton_singleton (a b : R) :
    hmulSet {a} {b} = HyperMul.hmul a b := Hyperop.hopSet_singleton_singleton _ a b

lemma hmulLeft_mono {a : R} {B₁ B₂ : Set R} (hB : B₁ ⊆ B₂) : hmulLeft a B₁ ⊆ hmulLeft a B₂ :=
  Hyperop.hopLeft_mono hB

lemma hmulRight_mono {A₁ A₂ : Set R} {b : R} (hA : A₁ ⊆ A₂) : hmulRight A₁ b ⊆ hmulRight A₂ b :=
  Hyperop.hopRight_mono hA

lemma hmulSet_mono {A₁ A₂ B₁ B₂ : Set R} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    hmulSet A₁ B₁ ⊆ hmulSet A₂ B₂ := Hyperop.hopSet_mono hA hB

lemma hmulLeft_union (a : R) (B₁ B₂ : Set R) :
    hmulLeft a (B₁ ∪ B₂) = hmulLeft a B₁ ∪ hmulLeft a B₂ := Hyperop.hopLeft_union _ a B₁ B₂

lemma hmulRight_union (A₁ A₂ : Set R) (b : R) :
    hmulRight (A₁ ∪ A₂) b = hmulRight A₁ b ∪ hmulRight A₂ b := Hyperop.hopRight_union _ A₁ A₂ b

lemma hmulSet_union_left (A₁ A₂ B : Set R) :
    hmulSet (A₁ ∪ A₂) B = hmulSet A₁ B ∪ hmulSet A₂ B := Hyperop.hopSet_union_left _ A₁ A₂ B

lemma hmulSet_union_right (A B₁ B₂ : Set R) :
    hmulSet A (B₁ ∪ B₂) = hmulSet A B₁ ∪ hmulSet A B₂ := Hyperop.hopSet_union_right _ A B₁ B₂
end HyperMulLiftings

section HmulList
variable {R : Type*} [HyperMul R] [One R]
/-- Right-associated finite-list hyperproduct `a₁ · (a₂ · ⋯ · aₙ)` with empty product `{1}`. -/
@[expose] def hmulList (l : List R) : Set R := Hyperop.hopList HyperMul.hmul 1 l

lemma hmulList_def (l : List R) : hmulList l = Hyperop.hopList HyperMul.hmul 1 l := rfl

@[simp, grind =] lemma hmulList_nil : hmulList ([] : List R) = {1} := rfl

@[simp, grind =] lemma hmulList_singleton (a : R) : hmulList [a] = {a} := rfl

@[simp, grind =] lemma hmulList_cons_cons (a b : R) (as : List R) :
    hmulList (a :: b :: as) = hmulLeft a (hmulList (b :: as)) := rfl

/-- Right-associated set-list hyperproduct `A₁ · (A₂ · ⋯ · Aₙ)` with empty product `{1}`. -/
@[expose] def hmulListSet : List (Set R) → Set R
  | [] => {1}
  | [A] => A
  | A :: B :: As => hmulSet A (hmulListSet (B :: As))

@[simp, grind =] lemma hmulListSet_nil : hmulListSet ([] : List (Set R)) = {1} := rfl

@[simp, grind =] lemma hmulListSet_singleton (A : Set R) : hmulListSet [A] = A := rfl

@[simp, grind =] lemma hmulListSet_cons_cons (A B : Set R) (As : List (Set R)) :
    hmulListSet (A :: B :: As) = hmulSet A (hmulListSet (B :: As)) := rfl

/-- Element-list hyperproduct `hmulList l` agrees with `hmulListSet` applied to singletons. -/
theorem hmulList_eq_hmulListSet_map_singleton (l : List R) :
    hmulList l = hmulListSet (l.map singleton) :=
  match l with
  | [] | [_] => rfl
  | a :: b :: as => by
    rw [hmulList_cons_cons, ← hmulSet_singleton_left,
      hmulList_eq_hmulListSet_map_singleton (b :: as)]; rfl

/-- Componentwise set inclusion lifts to `hmulListSet`. -/
theorem hmulListSet_mono {l₁ l₂ : List (Set R)} (h : List.Forall₂ (· ⊆ ·) l₁ l₂) :
    hmulListSet l₁ ⊆ hmulListSet l₂ :=
  match h with
  | .nil => Set.Subset.rfl
  | .cons hA .nil => hA
  | .cons hA (.cons hB hAs) => hmulSet_mono hA (hmulListSet_mono (.cons hB hAs))
end HmulList

section HaddListSet
variable {H : Type*} [HyperAdd H] [Zero H]
/-- Right-associated set-list hypersum `A₁ + (A₂ + ⋯ + Aₙ)` with empty sum `{0}`. -/
@[expose] def haddListSet : List (Set H) → Set H
  | [] => {0}
  | [A] => A
  | A :: B :: As => haddSet A (haddListSet (B :: As))

@[simp, grind =] lemma haddListSet_nil : haddListSet ([] : List (Set H)) = {0} := rfl

@[simp, grind =] lemma haddListSet_singleton (A : Set H) : haddListSet [A] = A := rfl

@[simp, grind =] lemma haddListSet_cons_cons (A B : Set H) (As : List (Set H)) :
    haddListSet (A :: B :: As) = haddSet A (haddListSet (B :: As)) := rfl

/-- Element-list hypersum `haddList l` agrees with `haddListSet` applied to singletons. -/
theorem haddList_eq_haddListSet_map_singleton (l : List H) :
    haddList l = haddListSet (l.map singleton) :=
  match l with
  | [] | [_] => rfl
  | x :: y :: xs => by
    rw [haddList_cons_cons, ← haddSet_singleton_left,
      haddList_eq_haddListSet_map_singleton (y :: xs)]; rfl

/-- Componentwise set inclusion lifts to `haddListSet`. -/
theorem haddListSet_mono {l₁ l₂ : List (Set H)} (h : List.Forall₂ (· ⊆ ·) l₁ l₂) :
    haddListSet l₁ ⊆ haddListSet l₂ :=
  match h with
  | .nil => Set.Subset.rfl
  | .cons hA .nil => hA
  | .cons hA (.cons hB hAs) => haddSet_mono hA (haddListSet_mono (.cons hB hAs))
end HaddListSet

section MartyNonempty
variable {H : Type*} [AddMartyHypergroup H]
/-- Left element-to-set hyperaddition preserves nonemptiness in an `AddMartyHypergroup`. -/
theorem haddLeft_nonempty (x : H) {B : Set H} (hB : B.Nonempty) : (haddLeft x B).Nonempty := by
  rcases hB with ⟨b, hb⟩
  exact (AddMartyHypergroup.hadd_nonempty x b).mono fun _ hz ↦ mem_haddLeft_iff.mpr ⟨b, hb, hz⟩

/-- Right set-to-element hyperaddition preserves nonemptiness in an `AddMartyHypergroup`. -/
theorem haddRight_nonempty {A : Set H} (y : H) (hA : A.Nonempty) : (haddRight A y).Nonempty := by
  rcases hA with ⟨a, ha⟩
  exact (AddMartyHypergroup.hadd_nonempty a y).mono fun _ hz ↦ mem_haddRight_iff.mpr ⟨a, ha, hz⟩

/-- Setwise hyperaddition of nonempty sets is nonempty in an `AddMartyHypergroup`. -/
theorem haddSet_nonempty {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    (haddSet A B).Nonempty := by
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩
  exact (AddMartyHypergroup.hadd_nonempty a b).mono
    fun _ hz ↦ mem_haddSet_iff.mpr ⟨a, ha, b, hb, hz⟩

/-- Every finite-list hypersum `haddList l` is nonempty in an `AddMartyHypergroup` with `0`. -/
theorem haddList_nonempty [Zero H] (l : List H) : (haddList l).Nonempty :=
  match l with
  | [] => ⟨0, by simp⟩
  | [x] => ⟨x, by simp⟩
  | x :: y :: xs => haddLeft_nonempty x (haddList_nonempty (y :: xs))

/-- The set-list hypersum `haddListSet l` is nonempty whenever every set in `l` is nonempty. -/
theorem haddListSet_nonempty [Zero H] {l : List (Set H)} (hl : ∀ A ∈ l, A.Nonempty) :
    (haddListSet l).Nonempty :=
  match l with
  | [] => ⟨0, by simp⟩
  | [A] => hl A (by simp)
  | A :: B :: As => haddSet_nonempty (hl A (by simp))
      (haddListSet_nonempty fun C hC ↦ hl C (List.mem_cons_of_mem A hC))

private lemma haddLeft_zero_of_id [Zero H] (hz : ∀ x : H, HyperAdd.hadd 0 x = {x}) (A : Set H) :
    haddLeft (0 : H) A = A := by ext x; simp [hz]

private lemma haddRight_zero_of_id [Zero H] (hz : ∀ x : H, HyperAdd.hadd x 0 = {x}) (A : Set H) :
    haddRight A (0 : H) = A := by ext x; simp [hz]

private lemma haddListSet_cons_of_id [Zero H] (hz : ∀ x : H, HyperAdd.hadd x 0 = {x})
    (A : Set H) (As : List (Set H)) : haddListSet (A :: As) = haddSet A (haddListSet As) :=
  match As with
  | [] => by simp [haddRight_zero_of_id hz]
  | _ :: _ => rfl

private lemma haddListSet_append_of_id [Zero H] (hz₁ : ∀ x : H, HyperAdd.hadd 0 x = {x})
    (hz₂ : ∀ x : H, HyperAdd.hadd x 0 = {x}) (l₁ l₂ : List (Set H)) :
    haddListSet (l₁ ++ l₂) = haddSet (haddListSet l₁) (haddListSet l₂) := by
  induction l₁ with
  | nil => simp [haddLeft_zero_of_id hz₁]
  | cons A As ih =>
    rw [List.cons_append, haddListSet_cons_of_id hz₂ A (As ++ l₂), ih,
      ← AddMartyHypergroup.haddSet_assoc, ← haddListSet_cons_of_id hz₂ A As]
end MartyNonempty

/-! ### Section 2: General Hyperrings, General Hyperfields, `DiscreteHyper`, and `OfKrasner` -/

/-- A general hyperring (Rota / Vougiouklis): an additive Marty hypergroup `(R, hadd)` equipped
with a nonempty, associative binary hypermultiplication distributing bilaterally over `hadd`. -/
class GeneralHyperring (R : Type*) extends AddMartyHypergroup R, HyperMul R where
  /-- Every binary hyperproduct `hmul a b` is nonempty. -/
  hmul_nonempty : ∀ a b : R, (hmul a b).Nonempty
  /-- Associativity `(a · b) · c = a · (b · c)` of hypermultiplication. -/
  hmul_assoc : ∀ a b c : R, hmulRight (hmul a b) c = hmulLeft a (hmul b c)
  /-- Left distributivity `a · (b + c) = a · b + a · c`. -/
  hmul_hadd : ∀ a b c : R, hmulLeft a (HyperAdd.hadd b c) = haddSet (hmul a b) (hmul a c)
  /-- Right distributivity `(a + b) · c = a · c + b · c`. -/
  hadd_hmul : ∀ a b c : R, hmulRight (HyperAdd.hadd a b) c = haddSet (hmul a c) (hmul b c)

namespace GeneralHyperring
variable {R : Type*} [GeneralHyperring R]
/-- Left element-to-set hypermultiplication preserves nonemptiness in a `GeneralHyperring`. -/
theorem hmulLeft_nonempty (a : R) {B : Set R} (hB : B.Nonempty) : (hmulLeft a B).Nonempty := by
  rcases hB with ⟨b, hb⟩
  exact (GeneralHyperring.hmul_nonempty a b).mono fun _ hz ↦ mem_hmulLeft_iff.mpr ⟨b, hb, hz⟩

/-- Right set-to-element hypermultiplication preserves nonemptiness in a `GeneralHyperring`. -/
theorem hmulRight_nonempty {A : Set R} (b : R) (hA : A.Nonempty) : (hmulRight A b).Nonempty := by
  rcases hA with ⟨a, ha⟩
  exact (GeneralHyperring.hmul_nonempty a b).mono fun _ hz ↦ mem_hmulRight_iff.mpr ⟨a, ha, hz⟩

/-- Setwise hypermultiplication of nonempty sets is nonempty in a `GeneralHyperring`. -/
theorem hmulSet_nonempty {A B : Set R} (hA : A.Nonempty) (hB : B.Nonempty) :
    (hmulSet A B).Nonempty := by
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩
  exact (GeneralHyperring.hmul_nonempty a b).mono
    fun _ hz ↦ mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hz⟩

/-- Every finite-list hyperproduct `hmulList l` is nonempty in a `GeneralHyperring` with `1`. -/
theorem hmulList_nonempty [One R] (l : List R) : (hmulList l).Nonempty :=
  match l with
  | [] => ⟨1, by simp⟩
  | [a] => ⟨a, by simp⟩
  | a :: b :: as => hmulLeft_nonempty a (hmulList_nonempty (b :: as))

/-- The set-list hyperproduct `hmulListSet l` is nonempty whenever every set in `l` is nonempty. -/
theorem hmulListSet_nonempty [One R] {l : List (Set R)} (hl : ∀ A ∈ l, A.Nonempty) :
    (hmulListSet l).Nonempty :=
  match l with
  | [] => ⟨1, by simp⟩
  | [A] => hl A (by simp)
  | A :: B :: As => hmulSet_nonempty (hl A (by simp))
      (hmulListSet_nonempty fun C hC ↦ hl C (List.mem_cons_of_mem A hC))

/-- Setwise associativity `(A · B) · C = A · (B · C)` in a `GeneralHyperring`. -/
theorem hmulSet_assoc (A B C : Set R) : hmulSet (hmulSet A B) C = hmulSet A (hmulSet B C) :=
  Hyperop.IsAssoc.hopSet_assoc GeneralHyperring.hmul_assoc A B C

/-- Left elementwise multiplication distributes over `haddSet`: `a · (B + C) = a · B + a · C`. -/
theorem hmulLeft_haddSet (a : R) (B C : Set R) :
    hmulLeft a (haddSet B C) = haddSet (hmulLeft a B) (hmulLeft a C) :=
  biUnion_hopSet_distrib HyperAdd.hadd HyperAdd.hadd (HyperMul.hmul a)
    (HyperMul.hmul a) (HyperMul.hmul a) (GeneralHyperring.hmul_hadd a) B C

/-- Right elementwise multiplication distributes over `haddSet`: `(A + B) · c = A · c + B · c`. -/
theorem hmulRight_haddSet (A B : Set R) (c : R) :
    hmulRight (haddSet A B) c = haddSet (hmulRight A c) (hmulRight B c) :=
  biUnion_hopSet_distrib HyperAdd.hadd HyperAdd.hadd (HyperMul.hmul · c)
    (HyperMul.hmul · c) (HyperMul.hmul · c) (fun a b ↦ GeneralHyperring.hadd_hmul a b c) A B

/-- Left setwise subdistributivity `A · (B + C) ⊆ A · B + A · C` in a `GeneralHyperring`. -/
theorem hmulSet_haddSet (A B C : Set R) :
    hmulSet A (haddSet B C) ⊆ haddSet (hmulSet A B) (hmulSet A C) := fun _ hz ↦ by
  rcases mem_hmulSet_iff.mp hz with ⟨a, ha, u, hu, hzu⟩
  have hsub : ∀ S : Set R, hmulLeft a S ⊆ hmulSet A S := fun S ↦ by
    rw [← hmulSet_singleton_left]; exact hmulSet_mono (Set.singleton_subset_iff.mpr ha) .rfl
  exact haddSet_mono (hsub B) (hsub C) (hmulLeft_haddSet a B C ▸ mem_hmulLeft_iff.mpr ⟨u, hu, hzu⟩)

/-- Right setwise subdistributivity `(A + B) · C ⊆ A · C + B · C` in a `GeneralHyperring`. -/
theorem haddSet_hmulSet (A B C : Set R) :
    hmulSet (haddSet A B) C ⊆ haddSet (hmulSet A C) (hmulSet B C) := fun _ hz ↦ by
  rcases mem_hmulSet_iff.mp hz with ⟨u, hu, c, hc, hzu⟩
  have hsub : ∀ S : Set R, hmulRight S c ⊆ hmulSet S C := fun S ↦ by
    rw [← hmulSet_singleton_right]; exact hmulSet_mono .rfl (Set.singleton_subset_iff.mpr hc)
  exact haddSet_mono (hsub A) (hsub B)
    (hmulRight_haddSet A B c ▸ mem_hmulRight_iff.mpr ⟨u, hu, hzu⟩)

/-- Left elementwise multiplication distributes over any nonempty list of sets in `haddListSet`. -/
theorem hmulLeft_haddListSet_of_ne_nil [Zero R] (a : R) {l : List (Set R)} (hl : l ≠ []) :
    hmulLeft a (haddListSet l) = haddListSet (l.map (hmulLeft a)) :=
  match l with
  | [] => absurd rfl hl
  | [_] => rfl
  | A :: B :: As => by
    rw [haddListSet_cons_cons, hmulLeft_haddSet,
      hmulLeft_haddListSet_of_ne_nil a (List.cons_ne_nil B As)]; rfl

/-- Right elementwise multiplication distributes over any nonempty list of sets in `haddListSet`. -/
theorem hmulRight_haddListSet_of_ne_nil [Zero R] {l : List (Set R)} (hl : l ≠ []) (c : R) :
    hmulRight (haddListSet l) c = haddListSet (l.map (hmulRight · c)) :=
  match l with
  | [] => absurd rfl hl
  | [_] => rfl
  | A :: B :: As => by
    rw [haddListSet_cons_cons, hmulRight_haddSet,
      hmulRight_haddListSet_of_ne_nil (List.cons_ne_nil B As) c]; rfl
end GeneralHyperring

/-- A general hyperfield: a `GeneralHyperring` equipped with scalar identities `0` and `1` whose
nonzero elements `F \ {0}` are closed under hypermultiplication and two-sided reproductive. -/
class GeneralHyperfield (F : Type*) [Zero F] [One F] extends GeneralHyperring F where
  /-- Left scalar additive identity `0 + a = {a}`. -/
  zero_hadd : ∀ a : F, HyperAdd.hadd 0 a = {a}
  /-- Right scalar additive identity `a + 0 = {a}`. -/
  hadd_zero : ∀ a : F, HyperAdd.hadd a 0 = {a}
  /-- Left scalar multiplicative identity `1 · a = {a}`. -/
  one_hmul : ∀ a : F, HyperMul.hmul 1 a = {a}
  /-- Right scalar multiplicative identity `a · 1 = {a}`. -/
  hmul_one : ∀ a : F, HyperMul.hmul a 1 = {a}
  /-- Nonzero elements are closed under hypermultiplication: `a ≠ 0 → b ≠ 0 → c ∈ a · b → c ≠ 0`. -/
  hmul_ne_zero : ∀ {a b c : F}, a ≠ 0 → b ≠ 0 → c ∈ HyperMul.hmul a b → c ≠ 0
  /-- Left multiplicative reproductivity on `F \ {0}`. -/
  reprod_hmul_left : ∀ {a : F}, a ≠ 0 → ∀ b : F, b ≠ 0 → ∃ u : F, u ≠ 0 ∧ b ∈ HyperMul.hmul a u
  /-- Right multiplicative reproductivity on `F \ {0}`. -/
  reprod_hmul_right : ∀ {a : F}, a ≠ 0 → ∀ b : F, b ≠ 0 → ∃ v : F, v ≠ 0 ∧ b ∈ HyperMul.hmul v a

attribute [simp, grind =] GeneralHyperfield.zero_hadd GeneralHyperfield.hadd_zero
  GeneralHyperfield.one_hmul GeneralHyperfield.hmul_one

namespace GeneralHyperfield
variable {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
@[simp, grind =] lemma zero_haddLeft (A : Set F) : haddLeft (0 : F) A = A :=
  haddLeft_zero_of_id GeneralHyperfield.zero_hadd A

@[simp, grind =] lemma haddRight_zero (A : Set F) : haddRight A (0 : F) = A :=
  haddRight_zero_of_id GeneralHyperfield.hadd_zero A

@[simp, grind =] lemma one_hmulLeft (A : Set F) : hmulLeft (1 : F) A = A := by
  ext a; simp [mem_hmulLeft_iff]

@[simp, grind =] lemma hmulRight_one (A : Set F) : hmulRight A (1 : F) = A := by
  ext a; simp [mem_hmulRight_iff]

/-- Uniform `cons` recursion for `haddList` in a `GeneralHyperfield`. -/
theorem haddList_cons (a : F) (as : List F) : haddList (a :: as) = haddLeft a (haddList as) :=
  Hyperop.hopList_cons_of_right_id GeneralHyperfield.hadd_zero a as

/-- Uniform `cons` recursion for `hmulList` in a `GeneralHyperfield`. -/
theorem hmulList_cons (a : F) (as : List F) : hmulList (a :: as) = hmulLeft a (hmulList as) :=
  Hyperop.hopList_cons_of_right_id GeneralHyperfield.hmul_one a as

/-- Uniform `cons` recursion for `haddListSet` in a `GeneralHyperfield`. -/
theorem haddListSet_cons (A : Set F) (As : List (Set F)) :
    haddListSet (A :: As) = haddSet A (haddListSet As) :=
  haddListSet_cons_of_id GeneralHyperfield.hadd_zero A As

/-- Uniform `cons` recursion for `hmulListSet` in a `GeneralHyperfield`. -/
theorem hmulListSet_cons (A : Set F) (As : List (Set F)) :
    hmulListSet (A :: As) = hmulSet A (hmulListSet As) :=
  match As with
  | [] => by simp
  | _ :: _ => rfl

/-- Set-list hypersum of a concatenation splits via `haddSet` in a `GeneralHyperfield`. -/
theorem haddListSet_append (l₁ l₂ : List (Set F)) :
    haddListSet (l₁ ++ l₂) = haddSet (haddListSet l₁) (haddListSet l₂) :=
  haddListSet_append_of_id GeneralHyperfield.zero_hadd GeneralHyperfield.hadd_zero l₁ l₂

/-- Set-list hyperproduct of a concatenation splits via `hmulSet` in a `GeneralHyperfield`. -/
theorem hmulListSet_append (l₁ l₂ : List (Set F)) :
    hmulListSet (l₁ ++ l₂) = hmulSet (hmulListSet l₁) (hmulListSet l₂) := by
  induction l₁ with
  | nil => simp
  | cons A As ih =>
    rw [List.cons_append, hmulListSet_cons A (As ++ l₂), ih, ← GeneralHyperring.hmulSet_assoc,
      ← hmulListSet_cons A As]

/-- Element-list hypersum of a concatenation splits via `haddSet` in a `GeneralHyperfield`. -/
theorem haddList_append (l₁ l₂ : List F) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  rw [haddList_eq_haddListSet_map_singleton, List.map_append, haddListSet_append,
    ← haddList_eq_haddListSet_map_singleton, ← haddList_eq_haddListSet_map_singleton]

/-- Element-list hyperproduct of a concatenation splits via `hmulSet` in a `GeneralHyperfield`. -/
theorem hmulList_append (l₁ l₂ : List F) :
    hmulList (l₁ ++ l₂) = hmulSet (hmulList l₁) (hmulList l₂) := by
  rw [hmulList_eq_hmulListSet_map_singleton, List.map_append, hmulListSet_append,
    ← hmulList_eq_hmulListSet_map_singleton, ← hmulList_eq_hmulListSet_map_singleton]

/-- Left elementwise multiplication distributes over any nonempty `haddListSet` in `F`. -/
theorem hmulLeft_haddListSet_of_ne_nil (a : F) {l : List (Set F)} (hl : l ≠ []) :
    hmulLeft a (haddListSet l) = haddListSet (l.map (hmulLeft a)) :=
  GeneralHyperring.hmulLeft_haddListSet_of_ne_nil a hl
end GeneralHyperfield

namespace DiscreteHyper
open _root_.DiscreteHyper
/-- Singleton hypermultiplication `hmul x y = {x * y}` on `DiscreteHyper α`. -/
instance instHyperMul {α : Type*} [Mul α] : HyperMul (DiscreteHyper α) :=
  ⟨fun x y ↦ {x * y}⟩

lemma hmul_def {α : Type*} [Mul α] (x y : DiscreteHyper α) : HyperMul.hmul x y = {x * y} := rfl

@[simp, grind =] lemma hmul_mk {α : Type*} [Mul α] (a b : α) :
    HyperMul.hmul (⟨a⟩ : DiscreteHyper α) ⟨b⟩ = {⟨a * b⟩} := rfl

/-- Setwise hypermultiplication on `DiscreteHyper α` consists of all wrapped pairwise products. -/
theorem hmulSet_eq {α : Type*} [Mul α] (A B : Set (DiscreteHyper α)) :
    hmulSet A B = {z : DiscreteHyper α | ∃ a ∈ A, ∃ b ∈ B, z = ⟨a.val * b.val⟩} := by
  ext z; simp [mem_hmulSet_iff, hmul_def, DiscreteHyper.mk_mul]

/-- Finite-list hyperproduct of wrapped elements `l.map DiscreteHyper.mk` equals `{⟨l.prod⟩}`. -/
theorem hmulList_eq {M : Type*} [Monoid M] (l : List M) :
    hmulList (l.map DiscreteHyper.mk) = {DiscreteHyper.mk l.prod} :=
  match l with
  | [] | [_] => by simp
  | a :: b :: as => by
    rw [List.map_cons, List.map_cons, hmulList_cons_cons, ← List.map_cons,
      hmulList_eq (b :: as), hmulLeft_singleton, hmul_mk]; simp [List.prod_cons]

/-- Every ordinary `Ring` induces a `GeneralHyperring` on `DiscreteHyper R`. -/
instance instGeneralHyperring {R : Type*} [Ring R] :
    GeneralHyperring (DiscreteHyper R) where
  hmul_nonempty a b := ⟨a * b, rfl⟩
  hmul_assoc a b c := by ext z; simp [hmul_def, mul_assoc]
  hmul_hadd a b c := by simp [hadd_def, hmul_def, DiscreteHyper.ext_iff, left_distrib]
  hadd_hmul a b c := by simp [hadd_def, hmul_def, DiscreteHyper.ext_iff, right_distrib]

/-- Every ordinary `Field` induces a `GeneralHyperfield` on `DiscreteHyper K`. -/
instance instGeneralHyperfield {K : Type*} [Field K] :
    GeneralHyperfield (DiscreteHyper K) where
  zero_hadd := Polygroup.zero_hadd
  hadd_zero := Polygroup.hadd_zero
  one_hmul a := by simp [hmul_def]
  hmul_one a := by simp [hmul_def]
  hmul_ne_zero ha hb hc := by
    rw [hmul_def, Set.mem_singleton_iff] at hc; exact hc ▸ mul_ne_zero ha hb
  reprod_hmul_left {a} ha b hb :=
    ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, by simp [hmul_def, mul_inv_cancel_left₀ ha]⟩
  reprod_hmul_right {a} ha b hb :=
    ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by simp [hmul_def, inv_mul_cancel_right₀ ha]⟩
end DiscreteHyper

/-- Type wrapper embedding any Krasner hyperring or Krasner hyperfield `R` (with multivalued
addition and single-valued multiplication) into the `GeneralHyperring` / `GeneralHyperfield`
hierarchy via singleton hypermultiplication `hmul x y = {⟨x.val * y.val⟩}`. -/
@[ext] structure OfKrasner (R : Type*) where
  /-- Underlying value in `R`. -/
  val : R

namespace OfKrasner
section Basic
variable {R : Type*}
/-- Canonical bijection `R ≃ OfKrasner R`. -/
@[expose] def equiv : R ≃ OfKrasner R := ⟨OfKrasner.mk, OfKrasner.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (a : R) : equiv a = ⟨a⟩ := rfl

@[simp, grind =] lemma equiv_symm_apply (x : OfKrasner R) : equiv.symm x = x.val := rfl

/-- `OfKrasner R` inherits nontriviality from `R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (OfKrasner R) := equiv.symm.nontrivial

/-- Zero element on `OfKrasner R`. -/
instance instZero [Zero R] : Zero (OfKrasner R) := ⟨⟨0⟩⟩

/-- Multiplicative identity on `OfKrasner R`. -/
instance instOne [One R] : One (OfKrasner R) := ⟨⟨1⟩⟩

/-- Additive negation on `OfKrasner R`. -/
instance instNeg [Neg R] : Neg (OfKrasner R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Multiplicative inverse on `OfKrasner R`. -/
instance instInv [Inv R] : Inv (OfKrasner R) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Hyperaddition lifted from `R` onto `OfKrasner R`. -/
instance instHyperAdd [HyperAdd R] : HyperAdd (OfKrasner R) := equiv.hyperAdd

/-- Singleton hypermultiplication `hmul x y = {⟨x.val * y.val⟩}` induced by `Mul R`. -/
instance instHyperMul [Mul R] : HyperMul (OfKrasner R) := ⟨fun x y ↦ {⟨x.val * y.val⟩}⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : OfKrasner R).val = 0 := rfl

@[simp, grind =] lemma val_one [One R] : (1 : OfKrasner R).val = 1 := rfl

@[simp, grind =] lemma val_neg [Neg R] (x : OfKrasner R) : (-x).val = -x.val := rfl

@[simp, grind =] lemma val_inv [Inv R] (x : OfKrasner R) : x⁻¹.val = x.val⁻¹ := rfl

@[simp, grind =] lemma mk_zero [Zero R] : (⟨0⟩ : OfKrasner R) = 0 := rfl

@[simp, grind =] lemma mk_one [One R] : (⟨1⟩ : OfKrasner R) = 1 := rfl

@[simp, grind =] lemma mk_neg [Neg R] (a : R) : (⟨-a⟩ : OfKrasner R) = -⟨a⟩ := rfl

lemma hadd_def [HyperAdd R] (x y : OfKrasner R) :
    HyperAdd.hadd x y = OfKrasner.mk '' HyperAdd.hadd x.val y.val := rfl

@[simp, grind =] lemma mem_hadd_iff [HyperAdd R] {x y z : OfKrasner R} :
    z ∈ HyperAdd.hadd x y ↔ z.val ∈ HyperAdd.hadd x.val y.val := by
  rw [hadd_def, Set.mem_image]; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨z.val, hz, rfl⟩⟩

lemma hmul_def [Mul R] (x y : OfKrasner R) : HyperMul.hmul x y = {⟨x.val * y.val⟩} := rfl

@[simp, grind =] lemma hmul_mk [Mul R] (a b : R) :
    HyperMul.hmul (⟨a⟩ : OfKrasner R) ⟨b⟩ = {⟨a * b⟩} := rfl

/-- `OfKrasner R` inherits `AddCanonicalHypergroup` from `R`. -/
instance instAddCanonicalHypergroup [AddCanonicalHypergroup R] :
    AddCanonicalHypergroup (OfKrasner R) := equiv.canonicalHypergroup

/-- Every `KrasnerHyperring` embeds as a `GeneralHyperring` via `OfKrasner`. -/
instance instGeneralHyperring [KrasnerHyperring R] : GeneralHyperring (OfKrasner R) where
  hmul_nonempty a b := ⟨⟨a.val * b.val⟩, rfl⟩
  hmul_assoc a b c := by ext z; simp [hmul_def, mul_assoc]
  hmul_hadd a b c := by
    ext z; simp only [mem_hmulLeft_iff, mem_hadd_iff, hmul_def, Set.mem_singleton_iff,
      haddSet_singleton_singleton, ← NonUnitalKrasnerHyperring.mul_hadd, Set.mem_image]
    exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u.val, hu, (congrArg val hzu).symm⟩,
      fun ⟨w, hw, hwz⟩ ↦ ⟨⟨w⟩, hw, OfKrasner.ext hwz.symm⟩⟩
  hadd_hmul a b c := by
    ext z; simp only [mem_hmulRight_iff, mem_hadd_iff, hmul_def, Set.mem_singleton_iff,
      haddSet_singleton_singleton, ← NonUnitalKrasnerHyperring.hadd_mul, Set.mem_image]
    exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u.val, hu, (congrArg val hzu).symm⟩,
      fun ⟨w, hw, hwz⟩ ↦ ⟨⟨w⟩, hw, OfKrasner.ext hwz.symm⟩⟩

/-- Every `KrasnerHyperfield` embeds as a `GeneralHyperfield` via `OfKrasner`. -/
instance instGeneralHyperfield {F : Type*} [KrasnerHyperfield F] :
    GeneralHyperfield (OfKrasner F) where
  zero_hadd := Polygroup.zero_hadd
  hadd_zero := Polygroup.hadd_zero
  one_hmul a := by ext z; simp [hmul_def, OfKrasner.ext_iff]
  hmul_one a := by ext z; simp [hmul_def, OfKrasner.ext_iff]
  hmul_ne_zero {a b c} ha hb hc := by
    rw [hmul_def, Set.mem_singleton_iff] at hc
    exact fun h ↦ mul_ne_zero (fun h₀ ↦ ha (OfKrasner.ext h₀)) (fun h₀ ↦ hb (OfKrasner.ext h₀))
      ((congrArg val hc).symm.trans (congrArg val h))
  reprod_hmul_left {a} ha b hb := by
    have ha' : a.val ≠ 0 := fun h ↦ ha (OfKrasner.ext h)
    refine ⟨⟨a.val⁻¹ * b.val⟩,
      fun h ↦ mul_ne_zero (inv_ne_zero ha') (fun h₀ ↦ hb (OfKrasner.ext h₀)) (congrArg val h),
      Set.mem_singleton_iff.mpr (OfKrasner.ext (mul_inv_cancel_left₀ ha' b.val).symm)⟩
  reprod_hmul_right {a} ha b hb := by
    have ha' : a.val ≠ 0 := fun h ↦ ha (OfKrasner.ext h)
    refine ⟨⟨b.val * a.val⁻¹⟩,
      fun h ↦ mul_ne_zero (fun h₀ ↦ hb (OfKrasner.ext h₀)) (inv_ne_zero ha') (congrArg val h),
      Set.mem_singleton_iff.mpr (OfKrasner.ext (inv_mul_cancel_right₀ ha' b.val).symm)⟩
end Basic
end OfKrasner

/-! ### Section 3: Hypermodules and Hypervector Spaces -/

/-- Typeclass equipping `M` with a set-valued scalar action `R → M → Set M` by `R`. -/
class HyperSMul (R M : Type*) where
  /-- Set-valued scalar multiplication `a · x ⊆ M`. -/
  hsmul : R → M → Set M

section HyperSMulLiftings
variable {R M : Type*} [HyperSMul R M]
/-- Left set-to-element scalar action `S · x = ⋃ a ∈ S, hsmul a x`. -/
@[expose] def hsmulLeft (S : Set R) (x : M) : Set M := ⋃ a ∈ S, HyperSMul.hsmul a x

lemma hsmulLeft_def (S : Set R) (x : M) : hsmulLeft S x = ⋃ a ∈ S, HyperSMul.hsmul a x := rfl

/-- Right element-to-set scalar action `a · A = ⋃ x ∈ A, hsmul a x`. -/
@[expose] def hsmulRight (a : R) (A : Set M) : Set M := ⋃ x ∈ A, HyperSMul.hsmul a x

lemma hsmulRight_def (a : R) (A : Set M) : hsmulRight a A = ⋃ x ∈ A, HyperSMul.hsmul a x := rfl

/-- Setwise scalar action `S · A = ⋃ a ∈ S, ⋃ x ∈ A, hsmul a x`. -/
@[expose] def hsmulSet (S : Set R) (A : Set M) : Set M := ⋃ a ∈ S, ⋃ x ∈ A, HyperSMul.hsmul a x

lemma hsmulSet_def (S : Set R) (A : Set M) :
    hsmulSet S A = ⋃ a ∈ S, ⋃ x ∈ A, HyperSMul.hsmul a x := rfl

@[grind =] lemma mem_hsmulLeft_iff {S : Set R} {x y : M} :
    y ∈ hsmulLeft S x ↔ ∃ a ∈ S, y ∈ HyperSMul.hsmul a x := by simp [hsmulLeft_def]

@[grind =] lemma mem_hsmulRight_iff {a : R} {A : Set M} {y : M} :
    y ∈ hsmulRight a A ↔ ∃ x ∈ A, y ∈ HyperSMul.hsmul a x := by simp [hsmulRight_def]

@[grind =] lemma mem_hsmulSet_iff {S : Set R} {A : Set M} {y : M} :
    y ∈ hsmulSet S A ↔ ∃ a ∈ S, ∃ x ∈ A, y ∈ HyperSMul.hsmul a x := by simp [hsmulSet_def]

@[simp] lemma hsmulLeft_empty (x : M) : hsmulLeft (∅ : Set R) x = ∅ := by simp [hsmulLeft_def]

@[simp] lemma hsmulRight_empty (a : R) : hsmulRight a (∅ : Set M) = ∅ := by simp [hsmulRight_def]

@[simp] lemma hsmulSet_empty_left (A : Set M) : hsmulSet (∅ : Set R) A = ∅ := by simp [hsmulSet_def]

@[simp] lemma hsmulSet_empty_right (S : Set R) : hsmulSet S (∅ : Set M) = ∅ := by
  simp [hsmulSet_def]

@[simp, grind =] lemma hsmulSet_singleton_left (a : R) (A : Set M) :
    hsmulSet {a} A = hsmulRight a A := by ext y; simp [mem_hsmulSet_iff, mem_hsmulRight_iff]

@[simp, grind =] lemma hsmulSet_singleton_right (S : Set R) (x : M) :
    hsmulSet S {x} = hsmulLeft S x := by ext y; simp [mem_hsmulSet_iff, mem_hsmulLeft_iff]

@[simp, grind =] lemma hsmulLeft_singleton (a : R) (x : M) :
    hsmulLeft {a} x = HyperSMul.hsmul a x := by simp [hsmulLeft_def]

@[simp, grind =] lemma hsmulRight_singleton (a : R) (x : M) :
    hsmulRight a {x} = HyperSMul.hsmul a x := by simp [hsmulRight_def]

lemma hsmulSet_singleton_singleton (a : R) (x : M) :
    hsmulSet {a} {x} = HyperSMul.hsmul a x := by simp

lemma hsmulLeft_mono {S₁ S₂ : Set R} {x : M} (hS : S₁ ⊆ S₂) :
    hsmulLeft S₁ x ⊆ hsmulLeft S₂ x := fun _ hy ↦ by
  rcases mem_hsmulLeft_iff.mp hy with ⟨a, ha, hya⟩; exact mem_hsmulLeft_iff.mpr ⟨a, hS ha, hya⟩

lemma hsmulRight_mono {a : R} {A₁ A₂ : Set M} (hA : A₁ ⊆ A₂) :
    hsmulRight a A₁ ⊆ hsmulRight a A₂ := fun _ hy ↦ by
  rcases mem_hsmulRight_iff.mp hy with ⟨x, hx, hyx⟩; exact mem_hsmulRight_iff.mpr ⟨x, hA hx, hyx⟩

lemma hsmulSet_mono {S₁ S₂ : Set R} {A₁ A₂ : Set M} (hS : S₁ ⊆ S₂) (hA : A₁ ⊆ A₂) :
    hsmulSet S₁ A₁ ⊆ hsmulSet S₂ A₂ := fun _ hy ↦ by
  rcases mem_hsmulSet_iff.mp hy with ⟨a, ha, x, hx, hyax⟩
  exact mem_hsmulSet_iff.mpr ⟨a, hS ha, x, hA hx, hyax⟩

lemma hsmulLeft_union (S₁ S₂ : Set R) (x : M) :
    hsmulLeft (S₁ ∪ S₂) x = hsmulLeft S₁ x ∪ hsmulLeft S₂ x :=
  Set.biUnion_union S₁ S₂ (HyperSMul.hsmul · x)

lemma hsmulRight_union (a : R) (A₁ A₂ : Set M) :
    hsmulRight a (A₁ ∪ A₂) = hsmulRight a A₁ ∪ hsmulRight a A₂ :=
  Set.biUnion_union A₁ A₂ (HyperSMul.hsmul a)

lemma hsmulSet_union_left (S₁ S₂ : Set R) (A : Set M) :
    hsmulSet (S₁ ∪ S₂) A = hsmulSet S₁ A ∪ hsmulSet S₂ A :=
  Set.biUnion_union S₁ S₂ fun a ↦ ⋃ x ∈ A, HyperSMul.hsmul a x

lemma hsmulSet_union_right (S : Set R) (A₁ A₂ : Set M) :
    hsmulSet S (A₁ ∪ A₂) = hsmulSet S A₁ ∪ hsmulSet S A₂ := by
  ext y; simp only [mem_hsmulSet_iff, Set.mem_union]
  exact ⟨fun ⟨a, ha, x, hx, hy⟩ ↦
      hx.elim (fun h ↦ .inl ⟨a, ha, x, h, hy⟩) (fun h ↦ .inr ⟨a, ha, x, h, hy⟩),
    fun h ↦ h.elim (fun ⟨a, ha, x, hx, hy⟩ ↦ ⟨a, ha, x, .inl hx, hy⟩)
      (fun ⟨a, ha, x, hx, hy⟩ ↦ ⟨a, ha, x, .inr hx, hy⟩)⟩
end HyperSMulLiftings

/-- A left hypermodule over a `GeneralHyperring R`: an additive Marty hypergroup `M` with a
nonempty set-valued scalar action distributing over both hyperadditions and associating with
hypermultiplication. -/
class HyperModule (R M : Type*) [GeneralHyperring R] extends AddMartyHypergroup M, HyperSMul R M
    where
  /-- Every scalar hyperproduct `hsmul a x` is nonempty. -/
  hsmul_nonempty : ∀ (a : R) (x : M), (hsmul a x).Nonempty
  /-- Scalar multiplication distributes over module hyperaddition: `a · (x + y) = a · x + a · y`. -/
  hsmul_hadd : ∀ (a : R) (x y : M),
    hsmulRight a (HyperAdd.hadd x y) = haddSet (hsmul a x) (hsmul a y)
  /-- Scalar hyperaddition distributes over scalar action: `(a + b) · x = a · x + b · x`. -/
  hadd_hsmul : ∀ (a b : R) (x : M),
    hsmulLeft (HyperAdd.hadd a b) x = haddSet (hsmul a x) (hsmul b x)
  /-- Scalar hypermultiplication associates with scalar action: `(a · b) · x = a · (b · x)`. -/
  hmul_hsmul : ∀ (a b : R) (x : M),
    hsmulLeft (HyperMul.hmul a b) x = hsmulRight a (hsmul b x)

namespace HyperModule
variable {R M : Type*} [GeneralHyperring R] [HyperModule R M]
/-- `hsmulLeft S x` is nonempty whenever `S` is nonempty. -/
theorem hsmulLeft_nonempty {S : Set R} (hS : S.Nonempty) (x : M) : (hsmulLeft S x).Nonempty := by
  rcases hS with ⟨a, ha⟩
  exact (HyperModule.hsmul_nonempty a x).mono fun _ hy ↦ mem_hsmulLeft_iff.mpr ⟨a, ha, hy⟩

/-- `hsmulRight a A` is nonempty whenever `A` is nonempty. -/
theorem hsmulRight_nonempty (a : R) {A : Set M} (hA : A.Nonempty) : (hsmulRight a A).Nonempty := by
  rcases hA with ⟨x, hx⟩
  exact (HyperModule.hsmul_nonempty a x).mono fun _ hy ↦ mem_hsmulRight_iff.mpr ⟨x, hx, hy⟩

/-- `hsmulSet S A` is nonempty whenever both `S` and `A` are nonempty. -/
theorem hsmulSet_nonempty {S : Set R} {A : Set M} (hS : S.Nonempty) (hA : A.Nonempty) :
    (hsmulSet S A).Nonempty := by
  rcases hS with ⟨a, ha⟩; rcases hA with ⟨x, hx⟩
  exact (HyperModule.hsmul_nonempty a x).mono fun _ hy ↦ mem_hsmulSet_iff.mpr ⟨a, ha, x, hx, hy⟩

/-- Scalar action by `a : R` distributes over setwise hyperaddition `haddSet` in `M`. -/
theorem hsmulRight_haddSet (a : R) (A B : Set M) :
    hsmulRight a (haddSet A B) = haddSet (hsmulRight a A) (hsmulRight a B) :=
  biUnion_hopSet_distrib HyperAdd.hadd HyperAdd.hadd (HyperSMul.hsmul a)
    (HyperSMul.hsmul a) (HyperSMul.hsmul a) (HyperModule.hsmul_hadd a) A B

/-- Setwise scalar hyperaddition `haddSet S T` distributes over `hsmulLeft · x`. -/
theorem haddSet_hsmulLeft (S T : Set R) (x : M) :
    hsmulLeft (haddSet S T) x = haddSet (hsmulLeft S x) (hsmulLeft T x) :=
  biUnion_hopSet_distrib HyperAdd.hadd HyperAdd.hadd (HyperSMul.hsmul · x)
    (HyperSMul.hsmul · x) (HyperSMul.hsmul · x) (fun a b ↦ HyperModule.hadd_hsmul a b x) S T

/-- Element-set scalar product compatibility `(a · S) · x = a · (S · x)`. -/
theorem hmulLeft_hsmulLeft (a : R) (S : Set R) (x : M) :
    hsmulLeft (hmulLeft a S) x = hsmulRight a (hsmulLeft S x) := by
  ext w; simp only [mem_hsmulLeft_iff, mem_hmulLeft_iff, mem_hsmulRight_iff]
  refine ⟨fun ⟨c, ⟨b, hb, hcb⟩, hwc⟩ ↦ ?_, fun ⟨y, ⟨b, hb, hy⟩, hwy⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hwy⟩ := mem_hsmulRight_iff.mp
      (HyperModule.hmul_hsmul a b x ▸ mem_hsmulLeft_iff.mpr ⟨c, hcb, hwc⟩)
    exact ⟨y, ⟨b, hb, hy⟩, hwy⟩
  · obtain ⟨c, hcb, hwc⟩ := mem_hsmulLeft_iff.mp
      ((HyperModule.hmul_hsmul a b x).symm ▸ mem_hsmulRight_iff.mpr ⟨y, hy, hwy⟩)
    exact ⟨c, ⟨b, hb, hcb⟩, hwc⟩

/-- Full setwise associativity `(S · T) · A = S · (T · A)` for `HyperModule`. -/
theorem hmulSet_hsmulSet (S T : Set R) (A : Set M) :
    hsmulSet (hmulSet S T) A = hsmulSet S (hsmulSet T A) := by
  ext w; simp only [mem_hsmulSet_iff, mem_hmulSet_iff]
  refine ⟨fun ⟨c, ⟨a, ha, b, hb, hcab⟩, x, hx, hwc⟩ ↦ ?_,
    fun ⟨a, ha, y, ⟨b, hb, x, hx, hy⟩, hwy⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hwy⟩ := mem_hsmulRight_iff.mp
      (HyperModule.hmul_hsmul a b x ▸ mem_hsmulLeft_iff.mpr ⟨c, hcab, hwc⟩)
    exact ⟨a, ha, y, ⟨b, hb, x, hx, hy⟩, hwy⟩
  · obtain ⟨c, hcab, hwc⟩ := mem_hsmulLeft_iff.mp
      ((HyperModule.hmul_hsmul a b x).symm ▸ mem_hsmulRight_iff.mpr ⟨y, hy, hwy⟩)
    exact ⟨c, ⟨a, ha, b, hb, hcab⟩, x, hx, hwc⟩
end HyperModule

/-- A hypervector space over a `GeneralHyperfield F`: a `HyperModule F M` equipped with a scalar
additive zero `0 : M` satisfying `0 + x = {x} = x + 0`, `(0 : F) · x = {0}`, and
`(1 : F) · x = {x}`. -/
class HyperVectorSpace (F M : Type*) [Zero F] [One F] [GeneralHyperfield F] [Zero M]
    extends HyperModule F M where
  /-- Left scalar additive identity `0 + x = {x}` in `M`. -/
  zero_hadd : ∀ x : M, HyperAdd.hadd 0 x = {x}
  /-- Right scalar additive identity `x + 0 = {x}` in `M`. -/
  hadd_zero : ∀ x : M, HyperAdd.hadd x 0 = {x}
  /-- Action of `0 : F` sends every vector to `{0}`. -/
  zero_hsmul : ∀ x : M, HyperSMul.hsmul (0 : F) x = {0}
  /-- Action of `1 : F` acts as the scalar identity `{x}`. -/
  one_hsmul : ∀ x : M, HyperSMul.hsmul (1 : F) x = {x}

attribute [simp, grind =] HyperVectorSpace.zero_hsmul HyperVectorSpace.one_hsmul

namespace HyperVectorSpace
section WithExplicitField
variable (F : Type*) {M : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero M]
  [HyperVectorSpace F M]
lemma zero_haddLeft (A : Set M) : haddLeft (0 : M) A = A :=
  haddLeft_zero_of_id (HyperVectorSpace.zero_hadd (F := F)) A

lemma haddRight_zero (A : Set M) : haddRight A (0 : M) = A :=
  haddRight_zero_of_id (HyperVectorSpace.hadd_zero (F := F)) A

/-- Uniform `cons` recursion for `haddList` in a `HyperVectorSpace`. -/
theorem haddList_cons (x : M) (xs : List M) : haddList (x :: xs) = haddLeft x (haddList xs) :=
  Hyperop.hopList_cons_of_right_id (HyperVectorSpace.hadd_zero (F := F)) x xs

/-- Uniform `cons` recursion for `haddListSet` in a `HyperVectorSpace`. -/
theorem haddListSet_cons (A : Set M) (As : List (Set M)) :
    haddListSet (A :: As) = haddSet A (haddListSet As) :=
  haddListSet_cons_of_id (HyperVectorSpace.hadd_zero (F := F)) A As

/-- Set-list hypersum of a concatenation splits via `haddSet` in a `HyperVectorSpace`. -/
theorem haddListSet_append (l₁ l₂ : List (Set M)) :
    haddListSet (l₁ ++ l₂) = haddSet (haddListSet l₁) (haddListSet l₂) :=
  haddListSet_append_of_id (HyperVectorSpace.zero_hadd (F := F))
    (HyperVectorSpace.hadd_zero (F := F)) l₁ l₂

/-- Element-list hypersum of a concatenation splits via `haddSet` in a `HyperVectorSpace`. -/
theorem haddList_append (l₁ l₂ : List M) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  rw [haddList_eq_haddListSet_map_singleton, List.map_append, haddListSet_append F,
    ← haddList_eq_haddListSet_map_singleton, ← haddList_eq_haddListSet_map_singleton]
end WithExplicitField

section WithImplicitField
variable {F M : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero M] [HyperVectorSpace F M]
/-- Scalar action by `0 : F` sends any nonempty subset `A ⊆ M` to `{0}`. -/
theorem hsmulRight_zero {A : Set M} (hA : A.Nonempty) : hsmulRight (0 : F) A = {0} := by
  simpa only [hsmulRight_def, zero_hsmul] using biUnion_const_of_nonempty hA (0 : M)

/-- Scalar action by `1 : F` acts as the identity on every subset `A ⊆ M`. -/
@[simp, grind =] theorem hsmulRight_one (A : Set M) : hsmulRight (1 : F) A = A := by
  ext y; simp [mem_hsmulRight_iff]

/-- Scalar action by `a : F` distributes over any nonempty list of sets in `haddListSet`. -/
theorem hsmulRight_haddListSet (a : F) {l : List (Set M)} (hl : l ≠ []) :
    hsmulRight a (haddListSet l) = haddListSet (l.map (hsmulRight a)) :=
  match l with
  | [] => absurd rfl hl
  | [_] => rfl
  | A :: B :: As => by
    rw [haddListSet_cons_cons, HyperModule.hsmulRight_haddSet,
      hsmulRight_haddListSet a (List.cons_ne_nil B As)]; rfl
end WithImplicitField
end HyperVectorSpace

/-! ### Section 4: Lie Hyperalgebras, Derived Subsets, and Canonical Instances -/

/-- Typeclass equipping `L` with a set-valued binary hyperbracket `L → L → Set L`. -/
class HyperBracket (L : Type*) where
  /-- The binary hyperbracket `[x, y] ⊆ L` on `L`. -/
  hbracket : L → L → Set L

section HyperBracketLiftings
variable {L : Type*} [HyperBracket L]
/-- Left set-to-element hyperbracket `[A, y] = ⋃ x ∈ A, hbracket x y`. -/
@[expose] def hbracketLeft (A : Set L) (y : L) : Set L :=
  Hyperop.hopRight HyperBracket.hbracket A y

lemma hbracketLeft_def (A : Set L) (y : L) :
    hbracketLeft A y = Hyperop.hopRight HyperBracket.hbracket A y := rfl

/-- Right element-to-set hyperbracket `[x, B] = ⋃ y ∈ B, hbracket x y`. -/
@[expose] def hbracketRight (x : L) (B : Set L) : Set L :=
  Hyperop.hopLeft HyperBracket.hbracket x B

lemma hbracketRight_def (x : L) (B : Set L) :
    hbracketRight x B = Hyperop.hopLeft HyperBracket.hbracket x B := rfl

/-- Setwise hyperbracket `[A, B] = ⋃ x ∈ A, ⋃ y ∈ B, hbracket x y`. -/
@[expose] def hbracketSet (A B : Set L) : Set L := Hyperop.hopSet HyperBracket.hbracket A B

lemma hbracketSet_def (A B : Set L) :
    hbracketSet A B = Hyperop.hopSet HyperBracket.hbracket A B := rfl

@[grind =] lemma mem_hbracketLeft_iff {A : Set L} {y z : L} :
    z ∈ hbracketLeft A y ↔ ∃ x ∈ A, z ∈ HyperBracket.hbracket x y := Hyperop.mem_hopRight_iff

@[grind =] lemma mem_hbracketRight_iff {x z : L} {B : Set L} :
    z ∈ hbracketRight x B ↔ ∃ y ∈ B, z ∈ HyperBracket.hbracket x y := Hyperop.mem_hopLeft_iff

@[grind =] lemma mem_hbracketSet_iff {A B : Set L} {z : L} :
    z ∈ hbracketSet A B ↔ ∃ x ∈ A, ∃ y ∈ B, z ∈ HyperBracket.hbracket x y :=
  Hyperop.mem_hopSet_iff

@[simp] lemma hbracketLeft_empty (y : L) : hbracketLeft ∅ y = ∅ := Hyperop.hopRight_empty _ y

@[simp] lemma hbracketRight_empty (x : L) : hbracketRight x ∅ = ∅ := Hyperop.hopLeft_empty _ x

@[simp] lemma hbracketSet_empty_left (B : Set L) : hbracketSet ∅ B = ∅ :=
  Hyperop.hopSet_empty_left _ B

@[simp] lemma hbracketSet_empty_right (A : Set L) : hbracketSet A ∅ = ∅ :=
  Hyperop.hopSet_empty_right _ A

@[simp, grind =] lemma hbracketSet_singleton_left (x : L) (B : Set L) :
    hbracketSet {x} B = hbracketRight x B := Hyperop.hopSet_singleton_left _ x B

@[simp, grind =] lemma hbracketSet_singleton_right (A : Set L) (y : L) :
    hbracketSet A {y} = hbracketLeft A y := Hyperop.hopSet_singleton_right _ A y

@[simp, grind =] lemma hbracketLeft_singleton (x y : L) :
    hbracketLeft {x} y = HyperBracket.hbracket x y := Hyperop.hopRight_singleton _ x y

@[simp, grind =] lemma hbracketRight_singleton (x y : L) :
    hbracketRight x {y} = HyperBracket.hbracket x y := Hyperop.hopLeft_singleton _ x y

lemma hbracketSet_singleton_singleton (x y : L) :
    hbracketSet {x} {y} = HyperBracket.hbracket x y := Hyperop.hopSet_singleton_singleton _ x y

lemma hbracketLeft_mono {A₁ A₂ : Set L} {y : L} (hA : A₁ ⊆ A₂) :
    hbracketLeft A₁ y ⊆ hbracketLeft A₂ y := Hyperop.hopRight_mono hA

lemma hbracketRight_mono {x : L} {B₁ B₂ : Set L} (hB : B₁ ⊆ B₂) :
    hbracketRight x B₁ ⊆ hbracketRight x B₂ := Hyperop.hopLeft_mono hB

lemma hbracketSet_mono {A₁ A₂ B₁ B₂ : Set L} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    hbracketSet A₁ B₁ ⊆ hbracketSet A₂ B₂ := Hyperop.hopSet_mono hA hB

lemma hbracketLeft_union (A₁ A₂ : Set L) (y : L) :
    hbracketLeft (A₁ ∪ A₂) y = hbracketLeft A₁ y ∪ hbracketLeft A₂ y :=
  Hyperop.hopRight_union _ A₁ A₂ y

lemma hbracketRight_union (x : L) (B₁ B₂ : Set L) :
    hbracketRight x (B₁ ∪ B₂) = hbracketRight x B₁ ∪ hbracketRight x B₂ :=
  Hyperop.hopLeft_union _ x B₁ B₂

lemma hbracketSet_union_left (A₁ A₂ B : Set L) :
    hbracketSet (A₁ ∪ A₂) B = hbracketSet A₁ B ∪ hbracketSet A₂ B :=
  Hyperop.hopSet_union_left _ A₁ A₂ B

lemma hbracketSet_union_right (A B₁ B₂ : Set L) :
    hbracketSet A (B₁ ∪ B₂) = hbracketSet A B₁ ∪ hbracketSet A B₂ :=
  Hyperop.hopSet_union_right _ A B₁ B₂
end HyperBracketLiftings

/-- A Lie hyperalgebra over a `GeneralHyperfield F`: a `HyperVectorSpace F L` equipped with a
nonempty set-valued binary hyperbracket `hbracket : L → L → Set L` that is `F`-bilinear over
two-term scalar combinations, contains `0` on the diagonal (`0 ∈ [x, x]`), and satisfies the
multivalued Jacobi inclusion `0 ∈ ([x, [y, z]] + [y, [z, x]]) + [z, [x, y]]`. -/
class LieHyperalgebra (F L : Type*) [Zero F] [One F] [GeneralHyperfield F] [Zero L]
    extends HyperVectorSpace F L, HyperBracket L where
  /-- Every binary hyperbracket `[x, y]` is nonempty. -/
  hbracket_nonempty : ∀ x y : L, (hbracket x y).Nonempty
  /-- Left `F`-bilinearity `[a₁ · x₁ + a₂ · x₂, y] = a₁ · [x₁, y] + a₂ · [x₂, y]`. -/
  hbracket_linear_left : ∀ (a₁ a₂ : F) (x₁ x₂ y : L),
    hbracketLeft (haddSet (HyperSMul.hsmul a₁ x₁) (HyperSMul.hsmul a₂ x₂)) y =
      haddSet (hsmulRight a₁ (hbracket x₁ y)) (hsmulRight a₂ (hbracket x₂ y))
  /-- Right `F`-bilinearity `[x, a₁ · y₁ + a₂ · y₂] = a₁ · [x, y₁] + a₂ · [x, y₂]`. -/
  hbracket_linear_right : ∀ (a₁ a₂ : F) (x y₁ y₂ : L),
    hbracketRight x (haddSet (HyperSMul.hsmul a₁ y₁) (HyperSMul.hsmul a₂ y₂)) =
      haddSet (hsmulRight a₁ (hbracket x y₁)) (hsmulRight a₂ (hbracket x y₂))
  /-- Alternating diagonal law `0 ∈ [x, x]`. -/
  zero_mem_hbracket_self : ∀ x : L, (0 : L) ∈ hbracket x x
  /-- Multivalued Jacobi identity `0 ∈ ([x, [y, z]] + [y, [z, x]]) + [z, [x, y]]`. -/
  zero_mem_jacobi : ∀ x y z : L,
    (0 : L) ∈ haddSet (haddSet (hbracketRight x (hbracket y z))
      (hbracketRight y (hbracket z x))) (hbracketRight z (hbracket x y))

namespace LieHyperalgebra
section WithExplicitField
variable (F : Type*) {L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
  [LieHyperalgebra F L]
/-- `hbracketLeft A y` is nonempty whenever `A` is nonempty. -/
theorem hbracketLeft_nonempty {A : Set L} (hA : A.Nonempty) (y : L) :
    (hbracketLeft A y).Nonempty := by
  rcases hA with ⟨x, hx⟩; exact (LieHyperalgebra.hbracket_nonempty (F := F) x y).mono
    fun _ hz ↦ mem_hbracketLeft_iff.mpr ⟨x, hx, hz⟩

/-- `hbracketRight x B` is nonempty whenever `B` is nonempty. -/
theorem hbracketRight_nonempty (x : L) {B : Set L} (hB : B.Nonempty) :
    (hbracketRight x B).Nonempty := by
  rcases hB with ⟨y, hy⟩; exact (LieHyperalgebra.hbracket_nonempty (F := F) x y).mono
    fun _ hz ↦ mem_hbracketRight_iff.mpr ⟨y, hy, hz⟩

/-- `hbracketSet A B` is nonempty whenever both `A` and `B` are nonempty. -/
theorem hbracketSet_nonempty {A B : Set L} (hA : A.Nonempty) (hB : B.Nonempty) :
    (hbracketSet A B).Nonempty := by
  rcases hA with ⟨x, hx⟩; rcases hB with ⟨y, hy⟩
  exact (LieHyperalgebra.hbracket_nonempty (F := F) x y).mono
    fun _ hz ↦ mem_hbracketSet_iff.mpr ⟨x, hx, y, hy, hz⟩

/-- Left additivity `[x₁ + x₂, y] = [x₁, y] + [x₂, y]` of the hyperbracket. -/
theorem hbracket_hadd_left (x₁ x₂ y : L) :
    hbracketLeft (HyperAdd.hadd x₁ x₂) y =
      haddSet (HyperBracket.hbracket x₁ y) (HyperBracket.hbracket x₂ y) := by
  simpa [haddSet_singleton_singleton] using
    LieHyperalgebra.hbracket_linear_left (1 : F) (1 : F) x₁ x₂ y

/-- Right additivity `[x, y₁ + y₂] = [x, y₁] + [x, y₂]` of the hyperbracket. -/
theorem hbracket_hadd_right (x y₁ y₂ : L) :
    hbracketRight x (HyperAdd.hadd y₁ y₂) =
      haddSet (HyperBracket.hbracket x y₁) (HyperBracket.hbracket x y₂) := by
  simpa [haddSet_singleton_singleton] using
    LieHyperalgebra.hbracket_linear_right (1 : F) (1 : F) x y₁ y₂

/-- Left zero absorption `[0, y] = {0}` in a `LieHyperalgebra`. -/
theorem hbracket_zero_left (y : L) : HyperBracket.hbracket (0 : L) y = {0} := by
  have h := LieHyperalgebra.hbracket_linear_left (0 : F) (0 : F) (0 : L) (0 : L) y
  have hz :=
    HyperVectorSpace.hsmulRight_zero (F := F) (LieHyperalgebra.hbracket_nonempty (F := F) 0 y)
  simpa only [HyperVectorSpace.zero_hsmul, haddSet_singleton_singleton,
    HyperVectorSpace.zero_hadd (F := F) (0 : L), hbracketLeft_singleton, hz] using h

/-- Right zero absorption `[x, 0] = {0}` in a `LieHyperalgebra`. -/
theorem hbracket_zero_right (x : L) : HyperBracket.hbracket x (0 : L) = {0} := by
  have h := LieHyperalgebra.hbracket_linear_right (0 : F) (0 : F) x (0 : L) (0 : L)
  have hz :=
    HyperVectorSpace.hsmulRight_zero (F := F) (LieHyperalgebra.hbracket_nonempty (F := F) x 0)
  simpa only [HyperVectorSpace.zero_hsmul, haddSet_singleton_singleton,
    HyperVectorSpace.zero_hadd (F := F) (0 : L), hbracketRight_singleton, hz] using h

/-- Left elementwise bracket distributes over `haddSet`: `[A + B, y] = [A, y] + [B, y]`. -/
theorem hbracketLeft_haddSet (A B : Set L) (y : L) :
    hbracketLeft (haddSet A B) y = haddSet (hbracketLeft A y) (hbracketLeft B y) :=
  biUnion_hopSet_distrib HyperAdd.hadd HyperAdd.hadd (HyperBracket.hbracket · y)
    (HyperBracket.hbracket · y) (HyperBracket.hbracket · y)
    (fun a b ↦ hbracket_hadd_left F a b y) A B

/-- Right elementwise bracket distributes over `haddSet`: `[x, A + B] = [x, A] + [x, B]`. -/
theorem hbracketRight_haddSet (x : L) (A B : Set L) :
    hbracketRight x (haddSet A B) = haddSet (hbracketRight x A) (hbracketRight x B) :=
  biUnion_hopSet_distrib HyperAdd.hadd HyperAdd.hadd (HyperBracket.hbracket x)
    (HyperBracket.hbracket x) (HyperBracket.hbracket x) (hbracket_hadd_right F x) A B

/-- Left setwise subdistributivity `[A + B, C] ⊆ [A, C] + [B, C]` of the hyperbracket. -/
theorem hbracketSet_haddSet_left (A B C : Set L) :
    hbracketSet (haddSet A B) C ⊆ haddSet (hbracketSet A C) (hbracketSet B C) := fun _ hw ↦ by
  rcases mem_hbracketSet_iff.mp hw with ⟨u, hu, c, hc, hwu⟩
  have hsub : ∀ S : Set L, hbracketLeft S c ⊆ hbracketSet S C := fun S ↦ by
    rw [← hbracketSet_singleton_right]
    exact hbracketSet_mono .rfl (Set.singleton_subset_iff.mpr hc)
  exact haddSet_mono (hsub A) (hsub B)
    (hbracketLeft_haddSet F A B c ▸ mem_hbracketLeft_iff.mpr ⟨u, hu, hwu⟩)

/-- Right setwise subdistributivity `[A, B + C] ⊆ [A, B] + [A, C]` of the hyperbracket. -/
theorem hbracketSet_haddSet_right (A B C : Set L) :
    hbracketSet A (haddSet B C) ⊆ haddSet (hbracketSet A B) (hbracketSet A C) := fun _ hw ↦ by
  rcases mem_hbracketSet_iff.mp hw with ⟨a, ha, u, hu, hwu⟩
  have hsub : ∀ S : Set L, hbracketRight a S ⊆ hbracketSet A S := fun S ↦ by
    rw [← hbracketSet_singleton_left]; exact hbracketSet_mono (Set.singleton_subset_iff.mpr ha) .rfl
  exact haddSet_mono (hsub B) (hsub C)
    (hbracketRight_haddSet F a B C ▸ mem_hbracketRight_iff.mpr ⟨u, hu, hwu⟩)

/-- Left hyperbracket distributes over `haddListSet` for every list of subsets `l`. -/
theorem hbracketLeft_haddListSet (l : List (Set L)) (y : L) :
    hbracketLeft (haddListSet l) y = haddListSet (l.map fun A ↦ hbracketLeft A y) :=
  match l with
  | [] => by simp [hbracket_zero_left F]
  | [_] => rfl
  | A :: B :: As => by
    rw [haddListSet_cons_cons, hbracketLeft_haddSet F, hbracketLeft_haddListSet (B :: As) y]; rfl

/-- Right hyperbracket distributes over `haddListSet` for every list of subsets `l`. -/
theorem hbracketRight_haddListSet (x : L) (l : List (Set L)) :
    hbracketRight x (haddListSet l) = haddListSet (l.map fun A ↦ hbracketRight x A) :=
  match l with
  | [] => by simp [hbracket_zero_right F]
  | [_] => rfl
  | A :: B :: As => by
    rw [haddListSet_cons_cons, hbracketRight_haddSet F, hbracketRight_haddListSet x (B :: As)]; rfl

/-- Left hyperbracket distributes over element-list hypersums `haddList l`. -/
theorem hbracketLeft_haddList (l : List L) (y : L) :
    hbracketLeft (haddList l) y = haddListSet (l.map fun x ↦ HyperBracket.hbracket x y) := by
  rw [haddList_eq_haddListSet_map_singleton, hbracketLeft_haddListSet F, List.map_map]
  simp only [Function.comp_def, hbracketLeft_singleton]

/-- Right hyperbracket distributes over element-list hypersums `haddList l`. -/
theorem hbracketRight_haddList (x : L) (l : List L) :
    hbracketRight x (haddList l) = haddListSet (l.map fun y ↦ HyperBracket.hbracket x y) := by
  rw [haddList_eq_haddListSet_map_singleton, hbracketRight_haddListSet F, List.map_map]
  simp only [Function.comp_def, hbracketRight_singleton]
end WithExplicitField

section WithImplicitField
variable {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L] [LieHyperalgebra F L]
/-- Left scalar homogeneity `[a · x, y] = a · [x, y]` of the hyperbracket. -/
theorem hbracket_hsmul_left (a : F) (x y : L) :
    hbracketLeft (HyperSMul.hsmul a x) y = hsmulRight a (HyperBracket.hbracket x y) := by
  have h := LieHyperalgebra.hbracket_linear_left a (0 : F) x (0 : L) y
  have hz :=
    HyperVectorSpace.hsmulRight_zero (F := F) (LieHyperalgebra.hbracket_nonempty (F := F) 0 y)
  simpa only [HyperVectorSpace.zero_hsmul, haddSet_singleton_right,
    HyperVectorSpace.haddRight_zero F, hz] using h

/-- Right scalar homogeneity `[x, a · y] = a · [x, y]` of the hyperbracket. -/
theorem hbracket_hsmul_right (a : F) (x y : L) :
    hbracketRight x (HyperSMul.hsmul a y) = hsmulRight a (HyperBracket.hbracket x y) := by
  have h := LieHyperalgebra.hbracket_linear_right a (0 : F) x y (0 : L)
  have hz :=
    HyperVectorSpace.hsmulRight_zero (F := F) (LieHyperalgebra.hbracket_nonempty (F := F) x 0)
  simpa only [HyperVectorSpace.zero_hsmul, haddSet_singleton_right,
    HyperVectorSpace.haddRight_zero F, hz] using h

/-- Setwise left scalar homogeneity `[a · A, B] = a · [A, B]` of the hyperbracket. -/
theorem hbracketSet_hsmulRight_left (a : F) (A B : Set L) :
    hbracketSet (hsmulRight a A) B = hsmulRight a (hbracketSet A B) := by
  ext w; simp only [mem_hbracketSet_iff, mem_hsmulRight_iff]
  refine ⟨fun ⟨u, ⟨x, hx, hux⟩, y, hy, hwu⟩ ↦ ?_, fun ⟨z, ⟨x, hx, y, hy, hz⟩, hwz⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hwz⟩ := mem_hsmulRight_iff.mp
      (hbracket_hsmul_left a x y ▸ mem_hbracketLeft_iff.mpr ⟨u, hux, hwu⟩)
    exact ⟨z, ⟨x, hx, y, hy, hz⟩, hwz⟩
  · obtain ⟨u, hux, hwu⟩ := mem_hbracketLeft_iff.mp
      ((hbracket_hsmul_left a x y).symm ▸ mem_hsmulRight_iff.mpr ⟨z, hz, hwz⟩)
    exact ⟨u, ⟨x, hx, hux⟩, y, hy, hwu⟩

/-- Setwise right scalar homogeneity `[A, a · B] = a · [A, B]` of the hyperbracket. -/
theorem hbracketSet_hsmulRight_right (a : F) (A B : Set L) :
    hbracketSet A (hsmulRight a B) = hsmulRight a (hbracketSet A B) := by
  ext w; simp only [mem_hbracketSet_iff, mem_hsmulRight_iff]
  refine ⟨fun ⟨x, hx, u, ⟨y, hy, huy⟩, hwu⟩ ↦ ?_, fun ⟨z, ⟨x, hx, y, hy, hz⟩, hwz⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hwz⟩ := mem_hsmulRight_iff.mp
      (hbracket_hsmul_right a x y ▸ mem_hbracketRight_iff.mpr ⟨u, huy, hwu⟩)
    exact ⟨z, ⟨x, hx, y, hy, hz⟩, hwz⟩
  · obtain ⟨u, huy, hwu⟩ := mem_hbracketRight_iff.mp
      ((hbracket_hsmul_right a x y).symm ▸ mem_hsmulRight_iff.mpr ⟨z, hz, hwz⟩)
    exact ⟨x, hx, u, ⟨y, hy, huy⟩, hwu⟩

/-- Left elementwise scalar homogeneity `[a · A, y] = a · [A, y]`. -/
theorem hbracketLeft_hsmulRight (a : F) (A : Set L) (y : L) :
    hbracketLeft (hsmulRight a A) y = hsmulRight a (hbracketLeft A y) := by
  simpa only [hbracketSet_singleton_right] using hbracketSet_hsmulRight_left a A {y}

/-- Right elementwise scalar homogeneity `[x, a · B] = a · [x, B]`. -/
theorem hbracketRight_hsmulRight (a : F) (x : L) (B : Set L) :
    hbracketRight x (hsmulRight a B) = hsmulRight a (hbracketRight x B) := by
  simpa only [hbracketSet_singleton_left] using hbracketSet_hsmulRight_right a {x} B
end WithImplicitField
end LieHyperalgebra

section DerivedHyperSet
/-- Iterated derived bracket subsets `L^{(0)} = Set.univ`, `L^{(i + 1)} = [L^{(i)}, L^{(i)}]`
of a carrier equipped with a hyperbracket. -/
@[expose] def derivedHyperSet (L : Type*) [HyperBracket L] : ℕ → Set L
  | 0 => Set.univ
  | i + 1 => hbracketSet (derivedHyperSet L i) (derivedHyperSet L i)

@[simp, grind =] lemma derivedHyperSet_zero (L : Type*) [HyperBracket L] :
    derivedHyperSet L 0 = Set.univ := rfl

@[simp, grind =] lemma derivedHyperSet_succ (L : Type*) [HyperBracket L] (i : ℕ) :
    derivedHyperSet L (i + 1) = hbracketSet (derivedHyperSet L i) (derivedHyperSet L i) := rfl

/-- The zero vector `0 : L` belongs to every derived bracket subset `derivedHyperSet L i`. -/
theorem zero_mem_derivedHyperSet (F : Type*) {L : Type*} [Zero F] [One F] [GeneralHyperfield F]
    [Zero L] [LieHyperalgebra F L] (i : ℕ) : (0 : L) ∈ derivedHyperSet L i := by
  induction i with
  | zero => exact Set.mem_univ 0
  | succ i ih =>
    exact mem_hbracketSet_iff.mpr ⟨0, ih, 0, ih, LieHyperalgebra.zero_mem_hbracket_self (F := F) 0⟩

/-- Every derived bracket subset `derivedHyperSet L i` of a `LieHyperalgebra` is nonempty. -/
theorem derivedHyperSet_nonempty (F : Type*) {L : Type*} [Zero F] [One F] [GeneralHyperfield F]
    [Zero L] [LieHyperalgebra F L] (i : ℕ) : (derivedHyperSet L i).Nonempty :=
  ⟨0, zero_mem_derivedHyperSet F i⟩

/-- Each derived bracket subset is contained in its predecessor: `L^{(i + 1)} ⊆ L^{(i)}`. -/
theorem derivedHyperSet_succ_subset {L : Type*} [HyperBracket L] (i : ℕ) :
    derivedHyperSet L (i + 1) ⊆ derivedHyperSet L i := by
  induction i with
  | zero => exact Set.subset_univ _
  | succ i ih => exact hbracketSet_mono ih ih

/-- The derived bracket filtration `i ↦ derivedHyperSet L i` is antitone. -/
theorem derivedHyperSet_antitone {L : Type*} [HyperBracket L] :
    Antitone (derivedHyperSet L) := antitone_nat_of_succ_le derivedHyperSet_succ_subset
end DerivedHyperSet

namespace DiscreteHyper
open _root_.DiscreteHyper
/-- Singleton scalar hyperaction `hsmul r m = {⟨r.val • m.val⟩}` on `DiscreteHyper`. -/
instance instHyperSMul {R M : Type*} [SMul R M] :
    HyperSMul (DiscreteHyper R) (DiscreteHyper M) := ⟨fun r m ↦ {⟨r.val • m.val⟩}⟩

lemma hsmul_def {R M : Type*} [SMul R M] (r : DiscreteHyper R) (m : DiscreteHyper M) :
    HyperSMul.hsmul r m = {⟨r.val • m.val⟩} := rfl

@[simp, grind =] lemma hsmul_mk {R M : Type*} [SMul R M] (r : R) (m : M) :
    HyperSMul.hsmul (⟨r⟩ : DiscreteHyper R) (⟨m⟩ : DiscreteHyper M) = {⟨r • m⟩} := rfl

/-- Every classical `Module R M` over a `Ring R` induces a `HyperModule` on `DiscreteHyper`. -/
instance instHyperModule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    HyperModule (DiscreteHyper R) (DiscreteHyper M) where
  hsmul_nonempty r m := ⟨⟨r.val • m.val⟩, rfl⟩
  hsmul_hadd r x y := by rcases r with ⟨r⟩; rcases x with ⟨x⟩; rcases y with ⟨y⟩; simp [smul_add]
  hadd_hsmul a b x := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases x with ⟨x⟩; simp [add_smul]
  hmul_hsmul a b x := by simp [hmul_def, hsmul_def, mul_smul]

/-- Every classical vector space `Module K M` over a `Field K` induces a `HyperVectorSpace` on
`DiscreteHyper`. -/
instance instHyperVectorSpace {K M : Type*} [Field K] [AddCommGroup M] [Module K M] :
    HyperVectorSpace (DiscreteHyper K) (DiscreteHyper M) where
  zero_hadd := Polygroup.zero_hadd
  hadd_zero := Polygroup.hadd_zero
  zero_hsmul x := by
    rcases x with ⟨x⟩; change ({⟨(0 : K) • x⟩} : Set (DiscreteHyper M)) = {0}; simp
  one_hsmul x := by
    rcases x with ⟨x⟩; change ({⟨(1 : K) • x⟩} : Set (DiscreteHyper M)) = {⟨x⟩}; simp

/-- Singleton hyperbracket `hbracket x y = {⟨⁅x.val, y.val⁆⟩}` on `DiscreteHyper L`. -/
instance instHyperBracket {L : Type*} [Bracket L L] : HyperBracket (DiscreteHyper L) :=
  ⟨fun x y ↦ {⟨⁅x.val, y.val⁆⟩}⟩

lemma hbracket_def {L : Type*} [Bracket L L] (x y : DiscreteHyper L) :
    HyperBracket.hbracket x y = {⟨⁅x.val, y.val⁆⟩} := rfl

@[simp, grind =] lemma hbracket_mk {L : Type*} [Bracket L L] (x y : L) :
    HyperBracket.hbracket (⟨x⟩ : DiscreteHyper L) ⟨y⟩ = {⟨⁅x, y⁆⟩} := rfl

/-- Every classical `LieAlgebra K L` over a `Field K` induces a `LieHyperalgebra` on
`DiscreteHyper`. -/
instance instLieHyperalgebra {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    LieHyperalgebra (DiscreteHyper K) (DiscreteHyper L) where
  hbracket_nonempty x y := ⟨⟨⁅x.val, y.val⁆⟩, rfl⟩
  hbracket_linear_left a₁ a₂ x₁ x₂ y := by
    rcases a₁ with ⟨a₁⟩; rcases a₂ with ⟨a₂⟩
    rcases x₁ with ⟨x₁⟩; rcases x₂ with ⟨x₂⟩; rcases y with ⟨y⟩; simp [hadd_mk]
  hbracket_linear_right a₁ a₂ x y₁ y₂ := by
    rcases a₁ with ⟨a₁⟩; rcases a₂ with ⟨a₂⟩
    rcases x with ⟨x⟩; rcases y₁ with ⟨y₁⟩; rcases y₂ with ⟨y₂⟩; simp [hadd_mk]
  zero_mem_hbracket_self x := by rcases x with ⟨x⟩; simp
  zero_mem_jacobi x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    simp only [hbracket_mk, hbracketRight_singleton, haddSet_singleton_singleton, hadd_mk,
      Set.mem_singleton_iff, ← mk_zero, DiscreteHyper.mk.injEq]
    rw [leibniz_lie, ← lie_skew x z, lie_neg, ← lie_skew ⁅x, y⁆ z]; abel
end DiscreteHyper

namespace OfKrasner
/-- Self scalar hyperaction `hsmul a x = {⟨a.val * x.val⟩}` on `OfKrasner R`. -/
instance instHyperSMul {R : Type*} [Mul R] : HyperSMul (OfKrasner R) (OfKrasner R) :=
  ⟨fun a x ↦ {⟨a.val * x.val⟩}⟩

lemma hsmul_def {R : Type*} [Mul R] (a x : OfKrasner R) :
    HyperSMul.hsmul a x = {⟨a.val * x.val⟩} := rfl

@[simp, grind =] lemma hsmul_mk {R : Type*} [Mul R] (a x : R) :
    HyperSMul.hsmul (⟨a⟩ : OfKrasner R) (⟨x⟩ : OfKrasner R) = {⟨a * x⟩} := rfl

/-- Self `HyperModule` structure on `OfKrasner R` for any `KrasnerHyperring R`. -/
instance instHyperModule {R : Type*} [KrasnerHyperring R] :
    HyperModule (OfKrasner R) (OfKrasner R) where
  hsmul_nonempty a x := ⟨⟨a.val * x.val⟩, rfl⟩
  hsmul_hadd a x y := GeneralHyperring.hmul_hadd a x y
  hadd_hsmul a b x := GeneralHyperring.hadd_hmul a b x
  hmul_hsmul a b x := GeneralHyperring.hmul_assoc a b x

/-- Self `HyperVectorSpace` structure on `OfKrasner F` for any `KrasnerHyperfield F`. -/
instance instHyperVectorSpace {F : Type*} [KrasnerHyperfield F] :
    HyperVectorSpace (OfKrasner F) (OfKrasner F) where
  zero_hadd := GeneralHyperfield.zero_hadd
  hadd_zero := GeneralHyperfield.hadd_zero
  zero_hsmul x := by rcases x with ⟨x⟩; change ({⟨(0 : F) * x⟩} : Set (OfKrasner F)) = {0}; simp
  one_hsmul x := by rcases x with ⟨x⟩; change ({⟨(1 : F) * x⟩} : Set (OfKrasner F)) = {⟨x⟩}; simp

/-- Trivial (abelian) hyperbracket `hbracket _ _ = {0}` on `OfKrasner R`. -/
instance instHyperBracket {R : Type*} [Zero R] : HyperBracket (OfKrasner R) :=
  ⟨fun _ _ ↦ {0}⟩

lemma hbracket_def {R : Type*} [Zero R] (x y : OfKrasner R) :
    HyperBracket.hbracket x y = {0} := rfl

@[simp, grind =] lemma hbracket_eq {R : Type*} [Zero R] (x y : OfKrasner R) :
    HyperBracket.hbracket x y = {0} := rfl

private lemma hsmul_zero_right_eq {F : Type*} [KrasnerHyperfield F] (a : OfKrasner F) :
    HyperSMul.hsmul a (0 : OfKrasner F) = {0} := by rw [hsmul_def, val_zero, mul_zero, mk_zero]

/-- Abelian one-dimensional `LieHyperalgebra` structure on `OfKrasner F` over itself for any
`KrasnerHyperfield F`. -/
instance instLieHyperalgebra {F : Type*} [KrasnerHyperfield F] :
    LieHyperalgebra (OfKrasner F) (OfKrasner F) where
  hbracket_nonempty _ _ := ⟨0, rfl⟩
  hbracket_linear_left a₁ a₂ x₁ x₂ y := by
    have hne := haddSet_nonempty (HyperModule.hsmul_nonempty a₁ x₁)
      (HyperModule.hsmul_nonempty a₂ x₂)
    have hlhs : hbracketLeft (haddSet (HyperSMul.hsmul a₁ x₁) (HyperSMul.hsmul a₂ x₂)) y = {0} := by
      simpa only [hbracketLeft_def, Hyperop.hopRight_def, hbracket_eq] using
        biUnion_const_of_nonempty hne (0 : OfKrasner F)
    rw [hlhs, hbracket_eq, hbracket_eq, hsmulRight_singleton, hsmulRight_singleton,
      hsmul_zero_right_eq, hsmul_zero_right_eq, haddSet_singleton_singleton,
      GeneralHyperfield.zero_hadd]
  hbracket_linear_right a₁ a₂ x y₁ y₂ := by
    have hne := haddSet_nonempty (HyperModule.hsmul_nonempty a₁ y₁)
      (HyperModule.hsmul_nonempty a₂ y₂)
    have hlhs :
        hbracketRight x (haddSet (HyperSMul.hsmul a₁ y₁) (HyperSMul.hsmul a₂ y₂)) = {0} := by
      simpa only [hbracketRight_def, Hyperop.hopLeft_def, hbracket_eq] using
        biUnion_const_of_nonempty hne (0 : OfKrasner F)
    rw [hlhs, hbracket_eq, hbracket_eq, hsmulRight_singleton, hsmulRight_singleton,
      hsmul_zero_right_eq, hsmul_zero_right_eq, haddSet_singleton_singleton,
      GeneralHyperfield.zero_hadd]
  zero_mem_hbracket_self _ := rfl
  zero_mem_jacobi _ _ _ := by simp
end OfKrasner

/-- Nontrivial genuinely multivalued `LieHyperalgebra` witness: Krasner's two-element rational
quotient hyperfield `ℚ / ℚˣ`, wrapped in `OfKrasner`, forms a nontrivial `GeneralHyperfield` and
a nontrivial `LieHyperalgebra` over itself in which `1 + 1 = {0, 1}` has two distinct elements. -/
theorem exists_multivalued_lieHyperalgebra :
    ∃ (F L : Type) (_ : Zero F) (_ : One F) (_ : GeneralHyperfield F) (_ : Zero L)
      (_ : LieHyperalgebra F L) (_ : Nontrivial F) (_ : Nontrivial L) (x y : L),
      (HyperAdd.hadd x y).Nontrivial := by
  let K := OfKrasner (KrasnerQuotient (⊤ : Subgroup ℚˣ))
  exact ⟨K, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 1, 1,
    nontrivial_krasnerQuotientRatTop_hadd_one_one.image OfKrasner.equiv.injective⟩

end PaperLib

end
