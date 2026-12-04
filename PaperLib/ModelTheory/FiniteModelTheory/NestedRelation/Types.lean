module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Basic

/-!
# Nested Relational Types, Standard Instances, General Models, and Mostowski Collapse

This module develops the type system for nested relations built from an unspecified sort of
Ur-elements and a unit type via binary products and powersets, together with subtype relations,
typed subtype occurrence paths, standard (possibly infinite) nested relational values, general
(possibly non-extensional) models obeying the pairing and projection axioms, and the typed
Mostowski collapse into standard nested relations.

## Main definitions

- `PaperLib.NestedRelation.NRType`: inductive grammar of nested relational types (`ur`, `unit`,
  `prod`, `set`), Boolean abbreviation `NRType.bool`, size, depth, monadic types `NRType.monadic`,
  and subtype relation `NRType.IsSubtype` with finite subtype set `NRType.subtypes`.
- `PaperLib.NestedRelation.SubtypeOcc`: intrinsically typed paths in `{1, 2, m}^*` addressing
  subtype occurrences within a nested relational type, with composition and `snocMem`.
- `PaperLib.NestedRelation.NRVal`: universe-polymorphic standard interpretation of nested
  relational types over a type `U` of Ur-elements, including Boolean values (`boolTrue`,
  `boolFalse`, `boolOfProp`), default inhabitants `defaultVal`, and singleton extraction
  `singletonGet`.
- `PaperLib.NestedRelation.NRStructure`, `PaperLib.NestedRelation.NRStructure.IsExtensional`,
  `PaperLib.NestedRelation.NRStructure.instNRVal`, `PaperLib.NestedRelation.NRStructure.collapse`:
  multi-sorted structures for nested relational signatures, extensionality, canonical standard
  structures on `NRVal U`, and the typed Mostowski collapse.
- `PaperLib.NestedRelation.StdVar`, `PaperLib.NestedRelation.NRSchema`: countable typed variable
  family and nested relational schemas.

## Main results

- `PaperLib.NestedRelation.NRStructure.isExtensional_standard`: standard nested relational
  structures are extensional.
- `PaperLib.NestedRelation.NRStructure.collapse_standard`: the typed Mostowski collapse is the
  identity on standard nested relational structures.
- `PaperLib.NestedRelation.NRStructure.collapse_injective_of_isExtensional` and
  `PaperLib.NestedRelation.NRStructure.mem_iff_collapse_mem_of_isExtensional`: injectivity and
  membership reflection of the typed Mostowski collapse on extensional structures.

## References

- P. Buneman, S. Naqvi, V. Tannen, L. Wong, *Principles of programming with complex objects and
  collection types*, Theoretical Computer Science 149(1) (1995), 3–48,
  DOI `10.1016/0304-3975(95)00024-q`.
- L. Wong, *Normal Forms and Conservative Extension Properties for Query Languages over Collection
  Types*, Journal of Computer and System Sciences 52(3) (1996), 495–505,
  DOI `10.1006/jcss.1996.0037`.
- T. Jech, *Set Theory*, 3rd Millennium Edition, Springer Monographs in Mathematics (2003),
  DOI `10.1007/3-540-44761-x`.
-/

public section

universe u v

namespace PaperLib.NestedRelation

/-! ### Nested Relational Types -/

/-- Grammar of nested relational types built from Ur-elements (`ur`) and a singleton unit type
(`unit`) using binary products (`prod`) and powersets (`set`). -/
inductive NRType : Type where
  /-- Basic scalar type of Ur-elements. -/
  | ur : NRType
  /-- Singleton unit type. -/
  | unit : NRType
  /-- Binary product type `T₁ × T₂`. -/
  | prod : NRType → NRType → NRType
  /-- Powerset type `Set(T)`. -/
  | set : NRType → NRType
  deriving DecidableEq, Repr

namespace NRType

/-- `NRType` is inhabited by the Ur-element sort. -/
instance instInhabited : Inhabited NRType := ⟨.ur⟩

/-- The Boolean type `Set(unit)` having two canonical elements `∅` and `{⟨⟩}`. -/
abbrev bool : NRType := .set .unit

/-- Syntactic size (number of constructors) of a nested relational type. -/
def size : NRType → ℕ
  | .ur => 1
  | .unit => 1
  | .prod t₁ t₂ => 1 + t₁.size + t₂.size
  | .set t => 1 + t.size

/-- Unfolding equation for `NRType.size`. -/
lemma size_def (t : NRType) :
    t.size = match t with
      | .ur => 1
      | .unit => 1
      | .prod t₁ t₂ => 1 + t₁.size + t₂.size
      | .set t => 1 + t.size := by
  cases t <;> rfl

@[simp] lemma size_ur : NRType.ur.size = 1 := by rfl
@[simp] lemma size_unit : NRType.unit.size = 1 := by rfl
@[simp] lemma size_prod (t₁ t₂ : NRType) : (NRType.prod t₁ t₂).size = 1 + t₁.size + t₂.size := by
  rfl
@[simp] lemma size_set (t : NRType) : (NRType.set t).size = 1 + t.size := by rfl

/-- Every nested relational type has positive size. -/
theorem size_pos (t : NRType) : 0 < t.size := by
  cases t <;> simp [size] <;> omega

/-- Nesting depth of a nested relational type. -/
def depth : NRType → ℕ
  | .ur => 0
  | .unit => 0
  | .prod t₁ t₂ => 1 + max t₁.depth t₂.depth
  | .set t => 1 + t.depth

/-- Unfolding equation for `NRType.depth`. -/
lemma depth_def (t : NRType) :
    t.depth = match t with
      | .ur => 0
      | .unit => 0
      | .prod t₁ t₂ => 1 + max t₁.depth t₂.depth
      | .set t => 1 + t.depth := by
  cases t <;> rfl

@[simp] lemma depth_ur : NRType.ur.depth = 0 := by rfl
@[simp] lemma depth_unit : NRType.unit.depth = 0 := by rfl
@[simp] lemma depth_prod (t₁ t₂ : NRType) :
    (NRType.prod t₁ t₂).depth = 1 + max t₁.depth t₂.depth := by rfl
@[simp] lemma depth_set (t : NRType) : (NRType.set t).depth = 1 + t.depth := by rfl

/-- The `n`-th monadic nested relational type `Ur_n`, defined by `Ur_0 = ur` and
`Ur_{n+1} = Set(Ur_n)`. -/
def monadic : ℕ → NRType
  | 0 => .ur
  | n + 1 => .set (monadic n)

/-- Unfolding equation for `NRType.monadic`. -/
lemma monadic_def (n : ℕ) :
    monadic n = match n with
      | 0 => .ur
      | k + 1 => .set (monadic k) := by
  cases n <;> rfl

@[simp] lemma monadic_zero : monadic 0 = .ur := by rfl
@[simp] lemma monadic_succ (n : ℕ) : monadic (n + 1) = .set (monadic n) := by rfl

/-- The depth of `monadic n` equals `n`. -/
@[simp] theorem depth_monadic (n : ℕ) : (monadic n).depth = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [monadic, ih]; omega

/-- The map `n ↦ monadic n` is injective. -/
theorem monadic_injective : Function.Injective monadic := by
  intro m n h
  have := congrArg depth h
  simpa using this

/-- A nested relational type is monadic if it is built solely from `ur` and `set`. -/
def IsMonadic (t : NRType) : Prop := ∃ n : ℕ, t = monadic n

/-- Unfolding equation for `NRType.IsMonadic`. -/
lemma isMonadic_def (t : NRType) : t.IsMonadic = ∃ n : ℕ, t = monadic n := by rfl

/-- Characterization of `NRType.IsMonadic`. -/
lemma isMonadic_iff {t : NRType} : t.IsMonadic ↔ ∃ n : ℕ, t = monadic n := Iff.rfl

@[simp] theorem isMonadic_ur : NRType.ur.IsMonadic := ⟨0, rfl⟩
@[simp] theorem not_isMonadic_unit : ¬ NRType.unit.IsMonadic := by
  rintro ⟨_ | n, h⟩ <;> cases h
@[simp] theorem not_isMonadic_prod (t₁ t₂ : NRType) : ¬ (NRType.prod t₁ t₂).IsMonadic := by
  rintro ⟨_ | n, h⟩ <;> cases h
@[simp] theorem isMonadic_set_iff (t : NRType) : (NRType.set t).IsMonadic ↔ t.IsMonadic := by
  constructor
  · rintro ⟨_ | n, h⟩
    · cases h
    · cases h; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩

/-- `IsSubtype s t` holds when `s` occurs as a subtype of `t` (reflexively and transitively). -/
def IsSubtype (s : NRType) : NRType → Prop
  | .ur => s = .ur
  | .unit => s = .unit
  | .prod t₁ t₂ => s = .prod t₁ t₂ ∨ IsSubtype s t₁ ∨ IsSubtype s t₂
  | .set t => s = .set t ∨ IsSubtype s t

/-- Unfolding equation for `NRType.IsSubtype`. -/
lemma isSubtype_def (s t : NRType) :
    IsSubtype s t = match t with
      | .ur => s = .ur
      | .unit => s = .unit
      | .prod t₁ t₂ => s = .prod t₁ t₂ ∨ IsSubtype s t₁ ∨ IsSubtype s t₂
      | .set t' => s = .set t' ∨ IsSubtype s t' := by
  cases t <;> rfl

@[simp] lemma isSubtype_ur (s : NRType) : IsSubtype s .ur ↔ s = .ur := Iff.rfl
@[simp] lemma isSubtype_unit (s : NRType) : IsSubtype s .unit ↔ s = .unit := Iff.rfl
@[simp] lemma isSubtype_prod (s t₁ t₂ : NRType) :
    IsSubtype s (.prod t₁ t₂) ↔ s = .prod t₁ t₂ ∨ IsSubtype s t₁ ∨ IsSubtype s t₂ := Iff.rfl
@[simp] lemma isSubtype_set (s t : NRType) :
    IsSubtype s (.set t) ↔ s = .set t ∨ IsSubtype s t := Iff.rfl

/-- Every type is a subtype of itself. -/
@[simp] theorem isSubtype_refl (t : NRType) : IsSubtype t t := by
  cases t <;> simp

/-- Subtypes have size at most the enclosing type. -/
theorem size_le_of_isSubtype {s t : NRType} (h : IsSubtype s t) : s.size ≤ t.size := by
  induction t with
  | ur => cases h; exact le_rfl
  | unit => cases h; exact le_rfl
  | prod t₁ t₂ ih₁ ih₂ =>
    rcases h with rfl | h₁ | h₂
    · exact le_rfl
    · have := ih₁ h₁; simp only [size_prod]; omega
    · have := ih₂ h₂; simp only [size_prod]; omega
  | set t ih =>
    rcases h with rfl | h'
    · exact le_rfl
    · have := ih h'; simp only [size_set]; omega

/-- The subtype relation is transitive. -/
theorem isSubtype_trans {r s t : NRType} (hrs : IsSubtype r s) (hst : IsSubtype s t) :
    IsSubtype r t := by
  induction t with
  | ur => cases hst; exact hrs
  | unit => cases hst; exact hrs
  | prod t₁ t₂ ih₁ ih₂ =>
    rcases hst with rfl | h₁ | h₂
    · exact hrs
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | set t ih =>
    rcases hst with rfl | h'
    · exact hrs
    · exact Or.inr (ih h')

/-- The subtype relation is antisymmetric. -/
theorem isSubtype_antisymm {s t : NRType} (hst : IsSubtype s t) (hts : IsSubtype t s) :
    s = t := by
  have h1 := size_le_of_isSubtype hst
  have h2 := size_le_of_isSubtype hts
  cases t with
  | ur => exact hst
  | unit => exact hst
  | prod t₁ t₂ =>
    rcases hst with rfl | h₁ | h₂
    · rfl
    · have := size_le_of_isSubtype h₁; simp only [size_prod] at h2; omega
    · have := size_le_of_isSubtype h₂; simp only [size_prod] at h2; omega
  | set t' =>
    rcases hst with rfl | h'
    · rfl
    · have := size_le_of_isSubtype h'; simp only [size_set] at h2; omega

/-- The finite set of all subtypes of a nested relational type `t`. -/
def subtypes : NRType → Finset NRType
  | .ur => {.ur}
  | .unit => {.unit}
  | .prod t₁ t₂ => insert (.prod t₁ t₂) (t₁.subtypes ∪ t₂.subtypes)
  | .set t => insert (.set t) t.subtypes

/-- Unfolding equation for `NRType.subtypes`. -/
lemma subtypes_def (t : NRType) :
    t.subtypes = match t with
      | .ur => {.ur}
      | .unit => {.unit}
      | .prod t₁ t₂ => insert (.prod t₁ t₂) (t₁.subtypes ∪ t₂.subtypes)
      | .set t' => insert (.set t') t'.subtypes := by
  cases t <;> rfl

@[simp] lemma subtypes_ur : NRType.ur.subtypes = {.ur} := by rfl
@[simp] lemma subtypes_unit : NRType.unit.subtypes = {.unit} := by rfl
@[simp] lemma subtypes_prod (t₁ t₂ : NRType) :
    (NRType.prod t₁ t₂).subtypes = insert (.prod t₁ t₂) (t₁.subtypes ∪ t₂.subtypes) := by rfl
@[simp] lemma subtypes_set (t : NRType) :
    (NRType.set t).subtypes = insert (.set t) t.subtypes := by rfl

/-- Membership in `t.subtypes` characterizes `IsSubtype s t`. -/
@[simp] theorem mem_subtypes_iff {s t : NRType} : s ∈ t.subtypes ↔ IsSubtype s t := by
  induction t with
  | ur => simp
  | unit => simp
  | prod t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | set t ih => simp [ih]

/-- Right-associated `n`-ary product of a list of nested relational types, with empty product
`unit` and singleton list `[t]` mapped to `t`. -/
def prodList : List NRType → NRType
  | [] => .unit
  | [t] => t
  | t :: ts => .prod t (prodList ts)

/-- Unfolding equation for `NRType.prodList`. -/
lemma prodList_def (ts : List NRType) :
    prodList ts = match ts with
      | [] => .unit
      | [t] => t
      | t :: u :: us => .prod t (prodList (u :: us)) := by
  rcases ts with _ | ⟨t, _ | ⟨u, us⟩⟩ <;> rfl

@[simp] lemma prodList_nil : prodList [] = .unit := by rfl
@[simp] lemma prodList_singleton (t : NRType) : prodList [t] = t := by rfl
@[simp] lemma prodList_cons_cons (t₁ t₂ : NRType) (ts : List NRType) :
    prodList (t₁ :: t₂ :: ts) = .prod t₁ (prodList (t₂ :: ts)) := by rfl

end NRType

/-! ### Subtype Occurrences -/

/-- A typed subtype occurrence path from an enclosing type `t` to a target subtype `u`,
corresponding to words over `{1, 2, m}` navigating projections and set memberships. -/
inductive SubtypeOcc : NRType → NRType → Type where
  /-- Empty path `ε` targeting the type itself. -/
  | nil {t : NRType} : SubtypeOcc t t
  /-- Membership step `m` entering the element type of a set type. -/
  | mem {t u : NRType} : SubtypeOcc t u → SubtypeOcc (.set t) u
  /-- First-projection step `1` entering the left component of a product type. -/
  | fst {t₁ t₂ u : NRType} : SubtypeOcc t₁ u → SubtypeOcc (.prod t₁ t₂) u
  /-- Second-projection step `2` entering the right component of a product type. -/
  | snd {t₁ t₂ u : NRType} : SubtypeOcc t₂ u → SubtypeOcc (.prod t₁ t₂) u
  deriving DecidableEq, Repr

namespace SubtypeOcc

/-- Number of steps in a subtype occurrence path. -/
def length : ∀ {t u : NRType}, SubtypeOcc t u → ℕ
  | _, _, .nil => 0
  | _, _, .mem p => 1 + p.length
  | _, _, .fst p => 1 + p.length
  | _, _, .snd p => 1 + p.length

@[simp] lemma length_nil {t : NRType} : (SubtypeOcc.nil (t := t)).length = 0 := by rfl
@[simp] lemma length_mem {t u : NRType} (p : SubtypeOcc t u) : p.mem.length = 1 + p.length := by rfl
@[simp] lemma length_fst {t₁ t₂ u : NRType} (p : SubtypeOcc t₁ u) :
    (SubtypeOcc.fst (t₂ := t₂) p).length = 1 + p.length := by rfl
@[simp] lemma length_snd {t₁ t₂ u : NRType} (p : SubtypeOcc t₂ u) :
    (SubtypeOcc.snd (t₁ := t₁) p).length = 1 + p.length := by rfl

/-- Composition of subtype occurrence paths. -/
def comp : ∀ {t u v : NRType}, SubtypeOcc t u → SubtypeOcc u v → SubtypeOcc t v
  | _, _, _, .nil, q => q
  | _, _, _, .mem p, q => .mem (p.comp q)
  | _, _, _, .fst p, q => .fst (p.comp q)
  | _, _, _, .snd p, q => .snd (p.comp q)

@[simp] lemma comp_nil_left {t u : NRType} (q : SubtypeOcc t u) : SubtypeOcc.nil.comp q = q := by
  rfl
@[simp] lemma comp_mem {t u v : NRType} (p : SubtypeOcc t u) (q : SubtypeOcc u v) :
    p.mem.comp q = (p.comp q).mem := by rfl
@[simp] lemma comp_fst {t₁ t₂ u v : NRType} (p : SubtypeOcc t₁ u) (q : SubtypeOcc u v) :
    (SubtypeOcc.fst (t₂ := t₂) p).comp q = SubtypeOcc.fst (p.comp q) := by rfl
@[simp] lemma comp_snd {t₁ t₂ u v : NRType} (p : SubtypeOcc t₂ u) (q : SubtypeOcc u v) :
    (SubtypeOcc.snd (t₁ := t₁) p).comp q = SubtypeOcc.snd (p.comp q) := by rfl

/-- Right-identity law for path composition. -/
@[simp] theorem comp_nil_right {t u : NRType} (p : SubtypeOcc t u) : p.comp .nil = p := by
  induction p with
  | nil => rfl
  | mem _ ih => simp [ih]
  | fst _ ih => simp [ih]
  | snd _ ih => simp [ih]

/-- Associativity of path composition. -/
theorem comp_assoc {t u v w : NRType} (p : SubtypeOcc t u) (q : SubtypeOcc u v)
    (r : SubtypeOcc v w) : (p.comp q).comp r = p.comp (q.comp r) := by
  induction p with
  | nil => rfl
  | mem _ ih => simp [ih]
  | fst _ ih => simp [ih]
  | snd _ ih => simp [ih]

/-- Appends a single membership step at the inner end of a path targeting a set type. -/
def snocMem {t u : NRType} (p : SubtypeOcc t (.set u)) : SubtypeOcc t u :=
  p.comp (.mem .nil)

/-- Unfolding equation for `SubtypeOcc.snocMem`. -/
lemma snocMem_def {t u : NRType} (p : SubtypeOcc t (.set u)) :
    p.snocMem = p.comp (.mem .nil) := by rfl

@[simp] lemma snocMem_nil {u : NRType} :
    (SubtypeOcc.nil (t := .set u)).snocMem = .mem .nil := by rfl
@[simp] lemma snocMem_mem {t u : NRType} (p : SubtypeOcc t (.set u)) :
    p.mem.snocMem = p.snocMem.mem := by rfl
@[simp] lemma snocMem_fst {t₁ t₂ u : NRType} (p : SubtypeOcc t₁ (.set u)) :
    (SubtypeOcc.fst (t₂ := t₂) p).snocMem = SubtypeOcc.fst p.snocMem := by rfl
@[simp] lemma snocMem_snd {t₁ t₂ u : NRType} (p : SubtypeOcc t₂ (.set u)) :
    (SubtypeOcc.snd (t₁ := t₁) p).snocMem = SubtypeOcc.snd p.snocMem := by rfl

/-- Every subtype occurrence witnesses `NRType.IsSubtype`. -/
theorem isSubtype {t u : NRType} (p : SubtypeOcc t u) : NRType.IsSubtype u t := by
  induction p with
  | nil => exact NRType.isSubtype_refl _
  | mem _ ih => exact Or.inr ih
  | fst _ ih => exact Or.inr (Or.inl ih)
  | snd _ ih => exact Or.inr (Or.inr ih)

/-- Conversely, every subtype relationship is witnessed by a subtype occurrence path. -/
theorem nonempty_of_isSubtype {t u : NRType} (h : NRType.IsSubtype u t) :
    Nonempty (SubtypeOcc t u) := by
  induction t with
  | ur => cases h; exact ⟨.nil⟩
  | unit => cases h; exact ⟨.nil⟩
  | prod t₁ t₂ ih₁ ih₂ =>
    rcases h with rfl | h₁ | h₂
    · exact ⟨.nil⟩
    · obtain ⟨p⟩ := ih₁ h₁; exact ⟨.fst p⟩
    · obtain ⟨p⟩ := ih₂ h₂; exact ⟨.snd p⟩
  | set t ih =>
    rcases h with rfl | h'
    · exact ⟨.nil⟩
    · obtain ⟨p⟩ := ih h'; exact ⟨.mem p⟩

end SubtypeOcc

/-! ### Standard Nested Relational Values -/

/-- Standard (possibly infinite) nested relational values of type `t` over a type `U` of
Ur-elements: `ur ↦ U`, `unit ↦ PUnit`, `T₁ × T₂ ↦ Val T₁ × Val T₂`, and `Set(T) ↦ Set (Val T)`. -/
abbrev NRVal (U : Type u) : NRType → Type u
  | .ur => U
  | .unit => PUnit.{u + 1}
  | .prod t₁ t₂ => NRVal U t₁ × NRVal U t₂
  | .set t => Set (NRVal U t)

/-- The canonical Boolean truth value `{⟨⟩} : Set PUnit`. -/
def boolTrue : Set PUnit.{u + 1} := Set.univ

/-- Unfolding equation for `boolTrue`. -/
lemma boolTrue_def : (boolTrue.{u}) = (Set.univ : Set PUnit.{u + 1}) := by rfl

/-- Membership in `boolTrue` always holds. -/
@[simp] lemma mem_boolTrue_iff {x : PUnit.{u + 1}} : x ∈ boolTrue.{u} ↔ True := by
  simp [boolTrue_def]

/-- The canonical Boolean falsity value `∅ : Set PUnit`. -/
def boolFalse : Set PUnit.{u + 1} := ∅

/-- Unfolding equation for `boolFalse`. -/
lemma boolFalse_def : (boolFalse.{u}) = (∅ : Set PUnit.{u + 1}) := by rfl

/-- Membership in `boolFalse` never holds. -/
@[simp] lemma mem_boolFalse_iff {x : PUnit.{u + 1}} : x ∈ boolFalse.{u} ↔ False := by
  simp [boolFalse_def]

/-- Characteristic Boolean nested relation `{u : PUnit | P}` associated with a proposition `P`. -/
def boolOfProp (P : Prop) : Set PUnit.{u + 1} := { _x | P }

/-- Unfolding equation for `boolOfProp`. -/
lemma boolOfProp_def (P : Prop) :
    (boolOfProp.{u} P) = ({ _x : PUnit.{u + 1} | P } : Set PUnit.{u + 1}) := by rfl

/-- Membership of `x : PUnit` in `boolOfProp P` is equivalent to `P`. -/
@[simp] theorem mem_boolOfProp_iff {P : Prop} {x : PUnit.{u + 1}} :
    x ∈ boolOfProp.{u} P ↔ P := Iff.rfl

/-- `boolTrue` and `boolFalse` are distinct. -/
theorem boolTrue_ne_boolFalse : (boolTrue.{u}) ≠ boolFalse.{u} := by
  intro h
  have hmem : (PUnit.unit : PUnit.{u + 1}) ∈ boolFalse.{u} := by
    rw [← h]; exact Set.mem_univ (PUnit.unit : PUnit.{u + 1})
  exact hmem

/-- `boolOfProp P` equals `boolTrue` if and only if `P` holds. -/
@[simp] theorem boolOfProp_eq_boolTrue_iff {P : Prop} :
    boolOfProp.{u} P = boolTrue.{u} ↔ P := by
  constructor
  · intro h
    have : (PUnit.unit : PUnit.{u + 1}) ∈ boolOfProp.{u} P := by
      rw [h]; exact Set.mem_univ (PUnit.unit : PUnit.{u + 1})
    exact this
  · intro hP
    ext x
    exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hP⟩

/-- `boolOfProp P` equals `boolFalse` if and only if `¬ P` holds. -/
@[simp] theorem boolOfProp_eq_boolFalse_iff {P : Prop} :
    boolOfProp.{u} P = boolFalse.{u} ↔ ¬ P := by
  constructor
  · intro h hP
    have hmem : (PUnit.unit : PUnit.{u + 1}) ∈ boolFalse.{u} := by
      rw [← h]; exact hP
    exact hmem
  · intro hnP
    ext x
    exact ⟨fun hx ↦ absurd hx hnP, False.elim⟩

/-- Every element of `NRVal U .bool` is either `boolTrue` or `boolFalse`. -/
theorem eq_boolTrue_or_boolFalse {U : Type u} (b : NRVal U .bool) :
    b = boolTrue.{u} ∨ b = boolFalse.{u} := by
  by_cases h : (PUnit.unit : PUnit.{u + 1}) ∈ (b : Set PUnit.{u + 1})
  · left
    ext ⟨⟩
    exact ⟨fun _ ↦ Set.mem_univ (PUnit.unit : PUnit.{u + 1}), fun _ ↦ h⟩
  · right
    ext ⟨⟩
    exact ⟨fun hx ↦ absurd hx h, False.elim⟩

/-- Canonical default value of every nested relational type given a base Ur-element `d : U`. -/
def defaultVal {U : Type u} (d : U) : ∀ t : NRType, NRVal U t
  | .ur => d
  | .unit => PUnit.unit
  | .prod t₁ t₂ => (defaultVal d t₁, defaultVal d t₂)
  | .set _ => ∅

/-- Unfolding equation for `defaultVal`. -/
lemma defaultVal_def {U : Type u} (d : U) (t : NRType) :
    defaultVal d t = match t with
      | .ur => d
      | .unit => PUnit.unit
      | .prod t₁ t₂ => (defaultVal d t₁, defaultVal d t₂)
      | .set _ => ∅ := by
  cases t <;> rfl

@[simp] lemma defaultVal_ur {U : Type u} (d : U) : defaultVal d .ur = d := by rfl
@[simp] lemma defaultVal_unit {U : Type u} (d : U) : defaultVal d .unit = PUnit.unit := by rfl
@[simp] lemma defaultVal_prod {U : Type u} (d : U) (t₁ t₂ : NRType) :
    defaultVal d (.prod t₁ t₂) = (defaultVal d t₁, defaultVal d t₂) := by rfl
@[simp] lemma defaultVal_set {U : Type u} (d : U) (t : NRType) :
    defaultVal d (.set t) = (∅ : Set (NRVal U t)) := by rfl

/-- Singleton extraction operator `get_T`: returns the unique element of a singleton set `{x}`,
and `defaultVal d t` on all non-singleton sets. -/
noncomputable def singletonGet {U : Type u} (d : U) {t : NRType} (s : NRVal U (.set t)) :
    NRVal U t := by
  classical
  exact if h : ∃! x : NRVal U t, x ∈ (s : Set (NRVal U t)) then
    Classical.choose h.exists
  else
    defaultVal d t

/-- Unfolding equation for `singletonGet`. -/
lemma singletonGet_def {U : Type u} (d : U) {t : NRType} (s : NRVal U (.set t)) :
    singletonGet d s =
      @dite (NRVal U t) (∃! x : NRVal U t, x ∈ (s : Set (NRVal U t)))
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists)
        (fun _ ↦ defaultVal d t) := by
  classical
  rfl

/-- Evaluating `singletonGet` on a singleton set `{x}` yields `x`. -/
@[simp] theorem singletonGet_singleton {U : Type u} (d : U) {t : NRType} (x : NRVal U t) :
    singletonGet d (t := t) ({x} : Set (NRVal U t)) = x := by
  classical
  have hu : ∃! y : NRVal U t, y ∈ ({x} : Set (NRVal U t)) := ⟨x, rfl, fun _ hy ↦ hy⟩
  simp only [singletonGet, hu, ↓reduceDIte]
  exact Classical.choose_spec hu.exists

/-- Evaluating `singletonGet` on the empty set yields `defaultVal d t`. -/
@[simp] theorem singletonGet_empty {U : Type u} (d : U) (t : NRType) :
    singletonGet d (t := t) (∅ : Set (NRVal U t)) = defaultVal d t := by
  classical
  have hne : ¬ ∃! y : NRVal U t, y ∈ (∅ : Set (NRVal U t)) := by
    rintro ⟨y, hy, _⟩; exact hy
  simp only [singletonGet, hne, ↓reduceDIte]

/-! ### General Nested Relational Structures and Typed Mostowski Collapse -/

/-- A general (possibly non-extensional) multi-sorted structure on a family of carriers
`M : NRType → Type u` interpreting unit, pairing, projections, and typed membership while
satisfying the unit uniqueness and pairing/projection sanity axioms. -/
class NRStructure (M : NRType → Type u) : Type u where
  /-- Distinguished element of the unit sort. -/
  unitVal : M .unit
  /-- Uniqueness of the unit element. -/
  unit_uniq : ∀ x : M .unit, x = unitVal
  /-- Pairing operation on product types. -/
  pair : ∀ {t₁ t₂ : NRType}, M t₁ → M t₂ → M (.prod t₁ t₂)
  /-- First projection on product types. -/
  fst : ∀ {t₁ t₂ : NRType}, M (.prod t₁ t₂) → M t₁
  /-- Second projection on product types. -/
  snd : ∀ {t₁ t₂ : NRType}, M (.prod t₁ t₂) → M t₂
  /-- First beta law `π₁ ⟨x, y⟩ = x`. -/
  fst_pair : ∀ {t₁ t₂ : NRType} (x : M t₁) (y : M t₂), fst (pair x y) = x
  /-- Second beta law `π₂ ⟨x, y⟩ = y`. -/
  snd_pair : ∀ {t₁ t₂ : NRType} (x : M t₁) (y : M t₂), snd (pair x y) = y
  /-- Eta law `⟨π₁ p, π₂ p⟩ = p`. -/
  pair_fst_snd : ∀ {t₁ t₂ : NRType} (p : M (.prod t₁ t₂)), pair (fst p) (snd p) = p
  /-- Membership relation between sort `t` and sort `Set(t)`. -/
  toMembership : ∀ {t : NRType}, Membership (M t) (M (.set t))

namespace NRStructure

attribute [simp] fst_pair snd_pair pair_fst_snd

/-- Membership predicate between sort `t` and sort `Set(t)`. -/
@[expose] def mem {M : NRType → Type u} [NRStructure M] {t : NRType}
    (x : M t) (s : M (.set t)) : Prop :=
  @Membership.mem (M t) (M (.set t)) (toMembership (M := M) (t := t)) s x

/-- Characterization of `NRStructure.mem` via `NRStructure.toMembership`. -/
lemma mem_iff {M : NRType → Type u} [NRStructure M] {t : NRType} (x : M t) (s : M (.set t)) :
    mem x s ↔ @Membership.mem (M t) (M (.set t)) (toMembership (M := M) (t := t)) s x :=
  Iff.rfl

/-- Extensionality of a nested relational structure: elements of `Set(t)` with identical members
are equal. -/
def IsExtensional (M : NRType → Type u) [NRStructure M] : Prop :=
  ∀ {t : NRType} (x y : M (.set t)), (∀ z : M t, mem z x ↔ mem z y) → x = y

/-- Unfolding equation for `NRStructure.IsExtensional`. -/
lemma isExtensional_def (M : NRType → Type u) [NRStructure M] :
    IsExtensional M =
      ∀ {t : NRType} (x y : M (.set t)), (∀ z : M t, mem z x ↔ mem z y) → x = y := by rfl

/-- Characterization of `NRStructure.IsExtensional`. -/
lemma isExtensional_iff (M : NRType → Type u) [NRStructure M] :
    IsExtensional M ↔
      ∀ {t : NRType} (x y : M (.set t)), (∀ z : M t, mem z x ↔ mem z y) → x = y := Iff.rfl

/-- Pairing is injective in both arguments in any nested relational structure. -/
theorem pair_inj {M : NRType → Type u} [NRStructure M] {t₁ t₂ : NRType} {x₁ y₁ : M t₁}
    {x₂ y₂ : M t₂} (h : pair x₁ x₂ = pair y₁ y₂) : x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · simpa [fst_pair] using congrArg fst h
  · simpa [snd_pair] using congrArg snd h

/-- The canonical standard nested relational structure on `NRVal U`. -/
instance instNRVal (U : Type u) : NRStructure (NRVal U) where
  unitVal := PUnit.unit
  unit_uniq := fun _ ↦ rfl
  pair := Prod.mk
  fst := Prod.fst
  snd := Prod.snd
  fst_pair := fun _ _ ↦ rfl
  snd_pair := fun _ _ ↦ rfl
  pair_fst_snd := fun _ ↦ rfl
  toMembership := fun {t} ↦ (inferInstance : Membership (NRVal U t) (Set (NRVal U t)))

@[simp] lemma standard_unitVal (U : Type u) :
    (unitVal (M := NRVal U)) = PUnit.unit := by rfl
@[simp] lemma standard_pair (U : Type u) {t₁ t₂ : NRType} (x : NRVal U t₁) (y : NRVal U t₂) :
    pair (M := NRVal U) x y = (x, y) := by rfl
@[simp] lemma standard_fst (U : Type u) {t₁ t₂ : NRType} (p : NRVal U (.prod t₁ t₂)) :
    fst (M := NRVal U) p = p.1 := by rfl
@[simp] lemma standard_snd (U : Type u) {t₁ t₂ : NRType} (p : NRVal U (.prod t₁ t₂)) :
    snd (M := NRVal U) p = p.2 := by rfl
@[simp] lemma standard_mem (U : Type u) {t : NRType} (x : NRVal U t) (s : NRVal U (.set t)) :
    mem (M := NRVal U) x s ↔ x ∈ (s : Set (NRVal U t)) := Iff.rfl

/-- Every standard nested relational structure is extensional. -/
theorem isExtensional_standard (U : Type u) : IsExtensional (NRVal U) := by
  intro t x y h
  exact Set.ext h

/-- The typed Mostowski collapse mapping every element of a general nested relational structure
`M` into the standard nested relational structure over `M .ur`, by structural induction on `t`. -/
def collapse (M : NRType → Type u) [NRStructure M] : ∀ (t : NRType), M t → NRVal (M .ur) t
  | .ur, x => x
  | .unit, _ => PUnit.unit
  | .prod t₁ t₂, p => (collapse M t₁ (fst p), collapse M t₂ (snd p))
  | .set t, s => { y : NRVal (M .ur) t | ∃ x : M t, mem x s ∧ collapse M t x = y }

/-- Unfolding equation for `NRStructure.collapse`. -/
lemma collapse_def (M : NRType → Type u) [NRStructure M] (t : NRType) (x : M t) :
    collapse M t x = match t, x with
      | .ur, a => a
      | .unit, _ => PUnit.unit
      | .prod t₁ t₂, p => (collapse M t₁ (fst p), collapse M t₂ (snd p))
      | .set t', s =>
          { y : NRVal (M .ur) t' | ∃ a : M t', mem a s ∧ collapse M t' a = y } := by
  cases t <;> rfl

@[simp] lemma collapse_ur (M : NRType → Type u) [NRStructure M] (x : M .ur) :
    collapse M .ur x = x := by rfl
@[simp] lemma collapse_unit (M : NRType → Type u) [NRStructure M] (x : M .unit) :
    collapse M .unit x = PUnit.unit := by rfl
@[simp] lemma collapse_prod (M : NRType → Type u) [NRStructure M] {t₁ t₂ : NRType}
    (p : M (.prod t₁ t₂)) :
    collapse M (.prod t₁ t₂) p = (collapse M t₁ (fst p), collapse M t₂ (snd p)) := by rfl
lemma collapse_pair (M : NRType → Type u) [NRStructure M] {t₁ t₂ : NRType} (x : M t₁)
    (y : M t₂) :
    collapse M (.prod t₁ t₂) (pair x y) = (collapse M t₁ x, collapse M t₂ y) := by
  simp [collapse_prod]
lemma collapse_fst (M : NRType → Type u) [NRStructure M] {t₁ t₂ : NRType}
    (p : M (.prod t₁ t₂)) :
    (collapse M (.prod t₁ t₂) p).1 = collapse M t₁ (fst p) := by rfl
lemma collapse_snd (M : NRType → Type u) [NRStructure M] {t₁ t₂ : NRType}
    (p : M (.prod t₁ t₂)) :
    (collapse M (.prod t₁ t₂) p).2 = collapse M t₂ (snd p) := by rfl

/-- Characterization of membership in the Mostowski collapse of a set-sorted element. -/
theorem mem_collapse_iff (M : NRType → Type u) [NRStructure M] {t : NRType}
    (s : M (.set t)) (y : NRVal (M .ur) t) :
    y ∈ (collapse M (.set t) s : Set (NRVal (M .ur) t)) ↔
      ∃ x : M t, mem x s ∧ collapse M t x = y := Iff.rfl

/-- The Mostowski collapse on a standard nested relational structure is the identity at every
type. -/
@[simp] theorem collapse_standard (U : Type u) :
    ∀ (t : NRType) (x : NRVal U t), collapse (NRVal U) t x = x
  | .ur, _ => rfl
  | .unit, _ => rfl
  | .prod t₁ t₂, p => by
    change (collapse (NRVal U) t₁ p.1, collapse (NRVal U) t₂ p.2) = p
    rw [collapse_standard U t₁ p.1, collapse_standard U t₂ p.2]
  | .set t, s => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [collapse_standard U t x]
      exact hx
    · intro hy
      exact ⟨y, hy, collapse_standard U t y⟩

/-- On any extensional nested relational structure, the typed Mostowski collapse is injective at
every type. -/
theorem collapse_injective_of_isExtensional {M : NRType → Type u} [NRStructure M]
    (hExt : IsExtensional M) : ∀ (t : NRType), Function.Injective (collapse M t)
  | .ur => fun _ _ h ↦ h
  | .unit => fun x y _ ↦ by rw [unit_uniq x, unit_uniq y]
  | .prod t₁ t₂ => fun p q h ↦ by
    have h₁ : fst p = fst q :=
      collapse_injective_of_isExtensional hExt t₁ (congrArg Prod.fst h)
    have h₂ : snd p = snd q :=
      collapse_injective_of_isExtensional hExt t₂ (congrArg Prod.snd h)
    rw [← pair_fst_snd p, ← pair_fst_snd q, h₁, h₂]
  | .set t => fun s₁ s₂ h ↦ by
    apply hExt
    intro z
    constructor
    · intro hz
      have hmem : collapse M t z ∈ (collapse M (.set t) s₂ : Set (NRVal (M .ur) t)) := by
        rw [← h]; exact ⟨z, hz, rfl⟩
      rcases hmem with ⟨w, hw, hwz⟩
      have hEq : w = z := collapse_injective_of_isExtensional hExt t hwz
      exact hEq ▸ hw
    · intro hz
      have hmem : collapse M t z ∈ (collapse M (.set t) s₁ : Set (NRVal (M .ur) t)) := by
        rw [h]; exact ⟨z, hz, rfl⟩
      rcases hmem with ⟨w, hw, hwz⟩
      have hEq : w = z := collapse_injective_of_isExtensional hExt t hwz
      exact hEq ▸ hw

/-- On any extensional nested relational structure, membership is both preserved and reflected
by the Mostowski collapse. -/
theorem mem_iff_collapse_mem_of_isExtensional {M : NRType → Type u} [NRStructure M]
    (hExt : IsExtensional M) {t : NRType} (x : M t) (s : M (.set t)) :
    mem x s ↔ collapse M t x ∈ (collapse M (.set t) s : Set (NRVal (M .ur) t)) := by
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨w, hw, hEq⟩
    have := collapse_injective_of_isExtensional hExt t hEq
    exact this ▸ hw

private def nonExtCarrier : NRType → Type
  | .ur => PUnit
  | .unit => PUnit
  | .prod t₁ t₂ => nonExtCarrier t₁ × nonExtCarrier t₂
  | .set .ur => Bool
  | .set _ => PUnit

private instance instNonExtCarrier : NRStructure nonExtCarrier where
  unitVal := PUnit.unit
  unit_uniq := fun _ ↦ rfl
  pair := Prod.mk
  fst := Prod.fst
  snd := Prod.snd
  fst_pair := fun _ _ ↦ rfl
  snd_pair := fun _ _ ↦ rfl
  pair_fst_snd := fun _ ↦ rfl
  toMembership := fun {_} ↦ ⟨fun _ _ ↦ False⟩

/-- Sharpness witness: there exist general nested relational structures that fail extensionality
and on which the typed Mostowski collapse is not injective. -/
theorem exists_not_isExtensional_and_not_collapse_injective :
    ∃ (M : NRType → Type) (_ : NRStructure M),
      ¬ IsExtensional M ∧ ¬ Function.Injective (collapse M (.set .ur)) := by
  refine ⟨nonExtCarrier, instNonExtCarrier, ?_, ?_⟩
  · intro hExt
    have hEq : (false : nonExtCarrier (.set .ur)) = true :=
      hExt (t := .ur) false true (fun _ ↦ Iff.rfl)
    exact Bool.false_ne_true hEq
  · intro hInj
    have hCol : collapse nonExtCarrier (.set .ur) false =
        collapse nonExtCarrier (.set .ur) true := rfl
    exact Bool.false_ne_true (hInj hCol)

end NRStructure

/-! ### Variable Families and Nested Relational Schemas -/

/-- Canonical countable family of typed variables indexed by natural numbers at every type. -/
abbrev StdVar : NRType → Type := fun _ ↦ ℕ

/-- A nested relational schema associates each object identifier in `ι` with a type. -/
abbrev NRSchema (ι : Type v) : Type v := ι → NRType

/-- A standard instance of a nested relational schema `S` over Ur-element type `U`. -/
abbrev NRInstance (U : Type u) {ι : Type v} (S : NRSchema ι) : Type (max u v) :=
  ∀ i : ι, NRVal U (S i)

end PaperLib.NestedRelation

end
