module

public import PaperLib.Order.Filter.Tukey.Basic

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice

/-!
# Vojtáš Relational Systems, Tukey Morphisms, and Sequential Composition

This module formalizes Vojtáš's relational systems `PaperLib.Order.RelSys` on arbitrary domain
and response types, duality `PaperLib.Order.RelSys.dual`, sequential composition
`PaperLib.Order.RelSys.seqComp`, countable response extension `PaperLib.Order.RelSys.omegaExt`,
preorder embedding `PaperLib.Order.RelSys.ofPreorder`, the bounding and dominating cardinal
invariants `PaperLib.Order.RelSys.bfrak` and `PaperLib.Order.RelSys.dfrak` (with explicit
non-emptiness guards against Mathlib's totalized `sInf ∅ = 0`), Tukey morphisms
`PaperLib.Order.RelSys.IsTukeyMorphism`, the Tukey preorder `PaperLib.Order.RelSys.TukeyLe` and
equivalence `PaperLib.Order.RelSys.TukeyEquiv`, the bridge to preorder Tukey reducibility
`PaperLib.Order.TukeyLe`, and nontrivial positive and negative witnesses on `ℕ` and `Fin 2`.

## Main declarations

- `PaperLib.Order.RelSys`, `PaperLib.Order.RelSys.ofRel`, `PaperLib.Order.RelSys.rel`:
  binary relational system `(X, Y, R)` stored via its graph `carrier : Set (X × Y)` on genuine
  types `X` and `Y`.
- `PaperLib.Order.RelSys.dual`, `PaperLib.Order.RelSys.seqComp`, `PaperLib.Order.RelSys.omegaExt`,
  `PaperLib.Order.RelSys.ofPreorder`: duality, sequential composition `(R ; R')`, countable
  extension `R_ω`, and preorder embedding `(P, P, ≤)`.
- `PaperLib.Order.RelSys.IsUnbounded`, `PaperLib.Order.RelSys.IsDominating`,
  `PaperLib.Order.RelSys.bfrak`, `PaperLib.Order.RelSys.dfrak`: unbounded and dominating subsets
  together with the bounding and dominating cardinal invariants (`bfrak_le_iff`, `le_bfrak_iff`,
  `dfrak_le_iff`, `le_dfrak_iff`, `bfrak_dual_eq_dfrak`, `dfrak_dual_eq_bfrak`,
  `bfrak_seqComp_eq_min`, `dfrak_seqComp_le_mul`, `dfrak_seqComp_eq_mul`).
- `PaperLib.Order.RelSys.IsTukeyMorphism`, `PaperLib.Order.RelSys.TukeyLe`,
  `PaperLib.Order.RelSys.TukeyEquiv`: Tukey morphisms, preorder (`tukeyLe_refl`, `tukeyLe_trans`),
  equivalence (`tukeyEquiv_refl`, `tukeyEquiv_symm`, `tukeyEquiv_trans`), dual contravariance
  (`dual_tukeyLe_dual`), cardinal monotonicity (`bfrak_le_of_tukeyLe`, `dfrak_le_of_tukeyLe`),
  `ω`-extension laws (`omegaExt_tukeyLe_self`, `omegaExt_omegaExt_tukeyEquiv`), preorder bridge
  (`ofPreorder_tukeyLe_iff`, `ofPreorder_tukeyEquiv_iff`, `dfrak_ofPreorder`), and concrete
  witnesses on `ℕ` and `Fin 2`.
-/

public section

namespace PaperLib.Order

open scoped Cardinal

universe u v u' v' u'' v''

/-- A Vojtáš relational system `(X, Y, R)` consists of a domain type `X`, a response type `Y`,
and a binary relation `R ⊆ X × Y` stored as its graph `carrier : Set (X × Y)`. -/
structure RelSys (X : Type u) (Y : Type v) where
  /-- The graph `R ⊆ X × Y` of the relational system. -/
  carrier : Set (X × Y)

namespace RelSys

section Operations

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'}

/-- Construct a relational system from a binary predicate `r : X → Y → Prop`. -/
@[expose] def ofRel (r : X → Y → Prop) : RelSys X Y := ⟨{p | r p.1 p.2}⟩

/-- The underlying binary relation `R.rel x y`, holding iff `(x, y) ∈ R.carrier`. -/
@[expose] def rel (R : RelSys X Y) (x : X) (y : Y) : Prop := (x, y) ∈ R.carrier

/-- Two relational systems are equal iff their underlying relations agree pointwise. -/
@[ext]
theorem ext {R₁ R₂ : RelSys X Y} (h : ∀ x y, R₁.rel x y ↔ R₂.rel x y) : R₁ = R₂ := by
  cases R₁; cases R₂; congr; ext ⟨x, y⟩; exact h x y

/-- Pointwise evaluation of `RelSys.ofRel`. -/
@[simp, grind =]
theorem ofRel_rel (r : X → Y → Prop) (x : X) (y : Y) : (ofRel r).rel x y ↔ r x y := Iff.rfl

/-- The dual relational system `R.dual` on `Y` and `X`, given by `y R^⊥ x ↔ ¬ R.rel x y`. -/
@[expose] def dual (R : RelSys X Y) : RelSys Y X := ofRel fun y x ↦ ¬ R.rel x y

/-- Definitional unfolding of `RelSys.dual`. -/
lemma dual_def (R : RelSys X Y) : R.dual = ofRel fun y x ↦ ¬ R.rel x y := rfl

@[simp, grind =]
theorem dual_rel (R : RelSys X Y) (y : Y) (x : X) : R.dual.rel y x ↔ ¬ R.rel x y := Iff.rfl

/-- Dualizing a relational system twice recovers the original system. -/
@[simp] theorem dual_dual (R : RelSys X Y) : R.dual.dual = R := by ext x y; simp

/-- Dualization of relational systems is injective. -/
theorem dual_injective : Function.Injective (dual : RelSys X Y → RelSys Y X) :=
  fun _ _ h ↦ by simpa using congrArg dual h

@[simp] theorem dual_inj {R₁ R₂ : RelSys X Y} : R₁.dual = R₂.dual ↔ R₁ = R₂ :=
  dual_injective.eq_iff

/-- The sequential composition `(R ; R')` of `R : RelSys X Y` and `R' : RelSys X' Y'` on
`X × (Y → X')` and `Y × Y'`. -/
@[expose] def seqComp (R : RelSys X Y) (R' : RelSys X' Y') : RelSys (X × (Y → X')) (Y × Y') :=
  ofRel fun p q ↦ R.rel p.1 q.1 ∧ R'.rel (p.2 q.1) q.2

/-- Definitional unfolding of `RelSys.seqComp`. -/
lemma seqComp_def (R : RelSys X Y) (R' : RelSys X' Y') :
    R.seqComp R' = ofRel fun p q ↦ R.rel p.1 q.1 ∧ R'.rel (p.2 q.1) q.2 := rfl

@[simp, grind =]
theorem seqComp_rel (R : RelSys X Y) (R' : RelSys X' Y') (p : X × (Y → X')) (q : Y × Y') :
    (R.seqComp R').rel p q ↔ R.rel p.1 q.1 ∧ R'.rel (p.2 q.1) q.2 := Iff.rfl

/-- The `ω`-extension `R_ω` of `R : RelSys X Y` on `X` and `ℕ → Y`, relating `x` to `y : ℕ → Y`
when `∃ n, R.rel x (y n)`. -/
@[expose] def omegaExt (R : RelSys X Y) : RelSys X (ℕ → Y) :=
  ofRel fun x y ↦ ∃ n : ℕ, R.rel x (y n)

/-- Definitional unfolding of `RelSys.omegaExt`. -/
lemma omegaExt_def (R : RelSys X Y) : R.omegaExt = ofRel fun x y ↦ ∃ n : ℕ, R.rel x (y n) := rfl

@[simp, grind =]
theorem omegaExt_rel (R : RelSys X Y) (x : X) (y : ℕ → Y) :
    R.omegaExt.rel x y ↔ ∃ n : ℕ, R.rel x (y n) := Iff.rfl

/-- The relational system `(P, P, ≤)` associated with a preorder `P`. -/
@[expose] def ofPreorder (P : Type u) [Preorder P] : RelSys P P := ofRel (· ≤ ·)

/-- Definitional unfolding of `RelSys.ofPreorder`. -/
lemma ofPreorder_def (P : Type u) [Preorder P] : ofPreorder P = ofRel (· ≤ ·) := rfl

@[simp, grind =]
theorem ofPreorder_rel (P : Type u) [Preorder P] (x y : P) : (ofPreorder P).rel x y ↔ x ≤ y :=
  Iff.rfl

end Operations

section UnboundedAndDominating

variable {X : Type u} {Y : Type v}

/-- A subset `F ⊆ X` is *unbounded* for `R : RelSys X Y` if no `y : Y` relates to all `x ∈ F`. -/
@[expose] def IsUnbounded (R : RelSys X Y) (F : Set X) : Prop :=
  ¬ ∃ y : Y, ∀ x ∈ F, R.rel x y

/-- Definitional unfolding of `RelSys.IsUnbounded`. -/
lemma isUnbounded_def (R : RelSys X Y) (F : Set X) :
    R.IsUnbounded F = ¬ ∃ y : Y, ∀ x ∈ F, R.rel x y := rfl

@[grind =]
lemma isUnbounded_iff (R : RelSys X Y) (F : Set X) :
    R.IsUnbounded F ↔ ¬ ∃ y : Y, ∀ x ∈ F, R.rel x y := Iff.rfl

/-- Characterization of `R.IsUnbounded F` via `∀ y, ∃ x ∈ F, ¬ R.rel x y`. -/
theorem isUnbounded_iff_forall_exists (R : RelSys X Y) (F : Set X) :
    R.IsUnbounded F ↔ ∀ y : Y, ∃ x ∈ F, ¬ R.rel x y := by
  simp only [isUnbounded_iff]; push Not; rfl

theorem isUnbounded_empty_iff (R : RelSys X Y) : R.IsUnbounded ∅ ↔ IsEmpty Y := by
  simp [isUnbounded_iff]

/-- Every superset of an unbounded subset is unbounded. -/
theorem IsUnbounded.mono {R : RelSys X Y} {F₁ F₂ : Set X} (hsub : F₁ ⊆ F₂)
    (hF₁ : R.IsUnbounded F₁) : R.IsUnbounded F₂ := fun ⟨y, hy⟩ ↦ hF₁ ⟨y, fun x hx ↦ hy x (hsub hx)⟩

theorem isUnbounded_univ_iff (R : RelSys X Y) :
    R.IsUnbounded Set.univ ↔ ∀ y : Y, ∃ x : X, ¬ R.rel x y := by simp [isUnbounded_iff]

theorem exists_isUnbounded_iff (R : RelSys X Y) :
    (∃ F : Set X, R.IsUnbounded F) ↔ ∀ y : Y, ∃ x : X, ¬ R.rel x y :=
  ⟨fun ⟨F, hF⟩ y ↦ let ⟨x, _, hx⟩ := (R.isUnbounded_iff_forall_exists F).mp hF y; ⟨x, hx⟩,
    fun h ↦ ⟨Set.univ, (R.isUnbounded_univ_iff).mpr h⟩⟩

/-- A subset `D ⊆ Y` is *dominating* for `R : RelSys X Y` if every `x : X` admits `y ∈ D` with
`R.rel x y`. -/
@[expose] def IsDominating (R : RelSys X Y) (D : Set Y) : Prop := ∀ x : X, ∃ y ∈ D, R.rel x y

/-- Definitional unfolding of `RelSys.IsDominating`. -/
lemma isDominating_def (R : RelSys X Y) (D : Set Y) :
    R.IsDominating D = ∀ x : X, ∃ y ∈ D, R.rel x y := rfl

@[grind =]
lemma isDominating_iff (R : RelSys X Y) (D : Set Y) :
    R.IsDominating D ↔ ∀ x : X, ∃ y ∈ D, R.rel x y := Iff.rfl

theorem isDominating_empty_iff (R : RelSys X Y) : R.IsDominating ∅ ↔ IsEmpty X :=
  ⟨fun h ↦ ⟨fun x ↦ let ⟨_, hy, _⟩ := h x; hy⟩, fun h x ↦ h.elim x⟩

/-- Every superset of a dominating subset is dominating. -/
theorem IsDominating.mono {R : RelSys X Y} {D₁ D₂ : Set Y} (hsub : D₁ ⊆ D₂)
    (hD₁ : R.IsDominating D₁) : R.IsDominating D₂ :=
  fun x ↦ let ⟨y, hy, hxy⟩ := hD₁ x; ⟨y, hsub hy, hxy⟩

theorem isDominating_univ_iff (R : RelSys X Y) :
    R.IsDominating Set.univ ↔ ∀ x : X, ∃ y : Y, R.rel x y := by simp [isDominating_iff]

theorem exists_isDominating_iff (R : RelSys X Y) :
    (∃ D : Set Y, R.IsDominating D) ↔ ∀ x : X, ∃ y : Y, R.rel x y :=
  ⟨fun ⟨_, hD⟩ x ↦ let ⟨y, _, hxy⟩ := hD x; ⟨y, hxy⟩,
    fun h ↦ ⟨Set.univ, (R.isDominating_univ_iff).mpr h⟩⟩

theorem isDominating_dual_iff (R : RelSys X Y) (F : Set X) :
    R.dual.IsDominating F ↔ R.IsUnbounded F := by simp [isDominating_iff, isUnbounded_iff]

theorem isUnbounded_dual_iff (R : RelSys X Y) (D : Set Y) :
    R.dual.IsUnbounded D ↔ R.IsDominating D := by simp [isUnbounded_iff, isDominating_iff]

theorem isDominating_ofPreorder_iff (P : Type u) [Preorder P] (D : Set P) :
    (ofPreorder P).IsDominating D ↔ IsCofinal D := Iff.rfl

theorem isUnbounded_ofPreorder_iff (P : Type u) [Preorder P] (F : Set P) :
    (ofPreorder P).IsUnbounded F ↔ ¬ BddAbove F := Iff.rfl

end UnboundedAndDominating

section CardinalInvariants

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'}

/-- The bounding cardinal `bfrak R` in `Cardinal.{max u v}`: the least lifted cardinality of an
`R`-unbounded subset of `X` (defaulting to `0` via `sInf ∅` when every subset is bounded). -/
@[expose] noncomputable def bfrak (R : RelSys.{u, v} X Y) : Cardinal.{max u v} :=
  sInf ((fun F : Set X ↦ Cardinal.lift.{v} #F) '' {F : Set X | R.IsUnbounded F})

/-- Definitional unfolding of `RelSys.bfrak`. -/
lemma bfrak_def (R : RelSys.{u, v} X Y) :
    R.bfrak = sInf ((fun F : Set X ↦ Cardinal.lift.{v} #F) '' {F : Set X | R.IsUnbounded F}) :=
  rfl

/-- The dominating cardinal `dfrak R` in `Cardinal.{max u v}`: the least lifted cardinality of an
`R`-dominating subset of `Y` (defaulting to `0` via `sInf ∅` when none exists). -/
@[expose] noncomputable def dfrak (R : RelSys.{u, v} X Y) : Cardinal.{max u v} :=
  sInf ((fun D : Set Y ↦ Cardinal.lift.{u} #D) '' {D : Set Y | R.IsDominating D})

/-- Definitional unfolding of `RelSys.dfrak`. -/
lemma dfrak_def (R : RelSys.{u, v} X Y) :
    R.dfrak = sInf ((fun D : Set Y ↦ Cardinal.lift.{u} #D) '' {D : Set Y | R.IsDominating D}) :=
  rfl

/-- Every `R`-unbounded subset `F` gives an upper bound on `R.bfrak`. -/
theorem bfrak_le_of_isUnbounded {R : RelSys.{u, v} X Y} {F : Set X} (hF : R.IsUnbounded F) :
    R.bfrak ≤ Cardinal.lift.{v} #F := csInf_le' ⟨F, hF, rfl⟩

/-- Every `R`-dominating subset `D` gives an upper bound on `R.dfrak`. -/
theorem dfrak_le_of_isDominating {R : RelSys.{u, v} X Y} {D : Set Y} (hD : R.IsDominating D) :
    R.dfrak ≤ Cardinal.lift.{u} #D := csInf_le' ⟨D, hD, rfl⟩

/-- When an `R`-unbounded subset exists, `R.bfrak` is attained by some `R`-unbounded subset. -/
theorem exists_bfrak_eq (R : RelSys.{u, v} X Y) (h : ∀ y : Y, ∃ x : X, ¬ R.rel x y) :
    ∃ F : Set X, R.IsUnbounded F ∧ Cardinal.lift.{v} #F = R.bfrak := by
  have hne : ((fun F : Set X ↦ Cardinal.lift.{v} #F) '' {F : Set X | R.IsUnbounded F}).Nonempty :=
    ⟨Cardinal.lift.{v} #(Set.univ : Set X), Set.univ, (R.isUnbounded_univ_iff).mpr h, rfl⟩
  rcases csInf_mem hne with ⟨F, hF, hcard⟩; exact ⟨F, hF, hcard⟩

/-- When an `R`-dominating subset exists, `R.dfrak` is attained by some `R`-dominating subset. -/
theorem exists_dfrak_eq (R : RelSys.{u, v} X Y) (h : ∀ x : X, ∃ y : Y, R.rel x y) :
    ∃ D : Set Y, R.IsDominating D ∧ Cardinal.lift.{u} #D = R.dfrak := by
  have hne : ((fun D : Set Y ↦ Cardinal.lift.{u} #D) '' {D : Set Y | R.IsDominating D}).Nonempty :=
    ⟨Cardinal.lift.{u} #(Set.univ : Set Y), Set.univ, (R.isDominating_univ_iff).mpr h, rfl⟩
  rcases csInf_mem hne with ⟨D, hD, hcard⟩; exact ⟨D, hD, hcard⟩

/-- Under `∀ y, ∃ x, ¬ R.rel x y`, `R.bfrak ≤ κ` iff an unbounded set of size `≤ κ` exists. -/
theorem bfrak_le_iff (R : RelSys.{u, v} X Y) (h : ∀ y : Y, ∃ x : X, ¬ R.rel x y)
    {κ : Cardinal.{max u v}} :
    R.bfrak ≤ κ ↔ ∃ F : Set X, R.IsUnbounded F ∧ Cardinal.lift.{v} #F ≤ κ :=
  ⟨fun hle ↦ let ⟨F, hF, hcard⟩ := R.exists_bfrak_eq h; ⟨F, hF, hcard.symm ▸ hle⟩,
    fun ⟨_, hF, hcard⟩ ↦ (bfrak_le_of_isUnbounded hF).trans hcard⟩

/-- Under `∀ y, ∃ x, ¬ R.rel x y`, `κ ≤ R.bfrak` iff every `R`-unbounded subset has size `≥ κ`. -/
theorem le_bfrak_iff (R : RelSys.{u, v} X Y) (h : ∀ y : Y, ∃ x : X, ¬ R.rel x y)
    {κ : Cardinal.{max u v}} :
    κ ≤ R.bfrak ↔ ∀ F : Set X, R.IsUnbounded F → κ ≤ Cardinal.lift.{v} #F :=
  ⟨fun hκ _ hF ↦ hκ.trans (bfrak_le_of_isUnbounded hF),
    fun hle ↦ let ⟨F, hF, hcard⟩ := R.exists_bfrak_eq h; hcard ▸ hle F hF⟩

/-- Under `∀ x, ∃ y, R.rel x y`, `R.dfrak ≤ κ` iff an `R`-dominating subset of size `≤ κ` exists. -/
theorem dfrak_le_iff (R : RelSys.{u, v} X Y) (h : ∀ x : X, ∃ y : Y, R.rel x y)
    {κ : Cardinal.{max u v}} :
    R.dfrak ≤ κ ↔ ∃ D : Set Y, R.IsDominating D ∧ Cardinal.lift.{u} #D ≤ κ :=
  ⟨fun hle ↦ let ⟨D, hD, hcard⟩ := R.exists_dfrak_eq h; ⟨D, hD, hcard.symm ▸ hle⟩,
    fun ⟨_, hD, hcard⟩ ↦ (dfrak_le_of_isDominating hD).trans hcard⟩

/-- Under `∀ x, ∃ y, R.rel x y`, `κ ≤ R.dfrak` iff every `R`-dominating subset has size `≥ κ`. -/
theorem le_dfrak_iff (R : RelSys.{u, v} X Y) (h : ∀ x : X, ∃ y : Y, R.rel x y)
    {κ : Cardinal.{max u v}} :
    κ ≤ R.dfrak ↔ ∀ D : Set Y, R.IsDominating D → κ ≤ Cardinal.lift.{u} #D :=
  ⟨fun hκ _ hD ↦ hκ.trans (dfrak_le_of_isDominating hD),
    fun hle ↦ let ⟨D, hD, hcard⟩ := R.exists_dfrak_eq h; hcard ▸ hle D hD⟩

/-- Duality between `bfrak` and `dfrak`: `R.dual.bfrak = R.dfrak`. -/
@[simp]
theorem bfrak_dual_eq_dfrak (R : RelSys.{u, v} X Y) : R.dual.bfrak = R.dfrak := by
  simp only [bfrak_def, dfrak_def, isUnbounded_dual_iff]

/-- Duality between `dfrak` and `bfrak`: `R.dual.dfrak = R.bfrak`. -/
@[simp]
theorem dfrak_dual_eq_bfrak (R : RelSys.{u, v} X Y) : R.dual.dfrak = R.bfrak := by
  simp only [dfrak_def, bfrak_def, isDominating_dual_iff]

/-- Characterization of when `R.bfrak = 0` (either `Y` is empty or some `y` bounds all of `X`). -/
theorem bfrak_eq_zero_iff (R : RelSys.{u, v} X Y) :
    R.bfrak = 0 ↔ IsEmpty Y ∨ ∃ y : Y, ∀ x : X, R.rel x y := by
  rw [bfrak_def, Cardinal.sInf_eq_zero_iff]
  constructor
  · rintro (hemp | ⟨_, ⟨F, hF, rfl⟩, hzero⟩)
    · right; by_contra! h
      have hne : ((fun F : Set X ↦ Cardinal.lift.{v} #F) ''
          {F : Set X | R.IsUnbounded F}).Nonempty :=
        ⟨Cardinal.lift.{v} #(Set.univ : Set X), Set.univ, (R.isUnbounded_univ_iff).mpr h, rfl⟩
      exact hne.ne_empty hemp
    · left; rw [Cardinal.lift_eq_zero, Cardinal.mk_set_eq_zero_iff] at hzero
      exact (R.isUnbounded_empty_iff).mp (hzero ▸ hF)
  · rintro (hY | ⟨y, hy⟩)
    · exact Or.inr ⟨0, ⟨∅, (R.isUnbounded_empty_iff).mpr hY, by simp⟩, rfl⟩
    · left; ext κ; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro F hF _; exact hF ⟨y, fun x _ ↦ hy x⟩

/-- Characterization of when `R.dfrak = 0` (either `X` is empty or some `x` has no `R`-partner). -/
theorem dfrak_eq_zero_iff (R : RelSys.{u, v} X Y) :
    R.dfrak = 0 ↔ IsEmpty X ∨ ∃ x : X, ∀ y : Y, ¬ R.rel x y := by
  rw [← bfrak_dual_eq_dfrak, bfrak_eq_zero_iff]; simp

/-- The dominating cardinal of `ofPreorder P` agrees with Mathlib's cofinality `Order.cof P`. -/
theorem dfrak_ofPreorder (P : Type u) [Preorder P] : (ofPreorder P).dfrak = Order.cof P := by
  apply le_antisymm
  · rcases Order.exists_cof_eq P with ⟨D, hD, hcard⟩
    simpa [hcard] using dfrak_le_of_isDominating ((isDominating_ofPreorder_iff P D).mpr hD)
  · rw [le_dfrak_iff (ofPreorder P) (fun x ↦ ⟨x, le_rfl⟩)]
    intro D hD; simpa using Order.cof_le ((isDominating_ofPreorder_iff P D).mp hD)

/-- For any preorder `P` without a greatest element, `(ofPreorder P).bfrak ≤ Order.cof P`. -/
theorem bfrak_ofPreorder_le_cof (P : Type u) [Preorder P] [NoTopOrder P] :
    (ofPreorder P).bfrak ≤ Order.cof P := by
  rcases Order.exists_cof_eq P with ⟨D, hD, hcard⟩
  have hDbdd : ¬ BddAbove D := fun ⟨u, hu⟩ ↦
    let ⟨x, hx⟩ := exists_not_le u; let ⟨_, hd, hxd⟩ := hD x; hx (hxd.trans (hu hd))
  simpa [hcard] using bfrak_le_of_isUnbounded ((isUnbounded_ofPreorder_iff P D).mpr hDbdd)

private lemma lift_mk_image_le_max {α : Type u} {β : Type v} (f : α → β) (s : Set α) :
    Cardinal.lift.{max u u', v} #(f '' s) ≤ Cardinal.lift.{max v u', u} #s := by
  simpa [Cardinal.lift_lift] using
    Cardinal.lift_le.{u'}.mpr (Cardinal.mk_image_le_lift (f := f) (s := s))

/-- Universe-lifted sequential composition formula for `bfrak`: under the witness hypotheses for
both `R` and `R'`, `(R.seqComp R').bfrak` equals the minimum of the lifted `bfrak`s. -/
theorem lift_bfrak_seqComp_eq_min (R : RelSys.{u, v} X Y) (R' : RelSys.{u', v'} X' Y')
    (hR : ∀ y : Y, ∃ x : X, ¬ R.rel x y) (hR' : ∀ y' : Y', ∃ x' : X', ¬ R'.rel x' y') :
    (R.seqComp R').bfrak =
      min (Cardinal.lift.{max u' v'} R.bfrak) (Cardinal.lift.{max u v} R'.bfrak) := by
  apply le_antisymm
  · rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
    · simp [((R.seqComp R').bfrak_eq_zero_iff).mpr (Or.inl inferInstance),
        (R.bfrak_eq_zero_iff).mpr (Or.inl hY)]
    · rcases isEmpty_or_nonempty Y' with hY' | ⟨⟨y₀'⟩⟩
      · simp [((R.seqComp R').bfrak_eq_zero_iff).mpr (Or.inl inferInstance),
          (R'.bfrak_eq_zero_iff).mpr (Or.inl hY')]
      · rcases hR y₀ with ⟨x₀, _⟩; rcases hR' y₀' with ⟨x₀', _⟩; refine le_min ?_ ?_
        · rcases R.exists_bfrak_eq hR with ⟨F, hF, hcard⟩
          let φ : X → X × (Y → X') := fun x ↦ (x, fun _ ↦ x₀')
          have hG : (R.seqComp R').IsUnbounded (φ '' F) := fun ⟨q, hq⟩ ↦
            hF ⟨q.1, fun x hx ↦ (hq (φ x) ⟨x, hx, rfl⟩).1⟩
          rw [← hcard, Cardinal.lift_lift, ← congrFun Cardinal.lift_umax]
          have hle := bfrak_le_of_isUnbounded hG
          rw [← congrFun Cardinal.lift_umax] at hle
          exact hle.trans (lift_mk_image_le_max.{u, max u v u', max u v u' v'} φ F)
        · rcases R'.exists_bfrak_eq hR' with ⟨F', hF', hcard'⟩
          let φ : X' → X × (Y → X') := fun x' ↦ (x₀, fun _ ↦ x')
          have hG : (R.seqComp R').IsUnbounded (φ '' F') := fun ⟨q, hq⟩ ↦
            hF' ⟨q.2, fun x' hx' ↦ (hq (φ x') ⟨x', hx', rfl⟩).2⟩
          rw [← hcard', Cardinal.lift_lift, ← congrFun Cardinal.lift_umax]
          have hle := bfrak_le_of_isUnbounded hG
          rw [← congrFun Cardinal.lift_umax] at hle
          exact hle.trans (lift_mk_image_le_max.{u', max u v u', max u v u' v'} φ F')
  · have hseq : ∀ q : Y × Y', ∃ p : X × (Y → X'), ¬ (R.seqComp R').rel p q := by
      rintro ⟨y, y'⟩; rcases hR y with ⟨x, hx⟩; rcases hR' y' with ⟨x', _⟩
      exact ⟨(x, fun _ ↦ x'), fun h ↦ hx h.1⟩
    rw [le_bfrak_iff (R.seqComp R') hseq]; intro F hF; by_contra! hlt; rw [lt_min_iff] at hlt
    have hlt₁ : Cardinal.lift.{max u' v'} (Cardinal.lift.{v} #(Prod.fst '' F)) <
        Cardinal.lift.{max u' v'} R.bfrak := by
      refine lt_of_le_of_lt ?_ hlt.1
      rw [Cardinal.lift_lift, ← congrFun Cardinal.lift_umax]
      conv_rhs => rw [← congrFun Cardinal.lift_umax]
      exact lift_mk_image_le_max.{max u v u', u, max u v u' v'} Prod.fst F
    have hF₁_bdd : ¬ R.IsUnbounded (Prod.fst '' F) := fun hU ↦
      (Cardinal.lift_lt.mp hlt₁).not_ge (bfrak_le_of_isUnbounded hU)
    rw [isUnbounded_iff, not_not] at hF₁_bdd; rcases hF₁_bdd with ⟨y, hy⟩
    let ψ : X × (Y → X') → X' := fun p ↦ p.2 y
    have hlt₂ : Cardinal.lift.{max u v} (Cardinal.lift.{v'} #(ψ '' F)) <
        Cardinal.lift.{max u v} R'.bfrak := by
      refine lt_of_le_of_lt ?_ hlt.2
      rw [Cardinal.lift_lift, ← congrFun Cardinal.lift_umax]
      conv_rhs => rw [← congrFun Cardinal.lift_umax]
      exact lift_mk_image_le_max.{max u v u', u', max u v u' v'} ψ F
    have hF₂_bdd : ¬ R'.IsUnbounded (ψ '' F) := fun hU ↦
      (Cardinal.lift_lt.mp hlt₂).not_ge (bfrak_le_of_isUnbounded hU)
    rw [isUnbounded_iff, not_not] at hF₂_bdd; rcases hF₂_bdd with ⟨y', hy'⟩
    exact hF ⟨(y, y'), fun p hp ↦ ⟨hy p.1 ⟨p, hp, rfl⟩, hy' (ψ p) ⟨p, hp, rfl⟩⟩⟩

/-- Same-universe sequential composition formula for `bfrak`:
`(R.seqComp R').bfrak = min R.bfrak R'.bfrak`. -/
theorem bfrak_seqComp_eq_min {X Y X' Y' : Type u} (R : RelSys X Y) (R' : RelSys X' Y')
    (hR : ∀ y : Y, ∃ x : X, ¬ R.rel x y) (hR' : ∀ y' : Y', ∃ x' : X', ¬ R'.rel x' y') :
    (R.seqComp R').bfrak = min R.bfrak R'.bfrak := by
  simpa using lift_bfrak_seqComp_eq_min R R' hR hR'

/-- Universe-lifted upper bound on `dfrak` of a sequential composition:
`(R.seqComp R').dfrak ≤ lift R.dfrak * lift R'.dfrak`. -/
theorem dfrak_seqComp_le_mul_lift (R : RelSys.{u, v} X Y) (R' : RelSys.{u', v'} X' Y') :
    (R.seqComp R').dfrak ≤
      Cardinal.lift.{max u' v'} R.dfrak * Cardinal.lift.{max u v} R'.dfrak := by
  by_cases hR : ∀ x : X, ∃ y : Y, R.rel x y
  · by_cases hR' : ∀ x' : X', ∃ y' : Y', R'.rel x' y'
    · rcases R.exists_dfrak_eq hR with ⟨D, hD, hcard⟩
      rcases R'.exists_dfrak_eq hR' with ⟨D', hD', hcard'⟩
      have hprod : (R.seqComp R').IsDominating (D ×ˢ D') := by
        rintro ⟨x, f⟩; rcases hD x with ⟨y, hy, hxy⟩
        rcases hD' (f y) with ⟨y', hy', hfy⟩; exact ⟨(y, y'), ⟨hy, hy'⟩, hxy, hfy⟩
      rw [← hcard, ← hcard']
      have hle := dfrak_le_of_isDominating hprod
      rw [(Equiv.Set.prod D D').cardinal_eq, Cardinal.mk_prod, Cardinal.lift_mul] at hle
      have h1 : Cardinal.lift.{max (max u u') v} (Cardinal.lift.{v'} #D) =
          Cardinal.lift.{max u' v'} (Cardinal.lift.{u} #D) := by
        rw [Cardinal.lift_lift, Cardinal.lift_lift, ← congrFun Cardinal.lift_umax]
        conv_rhs => rw [← congrFun Cardinal.lift_umax]
      have h2 : Cardinal.lift.{max (max u u') v} (Cardinal.lift.{v} #D') =
          Cardinal.lift.{max u v} (Cardinal.lift.{u'} #D') := by
        rw [Cardinal.lift_lift, Cardinal.lift_lift]
      rw [← h1, ← h2]; exact hle
    · push Not at hR'; rcases hR' with ⟨x₀', hx₀'⟩
      have hzero : (R.seqComp R').dfrak = 0 := (R.seqComp R').dfrak_eq_zero_iff.mpr <| by
        rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
        · exact Or.inl inferInstance
        · exact Or.inr ⟨(x₀, fun _ ↦ x₀'), fun q hq ↦ hx₀' q.2 hq.2⟩
      simp [hzero]
  · push Not at hR; rcases hR with ⟨x₀, hx₀⟩
    have hzero : (R.seqComp R').dfrak = 0 := (R.seqComp R').dfrak_eq_zero_iff.mpr <| by
      rcases isEmpty_or_nonempty (Y → X') with hF | ⟨⟨f₀⟩⟩
      · exact Or.inl inferInstance
      · exact Or.inr ⟨(x₀, f₀), fun q hq ↦ hx₀ q.1 hq.1⟩
    simp [hzero]

/-- Same-universe upper bound on `dfrak` of a sequential composition:
`(R.seqComp R').dfrak ≤ R.dfrak * R'.dfrak`. -/
theorem dfrak_seqComp_le_mul {X Y X' Y' : Type u} (R : RelSys X Y) (R' : RelSys X' Y') :
    (R.seqComp R').dfrak ≤ R.dfrak * R'.dfrak := by
  simpa using dfrak_seqComp_le_mul_lift R R'

/-- Universe-lifted exact formula for `dfrak` of a sequential composition:
`(R.seqComp R').dfrak = lift R.dfrak * lift R'.dfrak`. -/
theorem dfrak_seqComp_eq_mul_lift (R : RelSys.{u, v} X Y) (R' : RelSys.{u', v'} X' Y') :
    (R.seqComp R').dfrak =
      Cardinal.lift.{max u' v'} R.dfrak * Cardinal.lift.{max u v} R'.dfrak := by
  refine le_antisymm (dfrak_seqComp_le_mul_lift R R') ?_
  by_cases hR : ∀ x : X, ∃ y : Y, R.rel x y
  · by_cases hR' : ∀ x' : X', ∃ y' : Y', R'.rel x' y'
    · rcases isEmpty_or_nonempty X' with hX' | ⟨⟨x₀'⟩⟩
      · simp [(R'.dfrak_eq_zero_iff).mpr (Or.inl hX')]
      · have hseq : ∀ p : X × (Y → X'), ∃ q : Y × Y', (R.seqComp R').rel p q := by
          rintro ⟨x, f⟩; rcases hR x with ⟨y, hy⟩; rcases hR' (f y) with ⟨y', hy'⟩
          exact ⟨(y, y'), hy, hy'⟩
        rw [le_dfrak_iff (R.seqComp R') hseq]; intro E hE
        let B : Set Y := {y : Y | R'.dfrak ≤ Cardinal.lift.{u'} #{y' : Y' | (y, y') ∈ E}}
        classical
        have hbad : ∀ y : Y, y ∉ B → ∃ x' : X', ∀ y' : Y', (y, y') ∈ E → ¬ R'.rel x' y' := by
          intro y hyB
          have hnotdom : ¬ R'.IsDominating {y' : Y' | (y, y') ∈ E} := fun hdom ↦
            (lt_of_not_ge hyB).not_ge (dfrak_le_of_isDominating hdom)
          simpa [IsDominating] using hnotdom
        let f : Y → X' := fun y ↦ if hy : y ∈ B then x₀' else (hbad y hy).choose
        have hBdom : R.IsDominating B := fun x ↦ by
          rcases hE (x, f) with ⟨⟨y, y'⟩, hyE, hxy, hfy⟩
          have hyB : y ∈ B := by
            by_contra hyB
            have hspec := (hbad y hyB).choose_spec y' hyE
            simp only [f, hyB, ↓reduceDIte] at hfy; exact hspec hfy
          exact ⟨y, hyB, hxy⟩
        have hsum_le :
            Cardinal.lift.{max u' v'} #B * Cardinal.lift.{v} R'.dfrak ≤
              Cardinal.lift.{u'} #E := by
          calc
            Cardinal.lift.{max u' v'} #B * Cardinal.lift.{v} R'.dfrak
                = Cardinal.sum (fun _ : B ↦ R'.dfrak) := (Cardinal.sum_const B R'.dfrak).symm
            _ ≤ Cardinal.sum (fun y : B ↦ Cardinal.lift.{u'} #{y' : Y' | (y.1, y') ∈ E}) :=
              Cardinal.sum_le_sum _ _ fun y ↦ y.2
            _ = Cardinal.lift.{u'} #(Σ y : B, {y' : Y' | (y.1, y') ∈ E}) := by
              rw [← Cardinal.lift_sum, ← Cardinal.mk_sigma]
            _ ≤ Cardinal.lift.{u'} #E := by
              refine Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective
                (f := fun p ↦ ⟨(p.1.1, p.2.1), p.2.2⟩) ?_)
              rintro ⟨⟨y₁, _⟩, ⟨y₁', h₁⟩⟩ ⟨⟨y₂, _⟩, ⟨y₂', h₂⟩⟩ heq; cases heq; rfl
        have hsum_lift := Cardinal.lift_le.{max u v}.mpr hsum_le
        simp only [Cardinal.lift_mul, Cardinal.lift_lift] at hsum_lift
        have hRd_lift := Cardinal.lift_le.{max u' v'}.mpr (dfrak_le_of_isDominating hBdom)
        rw [Cardinal.lift_lift] at hRd_lift
        have hB_eq : Cardinal.lift.{max u u' v'} #B =
            Cardinal.lift.{max v (max (max u u') v) v'} #B := by rw [← congrFun Cardinal.lift_umax]
        have hE_eq : Cardinal.lift.{max u' u v} #E =
            Cardinal.lift.{max (max u u') v} #E := by rw [← congrFun Cardinal.lift_umax]
        rw [hB_eq] at hRd_lift; rw [hE_eq] at hsum_lift
        exact (mul_le_mul' hRd_lift le_rfl).trans hsum_lift
    · push Not at hR'; simp [(R'.dfrak_eq_zero_iff).mpr (Or.inr hR')]
  · push Not at hR; simp [(R.dfrak_eq_zero_iff).mpr (Or.inr hR)]

/-- Same-universe exact formula for `dfrak` of a sequential composition:
`(R.seqComp R').dfrak = R.dfrak * R'.dfrak`. -/
theorem dfrak_seqComp_eq_mul {X Y X' Y' : Type u} (R : RelSys X Y) (R' : RelSys X' Y') :
    (R.seqComp R').dfrak = R.dfrak * R'.dfrak := by
  simpa using dfrak_seqComp_eq_mul_lift R R'

end CardinalInvariants

section TukeyMorphisms

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'} {X'' : Type u''} {Y'' : Type v''}

/-- A pair `(ψMinus : X → X', ψPlus : Y' → Y)` is a *Tukey morphism* from `R` to `R'` if
`R'.rel (ψMinus x) y' → R.rel x (ψPlus y')` for all `x : X` and `y' : Y'`. -/
@[expose] def IsTukeyMorphism (R : RelSys X Y) (R' : RelSys X' Y')
    (ψMinus : X → X') (ψPlus : Y' → Y) : Prop :=
  ∀ (x : X) (y' : Y'), R'.rel (ψMinus x) y' → R.rel x (ψPlus y')

/-- Definitional unfolding of `RelSys.IsTukeyMorphism`. -/
lemma isTukeyMorphism_def (R : RelSys X Y) (R' : RelSys X' Y')
    (ψMinus : X → X') (ψPlus : Y' → Y) :
    R.IsTukeyMorphism R' ψMinus ψPlus =
      ∀ (x : X) (y' : Y'), R'.rel (ψMinus x) y' → R.rel x (ψPlus y') := rfl

@[grind =]
lemma isTukeyMorphism_iff (R : RelSys X Y) (R' : RelSys X' Y')
    (ψMinus : X → X') (ψPlus : Y' → Y) :
    R.IsTukeyMorphism R' ψMinus ψPlus ↔
      ∀ (x : X) (y' : Y'), R'.rel (ψMinus x) y' → R.rel x (ψPlus y') := Iff.rfl

/-- The identity pair `(id, id)` is a Tukey morphism from `R` to `R`. -/
theorem IsTukeyMorphism.id (R : RelSys X Y) : R.IsTukeyMorphism R id id := fun _ _ h ↦ h

/-- Composition of Tukey morphisms `R → R'` and `R' → R''`. -/
theorem IsTukeyMorphism.comp {R : RelSys X Y} {R' : RelSys X' Y'} {R'' : RelSys X'' Y''}
    {ψMinus : X → X'} {ψPlus : Y' → Y} {φMinus : X' → X''} {φPlus : Y'' → Y'}
    (h₂ : R'.IsTukeyMorphism R'' φMinus φPlus) (h₁ : R.IsTukeyMorphism R' ψMinus ψPlus) :
    R.IsTukeyMorphism R'' (φMinus ∘ ψMinus) (ψPlus ∘ φPlus) :=
  fun x y'' h ↦ h₁ x (φPlus y'') (h₂ (ψMinus x) y'' h)

/-- Contravariant dualization of a Tukey morphism. -/
theorem IsTukeyMorphism.dual {R : RelSys X Y} {R' : RelSys X' Y'}
    {ψMinus : X → X'} {ψPlus : Y' → Y} (h : R.IsTukeyMorphism R' ψMinus ψPlus) :
    R'.dual.IsTukeyMorphism R.dual ψPlus ψMinus := fun y' x hnot ↦ mt (h x y') hnot

theorem isTukeyMorphism_dual_iff (R : RelSys X Y) (R' : RelSys X' Y')
    (ψMinus : X → X') (ψPlus : Y' → Y) :
    R'.dual.IsTukeyMorphism R.dual ψPlus ψMinus ↔ R.IsTukeyMorphism R' ψMinus ψPlus :=
  ⟨fun h ↦ by simpa using h.dual, IsTukeyMorphism.dual⟩

/-- The forward map `ψMinus` sends `R`-unbounded sets to `R'`-unbounded sets. -/
theorem IsTukeyMorphism.map_isUnbounded {R : RelSys X Y} {R' : RelSys X' Y'}
    {ψMinus : X → X'} {ψPlus : Y' → Y} (h : R.IsTukeyMorphism R' ψMinus ψPlus)
    {F : Set X} (hF : R.IsUnbounded F) : R'.IsUnbounded (ψMinus '' F) :=
  fun ⟨y', hy'⟩ ↦ hF ⟨ψPlus y', fun x hx ↦ h x y' (hy' (ψMinus x) ⟨x, hx, rfl⟩)⟩

/-- The backward map `ψPlus` sends `R'`-dominating sets to `R`-dominating sets. -/
theorem IsTukeyMorphism.map_isDominating {R : RelSys X Y} {R' : RelSys X' Y'}
    {ψMinus : X → X'} {ψPlus : Y' → Y} (h : R.IsTukeyMorphism R' ψMinus ψPlus)
    {D' : Set Y'} (hD' : R'.IsDominating D') : R.IsDominating (ψPlus '' D') := fun x ↦
  let ⟨y', hy', hrel⟩ := hD' (ψMinus x); ⟨ψPlus y', ⟨y', hy', rfl⟩, h x y' hrel⟩

theorem isTukeyMorphism_ofPreorder_iff (P : Type u) (Q : Type v) [Preorder P] [Preorder Q]
    (ψMinus : P → Q) (ψPlus : Q → P) :
    (ofPreorder P).IsTukeyMorphism (ofPreorder Q) ψMinus ψPlus ↔
      IsGaloisTukeyConnection ψMinus ψPlus := Iff.rfl

/-- Tukey reducibility `R ≤_T R'` between relational systems `R : RelSys X Y` and
`R' : RelSys X' Y'`, holding when a Tukey morphism `(ψMinus, ψPlus)` from `R` to `R'` exists. -/
@[expose] def TukeyLe (R : RelSys X Y) (R' : RelSys X' Y') : Prop :=
  ∃ (ψMinus : X → X') (ψPlus : Y' → Y), R.IsTukeyMorphism R' ψMinus ψPlus

/-- Definitional unfolding of `RelSys.TukeyLe`. -/
lemma tukeyLe_def (R : RelSys X Y) (R' : RelSys X' Y') :
    R.TukeyLe R' = ∃ (ψMinus : X → X') (ψPlus : Y' → Y), R.IsTukeyMorphism R' ψMinus ψPlus := rfl

@[grind =]
lemma tukeyLe_iff (R : RelSys X Y) (R' : RelSys X' Y') :
    R.TukeyLe R' ↔ ∃ (ψMinus : X → X') (ψPlus : Y' → Y), R.IsTukeyMorphism R' ψMinus ψPlus :=
  Iff.rfl

/-- Tukey equivalence `R ≃_T R'` between relational systems: `R.TukeyLe R' ∧ R'.TukeyLe R`. -/
@[expose] def TukeyEquiv (R : RelSys X Y) (R' : RelSys X' Y') : Prop :=
  R.TukeyLe R' ∧ R'.TukeyLe R

/-- Definitional unfolding of `RelSys.TukeyEquiv`. -/
lemma tukeyEquiv_def (R : RelSys X Y) (R' : RelSys X' Y') :
    R.TukeyEquiv R' = (R.TukeyLe R' ∧ R'.TukeyLe R) := rfl

@[simp, grind =]
lemma tukeyEquiv_iff (R : RelSys X Y) (R' : RelSys X' Y') :
    R.TukeyEquiv R' ↔ R.TukeyLe R' ∧ R'.TukeyLe R := Iff.rfl

/-- Reflexivity of `RelSys.TukeyLe`. -/
theorem tukeyLe_refl (R : RelSys X Y) : R.TukeyLe R := ⟨id, id, IsTukeyMorphism.id R⟩

/-- Transitivity of `RelSys.TukeyLe`. -/
theorem tukeyLe_trans {R : RelSys X Y} {R' : RelSys X' Y'} {R'' : RelSys X'' Y''}
    (h₁ : R.TukeyLe R') (h₂ : R'.TukeyLe R'') : R.TukeyLe R'' :=
  let ⟨ψ₁, θ₁, hm₁⟩ := h₁; let ⟨ψ₂, θ₂, hm₂⟩ := h₂; ⟨ψ₂ ∘ ψ₁, θ₁ ∘ θ₂, hm₂.comp hm₁⟩

/-- Reflexivity of `RelSys.TukeyEquiv`. -/
theorem tukeyEquiv_refl (R : RelSys X Y) : R.TukeyEquiv R := ⟨R.tukeyLe_refl, R.tukeyLe_refl⟩

/-- Symmetry of `RelSys.TukeyEquiv`. -/
theorem tukeyEquiv_symm {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyEquiv R') :
    R'.TukeyEquiv R := ⟨h.2, h.1⟩

/-- Transitivity of `RelSys.TukeyEquiv`. -/
theorem tukeyEquiv_trans {R : RelSys X Y} {R' : RelSys X' Y'} {R'' : RelSys X'' Y''}
    (h₁ : R.TukeyEquiv R') (h₂ : R'.TukeyEquiv R'') : R.TukeyEquiv R'' :=
  ⟨tukeyLe_trans h₁.1 h₂.1, tukeyLe_trans h₂.2 h₁.2⟩

/-- Contravariance of `RelSys.dual` with respect to `RelSys.TukeyLe`. -/
theorem dual_tukeyLe_dual {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyLe R') :
    R'.dual.TukeyLe R.dual := let ⟨ψMinus, ψPlus, hm⟩ := h; ⟨ψPlus, ψMinus, hm.dual⟩

theorem dual_tukeyLe_dual_iff {R : RelSys X Y} {R' : RelSys X' Y'} :
    R'.dual.TukeyLe R.dual ↔ R.TukeyLe R' :=
  ⟨fun h ↦ by simpa using dual_tukeyLe_dual h, dual_tukeyLe_dual⟩

/-- Dualizing preserves `RelSys.TukeyEquiv`. -/
theorem dual_tukeyEquiv_dual {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyEquiv R') :
    R.dual.TukeyEquiv R'.dual := ⟨dual_tukeyLe_dual h.2, dual_tukeyLe_dual h.1⟩

/-- Universe-lifted monotonicity of `bfrak` under `RelSys.TukeyLe`. -/
theorem lift_bfrak_le_of_tukeyLe {R : RelSys.{u, v} X Y} {R' : RelSys.{u', v'} X' Y'}
    (h : R.TukeyLe R') (hR : ∀ y : Y, ∃ x : X, ¬ R.rel x y) :
    Cardinal.lift.{max u v} R'.bfrak ≤ Cardinal.lift.{max u' v'} R.bfrak := by
  rcases h with ⟨ψMinus, _, hm⟩; rcases R.exists_bfrak_eq hR with ⟨F, hF, hcard⟩
  rw [← hcard, Cardinal.lift_lift]
  refine (Cardinal.lift_le.{max u v}.mpr (bfrak_le_of_isUnbounded (hm.map_isUnbounded hF))).trans ?_
  rw [Cardinal.lift_lift]
  exact Cardinal.lift_mk_le.{max v v', u', u}.mpr
    ⟨Function.Embedding.ofSurjective _ Set.imageFactorization_surjective⟩

/-- Monotonicity of `bfrak` under `RelSys.TukeyLe`. -/
theorem bfrak_le_of_tukeyLe {X : Type u} {Y : Type v} {X' : Type u} {Y' : Type v}
    {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyLe R')
    (hR : ∀ y : Y, ∃ x : X, ¬ R.rel x y) : R'.bfrak ≤ R.bfrak := by
  simpa using lift_bfrak_le_of_tukeyLe h hR

/-- Universe-lifted monotonicity of `dfrak` under `RelSys.TukeyLe`. -/
theorem lift_dfrak_le_of_tukeyLe {R : RelSys.{u, v} X Y} {R' : RelSys.{u', v'} X' Y'}
    (h : R.TukeyLe R') (hR' : ∀ x' : X', ∃ y' : Y', R'.rel x' y') :
    Cardinal.lift.{max u' v'} R.dfrak ≤ Cardinal.lift.{max u v} R'.dfrak := by
  rcases h with ⟨_, ψPlus, hm⟩; rcases R'.exists_dfrak_eq hR' with ⟨D', hD', hcard'⟩
  rw [← hcard', Cardinal.lift_lift]
  refine (Cardinal.lift_le.{max u' v'}.mpr
    (dfrak_le_of_isDominating (hm.map_isDominating hD'))).trans ?_
  rw [Cardinal.lift_lift]
  exact Cardinal.lift_mk_le.{max u u', v, v'}.mpr
    ⟨Function.Embedding.ofSurjective _ Set.imageFactorization_surjective⟩

/-- Monotonicity of `dfrak` under `RelSys.TukeyLe`. -/
theorem dfrak_le_of_tukeyLe {X : Type u} {Y : Type v} {X' : Type u} {Y' : Type v}
    {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyLe R')
    (hR' : ∀ x' : X', ∃ y' : Y', R'.rel x' y') : R.dfrak ≤ R'.dfrak := by
  simpa using lift_dfrak_le_of_tukeyLe h hR'

/-- Invariance of `bfrak` under `RelSys.TukeyEquiv`. -/
theorem bfrak_eq_of_tukeyEquiv {X : Type u} {Y : Type v} {X' : Type u} {Y' : Type v}
    {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyEquiv R')
    (hR : ∀ y : Y, ∃ x : X, ¬ R.rel x y) : R.bfrak = R'.bfrak := by
  rcases h.1 with ⟨ψMinus, _, hm⟩
  have hR' : ∀ y' : Y', ∃ x' : X', ¬ R'.rel x' y' := (R'.exists_isUnbounded_iff).mp
    ⟨ψMinus '' Set.univ, hm.map_isUnbounded ((R.isUnbounded_univ_iff).mpr hR)⟩
  exact le_antisymm (bfrak_le_of_tukeyLe h.2 hR') (bfrak_le_of_tukeyLe h.1 hR)

/-- Invariance of `dfrak` under `RelSys.TukeyEquiv`. -/
theorem dfrak_eq_of_tukeyEquiv {X : Type u} {Y : Type v} {X' : Type u} {Y' : Type v}
    {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyEquiv R')
    (hR' : ∀ x' : X', ∃ y' : Y', R'.rel x' y') : R.dfrak = R'.dfrak := by
  rcases h.1 with ⟨_, ψPlus, hm⟩
  have hR : ∀ x : X, ∃ y : Y, R.rel x y := (R.exists_isDominating_iff).mp
    ⟨ψPlus '' Set.univ, hm.map_isDominating ((R'.isDominating_univ_iff).mpr hR')⟩
  exact le_antisymm (dfrak_le_of_tukeyLe h.1 hR') (dfrak_le_of_tukeyLe h.2 hR)

/-- Sequential composition preserves `RelSys.TukeyLe` in both arguments. -/
theorem seqComp_tukeyLe_seqComp {X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ : Type*}
    {R₁ : RelSys X₁ Y₁} {R₂ : RelSys X₂ Y₂} {S₁ : RelSys Z₁ W₁} {S₂ : RelSys Z₂ W₂}
    (h₁ : R₁.TukeyLe S₁) (h₂ : R₂.TukeyLe S₂) : (R₁.seqComp R₂).TukeyLe (S₁.seqComp S₂) := by
  rcases h₁ with ⟨ψ₁Minus, ψ₁Plus, hm₁⟩; rcases h₂ with ⟨ψ₂Minus, ψ₂Plus, hm₂⟩
  exact ⟨fun p ↦ (ψ₁Minus p.1, fun w₁ ↦ ψ₂Minus (p.2 (ψ₁Plus w₁))),
    fun q ↦ (ψ₁Plus q.1, ψ₂Plus q.2),
    fun p q hrel ↦ ⟨hm₁ p.1 q.1 hrel.1, hm₂ (p.2 (ψ₁Plus q.1)) q.2 hrel.2⟩⟩

/-- Sequential composition preserves `RelSys.TukeyEquiv` in both arguments. -/
theorem seqComp_tukeyEquiv_seqComp {X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ : Type*}
    {R₁ : RelSys X₁ Y₁} {R₂ : RelSys X₂ Y₂} {S₁ : RelSys Z₁ W₁} {S₂ : RelSys Z₂ W₂}
    (h₁ : R₁.TukeyEquiv S₁) (h₂ : R₂.TukeyEquiv S₂) : (R₁.seqComp R₂).TukeyEquiv (S₁.seqComp S₂) :=
  ⟨seqComp_tukeyLe_seqComp h₁.1 h₂.1, seqComp_tukeyLe_seqComp h₁.2 h₂.2⟩

/-- The `ω`-extension `R.omegaExt` is always Tukey below `R`: `R.omegaExt.TukeyLe R`. -/
theorem omegaExt_tukeyLe_self (R : RelSys X Y) : R.omegaExt.TukeyLe R :=
  ⟨id, fun y _ ↦ y, fun _ _ hxy ↦ ⟨0, hxy⟩⟩

/-- Iterating `ω`-extension twice is Tukey equivalent to `R.omegaExt`. -/
theorem omegaExt_omegaExt_tukeyEquiv (R : RelSys X Y) :
    R.omegaExt.omegaExt.TukeyEquiv R.omegaExt := by
  refine ⟨omegaExt_tukeyLe_self R.omegaExt,
    ⟨id, fun f k ↦ f (Nat.unpair k).1 (Nat.unpair k).2, fun _ f ⟨m, n, hmn⟩ ↦ ⟨Nat.pair m n, ?_⟩⟩⟩
  simpa [Nat.unpair_pair] using hmn

/-- `omegaExt` is monotone with respect to `RelSys.TukeyLe`. -/
theorem omegaExt_tukeyLe_omegaExt {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyLe R') :
    R.omegaExt.TukeyLe R'.omegaExt := by
  rcases h with ⟨ψMinus, ψPlus, hm⟩
  exact ⟨ψMinus, fun f n ↦ ψPlus (f n), fun x f ⟨n, hn⟩ ↦ ⟨n, hm x (f n) hn⟩⟩

/-- `omegaExt` preserves `RelSys.TukeyEquiv`. -/
theorem omegaExt_tukeyEquiv_omegaExt {R : RelSys X Y} {R' : RelSys X' Y'} (h : R.TukeyEquiv R') :
    R.omegaExt.TukeyEquiv R'.omegaExt :=
  ⟨omegaExt_tukeyLe_omegaExt h.1, omegaExt_tukeyLe_omegaExt h.2⟩

/-- Bridge from relational-system Tukey reducibility to preorder `PaperLib.Order.TukeyLe`. -/
theorem ofPreorder_tukeyLe_iff (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] :
    (ofPreorder P).TukeyLe (ofPreorder Q) ↔ PaperLib.Order.TukeyLe P Q := by
  rw [PaperLib.Order.tukeyLe_iff, PaperLib.Order.tukeyGe_iff_exists_isGaloisTukeyConnection]
  exact exists_congr fun ψMinus ↦ exists_congr fun ψPlus ↦
    isTukeyMorphism_ofPreorder_iff P Q ψMinus ψPlus

/-- Bridge from relational-system Tukey equivalence to preorder `PaperLib.Order.TukeyEquiv`. -/
theorem ofPreorder_tukeyEquiv_iff (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] :
    (ofPreorder P).TukeyEquiv (ofPreorder Q) ↔ PaperLib.Order.TukeyEquiv P Q := by
  rw [tukeyEquiv_iff, PaperLib.Order.tukeyEquiv_iff_tukeyGe,
    ← PaperLib.Order.tukeyLe_iff (P := Q) (Q := P),
    ← PaperLib.Order.tukeyLe_iff (P := P) (Q := Q),
    ofPreorder_tukeyLe_iff, ofPreorder_tukeyLe_iff, and_comm]

end TukeyMorphisms

section NontrivialWitnesses

private lemma subsingleton_of_card_lt_two {α : Type*} {S : Set α} (hlt : #S < 2) :
    S.Subsingleton := by
  rw [← Cardinal.mk_le_one_iff_set_subsingleton]
  exact Cardinal.lt_natCast_add_one_iff.mp (by rwa [← one_add_one_eq_two] at hlt)

/-- The bounding cardinal of `(ℕ, ≤)` as a relational system is `ℵ₀`. -/
theorem bfrak_ofPreorder_nat : (ofPreorder ℕ).bfrak = ℵ₀ := by
  apply le_antisymm
  · exact (bfrak_le_of_isUnbounded ((isUnbounded_ofPreorder_iff ℕ Set.univ).mpr fun ⟨u, hu⟩ ↦
      Nat.not_succ_le_self u (hu (Set.mem_univ (u + 1))))).trans_eq (by simp)
  · rw [le_bfrak_iff (ofPreorder ℕ) (fun y ↦ ⟨y + 1, Nat.not_succ_le_self y⟩)]
    intro F hF; rw [Cardinal.lift_id, Cardinal.aleph0_le_mk_set]; intro hfin
    exact hF hfin.bddAbove

/-- The dominating cardinal of `(ℕ, ≤)` as a relational system is `ℵ₀`. -/
theorem dfrak_ofPreorder_nat : (ofPreorder ℕ).dfrak = ℵ₀ := by rw [dfrak_ofPreorder, Order.cof_nat]

/-- The system `(ℕ, ℕ, ≠)` satisfies `dfrak = 2`, `bfrak = ℵ₀`, and `dfrak < bfrak`. -/
theorem dfrak_lt_bfrak_ne_nat :
    let R : RelSys ℕ ℕ := ofRel (· ≠ ·)
    R.dfrak = 2 ∧ R.bfrak = ℵ₀ ∧ R.dfrak < R.bfrak := by
  let R : RelSys ℕ ℕ := ofRel (· ≠ ·)
  have hdom : R.IsDominating ({0, 1} : Set ℕ) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact ⟨1, Set.mem_insert_of_mem 0 (Set.mem_singleton 1), Nat.zero_ne_one⟩
    · exact ⟨0, Set.mem_insert 0 {1}, hx⟩
  have hd_le : R.dfrak ≤ 2 := by
    refine (dfrak_le_of_isDominating hdom).trans ?_
    rw [Cardinal.lift_id]
    refine (Cardinal.mk_le_of_surjective (f := fun i : Fin 2 ↦ (⟨if i = 0 then 0 else 1,
      by match i with | 0 => simp | 1 => simp⟩ : ({0, 1} : Set ℕ))) ?_).trans_eq (by simp)
    rintro ⟨x, hx | hx⟩
    · exact ⟨0, by simp [hx]⟩
    · simp only [Set.mem_singleton_iff] at hx; exact ⟨1, by simp [hx]⟩
  have hd_ge : 2 ≤ R.dfrak := by
    rw [le_dfrak_iff R (fun x ↦ ⟨x + 1, Nat.ne_of_lt (Nat.lt_succ_self x)⟩)]
    intro D hD; by_contra! hlt
    have hsub := subsingleton_of_card_lt_two (by simpa using hlt)
    rcases D.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact (R.isDominating_empty_iff.mp hD).elim 0
    · rcases hD y with ⟨y', hy', hyy'⟩; exact hyy' (hsub hy' hy).symm
  have hd : R.dfrak = 2 := le_antisymm hd_le hd_ge
  have hb_le : R.bfrak ≤ ℵ₀ := by
    simpa using bfrak_le_of_isUnbounded ((R.isUnbounded_univ_iff).mpr fun y ↦ ⟨y, not_not.mpr rfl⟩)
  have hb_ge : ℵ₀ ≤ R.bfrak := by
    rw [le_bfrak_iff R (fun y ↦ ⟨y, not_not.mpr rfl⟩)]
    intro F hF; rw [Cardinal.lift_id, Cardinal.aleph0_le_mk_set]; intro hfin
    obtain ⟨m, hm⟩ := hfin.bddAbove
    exact hF ⟨m + 1, fun x hx ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (hm hx))⟩
  have hb : R.bfrak = ℵ₀ := le_antisymm hb_le hb_ge
  exact ⟨hd, hb, by rw [hd, hb]; exact Cardinal.natCast_lt_aleph0⟩

/-- Negative witness for `omegaExt` converse: on `R := ofRel (· ≠ ·)`, `R.omegaExt.dfrak = 1`
whereas `R.dfrak = 2`, so `¬ R.TukeyLe R.omegaExt`. -/
theorem not_tukeyLe_omegaExt_ne_nat :
    let R : RelSys ℕ ℕ := ofRel (· ≠ ·)
    R.omegaExt.dfrak = 1 ∧ ¬ R.TukeyLe R.omegaExt := by
  let R : RelSys ℕ ℕ := ofRel (· ≠ ·)
  have hdom : R.omegaExt.IsDominating ({fun n : ℕ ↦ n} : Set (ℕ → ℕ)) :=
    fun x ↦ ⟨fun n ↦ n, Set.mem_singleton _, x + 1, Nat.ne_of_lt (Nat.lt_succ_self x)⟩
  have hd_le : R.omegaExt.dfrak ≤ 1 := by
    simpa [Cardinal.mk_singleton] using dfrak_le_of_isDominating hdom
  have hd_ge : 1 ≤ R.omegaExt.dfrak := by
    rw [le_dfrak_iff R.omegaExt (fun x ↦ ⟨fun _ ↦ x + 1, 0, Nat.ne_of_lt (Nat.lt_succ_self x)⟩)]
    intro D hD; rw [Cardinal.lift_id, Cardinal.one_le_iff_ne_zero, Cardinal.mk_set_ne_zero_iff]
    rcases hD 0 with ⟨y, hy, _⟩; exact ⟨y, hy⟩
  have hd1 : R.omegaExt.dfrak = 1 := le_antisymm hd_le hd_ge
  refine ⟨hd1, fun hle ↦ ?_⟩
  have h2le1 : R.dfrak ≤ R.omegaExt.dfrak :=
    dfrak_le_of_tukeyLe hle (fun x ↦ ⟨fun _ ↦ x + 1, 0, Nat.ne_of_lt (Nat.lt_succ_self x)⟩)
  rw [dfrak_lt_bfrak_ne_nat.1, hd1] at h2le1
  simp at h2le1

/-- Positive and negative preorder Tukey witnesses on `Fin 2` and `ℕ`. -/
theorem ofPreorder_fin2_tukeyLe_and_not_nat :
    (ofPreorder (Fin 2)).TukeyLe (ofPreorder ℕ) ∧
      ¬ (ofPreorder ℕ).TukeyLe (ofPreorder (Fin 2)) := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun x _ _ ↦ Fin.le_last x⟩, fun h ↦ ?_⟩
  rw [ofPreorder_tukeyLe_iff] at h
  exact not_tukeyGe_of_orderTop_of_noTopOrder (Fin 2) ℕ h

/-- Positive and negative `IsTukeyMorphism` witnesses on `ℕ`. -/
theorem exists_isTukeyMorphism_and_not_nat :
    (ofPreorder ℕ).IsTukeyMorphism (ofPreorder ℕ) (· + 1) id ∧
      ¬ (ofPreorder ℕ).IsTukeyMorphism (ofPreorder ℕ) id (fun _ ↦ 0) :=
  ⟨fun _ _ h ↦ Nat.le_of_succ_le h,
    fun h ↦ Nat.not_succ_le_zero 0 (h 1 1 ((ofPreorder_rel ℕ 1 1).mpr le_rfl))⟩

/-- Sharpness witness for `bfrak_le_of_tukeyLe` and `dfrak_le_of_tukeyLe` on `Fin 2`. -/
theorem bfrak_dfrak_empty_guard_sharpness_fin2 :
    let R₀ : RelSys (Fin 2) (Fin 2) := ofPreorder (Fin 2)
    let R₁ : RelSys (Fin 2) (Fin 2) := ofRel (· = ·)
    let R₂ : RelSys (Fin 2) (Fin 2) := ofRel fun x y ↦ x = 0 ∧ y = 0
    (R₀.TukeyLe R₁ ∧ R₀.bfrak = 0 ∧ R₁.bfrak = 2) ∧
      (R₀.TukeyLe R₂ ∧ R₀.dfrak = 1 ∧ R₂.dfrak = 0) := by
  let R₀ : RelSys (Fin 2) (Fin 2) := ofPreorder (Fin 2)
  let R₁ : RelSys (Fin 2) (Fin 2) := ofRel (· = ·)
  let R₂ : RelSys (Fin 2) (Fin 2) := ofRel fun x y ↦ x = 0 ∧ y = 0
  have hne : ∀ y : Fin 2, ∃ x : Fin 2, ¬ R₁.rel x y := fun y ↦
    ⟨y + 1, by match y with | 0 => simp [R₁] | 1 => simp [R₁]⟩
  have hb0 : R₀.bfrak = 0 := (R₀.bfrak_eq_zero_iff).mpr (Or.inr ⟨1, fun x ↦ Fin.le_last x⟩)
  have hb1 : R₁.bfrak = 2 := by
    apply le_antisymm
    · exact (bfrak_le_of_isUnbounded ((R₁.isUnbounded_univ_iff).mpr hne)).trans_eq (by
        rw [Cardinal.lift_id, Cardinal.mk_univ]; simp)
    · rw [le_bfrak_iff R₁ hne]; intro F hF; by_contra! hlt
      have hsub := subsingleton_of_card_lt_two (by simpa using hlt)
      rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · exact (R₁.isUnbounded_empty_iff.mp hF).elim 0
      · exact hF ⟨y, fun x hx ↦ hsub hx hy⟩
  have hd0 : R₀.dfrak = 1 := by rw [dfrak_ofPreorder, Order.cof_eq_one]
  have hd2 : R₂.dfrak = 0 := (R₂.dfrak_eq_zero_iff).mpr (Or.inr ⟨1, fun _ ⟨hx, _⟩ ↦ by cases hx⟩)
  exact ⟨⟨⟨id, fun _ ↦ 1, fun x _ _ ↦ Fin.le_last x⟩, hb0, hb1⟩,
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun x _ _ ↦ Fin.le_last x⟩, hd0, hd2⟩⟩

end NontrivialWitnesses

end RelSys

end PaperLib.Order
