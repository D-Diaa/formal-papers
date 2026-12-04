module

public import PaperLib.ModelTheory.MultiSorted.Basic

/-!
# Multi-Sorted Sort-Supported (`S₀`-Flat) Terms, Formulas, and Sort Restriction

This module develops sort-supported (`S₀`-flat) multi-sorted terms and bounded formulas, active sort
supports of languages and sublanguages, closure under Boolean connectives and `S₀`-quantifiers,
preservation and reflection along language homomorphisms and variable relabelings, and evaluation
invariance under sort-wise equivalences on `S₀` and sort restriction outside `S₀`.

## Main declarations

- `FirstOrder.MSLanguage.sortSupport`, `FirstOrder.MSLanguage.Sublanguage.sortSupport`,
  `FirstOrder.MSLanguage.IsSupportedOn`: active sort support of languages and sublanguages, and
  languages supported on `S₀ : Set S`.
- `FirstOrder.MSLanguage.MSTerm.HasSortSupport`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsFlatFormula`,
  `FirstOrder.MSLanguage.MSBoundedFormula.HasQuantifierSortsIn`: sort-supported terms, `S₀`-flat
  bounded formulas, and quantifier-sort support predicates.
- `FirstOrder.MSLanguage.LHom.hasSortSupport_onTerm_iff`,
  `FirstOrder.MSLanguage.LHom.isFlatFormula_onBoundedFormula_iff`,
  `FirstOrder.MSLanguage.LEquiv.isFlatFormula_onBoundedFormula_iff`: preservation and reflection of
  sort support and `S₀`-flatness along language morphisms and equivalences.
- `FirstOrder.MSLanguage.MSBoundedFormula.IsFlatFormula.realize_restrictSorts`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsFlatFormula.exists_empty_outside_realize_iff`:
  sort-restriction invariance of `S₀`-flat bounded formulas and sentences.
-/

@[expose] public section

section SortSupportAndFlatFormulas

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v u' v' w w₁ w₂ z₁ z₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- The active sort support of a multi-sorted language `L`: the set of sorts `s : S` occurring as
an input or output sort of a function symbol or as an argument sort of a relation symbol in `L`. -/
def sortSupport (L : MSLanguage.{u, v, w} S) : Set S :=
  { s : S | (∃ (n : ℕ) (σ : Fin n → S) (t : S), Nonempty (L.Functions n σ t) ∧
      (s = t ∨ ∃ i : Fin n, σ i = s)) ∨
    (∃ (n : ℕ) (σ : Fin n → S), Nonempty (L.Relations n σ) ∧ ∃ i : Fin n, σ i = s) }

/-- Definitional unfolding of `sortSupport`. -/
lemma sortSupport_def (L : MSLanguage.{u, v, w} S) :
    L.sortSupport =
      { s : S | (∃ (n : ℕ) (σ : Fin n → S) (t : S), Nonempty (L.Functions n σ t) ∧
          (s = t ∨ ∃ i : Fin n, σ i = s)) ∨
        (∃ (n : ℕ) (σ : Fin n → S), Nonempty (L.Relations n σ) ∧ ∃ i : Fin n, σ i = s) } := rfl

/-- Membership characterization for the active sort support `L.sortSupport`. -/
@[grind =] lemma mem_sortSupport_iff {L : MSLanguage.{u, v, w} S} {s : S} :
    s ∈ L.sortSupport ↔
      (∃ (n : ℕ) (σ : Fin n → S) (t : S), Nonempty (L.Functions n σ t) ∧
        (s = t ∨ ∃ i : Fin n, σ i = s)) ∨
      (∃ (n : ℕ) (σ : Fin n → S), Nonempty (L.Relations n σ) ∧ ∃ i : Fin n, σ i = s) := Iff.rfl

/-- The empty multi-sorted language has empty active sort support. -/
@[simp, grind =] lemma sortSupport_empty :
    (MSLanguage.empty.{u, v, w} S).sortSupport = ∅ := by
  ext s
  simp only [mem_sortSupport_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, _, _, ⟨f⟩, _⟩ | ⟨_, _, ⟨r⟩, _⟩)
  · exact f.elim
  · exact r.elim

/-- A multi-sorted language `L` is supported on `S₀ : Set S` (`L.IsSupportedOn S₀`) if every
function symbol and relation symbol of `L` only involves sorts in `S₀`. -/
def IsSupportedOn (L : MSLanguage.{u, v, w} S) (S₀ : Set S) : Prop :=
  (∀ (n : ℕ) (σ : Fin n → S) (t : S), Nonempty (L.Functions n σ t) →
    t ∈ S₀ ∧ ∀ i : Fin n, σ i ∈ S₀) ∧
  (∀ (n : ℕ) (σ : Fin n → S), Nonempty (L.Relations n σ) → ∀ i : Fin n, σ i ∈ S₀)

/-- Definitional unfolding of `IsSupportedOn`. -/
lemma isSupportedOn_def (L : MSLanguage.{u, v, w} S) (S₀ : Set S) :
    L.IsSupportedOn S₀ =
      ((∀ (n : ℕ) (σ : Fin n → S) (t : S), Nonempty (L.Functions n σ t) →
        t ∈ S₀ ∧ ∀ i : Fin n, σ i ∈ S₀) ∧
      (∀ (n : ℕ) (σ : Fin n → S), Nonempty (L.Relations n σ) → ∀ i : Fin n, σ i ∈ S₀)) := rfl

/-- Characterization of `IsSupportedOn` via sort containment for all symbols of `L`. -/
@[grind =] lemma isSupportedOn_iff {L : MSLanguage.{u, v, w} S} {S₀ : Set S} :
    L.IsSupportedOn S₀ ↔
      (∀ (n : ℕ) (σ : Fin n → S) (t : S), Nonempty (L.Functions n σ t) →
        t ∈ S₀ ∧ ∀ i : Fin n, σ i ∈ S₀) ∧
      (∀ (n : ℕ) (σ : Fin n → S), Nonempty (L.Relations n σ) → ∀ i : Fin n, σ i ∈ S₀) := Iff.rfl

/-- A multi-sorted language `L` is supported on `S₀` if and only if its active sort support
`L.sortSupport` is contained in `S₀`. -/
theorem isSupportedOn_iff_sortSupport_subset {L : MSLanguage.{u, v, w} S} {S₀ : Set S} :
    L.IsSupportedOn S₀ ↔ L.sortSupport ⊆ S₀ := by
  refine ⟨fun ⟨hf, hr⟩ s hs ↦ ?_, fun h ↦ ⟨fun n σ t hne ↦ ?_, fun n σ hne i ↦ ?_⟩⟩
  · rcases hs with ⟨n, σ, t, hne, rfl | ⟨i, rfl⟩⟩ | ⟨n, σ, hne, i, rfl⟩
    · exact (hf n σ s hne).1
    · exact (hf n σ t hne).2 i
    · exact hr n σ hne i
  · exact ⟨h (Or.inl ⟨n, σ, t, hne, Or.inl rfl⟩),
      fun i ↦ h (Or.inl ⟨n, σ, t, hne, Or.inr ⟨i, rfl⟩⟩)⟩
  · exact h (Or.inr ⟨n, σ, hne, i, rfl⟩)

/-- Every multi-sorted language `L` is supported on its own active sort support `L.sortSupport`. -/
lemma isSupportedOn_sortSupport (L : MSLanguage.{u, v, w} S) :
    L.IsSupportedOn L.sortSupport :=
  isSupportedOn_iff_sortSupport_subset.mpr Set.Subset.rfl

/-- `IsSupportedOn` is monotone with respect to enlarging the sort subset `S₀`. -/
lemma IsSupportedOn.mono {L : MSLanguage.{u, v, w} S} {S₀ S₁ : Set S}
    (hL : L.IsSupportedOn S₀) (hS : S₀ ⊆ S₁) : L.IsSupportedOn S₁ :=
  isSupportedOn_iff_sortSupport_subset.mpr ((isSupportedOn_iff_sortSupport_subset.mp hL).trans hS)

/-- Every multi-sorted language `L` is supported on `Set.univ`. -/
lemma isSupportedOn_univ (L : MSLanguage.{u, v, w} S) : L.IsSupportedOn Set.univ :=
  ⟨fun _ _ _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ _ _ _ ↦ trivial⟩

/-- The empty multi-sorted language is supported on every sort subset `S₀`. -/
lemma isSupportedOn_empty_lang (S₀ : Set S) :
    (MSLanguage.empty.{u, v, w} S).IsSupportedOn S₀ :=
  ⟨fun _ _ _ ⟨f⟩ ↦ f.elim, fun _ _ ⟨r⟩ ↦ r.elim⟩

/-- The active sort support of a sublanguage `L₀ : L.Sublanguage`, defined as the sort support of
`L₀.toLanguage`. -/
def Sublanguage.sortSupport {L : MSLanguage.{u, v, w} S} (L₀ : L.Sublanguage) : Set S :=
  L₀.toLanguage.sortSupport

/-- Definitional unfolding of `Sublanguage.sortSupport`. -/
lemma Sublanguage.sortSupport_def {L : MSLanguage.{u, v, w} S} (L₀ : L.Sublanguage) :
    L₀.sortSupport = L₀.toLanguage.sortSupport := rfl

/-- Membership characterization for `Sublanguage.sortSupport`. -/
@[simp, grind =] lemma Sublanguage.mem_sortSupport_iff {L : MSLanguage.{u, v, w} S}
    {L₀ : L.Sublanguage} {s : S} :
    s ∈ L₀.sortSupport ↔ s ∈ L₀.toLanguage.sortSupport := Iff.rfl

/-- `Sublanguage.sortSupport` is monotone with respect to sublanguage inclusion. -/
lemma Sublanguage.sortSupport_mono {L : MSLanguage.{u, v, w} S} {L₁ L₂ : L.Sublanguage}
    (h : L₁ ≤ L₂) : L₁.sortSupport ⊆ L₂.sortSupport := by
  intro s hs
  rcases hs with ⟨n, σ, t, ⟨f⟩, hst⟩ | ⟨n, σ, ⟨r⟩, i, hi⟩
  · exact Or.inl ⟨n, σ, t, ⟨(Sublanguage.inclusion h).onFunction f⟩, hst⟩
  · exact Or.inr ⟨n, σ, ⟨(Sublanguage.inclusion h).onRelation r⟩, i, hi⟩

/-- The active sort support of `L₁ ⊓ L₂` is contained in `L₁.sortSupport ∩ L₂.sortSupport`. -/
lemma Sublanguage.sortSupport_inf_subset {L : MSLanguage.{u, v, w} S} (L₁ L₂ : L.Sublanguage) :
    (L₁ ⊓ L₂).sortSupport ⊆ L₁.sortSupport ∩ L₂.sortSupport :=
  Set.subset_inter (sortSupport_mono inf_le_left) (sortSupport_mono inf_le_right)

/-- Positive witness for `IsSupportedOn`: a language with a constant symbol on sort `0` over
`ULift ℕ` is supported on the proper sort subset `{0}`. -/
theorem exists_isSupportedOn :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (s : S) (_ : Nonempty (L.Functions 0 Fin.elim0 s))
      (S₀ : Set S) (_ : S₀ ≠ Set.univ), L.IsSupportedOn S₀ := by
  let S_t := ULift.{w} ℕ
  let L_t : MSLanguage.{u, v, w} S_t :=
    ⟨fun n _ s ↦ ULift.{u} (PLift (n = 0 ∧ s = ULift.up 0)), fun _ _ ↦ PEmpty⟩
  refine ⟨S_t, nontrivial_ulift_nat, L_t, ULift.up 0, ⟨⟨PLift.up ⟨rfl, rfl⟩⟩⟩,
    {ULift.up 0}, ?_, ?_⟩
  · intro h
    have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set S_t) := h ▸ Set.mem_univ _
    exact Nat.one_ne_zero (ULift.up.inj h1)
  · refine ⟨fun m _ r ⟨⟨h⟩⟩ ↦ ?_, fun _ _ ⟨e⟩ ↦ e.elim⟩
    rcases h.down with ⟨rfl, rfl⟩
    exact ⟨Set.mem_singleton _, fun i ↦ i.elim0⟩

/-- Negative witness for `IsSupportedOn`: `unaryFuncLang` on `ULift ℕ` is not supported on `∅`. -/
theorem exists_not_isSupportedOn :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S),
      ¬ L.IsSupportedOn S₀ := by
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, unaryFuncLang _, ∅, fun h ↦ ?_⟩
  exact (h.1 1 ![ULift.up 0] (ULift.up 1) ⟨⟨PLift.up rfl⟩⟩).1

/-- Sort-support predicate on a multi-sorted term `t : L.MSTerm β s`: the output sort `s` and every
variable or function-argument sort occurring in `t` belong to `S₀`. -/
inductive MSTerm.HasSortSupport {L : MSLanguage.{u, v, w} S} {β : S → Type z₁} (S₀ : Set S) :
    ∀ {s : S}, L.MSTerm β s → Prop
  /-- A variable of sort `s ∈ S₀` has sort support in `S₀`. -/
  | var {s : S} (hs : s ∈ S₀) (x : β s) : HasSortSupport S₀ (.var x)
  /-- A function term whose output sort lies in `S₀` and whose arguments have sort support in `S₀`
  has sort support in `S₀`. -/
  | func {n : ℕ} {σ : Fin n → S} {s : S} (hs : s ∈ S₀) (f : L.Functions n σ s)
      {ts : ∀ i, L.MSTerm β (σ i)} (hts : ∀ i, HasSortSupport S₀ (ts i)) :
      HasSortSupport S₀ (.func f ts)

/-- If a term `t` of sort `s` has sort support in `S₀`, then its output sort `s` lies in `S₀`. -/
lemma MSTerm.HasSortSupport.out_mem {L : MSLanguage.{u, v, w} S} {β : S → Type z₁}
    {S₀ : Set S} {s : S} {t : L.MSTerm β s} (ht : t.HasSortSupport S₀) : s ∈ S₀ := by
  cases ht with
  | var hs => exact hs
  | func hs => exact hs

/-- `MSTerm.HasSortSupport` is monotone with respect to enlarging the sort subset `S₀`. -/
lemma MSTerm.HasSortSupport.mono {L : MSLanguage.{u, v, w} S} {β : S → Type z₁}
    {S₀ S₁ : Set S} (hS : S₀ ⊆ S₁) {s : S} {t : L.MSTerm β s}
    (ht : t.HasSortSupport S₀) : t.HasSortSupport S₁ := by
  induction ht with
  | var hs x => exact .var (hS hs) x
  | func hs f _ ih => exact .func (hS hs) f ih

/-- Every term over a language supported on `S₀` with variables only in `S₀` has sort support in
`S₀`. -/
lemma MSTerm.hasSortSupport_of_isSupportedOn {L : MSLanguage.{u, v, w} S} {β : S → Type z₁}
    {S₀ : Set S} (hL : L.IsSupportedOn S₀) (hβ : ∀ s, Nonempty (β s) → s ∈ S₀) :
    ∀ {s : S} (t : L.MSTerm β s), t.HasSortSupport S₀
  | s, .var x => .var (hβ s ⟨x⟩) x
  | s, .func f ts => .func (hL.1 _ _ s ⟨f⟩).1 f fun i ↦ hasSortSupport_of_isSupportedOn hL hβ (ts i)

/-- A variable term `.var x` of sort `s` has sort support in `S₀` if and only if `s ∈ S₀`. -/
@[simp, grind =] lemma MSTerm.hasSortSupport_var_iff {L : MSLanguage.{u, v, w} S}
    {β : S → Type z₁} {S₀ : Set S} {s : S} {x : β s} :
    (MSTerm.var x : L.MSTerm β s).HasSortSupport S₀ ↔ s ∈ S₀ :=
  ⟨fun h ↦ h.out_mem, fun hs ↦ .var hs x⟩

/-- A function term `.func f ts` of sort `s` has sort support in `S₀` if and only if `s ∈ S₀` and
every argument term `ts i` has sort support in `S₀`. -/
@[simp, grind =] lemma MSTerm.hasSortSupport_func_iff {L : MSLanguage.{u, v, w} S}
    {β : S → Type z₁} {S₀ : Set S} {n : ℕ} {σ : Fin n → S} {s : S}
    {f : L.Functions n σ s} {ts : ∀ i, L.MSTerm β (σ i)} :
    (MSTerm.func f ts).HasSortSupport S₀ ↔ s ∈ S₀ ∧ ∀ i, (ts i).HasSortSupport S₀ :=
  ⟨fun h ↦ by cases h with | func hs _ hts => exact ⟨hs, hts⟩,
    fun ⟨hs, hts⟩ ↦ .func hs f hts⟩

/-- Positive witness for `MSTerm.HasSortSupport` over nontrivial sort and variable types and a
proper sort support. -/
theorem MSTerm.exists_hasSortSupport :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (β : S → Type z₁) (_ : ∀ s, Nontrivial (β s))
      (S₀ : Set S) (_ : S₀ ≠ Set.univ) (s : S) (t : L.MSTerm β s),
      t.HasSortSupport S₀ := by
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, unaryFuncLang _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, {ULift.up 0}, ?_, ULift.up 0, .var (ULift.up 0),
    .var (Set.mem_singleton _) _⟩
  intro h
  have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set (ULift.{w} ℕ)) := h ▸ Set.mem_univ _
  exact Nat.one_ne_zero (ULift.up.inj h1)

/-- Negative witness for `MSTerm.HasSortSupport` over nontrivial sort and variable types. -/
theorem MSTerm.exists_not_hasSortSupport :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (β : S → Type z₁) (_ : ∀ s, Nontrivial (β s))
      (S₀ : Set S) (s : S) (t : L.MSTerm β s),
      ¬ t.HasSortSupport S₀ :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, unaryFuncLang _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, {ULift.up 0}, ULift.up 1, .var (ULift.up 0),
    fun h ↦ Nat.one_ne_zero (ULift.up.inj h.out_mem)⟩

/-- A bounded formula `φ : L.MSBoundedFormula α Γ` is *`S₀`-flat* (sort-supported on `S₀`,
`φ.IsFlatFormula S₀`) if every atomic equality, atomic relation argument, and quantified bound
variable occurring in `φ` exclusively involves sorts in `S₀`. -/
inductive MSBoundedFormula.IsFlatFormula {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    (S₀ : Set S) : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- Logical falsehood `⊥` is `S₀`-flat. -/
  | falsum {Γ : List S} : IsFlatFormula S₀ (.falsum : L.MSBoundedFormula α Γ)
  /-- Equality of two `S₀`-supported terms on a sort `s ∈ S₀` is `S₀`-flat. -/
  | equal {Γ : List S} {s : S} {t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s}
      (ht₁ : t₁.HasSortSupport S₀) (ht₂ : t₂.HasSortSupport S₀) :
      IsFlatFormula S₀ (.equal t₁ t₂)
  /-- A relation atom whose argument terms all have sort support in `S₀` is `S₀`-flat. -/
  | rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      {ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)}
      (hts : ∀ i, (ts i).HasSortSupport S₀) :
      IsFlatFormula S₀ (.rel R ts)
  /-- Implication preserves `IsFlatFormula S₀`. -/
  | imp {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : IsFlatFormula S₀ φ₁) (h₂ : IsFlatFormula S₀ φ₂) :
      IsFlatFormula S₀ (.imp φ₁ φ₂)
  /-- Universal quantification over a sort `s ∈ S₀` preserves `IsFlatFormula S₀`. -/
  | all {Γ : List S} {s : S} (hs : s ∈ S₀) {φ : L.MSBoundedFormula α (s :: Γ)}
      (hφ : IsFlatFormula S₀ φ) :
      IsFlatFormula S₀ (.all s φ)

namespace MSBoundedFormula

variable {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {β : S → Type z₂}

/-- `falsum` is always `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_falsum_iff {S₀ : Set S} {Γ : List S} :
    (falsum : L.MSBoundedFormula α Γ).IsFlatFormula S₀ ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ .falsum⟩

/-- `⊥` is always `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_bot_iff {S₀ : Set S} {Γ : List S} :
    (⊥ : L.MSBoundedFormula α Γ).IsFlatFormula S₀ ↔ True :=
  isFlatFormula_falsum_iff

/-- An equality atom `equal t₁ t₂` is `S₀`-flat iff both `t₁` and `t₂` have sort support in `S₀`. -/
@[simp, grind =] lemma isFlatFormula_equal_iff {S₀ : Set S} {Γ : List S} {s : S}
    {t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s} :
    (equal t₁ t₂).IsFlatFormula S₀ ↔ t₁.HasSortSupport S₀ ∧ t₂.HasSortSupport S₀ :=
  ⟨fun h ↦ by cases h with | equal h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .equal h₁ h₂⟩

/-- A relation atom `rel R ts` is `S₀`-flat iff every argument term `ts i` has sort support in
`S₀`. -/
@[simp, grind =] lemma isFlatFormula_rel_iff {S₀ : Set S} {Γ : List S} {n : ℕ} {σ : Fin n → S}
    {R : L.Relations n σ} {ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)} :
    (rel R ts).IsFlatFormula S₀ ↔ ∀ i, (ts i).HasSortSupport S₀ :=
  ⟨fun h ↦ by cases h with | rel _ hts => exact hts, fun hts ↦ .rel R hts⟩

/-- An implication `φ₁.imp φ₂` is `S₀`-flat iff both `φ₁` and `φ₂` are `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_imp_iff {S₀ : Set S} {Γ : List S}
    {φ₁ φ₂ : L.MSBoundedFormula α Γ} :
    (φ₁.imp φ₂).IsFlatFormula S₀ ↔ φ₁.IsFlatFormula S₀ ∧ φ₂.IsFlatFormula S₀ :=
  ⟨fun h ↦ by cases h with | imp h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .imp h₁ h₂⟩

/-- A universal formula `φ.all s` is `S₀`-flat iff `s ∈ S₀` and `φ` is `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_all_iff {S₀ : Set S} {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.all s).IsFlatFormula S₀ ↔ s ∈ S₀ ∧ φ.IsFlatFormula S₀ :=
  ⟨fun h ↦ by cases h with | all hs hφ => exact ⟨hs, hφ⟩, fun ⟨hs, hφ⟩ ↦ .all hs hφ⟩

/-- Negation preserves `IsFlatFormula S₀`. -/
theorem IsFlatFormula.not {S₀ : Set S} {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (hφ : φ.IsFlatFormula S₀) : (∼φ).IsFlatFormula S₀ :=
  .imp hφ .falsum

/-- A negated formula `∼φ` is `S₀`-flat iff `φ` is `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_not_iff {S₀ : Set S} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} :
    (∼φ).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ :=
  ⟨fun h ↦ by cases h with | imp h₁ _ => exact h₁, IsFlatFormula.not⟩

/-- Logical truth `⊤` is `S₀`-flat for every `S₀`. -/
theorem isFlatFormula_top (S₀ : Set S) {Γ : List S} :
    (⊤ : L.MSBoundedFormula α Γ).IsFlatFormula S₀ :=
  IsFlatFormula.falsum.not

/-- `⊤` is always `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_top_iff {S₀ : Set S} {Γ : List S} :
    (⊤ : L.MSBoundedFormula α Γ).IsFlatFormula S₀ ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ isFlatFormula_top S₀⟩

/-- Conjunction preserves `IsFlatFormula S₀`. -/
theorem IsFlatFormula.inf {S₀ : Set S} {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h₁ : φ₁.IsFlatFormula S₀) (h₂ : φ₂.IsFlatFormula S₀) : (φ₁ ⊓ φ₂).IsFlatFormula S₀ :=
  (h₁.imp h₂.not).not

/-- Disjunction preserves `IsFlatFormula S₀`. -/
theorem IsFlatFormula.sup {S₀ : Set S} {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h₁ : φ₁.IsFlatFormula S₀) (h₂ : φ₂.IsFlatFormula S₀) : (φ₁ ⊔ φ₂).IsFlatFormula S₀ :=
  h₁.not.imp h₂

/-- Bi-implication preserves `IsFlatFormula S₀`. -/
theorem IsFlatFormula.iff {S₀ : Set S} {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h₁ : φ₁.IsFlatFormula S₀) (h₂ : φ₂.IsFlatFormula S₀) : (φ₁ ⇔ φ₂).IsFlatFormula S₀ :=
  (h₁.imp h₂).inf (h₂.imp h₁)

/-- Existential quantification over a sort `s ∈ S₀` preserves `IsFlatFormula S₀`. -/
theorem IsFlatFormula.ex {S₀ : Set S} {Γ : List S} {s : S} (hs : s ∈ S₀)
    {φ : L.MSBoundedFormula α (s :: Γ)} (hφ : φ.IsFlatFormula S₀) :
    (φ.ex s).IsFlatFormula S₀ :=
  (hφ.not.all hs).not

/-- An existential formula `φ.ex s` is `S₀`-flat iff `s ∈ S₀` and `φ` is `S₀`-flat. -/
@[simp, grind =] lemma isFlatFormula_ex_iff {S₀ : Set S} {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.ex s).IsFlatFormula S₀ ↔ s ∈ S₀ ∧ φ.IsFlatFormula S₀ :=
  ⟨fun h ↦ by
    cases h with
    | imp hall _ =>
      cases hall with
      | all hs hnot => exact ⟨hs, isFlatFormula_not_iff.mp hnot⟩,
   fun ⟨hs, hφ⟩ ↦ hφ.ex hs⟩

/-- Finite list conjunctions preserve `IsFlatFormula S₀`. -/
theorem IsFlatFormula.listInf {S₀ : Set S} {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ φ ∈ l, φ.IsFlatFormula S₀) : (listInf l).IsFlatFormula S₀ := by
  induction l with
  | nil => exact isFlatFormula_top S₀
  | cons φ l ih => exact (hl φ (.head _)).inf (ih fun ψ hψ ↦ hl ψ (.tail _ hψ))

/-- Finite list disjunctions preserve `IsFlatFormula S₀`. -/
theorem IsFlatFormula.listSup {S₀ : Set S} {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ φ ∈ l, φ.IsFlatFormula S₀) : (listSup l).IsFlatFormula S₀ := by
  induction l with
  | nil => exact .falsum
  | cons φ l ih => exact (hl φ (.head _)).sup (ih fun ψ hψ ↦ hl ψ (.tail _ hψ))

/-- `IsFlatFormula` is monotone with respect to enlarging the sort subset `S₀`. -/
lemma IsFlatFormula.mono {S₀ S₁ : Set S} (hS : S₀ ⊆ S₁) {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsFlatFormula S₀) : φ.IsFlatFormula S₁ := by
  induction hφ with
  | falsum => exact .falsum
  | equal ht₁ ht₂ => exact .equal (ht₁.mono hS) (ht₂.mono hS)
  | rel R hts => exact .rel R fun i ↦ (hts i).mono hS
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | all hs _ ih => exact .all (hS hs) ih

/-- Every bounded formula `φ : L.MSBoundedFormula α Γ` is `Set.univ`-flat. -/
theorem isFlatFormula_univ {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    φ.IsFlatFormula Set.univ := by
  have hsupp : ∀ {Δ : List S} {s : S} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s),
      t.HasSortSupport Set.univ := fun t ↦
    MSTerm.hasSortSupport_of_isSupportedOn (isSupportedOn_univ L) (fun _ _ ↦ trivial) t
  induction φ with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact .equal (hsupp t₁) (hsupp t₂)
  | rel R ts => exact .rel R fun i ↦ hsupp (ts i)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | all _ _ ih => exact .all (Set.mem_univ _) ih

/-- Predicate asserting that every universally quantified bound-variable sort inside a bounded
formula `φ` belongs to `S₀`. -/
def HasQuantifierSortsIn (S₀ : Set S) : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ₁ φ₂ => HasQuantifierSortsIn S₀ φ₁ ∧ HasQuantifierSortsIn S₀ φ₂
  | _, .all s φ => s ∈ S₀ ∧ HasQuantifierSortsIn S₀ φ

/-- `falsum` trivially satisfies `HasQuantifierSortsIn S₀`. -/
@[simp, grind =] lemma hasQuantifierSortsIn_falsum {S₀ : Set S} {Γ : List S} :
    (falsum : L.MSBoundedFormula α Γ).HasQuantifierSortsIn S₀ ↔ True := Iff.rfl

/-- `⊥` trivially satisfies `HasQuantifierSortsIn S₀`. -/
@[simp, grind =] lemma hasQuantifierSortsIn_bot {S₀ : Set S} {Γ : List S} :
    (⊥ : L.MSBoundedFormula α Γ).HasQuantifierSortsIn S₀ ↔ True := Iff.rfl

/-- Equality atoms trivially satisfy `HasQuantifierSortsIn S₀`. -/
@[simp, grind =] lemma hasQuantifierSortsIn_equal {S₀ : Set S} {Γ : List S} {s : S}
    {t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s} :
    (equal t₁ t₂).HasQuantifierSortsIn S₀ ↔ True := Iff.rfl

/-- Relation atoms trivially satisfy `HasQuantifierSortsIn S₀`. -/
@[simp, grind =] lemma hasQuantifierSortsIn_rel {S₀ : Set S} {Γ : List S} {n : ℕ} {σ : Fin n → S}
    {R : L.Relations n σ} {ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)} :
    (rel R ts).HasQuantifierSortsIn S₀ ↔ True := Iff.rfl

/-- An implication satisfies `HasQuantifierSortsIn S₀` iff both sides do. -/
@[simp, grind =] lemma hasQuantifierSortsIn_imp {S₀ : Set S} {Γ : List S}
    {φ₁ φ₂ : L.MSBoundedFormula α Γ} :
    (φ₁.imp φ₂).HasQuantifierSortsIn S₀ ↔
      φ₁.HasQuantifierSortsIn S₀ ∧ φ₂.HasQuantifierSortsIn S₀ := Iff.rfl

/-- A universal formula `φ.all s` satisfies `HasQuantifierSortsIn S₀` iff `s ∈ S₀` and `φ` does. -/
@[simp, grind =] lemma hasQuantifierSortsIn_all {S₀ : Set S} {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.all s).HasQuantifierSortsIn S₀ ↔ s ∈ S₀ ∧ φ.HasQuantifierSortsIn S₀ := Iff.rfl

/-- Every `S₀`-flat bounded formula has all its quantified sorts in `S₀`. -/
lemma IsFlatFormula.hasQuantifierSortsIn {S₀ : Set S} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsFlatFormula S₀) : φ.HasQuantifierSortsIn S₀ := by
  induction hφ with
  | falsum | equal _ _ | rel _ _ => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | all hs _ ih => exact ⟨hs, ih⟩

/-- `HasQuantifierSortsIn` is monotone with respect to enlarging the sort subset `S₀`. -/
lemma HasQuantifierSortsIn.mono {S₀ S₁ : Set S} (hS : S₀ ⊆ S₁) {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hq : φ.HasQuantifierSortsIn S₀) :
    φ.HasQuantifierSortsIn S₁ := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | all _ _ ih => exact ⟨hS hq.1, ih hq.2⟩

/-- If `L` is supported on `S₀` and all free, bound, and quantified sorts of `φ` lie in `S₀`,
then `φ` is `S₀`-flat. -/
theorem isFlatFormula_of_isSupportedOn {S₀ : Set S} (hL : L.IsSupportedOn S₀)
    (hα : ∀ s, Nonempty (α s) → s ∈ S₀) {Γ : List S} (hΓ : ∀ s, BVar Γ s → s ∈ S₀)
    {φ : L.MSBoundedFormula α Γ} (hq : φ.HasQuantifierSortsIn S₀) :
    φ.IsFlatFormula S₀ := by
  induction φ with
  | falsum => exact .falsum
  | @equal Δ _ t₁ t₂ =>
    have hsum : ∀ s, Nonempty (α s ⊕ BVar Δ s) → s ∈ S₀ := by
      rintro s ⟨a | u⟩
      · exact hα s ⟨a⟩
      · exact hΓ s u
    exact .equal (MSTerm.hasSortSupport_of_isSupportedOn hL hsum t₁)
      (MSTerm.hasSortSupport_of_isSupportedOn hL hsum t₂)
  | @rel Δ _ _ R ts =>
    have hsum : ∀ s, Nonempty (α s ⊕ BVar Δ s) → s ∈ S₀ := by
      rintro s ⟨a | u⟩
      · exact hα s ⟨a⟩
      · exact hΓ s u
    exact .rel R fun i ↦ MSTerm.hasSortSupport_of_isSupportedOn hL hsum (ts i)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ hΓ hq.1) (ih₂ hΓ hq.2)
  | @all Δ s₀ _ ih =>
    refine .all hq.1 (ih (fun s u ↦ ?_) hq.2)
    cases u with
    | zero => exact hq.1
    | succ w => exact hΓ s w

end MSBoundedFormula

/-- Positive witness for `MSBoundedFormula.HasQuantifierSortsIn` over a nontrivial sort type. -/
theorem exists_hasQuantifierSortsIn :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
      (_ : S₀ ≠ Set.univ) (φ : L.MSSentence), φ.HasQuantifierSortsIn S₀ := by
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, {ULift.up 0}, ?_,
    MSBoundedFormula.all (ULift.up 0) .falsum, Set.mem_singleton _, trivial⟩
  intro h
  have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set (ULift.{w} ℕ)) := h ▸ Set.mem_univ _
  exact Nat.one_ne_zero (ULift.up.inj h1)

/-- Negative witness for `MSBoundedFormula.HasQuantifierSortsIn` over a nontrivial sort type. -/
theorem exists_not_hasQuantifierSortsIn :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
      (φ : L.MSSentence), ¬ φ.HasQuantifierSortsIn S₀ :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, {ULift.up 0},
    MSBoundedFormula.all (ULift.up 1) .falsum,
    fun h ↦ Nat.one_ne_zero (ULift.up.inj h.1)⟩

/-- Positive witness for `MSBoundedFormula.IsFlatFormula` on a nontrivial sort type and proper
sort support. -/
theorem exists_isFlatFormula :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
      (_ : S₀ ≠ Set.univ) (φ : L.MSSentence), φ.IsFlatFormula S₀ := by
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, {ULift.up 0}, ?_,
    MSBoundedFormula.all (ULift.up 0) (.equal (.var (Sum.inr BVar.zero))
      (.var (Sum.inr BVar.zero))), ?_⟩
  · intro h
    have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set (ULift.{w} ℕ)) := h ▸ Set.mem_univ _
    exact Nat.one_ne_zero (ULift.up.inj h1)
  · exact .all (Set.mem_singleton _) (.equal (.var (Set.mem_singleton _) _)
      (.var (Set.mem_singleton _) _))

/-- Negative witness for `MSBoundedFormula.IsFlatFormula` on a nontrivial sort type. -/
theorem exists_not_isFlatFormula :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
      (φ : L.MSSentence), ¬ φ.IsFlatFormula S₀ := by
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, {ULift.up 0},
    MSBoundedFormula.all (ULift.up 1) (.equal (.var (Sum.inr BVar.zero))
      (.var (Sum.inr BVar.zero))), fun h ↦ ?_⟩
  cases h with
  | all hs _ => exact Nat.one_ne_zero (ULift.up.inj hs)

end FirstOrder.MSLanguage

end SortSupportAndFlatFormulas

section FlatReductAndSortRestriction

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v u' v' w w₁ w₂ z₁ z₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Translating a term along `ϕ : L →ᴸ L'` preserves and reflects `MSTerm.HasSortSupport S₀`. -/
@[simp, grind =] theorem LHom.hasSortSupport_onTerm_iff {L : MSLanguage.{u, v, w} S}
    {L' : MSLanguage.{u', v', w} S} (ϕ : L →ᴸ L') {β : S → Type z₁} {S₀ : Set S}
    {s : S} (t : L.MSTerm β s) :
    (ϕ.onTerm t).HasSortSupport S₀ ↔ t.HasSortSupport S₀ := by
  induction t with
  | var x =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | var hs => exact .var hs x
    · cases h with | var hs => exact .var hs x
  | func f ts ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | func hs _ hts => exact .func hs f fun i ↦ (ih i).mp (hts i)
    · cases h with | func hs _ hts => exact .func hs (ϕ.onFunction f) fun i ↦ (ih i).mpr (hts i)

/-- Translating a term along `e : L ≃ᴸ L'` preserves and reflects `MSTerm.HasSortSupport S₀`. -/
@[grind =] lemma LEquiv.hasSortSupport_onTerm_iff {L : MSLanguage.{u, v, w} S}
    {L' : MSLanguage.{u', v', w} S} (e : L ≃ᴸ L') {β : S → Type z₁} {S₀ : Set S}
    {s : S} (t : L.MSTerm β s) :
    (e.onTerm t).HasSortSupport S₀ ↔ t.HasSortSupport S₀ :=
  e.toLHom.hasSortSupport_onTerm_iff t

/-- Translating a bounded formula along `ϕ : L →ᴸ L'` preserves and reflects
`MSBoundedFormula.IsFlatFormula S₀`. -/
@[simp, grind =] theorem LHom.isFlatFormula_onBoundedFormula_iff {L : MSLanguage.{u, v, w} S}
    {L' : MSLanguage.{u', v', w} S} (ϕ : L →ᴸ L') {α : S → Type z₁} {S₀ : Set S}
    {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    (ϕ.onBoundedFormula φ).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | imp φ₁ φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | all s φ ih => simp [ih]

/-- Translating a bounded formula along `e : L ≃ᴸ L'` preserves and reflects
`MSBoundedFormula.IsFlatFormula S₀`. -/
@[grind =] lemma LEquiv.isFlatFormula_onBoundedFormula_iff {L : MSLanguage.{u, v, w} S}
    {L' : MSLanguage.{u', v', w} S} (e : L ≃ᴸ L') {α : S → Type z₁} {S₀ : Set S}
    {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    (e.onBoundedFormula φ).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ :=
  e.toLHom.isFlatFormula_onBoundedFormula_iff φ

/-- Variable relabeling preserves and reflects `MSTerm.HasSortSupport S₀`. -/
@[simp, grind =] lemma MSTerm.hasSortSupport_relabel_iff {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {β : S → Type z₂} {S₀ : Set S} (g : ∀ ⦃s⦄, α s → β s)
    {s : S} (t : L.MSTerm α s) :
    (t.relabel g).HasSortSupport S₀ ↔ t.HasSortSupport S₀ := by
  induction t with
  | var x =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | var hs => exact .var hs x
    · cases h with | var hs => exact .var hs (g x)
  | func f ts ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | func hs _ hts => exact .func hs f fun i ↦ (ih i).mp (hts i)
    · cases h with | func hs _ hts => exact .func hs f fun i ↦ (ih i).mpr (hts i)

/-- Variable relabeling preserves `MSTerm.HasSortSupport S₀`. -/
lemma MSTerm.HasSortSupport.relabel {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {β : S → Type z₂} {S₀ : Set S} (g : ∀ ⦃s⦄, α s → β s) {s : S} {t : L.MSTerm α s}
    (ht : t.HasSortSupport S₀) : (t.relabel g).HasSortSupport S₀ :=
  (MSTerm.hasSortSupport_relabel_iff g t).mpr ht

/-- Variable reindexing `mapVars` preserves and reflects `MSBoundedFormula.IsFlatFormula S₀`. -/
@[simp, grind =] lemma MSBoundedFormula.isFlatFormula_mapVars_iff
    {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {β : S → Type z₂} {S₀ : Set S}
    {Γ Δ : List S} (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    (φ : L.MSBoundedFormula α Γ) :
    (φ.mapVars g).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ := by
  induction φ generalizing Δ with
  | falsum => simp
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | imp φ₁ φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | all s φ ih => simp [ih]

/-- Variable reindexing `mapVars` preserves `MSBoundedFormula.IsFlatFormula S₀`. -/
lemma MSBoundedFormula.IsFlatFormula.mapVars {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {β : S → Type z₂} {S₀ : Set S} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) {φ : L.MSBoundedFormula α Γ}
    (hφ : φ.IsFlatFormula S₀) : (φ.mapVars g).IsFlatFormula S₀ :=
  (MSBoundedFormula.isFlatFormula_mapVars_iff g φ).mpr hφ

/-- Free-variable relabeling `relabelFree` preserves and reflects
`MSBoundedFormula.IsFlatFormula S₀`. -/
@[simp, grind =] lemma MSBoundedFormula.isFlatFormula_relabelFree_iff
    {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {β : S → Type z₂} {S₀ : Set S}
    (g : ∀ ⦃s⦄, α s → β s) {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    (φ.relabelFree g).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ :=
  MSBoundedFormula.isFlatFormula_mapVars_iff _ φ

/-- Free-variable relabeling `relabelFree` preserves `MSBoundedFormula.IsFlatFormula S₀`. -/
lemma MSBoundedFormula.IsFlatFormula.relabelFree {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {β : S → Type z₂} {S₀ : Set S} (g : ∀ ⦃s⦄, α s → β s) {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsFlatFormula S₀) :
    (φ.relabelFree g).IsFlatFormula S₀ :=
  hφ.mapVars _

/-- A partial family of sort-wise maps `e` on `S₀` commuting with `S₀`-supported function symbols
commutes with the realization of every `S₀`-supported term `t`. -/
lemma MSTerm.HasSortSupport.map_realize {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {S₀ : Set S} (e : ∀ s, s ∈ S₀ → M s → N s)
    (hfun : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
      (hs : s ∈ S₀) (hσ : ∀ i, σ i ∈ S₀) (x : ∀ i, M (σ i)),
      e s hs (MSStructure.funMap f x) =
        MSStructure.funMap f (fun i ↦ e (σ i) (hσ i) (x i)))
    {β : S → Type z₁} {vM : ∀ s, β s → M s} {vN : ∀ s, β s → N s}
    (hv : ∀ s (hs : s ∈ S₀) (b : β s), e s hs (vM s b) = vN s b)
    {s : S} {t : L.MSTerm β s} (ht : t.HasSortSupport S₀) :
    e s ht.out_mem (t.realize vM) = t.realize vN := by
  induction ht with
  | var hs x => exact hv _ hs x
  | @func _ _ _ hs f ts hts ih =>
    change e _ hs (MSStructure.funMap f fun i ↦ (ts i).realize vM) =
      MSStructure.funMap f fun i ↦ (ts i).realize vN
    rw [hfun f hs (fun i ↦ (hts i).out_mem)]
    congr 1; funext i; exact ih i

/-- Evaluation invariance of `S₀`-flat bounded formulas along sort-wise equivalences on `S₀`,
independently of the carriers (possibly empty or non-isomorphic) on sorts outside `S₀`. -/
theorem MSBoundedFormula.IsFlatFormula.realize_restrictSorts {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {S₀ : Set S} (e : ∀ s, s ∈ S₀ → M s ≃ N s)
    (hfun : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
      (hs : s ∈ S₀) (hσ : ∀ i, σ i ∈ S₀) (x : ∀ i, M (σ i)),
      e s hs (MSStructure.funMap f x) =
        MSStructure.funMap f (fun i ↦ e (σ i) (hσ i) (x i)))
    (hrel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (hσ : ∀ i, σ i ∈ S₀) (x : ∀ i, M (σ i)),
      x ∈ MSStructure.relMap R ↔
        (fun i ↦ e (σ i) (hσ i) (x i)) ∈ MSStructure.relMap R)
    {α : S → Type z₁} {Γ : List S} {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsFlatFormula S₀)
    {vM : ∀ s, α s → M s} {vN : ∀ s, α s → N s}
    (hv : ∀ s (hs : s ∈ S₀) (x : α s), e s hs (vM s x) = vN s x)
    {xsM : ∀ ⦃s⦄, BVar Γ s → M s} {xsN : ∀ ⦃s⦄, BVar Γ s → N s}
    (hxs : ∀ s (hs : s ∈ S₀) (u : BVar Γ s), e s hs (xsM u) = xsN u) :
    φ.Realize vM xsM ↔ φ.Realize vN xsN := by
  have hsum : ∀ {Δ : List S} {ym : ∀ ⦃s⦄, BVar Δ s → M s} {yn : ∀ ⦃s⦄, BVar Δ s → N s},
      (∀ s (hs : s ∈ S₀) (u : BVar Δ s), e s hs (ym u) = yn u) →
      ∀ s (hs : s ∈ S₀) (x : α s ⊕ BVar Δ s),
        e s hs (Sum.elim (vM s) (@ym s) x) = Sum.elim (vN s) (@yn s) x := by
    intro Δ ym yn hym s hs x
    rcases x with a | u
    · exact hv s hs a
    · exact hym s hs u
  induction hφ with
  | falsum => rfl
  | equal ht₁ ht₂ =>
    rw [MSBoundedFormula.realize_equal, MSBoundedFormula.realize_equal]
    have e₁ := ht₁.map_realize (fun s hs ↦ e s hs) hfun (hsum hxs)
    have e₂ := ht₂.map_realize (fun s hs ↦ e s hs) hfun (hsum hxs)
    rw [← e₁, ← e₂]
    exact (e _ ht₁.out_mem).apply_eq_iff_eq.symm
  | rel R hts =>
    rw [MSBoundedFormula.realize_rel, MSBoundedFormula.realize_rel]
    rw [hrel R (fun i ↦ (hts i).out_mem)]
    refine Eq.to_iff (congrArg (· ∈ MSStructure.relMap R) (funext fun i ↦ ?_))
    exact (hts i).map_realize (fun s hs ↦ e s hs) hfun (hsum hxs)
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ hxs) (ih₂ hxs)
  | @all Γ₀ s₀ hs₀ θ _ ih =>
    rw [MSBoundedFormula.realize_all, MSBoundedFormula.realize_all]
    refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
    · have ha := h ((e s₀ hs₀).symm b)
      refine (ih (xsM := BVar.cons ((e s₀ hs₀).symm b) xsM) (xsN := BVar.cons b xsN) ?_).mp ha
      intro s hs u
      cases u with
      | zero => exact (e s₀ hs).apply_symm_apply b
      | succ w => exact hxs s hs w
    · refine (ih (xsM := BVar.cons a xsM) (xsN := BVar.cons (e s₀ hs₀ a) xsN) ?_).mpr
        (h (e s₀ hs₀ a))
      intro s hs u
      cases u with
      | zero => rfl
      | succ w => exact hxs s hs w

/-- If `L` is supported on `S₀`, replacing every sort carrier `M s` for `s ∉ S₀` by an empty type
produces an `L`-structure `N` agreeing with `M` on all `S₀`-flat `L`-sentences. -/
theorem MSBoundedFormula.IsFlatFormula.exists_empty_outside_realize_iff
    {L : MSLanguage.{u, v, w} S} {S₀ : Set S} (hL : L.IsSupportedOn S₀)
    (M : S → Type w₁) [strM : L.MSStructure M] :
    ∃ (N : S → Type w₁) (strN : L.MSStructure N),
      (∀ s, s ∉ S₀ → IsEmpty (N s)) ∧
      ∀ θ : L.MSSentence, θ.IsFlatFormula S₀ →
        (@MSSentence.Realize S L N strN θ ↔ M ⊨ θ) := by
  classical
  let N : S → Type w₁ := fun s ↦ if s ∈ S₀ then M s else PEmpty
  let e : ∀ s, s ∈ S₀ → M s ≃ N s := fun s hs ↦
    _root_.Equiv.cast (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  let strN : L.MSStructure N :=
    { funMap := fun {n σ s} f xs ↦
        have hs : s ∈ S₀ := (hL.1 n σ s ⟨f⟩).1
        have hσ : ∀ i, σ i ∈ S₀ := (hL.1 n σ s ⟨f⟩).2
        e s hs (strM.funMap f fun i ↦ (e (σ i) (hσ i)).symm (xs i))
      relMap := fun {n σ} R ↦
        have hσ : ∀ i, σ i ∈ S₀ := hL.2 n σ ⟨R⟩
        { xs | (fun i ↦ (e (σ i) (hσ i)).symm (xs i)) ∈ strM.relMap R } }
  refine ⟨N, strN, fun s hs ↦ ⟨fun x ↦ ?_⟩, fun θ hθ ↦ ?_⟩
  · exact (cast (ite_eq_right_iff.mpr fun h ↦ absurd h hs) x : PEmpty).elim
  · let _ := strM; let _ := strN
    exact (hθ.realize_restrictSorts e
      (fun {_ σ s} f hs hσ x ↦ congrArg (e s hs) (congrArg (strM.funMap f)
        (funext fun i ↦ ((e (σ i) (hσ i)).symm_apply_apply (x i)).symm)))
      (fun {_ σ} R hσ x ↦ Eq.to_iff (congrArg (· ∈ strM.relMap R)
        (funext fun i ↦ ((e (σ i) (hσ i)).symm_apply_apply (x i)).symm)))
      (fun _ _ a ↦ a.elim) (fun _ _ u ↦ by cases u)).symm

end FirstOrder.MSLanguage

end FlatReductAndSortRestriction
