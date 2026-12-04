module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Semantics
public import PaperLib.ModelTheory.Infinitary.BooleanValued.Sequent

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.OfArity

/-!
# Consistency Properties for $\mathrm{L}_{\infty\infty}$ and $\mathrm{L}_{\infty\omega}$

This module develops consistency properties over constant expansions `L.withConstants C`
for $\mathrm{L}_{\infty\infty}$ and $\mathrm{L}_{\infty\omega}$:

- **Consistency properties (`ConsistencyProperty`)**: families `S` of sets of `L(C)`-sentences
  closed under `(Con)` (no contradiction), `(Ind.1)` (moving negation inside), `(Ind.2)`
  (conjuncts), `(Ind.3)` (universal instantiation over `(L.Const ⊕ C)^B`), `(Ind.4)`
  (disjunct witness), `(Ind.5)` (existential witness in `C^B`), `(Str.1)` (symmetry of equality),
  `(Str.2)` (atomic substitution of equals), and `(Str.3)` (naming constants from `L.Const ⊕ C`
  by `C`).
- **Forcing preorder $\mathbb{P}_S$ (`ForcingCond`, `downwardClosure`)**: downward subset closure
  of a consistency property is again a consistency property, equipping
  `ForcingCond S` with the reverse-inclusion preorder `q ≤ p ↔ p.1 ⊆ q.1`.
- **Canonical consistency properties**:
  - From a class of Tarski models (`ConsistencyProperty.ofTarskiClass`).
  - From a Boolean-valued model (`ConsistencyProperty.ofBVModel`), together with
    maximality (`ConsistencyProperty.IsMaximal`).
  - From syntactic non-derivability for $\mathrm{L}_{\infty\omega}$
    (`ConsistencyProperty.ofNotDerivable`): finite sets `r` of
    $\mathrm{L}_{\infty\omega}$-sentences over `L(C)` with finitely many `C`-constants
    satisfying `r ∪ T ⊬ Δ`.

## Main declarations

- `InfinitaryLogic.ConsistencyProperty`, `InfinitaryLogic.ConsistencyProperty.IsMaximal`,
  `InfinitaryLogic.ConsistencyProperty.downwardClosure`
- `InfinitaryLogic.ConsistencyProperty.ForcingCond`,
  `InfinitaryLogic.ConsistencyProperty.instPreorderForcingCond`,
  `InfinitaryLogic.ConsistencyProperty.instPartialOrderForcingCond`
- `InfinitaryLogic.ConsistencyProperty.ofTarskiClass`,
  `InfinitaryLogic.ConsistencyProperty.ofBVModel`,
  `InfinitaryLogic.ConsistencyProperty.ofBVModel_isMaximal`,
  `InfinitaryLogic.ConsistencyProperty.ofNotDerivable`
-/

@[expose] public section

universe u v w

open scoped Cardinal

namespace InfinitaryLogic

/-! ### Consistency properties for $\mathrm{L}_{\infty\infty}$ -/

/-- A **consistency property** for `(L.withConstants C)`:
a family `sets` of sets of `InfSentence (L.withConstants C)` closed under the consistency and
decomposition clauses `(Con)`, `(Ind.1)`–`(Ind.5)`, and `(Str.1)`–`(Str.3)`. -/
@[ext]
structure ConsistencyProperty (L : RelSignature.{u}) (C : Type u) where
  /-- The underlying family of sets of `L(C)`-sentences. -/
  sets : Set (Set (InfSentence (L.withConstants C)))
  /-- `(Con)`: no `s ∈ sets` contains both `φ` and `φ.neg`. -/
  con : ∀ s ∈ sets, ∀ φ : InfSentence (L.withConstants C), φ ∈ s → φ.neg ∉ s
  /-- `(Ind.1)`: if `φ.neg ∈ s`, then `insert φ.moveNegInside s ∈ sets`. -/
  ind1 : ∀ s ∈ sets, ∀ φ : InfSentence (L.withConstants C),
    φ.neg ∈ s → insert φ.moveNegInside s ∈ sets
  /-- `(Ind.2)`: if `.conj I φs ∈ s`, then `insert (φs i) s ∈ sets` for every `i : I`. -/
  ind2 : ∀ s ∈ sets, ∀ (I : Type u) (φs : I → InfSentence (L.withConstants C)),
    InfFormula.conj I φs ∈ s → ∀ i : I, insert (φs i) s ∈ sets
  /-- `(Ind.3)`: if `.all B φ ∈ s`, then `insert (φ.instConsts cs) s ∈ sets` for every
  `cs : B → L.Const ⊕ C`. -/
  ind3 : ∀ s ∈ sets, ∀ (B : Type u) (φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B)),
    InfFormula.all B φ ∈ s → ∀ cs : B → (L.withConstants C).Const,
    insert (φ.instConsts cs) s ∈ sets
  /-- `(Ind.4)`: if `.disj I φs ∈ s`, then `insert (φs i) s ∈ sets` for some `i : I`. -/
  ind4 : ∀ s ∈ sets, ∀ (I : Type u) (φs : I → InfSentence (L.withConstants C)),
    InfFormula.disj I φs ∈ s → ∃ i : I, insert (φs i) s ∈ sets
  /-- `(Ind.5)`: if `.ex B φ ∈ s`, then `insert (φ.instConsts (Sum.inr ∘ cs)) s ∈ sets` for some
  `cs : B → C`. -/
  ind5 : ∀ s ∈ sets, ∀ (B : Type u) (φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B)),
    InfFormula.ex B φ ∈ s → ∃ cs : B → C, insert (φ.instConsts (Sum.inr ∘ cs)) s ∈ sets
  /-- `(Str.1)`: if `c = d ∈ s`, then `insert (d = c) s ∈ sets`. -/
  str1 : ∀ s ∈ sets, ∀ c d : (L.withConstants C).Const,
    (InfFormula.equal (.const c) (.const d) : InfSentence (L.withConstants C)) ∈ s →
    insert (InfFormula.equal (.const d) (.const c) : InfSentence (L.withConstants C)) s ∈ sets
  /-- `(Str.2)`: if `c = d ∈ s` and `φ.instConsts (fun _ ↦ d) ∈ s` for atomic `φ`, then
  `insert (φ.instConsts (fun _ ↦ c)) s ∈ sets`. -/
  str2 : ∀ s ∈ sets, ∀ c d : (L.withConstants C).Const,
    ∀ φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ PUnit.{u + 1}),
    φ.IsAtomic →
    (InfFormula.equal (.const c) (.const d) : InfSentence (L.withConstants C)) ∈ s →
    φ.instConsts (fun _ ↦ d) ∈ s →
    insert (φ.instConsts (fun _ ↦ c)) s ∈ sets
  /-- `(Str.3)`: for every `d : (L.withConstants C).Const`, `insert (c = d) s ∈ sets`. -/
  str3 : ∀ s ∈ sets, ∀ d : (L.withConstants C).Const,
    ∃ c : C,
      insert (InfFormula.equal (.const (Sum.inr c)) (.const d) :
        InfSentence (L.withConstants C)) s ∈ sets

namespace ConsistencyProperty

variable {L : RelSignature.{u}} {C : Type u}

/-- `SetLike` membership of sentence sets in a `ConsistencyProperty`. -/
instance instSetLike :
    SetLike (ConsistencyProperty L C) (Set (InfSentence (L.withConstants C))) where
  coe S := S.sets
  coe_injective _ _ h := ConsistencyProperty.ext h

@[simp, grind =]
theorem mem_sets {S : ConsistencyProperty L C} {s : Set (InfSentence (L.withConstants C))} :
    s ∈ S.sets ↔ s ∈ S := Iff.rfl

/-- Downward subset closure of a consistency property is again a consistency property. -/
def downwardClosure (S : ConsistencyProperty L C) : ConsistencyProperty L C where
  sets := {s | ∃ s₀ ∈ S, s ⊆ s₀}
  con := by
    rintro _ ⟨s₀, hs₀, hsub⟩ φ hφ hnφ
    exact S.con s₀ hs₀ φ (hsub hφ) (hsub hnφ)
  ind1 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ φ hφ
    exact ⟨_, S.ind1 s₀ hs₀ φ (hsub hφ), Set.insert_subset_insert hsub⟩
  ind2 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ I φs h i
    exact ⟨_, S.ind2 s₀ hs₀ I φs (hsub h) i, Set.insert_subset_insert hsub⟩
  ind3 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ B φ h cs
    exact ⟨_, S.ind3 s₀ hs₀ B φ (hsub h) cs, Set.insert_subset_insert hsub⟩
  ind4 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ I φs h
    obtain ⟨i, hi⟩ := S.ind4 s₀ hs₀ I φs (hsub h)
    exact ⟨i, _, hi, Set.insert_subset_insert hsub⟩
  ind5 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ B φ h
    obtain ⟨cs, hcs⟩ := S.ind5 s₀ hs₀ B φ (hsub h)
    exact ⟨cs, _, hcs, Set.insert_subset_insert hsub⟩
  str1 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ c d h
    exact ⟨_, S.str1 s₀ hs₀ c d (hsub h), Set.insert_subset_insert hsub⟩
  str2 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ c d φ hat hcd hinst
    exact ⟨_, S.str2 s₀ hs₀ c d φ hat (hsub hcd) (hsub hinst), Set.insert_subset_insert hsub⟩
  str3 := by
    rintro _ ⟨s₀, hs₀, hsub⟩ d
    obtain ⟨c, hc⟩ := S.str3 s₀ hs₀ d
    exact ⟨c, _, hc, Set.insert_subset_insert hsub⟩

@[simp, grind =]
theorem mem_downwardClosure_iff {S : ConsistencyProperty L C}
    {s : Set (InfSentence (L.withConstants C))} :
    s ∈ S.downwardClosure ↔ ∃ s₀ ∈ S, s ⊆ s₀ := Iff.rfl

theorem subset_downwardClosure (S : ConsistencyProperty L C) :
    (S : Set (Set (InfSentence (L.withConstants C)))) ⊆ S.downwardClosure :=
  fun s hs ↦ ⟨s, hs, Set.Subset.rfl⟩

/-- The forcing poset $\mathbb{P}_S$ associated to a consistency property `S`:
elements are `s ∈ S.downwardClosure`, ordered by reverse inclusion (`q ≤ p ↔ p.1 ⊆ q.1`). -/
def ForcingCond (S : ConsistencyProperty L C) : Type (u + 1) :=
  {s : Set (InfSentence (L.withConstants C)) // s ∈ S.downwardClosure}

instance instPreorderForcingCond (S : ConsistencyProperty L C) : Preorder (ForcingCond S) where
  le q p := p.1 ⊆ q.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hqr hpq := hpq.trans hqr

@[simp, grind =]
theorem forcingCond_le_iff {S : ConsistencyProperty L C} {p q : ForcingCond S} :
    q ≤ p ↔ p.1 ⊆ q.1 := Iff.rfl

/-- PartialOrder instance on `ForcingCond S` (reverse inclusion is antisymmetric). -/
instance instPartialOrderForcingCond (S : ConsistencyProperty L C) :
    PartialOrder (ForcingCond S) :=
  { instPreorderForcingCond S with
    le_antisymm := fun _ _ hqp hpq ↦ Subtype.ext (hpq.antisymm hqp) }

/-- Two conditions `p, q : ForcingCond S` are compatible iff `p ∪ q ∈ S.downwardClosure`. -/
theorem compat_forcingCond_iff {S : ConsistencyProperty L C} {p q : ForcingCond S} :
    Forcing.Compat p q ↔ p.1 ∪ q.1 ∈ S.downwardClosure := by
  refine ⟨fun ⟨r, hrp, hrq⟩ ↦ ?_, fun h ↦ ⟨⟨p.1 ∪ q.1, h⟩, Set.subset_union_left,
    Set.subset_union_right⟩⟩
  obtain ⟨s₀, hs₀, hrs₀⟩ := r.2
  exact ⟨s₀, hs₀, Set.union_subset ((forcingCond_le_iff.mp hrp).trans hrs₀)
    ((forcingCond_le_iff.mp hrq).trans hrs₀)⟩

/-- Conditions coming from `S` itself are dense in `ForcingCond S`. -/
theorem isDense_mem_forcingCond (S : ConsistencyProperty L C) :
    Forcing.IsDense {p : ForcingCond S | p.1 ∈ S} := by
  intro p
  obtain ⟨s₀, hs₀, hsub⟩ := p.2
  exact ⟨⟨s₀, S.subset_downwardClosure hs₀⟩, hsub, hs₀⟩

/-- A consistency property `S` is **`(κ, lam)`-maximal** if
every `p ∈ S` can decide every `L(C)_{κ,lam}`-sentence `φ` (either `insert φ p ∈ S` or
`insert φ.neg p ∈ S`). -/
def IsMaximal (S : ConsistencyProperty L C) (κ lam : Cardinal.{u}) : Prop :=
  ∀ p ∈ S, ∀ φ : InfSentence (L.withConstants C), φ.IsInL κ lam →
    insert φ p ∈ S ∨ insert φ.neg p ∈ S

/-! ### Canonical consistency properties -/

/-- Expand a Tarski structure for `L` to `L.withConstants C` by specifying `f : C → M`. -/
def expandTarski {M : Type w} (ℳ : TarskiStructure L M) (f : C → M) :
    TarskiStructure (L.withConstants C) M where
  nonempty := ℳ.nonempty
  relMap := ℳ.relMap
  constMap := Sum.elim ℳ.constMap f

@[simp, grind =]
theorem expandTarski_relMap {M : Type w} (ℳ : TarskiStructure L M) (f : C → M)
    (R : (L.withConstants C).Rel) (xs : (L.withConstants C).arity R → M) :
    (expandTarski ℳ f).relMap R xs ↔ ℳ.relMap R xs := Iff.rfl

@[simp, grind =]
theorem expandTarski_constMap_inl {M : Type w} (ℳ : TarskiStructure L M) (f : C → M)
    (d : L.Const) : (expandTarski ℳ f).constMap (Sum.inl d) = ℳ.constMap d := rfl

@[simp, grind =]
theorem expandTarski_constMap_inr {M : Type w} (ℳ : TarskiStructure L M) (f : C → M)
    (c : C) : (expandTarski ℳ f).constMap (Sum.inr c) = f c := rfl

theorem expandTarski_constMap {M : Type w} (ℳ : TarskiStructure L M) (f : C → M) :
    (expandTarski ℳ f).constMap = Sum.elim ℳ.constMap f := rfl

private theorem expandTarski_realize_instConsts {M : Type w} (ℳ : TarskiStructure L M)
    (f : C → M) {B_ : Type u} (φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B_))
    (cs : B_ → (L.withConstants C).Const) (ρ : PEmpty.{u + 1} → M) :
    (expandTarski ℳ f).Realize (φ.instConsts cs) ρ ↔
      (expandTarski ℳ f).Realize φ (Sum.elim ρ fun b ↦ (expandTarski ℳ f).constMap (cs b)) := by
  let ℳ' := expandTarski ℳ f
  rw [← BVStructure.toBVStructure_eval_eq_true_iff ℳ', InfFormula.instConsts_def,
    ℳ'.toBVStructure.eval_inst, BVStructure.toBVStructure_eval_eq_true_iff ℳ']
  rfl

private theorem expandTarski_realize_moveNegInside {M : Type w} (ℳ : TarskiStructure L M)
    (f : C → M) {V : Type u} (φ : InfFormula (L.withConstants C) V) (ρ : V → M) :
    (expandTarski ℳ f).Realize φ.moveNegInside ρ ↔
      (expandTarski ℳ f).Realize φ.neg ρ := by
  let ℳ' := expandTarski ℳ f
  rw [← BVStructure.toBVStructure_eval_eq_true_iff ℳ', ℳ'.toBVStructure.eval_moveNegInside,
    ← ℳ'.toBVStructure.eval_neg, BVStructure.toBVStructure_eval_eq_true_iff ℳ']

/-- **Semantic consistency property from a class of Tarski models**:
sets `s` of `L(C)`-sentences satisfying a closure property `P` (such as
finiteness or cardinality `≤ κ`) that hold in some `C`-expansion `expandTarski ℳ f` (with `f`
surjective onto `M`) of a structure in `𝒦`. -/
def ofTarskiClass (𝒦 : Set (Σ M : Type u, TarskiStructure L M))
    (P : Set (InfSentence (L.withConstants C)) → Prop)
    (hP : ∀ s, P s → ∀ φ, P (insert φ s)) :
    ConsistencyProperty L C where
  sets := {s | P s ∧ ∃ (M : Type u) (ℳ : TarskiStructure L M) (f : C → M),
    (⟨M, ℳ⟩ : Σ M : Type u, TarskiStructure L M) ∈ 𝒦 ∧
      Function.Surjective f ∧
      ∀ φ ∈ s, (expandTarski ℳ f).RealizeSentence φ}
  con := by
    rintro s ⟨_, M, ℳ, f, _, _, hsat⟩ φ hφ hnφ
    exact hsat φ.neg hnφ (hsat φ hφ)
  ind1 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ φ hφ
    refine ⟨hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact (expandTarski_realize_moveNegInside ℳ f φ PEmpty.elim).mpr (hsat φ.neg hφ)
    · exact hsat ψ hψ
  ind2 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ I φs h i
    refine ⟨hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact hsat _ h i
    · exact hsat ψ hψ
  ind3 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ B φ h cs
    refine ⟨hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact (expandTarski_realize_instConsts ℳ f φ cs PEmpty.elim).mpr
        (hsat _ h (fun b ↦ (expandTarski ℳ f).constMap (cs b)))
    · exact hsat ψ hψ
  ind4 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ I φs h
    obtain ⟨i, hi⟩ := hsat _ h
    refine ⟨i, hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact hi
    · exact hsat ψ hψ
  ind5 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ B φ h
    obtain ⟨g, hg⟩ := hsat _ h
    choose cs hcs using fun b ↦ hf (g b)
    refine ⟨cs, hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · change (expandTarski ℳ f).Realize (φ.instConsts (Sum.inr ∘ cs)) PEmpty.elim
      rw [expandTarski_realize_instConsts]
      convert hg using 2
      funext b
      exact hcs b
    · exact hsat ψ hψ
  str1 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ c d h
    refine ⟨hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact (hsat _ h).symm
    · exact hsat ψ hψ
  str2 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ c d φ _ hcd hinst
    refine ⟨hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · have heq : (expandTarski ℳ f).constMap c = (expandTarski ℳ f).constMap d := hsat _ hcd
      have hi := (expandTarski_realize_instConsts ℳ f φ (fun _ ↦ d) PEmpty.elim).mp (hsat _ hinst)
      change (expandTarski ℳ f).Realize (φ.instConsts (fun _ ↦ c)) PEmpty.elim
      rw [expandTarski_realize_instConsts]
      convert hi using 2
      funext _
      exact heq
    · exact hsat ψ hψ
  str3 := by
    rintro s ⟨hsP, M, ℳ, f, hℳ, hf, hsat⟩ d
    obtain ⟨c, hc⟩ := hf ((expandTarski ℳ f).constMap d)
    refine ⟨c, hP s hsP _, M, ℳ, f, hℳ, hf, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact hc
    · exact hsat ψ hψ

@[simp, grind =]
theorem mem_ofTarskiClass_iff (𝒦 : Set (Σ M : Type u, TarskiStructure L M))
    (P : Set (InfSentence (L.withConstants C)) → Prop)
    (hP : ∀ s, P s → ∀ φ, P (insert φ s))
    {s : Set (InfSentence (L.withConstants C))} :
    s ∈ ofTarskiClass 𝒦 P hP ↔
      P s ∧ ∃ (M : Type u) (ℳ : TarskiStructure L M) (f : C → M),
        (⟨M, ℳ⟩ : Σ M : Type u, TarskiStructure L M) ∈ 𝒦 ∧
          Function.Surjective f ∧
          ∀ φ ∈ s, (expandTarski ℳ f).RealizeSentence φ :=
  Iff.rfl

/-- **Semantic consistency property from a Boolean-valued model**:
for a `B`-valued model `ℳ` over a complete Boolean algebra `B` with a surjective constant
interpretation `f : C → M` (in particular `C = M` with `f = id`), the finite sets `r` of
`L(C)`-sentences with `⊥ < ⟦⋀ r⟧` form a consistency property. -/
noncomputable def ofBVModel {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}
    (ℳ : BVStructure L B M) (f : C → M) (hsurj : Function.Surjective f) :
    ConsistencyProperty L C where
  sets := {r : Set (InfSentence (L.withConstants C)) |
    r.Finite ∧ (⊥ : B) < ⨅ φ ∈ r, (ℳ.expandConstants f).evalSentence φ}
  con := by
    rintro r ⟨_, hpos⟩ φ hφ hnφ
    have hle : (⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ) ≤
        (ℳ.expandConstants f).evalSentence φ ⊓ (ℳ.expandConstants f).evalSentence φ.neg :=
      le_inf (iInf₂_le φ hφ) (iInf₂_le φ.neg hnφ)
    have hbot : (ℳ.expandConstants f).evalSentence φ ⊓
        (ℳ.expandConstants f).evalSentence φ.neg = ⊥ := by
      rw [BVStructure.evalSentence_neg, inf_compl_eq_bot]
    exact lt_irrefl (⊥ : B) (hpos.trans_le (hle.trans_eq hbot))
  ind1 := by
    rintro r ⟨hrf, hpos⟩ φ hφ
    refine ⟨hrf.insert _, ?_⟩
    have heq : (⨅ ψ ∈ insert φ.moveNegInside r, (ℳ.expandConstants f).evalSentence ψ) =
        ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ := by
      rw [iInf_insert]
      refine inf_eq_right.mpr ?_
      rw [BVStructure.evalSentence_moveNegInside, ← BVStructure.evalSentence_neg]
      exact iInf₂_le φ.neg hφ
    rwa [heq]
  ind2 := by
    rintro r ⟨hrf, hpos⟩ I φs h i
    refine ⟨hrf.insert _, ?_⟩
    have heq : (⨅ ψ ∈ insert (φs i) r, (ℳ.expandConstants f).evalSentence ψ) =
        ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ := by
      rw [iInf_insert]
      exact inf_eq_right.mpr ((iInf₂_le (InfFormula.conj I φs) h).trans (iInf_le _ i))
    rwa [heq]
  ind3 := by
    rintro r ⟨hrf, hpos⟩ B_ φ h cs
    refine ⟨hrf.insert _, ?_⟩
    have heq : (⨅ ψ ∈ insert (φ.instConsts cs) r, (ℳ.expandConstants f).evalSentence ψ) =
        ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ := by
      rw [iInf_insert]
      refine inf_eq_right.mpr ?_
      rw [BVStructure.evalSentence_instConsts]
      exact (iInf₂_le (InfFormula.all B_ φ) h).trans
        (iInf_le _ (fun b ↦ (ℳ.expandConstants f).constVal (cs b)))
    rwa [heq]
  ind4 := by
    rintro r ⟨hrf, hpos⟩ I φs h
    set v := ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ
    have hv : v ≤ ⨆ i, (ℳ.expandConstants f).evalSentence (φs i) :=
      iInf₂_le (InfFormula.disj I φs) h
    have hsup : (⨆ i, v ⊓ (ℳ.expandConstants f).evalSentence (φs i)) ≠ ⊥ := by
      rw [← inf_iSup_eq, inf_eq_left.mpr hv]
      exact hpos.ne'
    have hex : ∃ i, v ⊓ (ℳ.expandConstants f).evalSentence (φs i) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      exact hsup (iSup_eq_bot.mpr hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hrf.insert _, ?_⟩
    rw [iInf_insert, inf_comm]
    exact bot_lt_iff_ne_bot.mpr hi
  ind5 := by
    rintro r ⟨hrf, hpos⟩ B_ φ h
    set v := ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ
    have hv : v ≤ ⨆ g : B_ → M, (ℳ.expandConstants f).eval φ (Sum.elim PEmpty.elim g) :=
      iInf₂_le (InfFormula.ex B_ φ) h
    have hsup : (⨆ g : B_ → M, v ⊓ (ℳ.expandConstants f).eval φ (Sum.elim PEmpty.elim g)) ≠ ⊥ := by
      rw [← inf_iSup_eq, inf_eq_left.mpr hv]
      exact hpos.ne'
    have hex : ∃ g : B_ → M, v ⊓ (ℳ.expandConstants f).eval φ (Sum.elim PEmpty.elim g) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      exact hsup (iSup_eq_bot.mpr hall)
    obtain ⟨g, hg⟩ := hex
    choose cs hcs using fun b ↦ hsurj (g b)
    refine ⟨cs, hrf.insert _, ?_⟩
    rw [iInf_insert, inf_comm]
    have hfg : (ℳ.expandConstants f).evalSentence (φ.instConsts (Sum.inr ∘ cs)) =
        (ℳ.expandConstants f).eval φ (Sum.elim PEmpty.elim g) := by
      rw [BVStructure.evalSentence_instConsts]
      congr 1; funext x
      cases x with
      | inl v => exact v.elim
      | inr b => exact hcs b
    rw [hfg]
    exact bot_lt_iff_ne_bot.mpr hg
  str1 := by
    rintro r ⟨hrf, hpos⟩ c d h
    refine ⟨hrf.insert _, ?_⟩
    rw [iInf_insert]
    have heq : (ℳ.expandConstants f).evalSentence
        (InfFormula.equal (.const d) (.const c)) =
        (ℳ.expandConstants f).evalSentence (InfFormula.equal (.const c) (.const d)) := by
      simp only [BVStructure.evalSentence_equal, BVStructure.evalTerm_const,
        BVStructure.expandConstants_eqVal]
      exact ℳ.eqVal_symm _ _
    rw [heq, inf_eq_right.mpr (iInf₂_le (InfFormula.equal (.const c) (.const d)) h)]
    exact hpos
  str2 := by
    rintro r ⟨hrf, hpos⟩ c d φ _ hcd hinst
    refine ⟨hrf.insert _, ?_⟩
    rw [iInf_insert]
    have hle : ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ ≤
        (ℳ.expandConstants f).evalSentence (φ.instConsts (fun _ ↦ c)) := by
      have h1 : ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ ≤
          (ℳ.expandConstants f).evalSentence (.equal (.const c) (.const d)) ⊓
            (ℳ.expandConstants f).evalSentence (φ.instConsts (fun _ ↦ d)) :=
        le_inf (iInf₂_le _ hcd) (iInf₂_le _ hinst)
      refine h1.trans ?_
      rw [BVStructure.evalSentence_instConsts, BVStructure.evalSentence_instConsts]
      have hcongr : (ℳ.expandConstants f).evalSentence (.equal (.const c) (.const d)) ≤
          ⨅ x : PEmpty.{u + 1} ⊕ PUnit.{u + 1},
            (ℳ.expandConstants f).eqVal
              (Sum.elim PEmpty.elim (fun _ ↦ (ℳ.expandConstants f).constVal d) x)
              (Sum.elim PEmpty.elim (fun _ ↦ (ℳ.expandConstants f).constVal c) x) := by
        refine le_iInf fun x ↦ ?_
        rcases x with v | _
        · exact v.elim
        · simp only [Sum.elim_inr, BVStructure.evalSentence_equal, BVStructure.evalTerm_const,
            BVStructure.expandConstants_eqVal]
          exact (ℳ.eqVal_symm _ _).le
      exact (inf_le_inf_right _ hcongr).trans ((ℳ.expandConstants f).eval_eq_congr_le φ _ _)
    rw [inf_eq_right.mpr hle]
    exact hpos
  str3 := by
    rintro r ⟨hrf, hpos⟩ d
    obtain ⟨c, hc⟩ := hsurj ((ℳ.expandConstants f).constVal d)
    refine ⟨c, hrf.insert _, ?_⟩
    rw [iInf_insert]
    let sc : (L.withConstants C).Const := Sum.inr c
    have htop : (ℳ.expandConstants f).evalSentence
        (InfFormula.equal (.const sc) (.const d)) = ⊤ := by
      rw [BVStructure.evalSentence_equal, BVStructure.evalTerm_const,
        BVStructure.evalTerm_const, BVStructure.expandConstants_eqVal,
        BVStructure.expandConstants_constVal, Sum.elim_inr, hc]
      exact ℳ.eqVal_refl _
    change (ℳ.expandConstants f).evalSentence (InfFormula.equal (.const sc) (.const d)) ⊓ _ > _
    rw [htop, top_inf_eq]
    exact hpos

@[simp, grind =]
theorem mem_ofBVModel_iff {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}
    (ℳ : BVStructure L B M) (f : C → M) (hsurj : Function.Surjective f)
    {r : Set (InfSentence (L.withConstants C))} :
    r ∈ ofBVModel ℳ f hsurj ↔
      r.Finite ∧ (⊥ : B) < ⨅ φ ∈ r, (ℳ.expandConstants f).evalSentence φ :=
  Iff.rfl

/-- For any `BVStructure` `ℳ` and surjective `f : C → M`, `ofBVModel ℳ f hsurj` is
`(κ, lam)`-maximal for all `κ, lam`. -/
theorem ofBVModel_isMaximal {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}
    (ℳ : BVStructure L B M) (f : C → M) (hsurj : Function.Surjective f) (κ lam : Cardinal.{u}) :
    (ofBVModel ℳ f hsurj).IsMaximal κ lam := by
  classical
  rintro r ⟨hrf, hpos⟩ φ _
  set v := ⨅ ψ ∈ r, (ℳ.expandConstants f).evalSentence ψ
  set x := (ℳ.expandConstants f).evalSentence φ
  by_cases hbot : v ⊓ x = ⊥
  · refine Or.inr ⟨hrf.insert _, ?_⟩
    rw [iInf_insert, BVStructure.evalSentence_neg]
    have hxc : v ≤ xᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (inf_comm v x ▸ hbot))
    change ⊥ < xᶜ ⊓ v
    rw [inf_comm, inf_eq_left.mpr hxc]
    exact hpos
  · refine Or.inl ⟨hrf.insert _, ?_⟩
    rw [iInf_insert]
    change ⊥ < x ⊓ v
    rw [inf_comm]
    exact bot_lt_iff_ne_bot.mpr hbot

private theorem finite_extraConstsIn_const (c : (L.withConstants C).Const) :
    (Sum.inr ⁻¹' ({c} : Set (L.Const ⊕ C))).Finite :=
  (Set.finite_singleton c).preimage Sum.inr_injective.injOn

private theorem hasFiniteExtraConsts_instConsts {B : Type u} [Finite B]
    (φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B))
    (hφ : φ.HasFiniteExtraConsts) (cs : B → (L.withConstants C).Const) :
    (φ.instConsts cs).HasFiniteExtraConsts := by
  rw [InfFormula.hasFiniteExtraConsts_def, InfFormula.instConsts_def, InfFormula.inst_def]
  have hsub : (φ.subst (Sum.elim InfTerm.var fun b ↦ .const (cs b))).extraConstsIn ⊆
      φ.extraConstsIn ∪ ⋃ b : B, Sum.inr ⁻¹' ({cs b} : Set (L.Const ⊕ C)) := by
    intro c hc
    rcases InfFormula.constsIn_subst_subset
        (Sum.elim InfTerm.var fun b ↦ .const (cs b)) φ hc with h1 | h2
    · exact Or.inl h1
    · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp h2
      cases x with
      | inl v => exact v.elim
      | inr b => exact Or.inr (Set.mem_iUnion.mpr ⟨b, hx⟩)
  exact (hφ.union (Set.finite_iUnion fun b ↦ finite_extraConstsIn_const (cs b))).subset hsub

private theorem exists_inj_avoiding_finite {C B : Type u} [Infinite C] [Finite B]
    (F : Set C) (hF : F.Finite) : ∃ cs : B → C, Function.Injective cs ∧ ∀ b, cs b ∉ F := by
  classical
  have hinf : (Fᶜ : Set C).Infinite := hF.infinite_compl
  have : Infinite ↥Fᶜ := hinf.to_subtype
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let ι := Infinite.natEmbedding ↥Fᶜ
  refine ⟨fun b ↦ (ι (e b).1).1, fun b₁ b₂ h ↦ ?_, fun b ↦ (ι (e b).1).2⟩
  exact e.injective (Fin.ext (ι.injective (Subtype.ext h)))

/-- **Syntactic consistency property from non-derivability for $\mathrm{L}_{\infty\omega}$**:
given sets `T, Δ` of sentences over `L`, the family of finite sets `r` of
$\mathrm{L}_{\infty\omega}$-sentences over `L(C)` using finitely many constants from `C` such that
`r ∪ lift(T) ⊬ lift(Δ)` is a consistency property. -/
def ofNotDerivable (C : Type u) [Infinite C] (T Δ : Set (InfSentence L)) :
    ConsistencyProperty L C where
  sets := {r : Set (InfSentence (L.withConstants C)) |
    r.Finite ∧ (∀ φ ∈ r, φ.IsInLInfOmega ∧ φ.HasFiniteExtraConsts) ∧
    ¬ SequentDerivable (r ∪ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' T)
      (InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' Δ)}
  con := by
    rintro r ⟨_, _, hnd⟩ φ hφ hnφ
    exact hnd (SequentDerivable.contradiction_left (Or.inl hφ) (Or.inl hnφ))
  ind1 := by
    rintro r ⟨hrf, hrfin, hnd⟩ φ hφ
    refine ⟨hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · obtain ⟨hω, hfin⟩ := hrfin φ.neg hφ
        have hω' : φ.IsInLInfOmega := (InfFormula.isInLInfOmega_neg_iff φ).mp hω
        rw [InfFormula.hasFiniteExtraConsts_def, InfFormula.extraConstsIn_def,
          InfFormula.constsIn_neg] at hfin
        refine ⟨hω'.moveNegInside, ?_⟩
        rw [InfFormula.hasFiniteExtraConsts_def, InfFormula.extraConstsIn_moveNegInside,
          InfFormula.extraConstsIn_def]
        exact hfin
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      exact (SequentDerivable.neg_left_of_moveNegInside_left hd).mono
        (Set.insert_subset (Or.inl hφ) Set.Subset.rfl) Set.Subset.rfl
  ind2 := by
    rintro r ⟨hrf, hrfin, hnd⟩ I φs h i
    refine ⟨hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · obtain ⟨hω, hfin⟩ := hrfin _ h
        exact ⟨hω i, hfin.subset fun c hc ↦ Set.mem_iUnion.mpr ⟨i, hc⟩⟩
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      exact (SequentDerivable.conjL_of_mem i hd).mono
        (Set.insert_subset (Or.inl h) Set.Subset.rfl) Set.Subset.rfl
  ind3 := by
    rintro r ⟨hrf, hrfin, hnd⟩ B φ h cs
    obtain ⟨⟨hBfin, hφω⟩, hφfin⟩ := hrfin _ h
    refine ⟨hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · exact ⟨hφω.subst _, hasFiniteExtraConsts_instConsts φ hφfin cs⟩
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      exact (hd.allL (fun b ↦ .const (cs b))).mono
        (Set.insert_subset (Or.inl h) Set.Subset.rfl) Set.Subset.rfl
  ind4 := by
    rintro r ⟨hrf, hrfin, hnd⟩ I φs h
    by_contra hall
    push Not at hall
    have hder : ∀ i : I,
        SequentDerivable (insert (φs i)
          (r ∪ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' T))
          (InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' Δ) := by
      intro i
      obtain ⟨hω, hfin⟩ := hrfin _ h
      by_contra hndi
      exact hall i ⟨hrf.insert _, fun ψ hψ ↦ by
        rcases Set.mem_insert_iff.mp hψ with rfl | hψ
        · exact ⟨hω i, hfin.subset fun c hc ↦ Set.mem_iUnion.mpr ⟨i, hc⟩⟩
        · exact hrfin ψ hψ, fun hd ↦ hndi (by rwa [← Set.insert_union])⟩
    have hd := SequentDerivable.disjL hder
    exact hnd (hd.mono (Set.insert_subset (Or.inl h) Set.Subset.rfl) Set.Subset.rfl)
  ind5 := by
    rintro r ⟨hrf, hrfin, hnd⟩ B φ h
    obtain ⟨⟨hBfin, hφω⟩, hφfin⟩ := hrfin _ h
    have hused : (⋃ ψ ∈ r, ψ.extraConstsIn).Finite :=
      hrf.biUnion fun ψ hψ ↦ (hrfin ψ hψ).2
    obtain ⟨cs, hinj, hcs⟩ := exists_inj_avoiding_finite (B := B) _ hused
    refine ⟨cs, hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · exact ⟨hφω.subst _, hasFiniteExtraConsts_instConsts φ hφfin (Sum.inr ∘ cs)⟩
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      have hr : ∀ ψ ∈ r ∪ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' T,
          ∀ b : B, cs b ∉ ψ.extraConstsIn := by
        rintro ψ (hψr | ⟨χ, _, rfl⟩) b
        · exact fun hc ↦ hcs b (Set.mem_biUnion hψr hc)
        · simp
      have hΔ : ∀ ψ ∈ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' Δ,
          ∀ b : B, cs b ∉ ψ.extraConstsIn := by
        rintro _ ⟨χ, _, rfl⟩ b; simp
      have hφ_not : ∀ b : B, cs b ∉ φ.extraConstsIn := fun b hc ↦ hcs b (Set.mem_biUnion h hc)
      exact (SequentDerivable.exL_of_fresh_consts hinj hr hΔ hφ_not hd).mono
        (Set.insert_subset (Or.inl h) Set.Subset.rfl) Set.Subset.rfl
  str1 := by
    rintro r ⟨hrf, hrfin, hnd⟩ c d h
    refine ⟨hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · exact ⟨trivial, (finite_extraConstsIn_const d).union (finite_extraConstsIn_const c)⟩
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      exact (SequentDerivable.eqSymm_left hd).mono
        (Set.insert_subset (Or.inl h) Set.Subset.rfl) Set.Subset.rfl
  str2 := by
    rintro r ⟨hrf, hrfin, hnd⟩ c d φ _ hcd hinst
    obtain ⟨hω_inst, hfin_inst⟩ := hrfin _ hinst
    refine ⟨hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · have hω_φ : φ.IsInLInfOmega :=
          (InfFormula.isInLInfOmega_subst_iff _ φ).mp hω_inst
        have hsub : (φ.instConsts (fun _ ↦ c)).extraConstsIn ⊆
            (φ.instConsts (fun _ ↦ d)).extraConstsIn ∪ Sum.inr ⁻¹' ({c} : Set (L.Const ⊕ C)) := by
          intro x hx
          rcases InfFormula.constsIn_subst_subset _ φ hx with hφ | hv
          · exact Or.inl (InfFormula.constsIn_subset_subst _ φ hφ)
          · obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hv
            cases y with
            | inl v => exact v.elim
            | inr _ => exact Or.inr hy
        refine ⟨hω_φ.subst _, (hfin_inst.union (finite_extraConstsIn_const c)).subset hsub⟩
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      exact SequentDerivable.eqSubst_left_one (Or.inl hcd) (Or.inl hinst) hd
  str3 := by
    rintro r ⟨hrf, hrfin, hnd⟩ d
    classical
    let F : Set C := ⋃ ψ ∈ r, ψ.extraConstsIn
    have hF : F.Finite := hrf.biUnion fun ψ hψ ↦ (hrfin ψ hψ).2
    obtain ⟨c, hc⟩ := hF.infinite_compl.nonempty
    let sc : (L.withConstants C).Const := Sum.inr c
    have hcr : ∀ ψ ∈ r, c ∉ ψ.extraConstsIn := fun ψ hψ hmem ↦
      hc (Set.mem_biUnion hψ hmem)
    refine ⟨c, hrf.insert _, ?_, fun hd ↦ hnd ?_⟩
    · intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ
      · refine ⟨trivial, ?_⟩
        change (Sum.inr ⁻¹' ({sc} ∪ {d}) : Set C).Finite
        exact ((finite_extraConstsIn_const sc).union (finite_extraConstsIn_const d)).subset
          fun _ h ↦ h
      · exact hrfin ψ hψ
    · rw [Set.insert_union] at hd
      let f_rep : (L.withConstants C).Const → (L.withConstants C).Const :=
        fun x ↦ if x = sc then d else x
      let h_rep := RelSignature.Hom.mapConst f_rep
      have hmap := SequentDerivable.mapHom h_rep hd
      have h_eq : (InfFormula.equal (.const sc) (.const d) :
          InfSentence (L.withConstants C)).mapHom h_rep = .equal (.const d) (.const d) := by
        simp only [InfFormula.mapHom_equal, InfTerm.mapHom_const, h_rep,
          RelSignature.Hom.mapConst_onConst, f_rep, ite_true, ite_self]
      have h_self_r : ∀ ψ ∈ r, ψ.mapHom h_rep = ψ := fun ψ hψ ↦
        InfFormula.mapHom_mapConst_eq_self f_rep ψ fun x hx ↦ by
          by_cases hxc : x = sc
          · subst hxc; exact False.elim (hcr ψ hψ hx)
          · exact ite_eq_right fun h ↦ absurd h hxc
      have h_self_lift : ∀ χ₀ : InfSentence L,
          (χ₀.mapHom (RelSignature.Hom.withConstantsInl L C)).mapHom h_rep =
            χ₀.mapHom (RelSignature.Hom.withConstantsInl L C) := fun χ₀ ↦
        InfFormula.mapHom_mapConst_eq_self f_rep _ fun x hx ↦ by
          by_cases hxc : x = sc
          · subst hxc
            have hmem : c ∈ (χ₀.mapHom (RelSignature.Hom.withConstantsInl L C)).extraConstsIn :=
              (InfFormula.mem_extraConstsIn_iff).mpr hx
            simp at hmem
          · exact ite_eq_right fun h ↦ absurd h hxc
      have h_left : InfFormula.mapHom h_rep ''
          (r ∪ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' T) =
          r ∪ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' T := by
        ext ψ
        simp only [Set.mem_image]
        constructor
        · rintro ⟨χ, hχ | ⟨χ₀, hχ₀, rfl⟩, rfl⟩
          · exact Or.inl ((h_self_r χ hχ).symm ▸ hχ)
          · exact Or.inr ⟨χ₀, hχ₀, (h_self_lift χ₀).symm⟩
        · rintro (hψ | ⟨χ₀, hχ₀, rfl⟩)
          · exact ⟨ψ, Or.inl hψ, h_self_r ψ hψ⟩
          · exact ⟨χ₀.mapHom (RelSignature.Hom.withConstantsInl L C), Or.inr ⟨χ₀, hχ₀, rfl⟩,
              h_self_lift χ₀⟩
      have h_right : InfFormula.mapHom h_rep ''
          (InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' Δ) =
          InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' Δ := by
        ext ψ
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨χ₀, hχ₀, rfl⟩, rfl⟩
          exact ⟨χ₀, hχ₀, (h_self_lift χ₀).symm⟩
        · rintro ⟨χ₀, hχ₀, rfl⟩
          exact ⟨_, ⟨χ₀, hχ₀, rfl⟩, h_self_lift χ₀⟩
      rw [Set.image_insert_eq, h_eq, h_left, h_right] at hmap
      exact SequentDerivable.eqRefl_left hmap

@[simp, grind =]
theorem mem_ofNotDerivable_iff (C : Type u) [Infinite C] (T Δ : Set (InfSentence L))
    {r : Set (InfSentence (L.withConstants C))} :
    r ∈ ofNotDerivable C T Δ ↔
      r.Finite ∧ (∀ φ ∈ r, φ.IsInLInfOmega ∧ φ.HasFiniteExtraConsts) ∧
      ¬ SequentDerivable (r ∪ InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' T)
        (InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) '' Δ) :=
  Iff.rfl

end ConsistencyProperty

end InfinitaryLogic
