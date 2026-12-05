module

public import PaperLib.ModelTheory.FiniteModelTheory.RegularPathQuery

/-!
# C2RPQ Variable Restriction, Equality Collapse, Atom Refinement, and Symmetrization

This module develops atom refinement chains, variable restriction, equality collapse, effective
query refinements, and query-class closure predicates for conjunctive two-way regular path queries
(`C2RPQ`, `EffectiveC2RPQ`) over `ModelTheory.GraphDatabase`:

1. **Atom chains and condensations on `FinNFA (TwoWayLetter A)` (`PaperLib.FinNFA.AtomStep`,
   `PaperLib.FinNFA.AtomChain`)**: inductive chains of length at least `1` stepping through
   point-to-point sublanguages `M.sublanguage q q'` or singleton forward/backward letters,
   together with soundness into `G.twoWay.PathInLang (M.sublanguage q₀ qₙ)`
   (`PaperLib.FinNFA.AtomChain.pathWord`) and contiguous subchain condensation
   (`PaperLib.FinNFA.AtomChain.condense`, `PaperLib.FinNFA.AtomChain.condense_contained`).
2. **Strong-onto homomorphisms on variables (`C2RPQ.Hom.IsStrongOntoVars`) and variable restriction
   (`C2RPQ.restrictVars`, `C2RPQ.Hom.restrictVars`)**: surjectivity onto `γ₂.vars` and `γ₂.atoms`,
   equivalence with `IsStrongOnto` on `restrictVars`, semantic equivalence
   (`restrictVars_semEquiv`), and exact preservation of syntactic treewidth and pathwidth
   (`restrictVars_hasTreewidthLe_iff`, `restrictVars_hasPathwidthLe_iff`).
3. **Equality-atom queries and collapse (`PaperLib.ModelTheory.EqC2RPQ`)**: queries augmented with
   variable equality pairs `eqAtoms`, generated equivalence relation `EqC2RPQ.Rel` via
   `Relation.EqvGen`, quotient collapse `EqC2RPQ.collapse : C2RPQ (Quot γ.Rel) A n`, and exact
   satisfaction equivalence (`EqC2RPQ.collapse_satisfies_iff`).
4. **Effective query refinements (`EffectiveC2RPQ.IsAtomRefinementLe`,
   `EffectiveC2RPQ.IsRefinementLe`, `EffectiveC2RPQ.IsRefinement`)**: bounded and unbounded
   refinements obtained by replacing atoms of an `EffectiveC2RPQ` with equality atoms or
   `PaperLib.FinNFA.AtomChain`s (with fresh, pairwise distinct intermediate variables in `Sum.inr`)
   and collapsing equalities, containment soundness (`EffectiveC2RPQ.IsRefinement.contained`), and
   embedding of every `C2RPQ.IsExpansion` as a refinement
   (`EffectiveC2RPQ.isExpansion_isRefinement`).
5. **Two-way symmetrization (`C2RPQ.symmetrize`), collapsed expansions
   (`C2RPQ.IsCollapsedExpansion`), and query-class closure predicates
   (`C2RPQ.IsClosedUnderExpansions`, `C2RPQ.IsClosedUnderCollapsedExpansions`,
   `C2RPQ.IsClosedUnderSubqueries`, `C2RPQ.IsClosedUnderSymmetrize`)**: semantic and width
   preservation under symmetrization, containment and conjunctive/one-way preservation for
   collapsed expansions, and concrete positive and negative witnesses.
-/

public section

namespace PaperLib.FinNFA

universe u u₁ u₂ v w

section AtomChains

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {V : Type w}

/-- Single step in a `FinNFA` atom refinement chain from state `q` to state `q'`: either the full
point-to-point sublanguage `M.sublanguage q q'`, a singleton forward letter `{[.fwd a]}` accepted
from `q` to `q'`, or a singleton backward letter `{[.bwd a]}` accepted from `q` to `q'`. -/
def AtomStep (M : FinNFA (TwoWayLetter A)) (q : Fin M.stateCount)
    (L : Language (TwoWayLetter A)) (q' : Fin M.stateCount) : Prop :=
  L = M.sublanguage q q' ∨
    (∃ a : A, L = {[TwoWayLetter.fwd a]} ∧ [TwoWayLetter.fwd a] ∈ M.sublanguage q q') ∨
    (∃ a : A, L = {[TwoWayLetter.bwd a]} ∧ [TwoWayLetter.bwd a] ∈ M.sublanguage q q')

/-- Definitional unfolding of `PaperLib.FinNFA.AtomStep`. -/
theorem atomStep_def (M : FinNFA (TwoWayLetter A)) (q : Fin M.stateCount)
    (L : Language (TwoWayLetter A)) (q' : Fin M.stateCount) :
    AtomStep M q L q' =
      (L = M.sublanguage q q' ∨
        (∃ a : A, L = {[TwoWayLetter.fwd a]} ∧ [TwoWayLetter.fwd a] ∈ M.sublanguage q q') ∨
        (∃ a : A, L = {[TwoWayLetter.bwd a]} ∧ [TwoWayLetter.bwd a] ∈ M.sublanguage q q')) := by rfl

@[grind =]
theorem atomStep_iff (M : FinNFA (TwoWayLetter A)) (q : Fin M.stateCount)
    (L : Language (TwoWayLetter A)) (q' : Fin M.stateCount) :
    AtomStep M q L q' ↔
      L = M.sublanguage q q' ∨
        (∃ a : A, L = {[TwoWayLetter.fwd a]} ∧ [TwoWayLetter.fwd a] ∈ M.sublanguage q q') ∨
        (∃ a : A, L = {[TwoWayLetter.bwd a]} ∧ [TwoWayLetter.bwd a] ∈ M.sublanguage q q') := by rfl

/-- Constructor for a full sublanguage step in `PaperLib.FinNFA.AtomStep`. -/
theorem AtomStep.sublanguage (M : FinNFA (TwoWayLetter A)) (q q' : Fin M.stateCount) :
    AtomStep M q (M.sublanguage q q') q' := Or.inl rfl

/-- Constructor for a forward singleton step in `PaperLib.FinNFA.AtomStep`. -/
theorem AtomStep.fwd {M : FinNFA (TwoWayLetter A)} {q q' : Fin M.stateCount} {a : A}
    (h : [TwoWayLetter.fwd a] ∈ M.sublanguage q q') :
    AtomStep M q {[TwoWayLetter.fwd a]} q' := Or.inr (Or.inl ⟨a, rfl, h⟩)

/-- Constructor for a backward singleton step in `PaperLib.FinNFA.AtomStep`. -/
theorem AtomStep.bwd {M : FinNFA (TwoWayLetter A)} {q q' : Fin M.stateCount} {a : A}
    (h : [TwoWayLetter.bwd a] ∈ M.sublanguage q q') :
    AtomStep M q {[TwoWayLetter.bwd a]} q' := Or.inr (Or.inr ⟨a, rfl, h⟩)

/-- Every `AtomStep M q L q'` satisfies `L ≤ M.sublanguage q q'`. -/
theorem AtomStep.le_sublanguage {M : FinNFA (TwoWayLetter A)} {q q' : Fin M.stateCount}
    {L : Language (TwoWayLetter A)} (h : AtomStep M q L q') :
    L ≤ M.sublanguage q q' := by
  rcases h with rfl | ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
  · exact le_rfl
  · exact Set.singleton_subset_iff.mpr ha
  · exact Set.singleton_subset_iff.mpr ha

/-- Inductive chain `AtomChain M q₀ x chain y qₙ` of `1 ≤ chain.length` steps refining a run
from state `q₀` to `qₙ` in `M` into a list of regular path atoms connecting `x` to `y`. -/
inductive AtomChain (M : FinNFA (TwoWayLetter A)) :
    Fin M.stateCount → Var → List (Var × Language (TwoWayLetter A) × Var) →
    Var → Fin M.stateCount → Prop
  | single {q₀ q₁ : Fin M.stateCount} {x y : Var} {L : Language (TwoWayLetter A)} :
      AtomStep M q₀ L q₁ →
      AtomChain M q₀ x [(x, L, y)] y q₁
  | cons {q₀ q₁ q₂ : Fin M.stateCount} {x y z : Var} {L : Language (TwoWayLetter A)}
      {chain : List (Var × Language (TwoWayLetter A) × Var)} :
      AtomStep M q₀ L q₁ →
      AtomChain M q₁ y chain z q₂ →
      AtomChain M q₀ x ((x, L, y) :: chain) z q₂

/-- Every `AtomChain` has at least one atom (`1 ≤ chain.length`). -/
theorem AtomChain.one_le_length {M : FinNFA (TwoWayLetter A)}
    {q₀ qₙ : Fin M.stateCount} {x y : Var}
    {chain : List (Var × Language (TwoWayLetter A) × Var)}
    (h : AtomChain M q₀ x chain y qₙ) : 1 ≤ chain.length := by
  cases h with
  | single _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Concatenation of two `AtomChain`s sharing their intermediate endpoint variable and state. -/
theorem AtomChain.append {M : FinNFA (TwoWayLetter A)}
    {q₀ q₁ q₂ : Fin M.stateCount} {x y z : Var}
    {c₁ c₂ : List (Var × Language (TwoWayLetter A) × Var)}
    (h₁ : AtomChain M q₀ x c₁ y q₁) (h₂ : AtomChain M q₁ y c₂ z q₂) :
    AtomChain M q₀ x (c₁ ++ c₂) z q₂ := by
  induction h₁ with
  | single hs => exact AtomChain.cons hs h₂
  | cons hs _ ih => exact AtomChain.cons hs (ih h₂)

/-- Renaming variables along `f : Var₁ → Var₂` preserves `AtomChain`. -/
theorem AtomChain.mapVars {M : FinNFA (TwoWayLetter A)} (f : Var₁ → Var₂)
    {q₀ qₙ : Fin M.stateCount} {x y : Var₁}
    {chain : List (Var₁ × Language (TwoWayLetter A) × Var₁)}
    (h : AtomChain M q₀ x chain y qₙ) :
    AtomChain M q₀ (f x) (chain.map fun a ↦ (f a.1, a.2.1, f a.2.2)) (f y) qₙ := by
  induction h with
  | single hs => exact AtomChain.single hs
  | cons hs _ ih => exact AtomChain.cons hs ih

/-- Soundness of `AtomChain`: if every atom in `chain` is satisfied under `μ` in `G.twoWay`, then
`G.twoWay.PathInLang (M.sublanguage q₀ qₙ) (μ x) (μ y)` holds. -/
theorem AtomChain.pathWord {M : FinNFA (TwoWayLetter A)}
    {q₀ qₙ : Fin M.stateCount} {x y : Var}
    {chain : List (Var × Language (TwoWayLetter A) × Var)}
    (h : AtomChain M q₀ x chain y qₙ)
    {G : ModelTheory.GraphDatabase V A} {μ : Var → V}
    (hchain : ∀ atom ∈ chain, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)) :
    G.twoWay.PathInLang (M.sublanguage q₀ qₙ) (μ x) (μ y) := by
  induction h with
  | single hs => exact (hchain _ List.mem_cons_self).mono hs.le_sublanguage
  | @cons q₀ q₁ q₂ x r z L chain hs _ ih =>
    have hfirst : G.twoWay.PathInLang (M.sublanguage q₀ q₁) (μ x) (μ r) :=
      (hchain (x, L, r) List.mem_cons_self).mono hs.le_sublanguage
    have hrest : G.twoWay.PathInLang (M.sublanguage q₁ q₂) (μ r) (μ z) :=
      ih fun atom hatom ↦ hchain atom (List.mem_cons_of_mem _ hatom)
    exact (hfirst.trans_mul hrest).mono (M.sublanguage_mul_le q₀ q₁ q₂)

/-- Condensing a contiguous subchain `mid` between `(u, q₁)` and `(v, q₂)` into the single
point-to-point sublanguage atom `(u, M.sublanguage q₁ q₂, v)` preserves `AtomChain` and does not
increase chain length. -/
theorem AtomChain.condense {M : FinNFA (TwoWayLetter A)}
    {q₀ q₁ q₂ qₙ : Fin M.stateCount} {x u v y : Var}
    {pre mid suf : List (Var × Language (TwoWayLetter A) × Var)}
    (hpre : (pre = [] ∧ q₀ = q₁ ∧ x = u) ∨ AtomChain M q₀ x pre u q₁)
    (hmid : AtomChain M q₁ u mid v q₂)
    (hsuf : (suf = [] ∧ q₂ = qₙ ∧ v = y) ∨ AtomChain M q₂ v suf y qₙ) :
    AtomChain M q₀ x (pre ++ [(u, M.sublanguage q₁ q₂, v)] ++ suf) y qₙ ∧
      (pre ++ [(u, M.sublanguage q₁ q₂, v)] ++ suf).length ≤ (pre ++ mid ++ suf).length := by
  have hsingle : AtomChain M q₁ u [(u, M.sublanguage q₁ q₂, v)] v q₂ :=
    AtomChain.single (AtomStep.sublanguage M q₁ q₂)
  have hpm : AtomChain M q₀ x (pre ++ [(u, M.sublanguage q₁ q₂, v)]) v q₂ := by
    rcases hpre with ⟨rfl, rfl, rfl⟩ | hpre'
    · exact hsingle
    · exact hpre'.append hsingle
  have hpms : AtomChain M q₀ x (pre ++ [(u, M.sublanguage q₁ q₂, v)] ++ suf) y qₙ := by
    rcases hsuf with ⟨rfl, rfl, rfl⟩ | hsuf'
    · simpa using hpm
    · exact hpm.append hsuf'
  have hlen_mid : 1 ≤ mid.length := hmid.one_le_length
  have hlen :
      (pre ++ [(u, M.sublanguage q₁ q₂, v)] ++ suf).length ≤ (pre ++ mid ++ suf).length := by
    simp only [List.length_append, List.length_singleton]; omega
  exact ⟨hpms, hlen⟩

/-- Condensing an entire `AtomChain` into a single sublanguage atom `[(x, M.sublanguage q₀ qₙ, y)]`.
-/
theorem AtomChain.condense_full {M : FinNFA (TwoWayLetter A)}
    {q₀ qₙ : Fin M.stateCount} {x y : Var}
    {chain : List (Var × Language (TwoWayLetter A) × Var)}
    (_h : AtomChain M q₀ x chain y qₙ) :
    AtomChain M q₀ x [(x, M.sublanguage q₀ qₙ, y)] y qₙ :=
  AtomChain.single (AtomStep.sublanguage M q₀ qₙ)

/-- Query-containment soundness for subchain condensation: replacing a contiguous `AtomChain`
`mid` between `(u, q₁)` and `(v, q₂)` inside any `C2RPQ` by the single atom
`(u, M.sublanguage q₁ q₂, v)` yields a containing query. -/
theorem AtomChain.condense_contained {M : FinNFA (TwoWayLetter A)}
    {q₁ q₂ : Fin M.stateCount} {u v : Var}
    {mid : List (Var × Language (TwoWayLetter A) × Var)}
    (hmid : AtomChain M q₁ u mid v q₂) {n : ℕ} (outVars : Fin n → Var)
    (before after : List (Var × Language (TwoWayLetter A) × Var)) :
    PaperLib.ModelTheory.C2RPQ.Contained.{u, u, v, w}
      { outVars := outVars, atoms := before ++ mid ++ after }
      { outVars := outVars, atoms := before ++ [(u, M.sublanguage q₁ q₂, v)] ++ after } := by
  rw [PaperLib.ModelTheory.C2RPQ.contained_iff]
  intro V _ G ans hsat
  rw [PaperLib.ModelTheory.C2RPQ.satisfies_iff] at hsat ⊢
  obtain ⟨μ, hout, hsat⟩ := hsat
  refine ⟨μ, hout, fun atom hatom ↦ ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hatom
  rcases hatom with (hb | rfl) | ha
  · exact hsat atom (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hb))))
  · exact hmid.pathWord fun a ha ↦
      hsat a (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha))))
  · exact hsat atom (List.mem_append.mpr (Or.inr ha))

end AtomChains

end PaperLib.FinNFA

open ModelTheory

namespace PaperLib.ModelTheory

universe u u₁ u₂ u₃ v w

namespace C2RPQ

section StrongOntoAndRestrict

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {V : Type w} {n : ℕ}

namespace Hom

/-- Strong-onto property relative to occurring variables: every variable in `γ₂.vars` is the
image of some variable in `γ₁.vars`, and every atom in `γ₂.atoms` is the image of some atom in
`γ₁.atoms`. -/
def IsStrongOntoVars {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) : Prop :=
  (∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y) ∧
    ∀ atom₂ ∈ γ₂.atoms, ∃ atom₁ ∈ γ₁.atoms, (h atom₁.1, atom₁.2.1, h atom₁.2.2) = atom₂

/-- Definitional unfolding of `C2RPQ.Hom.IsStrongOntoVars`. -/
theorem isStrongOntoVars_def {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) :
    h.IsStrongOntoVars =
      ((∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y) ∧
        ∀ atom₂ ∈ γ₂.atoms, ∃ atom₁ ∈ γ₁.atoms, (h atom₁.1, atom₁.2.1, h atom₁.2.2) = atom₂) := by
  rfl

@[grind =]
theorem isStrongOntoVars_iff {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) :
    h.IsStrongOntoVars ↔
      (∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y) ∧
        ∀ atom₂ ∈ γ₂.atoms, ∃ atom₁ ∈ γ₁.atoms, (h atom₁.1, atom₁.2.1, h atom₁.2.2) = atom₂ := by
  rfl

/-- Every `IsStrongOnto` homomorphism is `IsStrongOntoVars`. -/
theorem IsStrongOnto.isStrongOntoVars {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    {h : γ₁.Hom γ₂} (hs : h.IsStrongOnto) : h.IsStrongOntoVars := by
  rw [Hom.isStrongOnto_iff] at hs
  exact hs

/-- Containment reversal along a strong-onto-variables homomorphism `h : γ₁.Hom γ₂`:
`γ₂` is contained in `γ₁`. -/
theorem IsStrongOntoVars.contained {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    {h : γ₁.Hom γ₂} (_hs : h.IsStrongOntoVars) :
    Contained.{u₂, u₁, v, w} γ₂ γ₁ := by
  rw [contained_iff]; intro V _ G u h₂; exact h.satisfies h₂

end Hom

/-- Restricts the variable type of `γ : C2RPQ Var A n` to its finite occurring variable support
`{v : Var // v ∈ γ.vars}`. -/
def restrictVars (γ : C2RPQ Var A n) : C2RPQ {v : Var // v ∈ γ.vars} A n where
  outVars i := ⟨γ.outVars i, γ.outVars_mem_vars i⟩
  atoms := γ.atoms.attach.map fun ⟨atom, hatom⟩ ↦
    (⟨atom.1, γ.fst_mem_vars hatom⟩, atom.2.1, ⟨atom.2.2, γ.snd_mem_vars hatom⟩)

/-- Definitional unfolding of `C2RPQ.restrictVars`. -/
theorem restrictVars_def (γ : C2RPQ Var A n) :
    γ.restrictVars =
      { outVars := fun i ↦ ⟨γ.outVars i, γ.outVars_mem_vars i⟩
        atoms := γ.atoms.attach.map fun ⟨atom, hatom⟩ ↦
          (⟨atom.1, γ.fst_mem_vars hatom⟩, atom.2.1, ⟨atom.2.2, γ.snd_mem_vars hatom⟩) } := by rfl

@[simp]
theorem restrictVars_outVars (γ : C2RPQ Var A n) (i : Fin n) :
    γ.restrictVars.outVars i = ⟨γ.outVars i, γ.outVars_mem_vars i⟩ := by rfl

@[simp]
theorem restrictVars_atoms (γ : C2RPQ Var A n) :
    γ.restrictVars.atoms =
      γ.atoms.attach.map fun ⟨atom, hatom⟩ ↦
        (⟨atom.1, γ.fst_mem_vars hatom⟩, atom.2.1, ⟨atom.2.2, γ.snd_mem_vars hatom⟩) := by rfl

/-- Atom membership characterization for `C2RPQ.restrictVars`. -/
@[grind =]
theorem mem_restrictVars_atoms_iff (γ : C2RPQ Var A n)
    (atom : {v : Var // v ∈ γ.vars} × Language (TwoWayLetter A) × {v : Var // v ∈ γ.vars}) :
    atom ∈ γ.restrictVars.atoms ↔ (atom.1.1, atom.2.1, atom.2.2.1) ∈ γ.atoms := by
  rw [restrictVars_atoms, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha⟩, -, rfl⟩; exact ha
  · intro ha
    refine ⟨⟨(atom.1.1, atom.2.1, atom.2.2.1), ha⟩, List.mem_attach _ _, ?_⟩
    rcases atom with ⟨⟨x, hx⟩, L, ⟨y, hy⟩⟩; rfl

@[simp]
theorem restrictVars_vars (γ : C2RPQ Var A n) : γ.restrictVars.vars = Set.univ := by
  ext ⟨x, hx⟩
  simp only [mem_vars_iff, restrictVars_outVars, Set.mem_univ, iff_true]
  rcases (mem_vars_iff γ x).mp hx with ⟨i, rfl⟩ | ⟨atom, hatom, hxy⟩
  · exact Or.inl ⟨i, rfl⟩
  · refine Or.inr ⟨(⟨atom.1, γ.fst_mem_vars hatom⟩, atom.2.1, ⟨atom.2.2, γ.snd_mem_vars hatom⟩),
      (mem_restrictVars_atoms_iff γ _).mpr hatom, ?_⟩
    rcases hxy with rfl | rfl <;> simp

/-- Mapping `γ.restrictVars` back along `Subtype.val` recovers `γ` identically. -/
theorem restrictVars_mapVars_val (γ : C2RPQ Var A n) :
    γ.restrictVars.mapVars Subtype.val = γ := by
  apply C2RPQ.ext
  · ext i; rw [mapVars_outVars, restrictVars_outVars]
  · rw [mapVars_atoms, restrictVars_atoms, List.map_map]
    trans List.map Subtype.val γ.atoms.attach
    · refine List.map_congr_left fun ⟨_, _⟩ _ ↦ rfl
    · exact (List.attach_map_val (l := γ.atoms) (f := id)).trans (List.map_id' γ.atoms)

/-- Satisfaction is preserved under restricting variables to occurring variables. -/
theorem restrictVars_satisfies_iff [Nonempty V] (γ : C2RPQ Var A n) (G : GraphDatabase V A)
    (u : Fin n → V) :
    γ.restrictVars.Satisfies G u ↔ γ.Satisfies G u := by
  classical
  simp only [satisfies_iff, restrictVars_outVars, mem_restrictVars_atoms_iff]
  constructor
  · rintro ⟨μ, hout, hatoms⟩
    refine ⟨fun x ↦ if hx : x ∈ γ.vars then μ ⟨x, hx⟩ else Classical.arbitrary V,
      fun i ↦ ?_, fun atom hatom ↦ ?_⟩
    · simp only [γ.outVars_mem_vars i, ↓reduceDIte]; exact hout i
    · simp only [γ.fst_mem_vars hatom, γ.snd_mem_vars hatom, ↓reduceDIte]
      exact hatoms (⟨atom.1, γ.fst_mem_vars hatom⟩, atom.2.1, ⟨atom.2.2, γ.snd_mem_vars hatom⟩)
        hatom
  · rintro ⟨μ, hout, hatoms⟩
    exact ⟨fun x ↦ μ x.1, hout, fun atom hatom ↦ hatoms _ hatom⟩

/-- Restricting `γ` to its occurring variables preserves semantic equivalence across all nonempty
databases. -/
theorem restrictVars_semEquiv (γ : C2RPQ Var A n) :
    SemEquiv.{u, u, v, w} γ.restrictVars γ := by
  rw [semEquiv_iff, contained_iff, contained_iff]
  exact ⟨fun _ _ G u h ↦ (restrictVars_satisfies_iff γ G u).mp h,
    fun _ _ G u h ↦ (restrictVars_satisfies_iff γ G u).mpr h⟩

/-- `γ.restrictVars` has the same syntactic treewidth bound `HasTreewidthLe k` as `γ`. -/
theorem restrictVars_hasTreewidthLe_iff (γ : C2RPQ Var A n) (k : ℕ) :
    γ.restrictVars.HasTreewidthLe k ↔ γ.HasTreewidthLe k := by
  have h := mapVars_hasTreewidthLe_iff (Subtype.val_injective : Function.Injective
    (Subtype.val : {v : Var // v ∈ γ.vars} → Var)) γ.restrictVars k
  rw [restrictVars_mapVars_val] at h; exact h.symm

/-- `γ.restrictVars` has the same syntactic pathwidth bound `HasPathwidthLe k` as `γ`. -/
theorem restrictVars_hasPathwidthLe_iff (γ : C2RPQ Var A n) (k : ℕ) :
    γ.restrictVars.HasPathwidthLe k ↔ γ.HasPathwidthLe k := by
  have h := mapVars_hasPathwidthLe_iff (Subtype.val_injective : Function.Injective
    (Subtype.val : {v : Var // v ∈ γ.vars} → Var)) γ.restrictVars k
  rw [restrictVars_mapVars_val] at h; exact h.symm

/-- Restricting a homomorphism `h : γ₁.Hom γ₂` to occurring variable subtypes yields a homomorphism
`γ₁.restrictVars.Hom γ₂.restrictVars`. -/
def Hom.restrictVars {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) :
    γ₁.restrictVars.Hom γ₂.restrictVars where
  toFun x := ⟨h x.1, by
    rcases (mem_vars_iff γ₁ x.1).mp x.2 with ⟨i, hi⟩ | ⟨atom, hatom, hxy⟩
    · have hmap : h (γ₁.outVars i) = γ₂.outVars i := h.map_outVars i
      rw [← hi, hmap]; exact γ₂.outVars_mem_vars i
    · have hatom₂ := h.map_atoms atom hatom
      rcases hxy with hxy | hxy
      · rw [hxy]; exact γ₂.fst_mem_vars hatom₂
      · rw [hxy]; exact γ₂.snd_mem_vars hatom₂⟩
  map_outVars i := Subtype.ext (h.map_outVars i)
  map_atoms atom hatom := by
    rw [mem_restrictVars_atoms_iff] at hatom ⊢; exact h.map_atoms _ hatom

theorem Hom.restrictVars_coe {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂)
    (x : {v : Var₁ // v ∈ γ₁.vars}) :
    ((h.restrictVars x : {v : Var₂ // v ∈ γ₂.vars}) : Var₂) = h x.1 := by rfl

/-- Definitional unfolding of `C2RPQ.Hom.restrictVars`. -/
theorem Hom.restrictVars_def {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) :
    h.restrictVars =
      { toFun := fun x ↦ ⟨h x.1, h.restrictVars_coe x ▸ (h.restrictVars x).2⟩
        map_outVars := fun i ↦ Subtype.ext (by
          simp only [restrictVars_outVars]; exact h.map_outVars i)
        map_atoms := fun atom hatom ↦
          (mem_restrictVars_atoms_iff γ₂ _).mpr
            (h.map_atoms _ ((mem_restrictVars_atoms_iff γ₁ _).mp hatom)) } := by rfl

@[simp, grind =]
theorem Hom.restrictVars_apply {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂)
    (x : {v : Var₁ // v ∈ γ₁.vars}) :
    h.restrictVars x = ⟨h x.1, h.restrictVars_coe x ▸ (h.restrictVars x).2⟩ := by rfl

/-- `h.IsStrongOntoVars` holds iff `h.restrictVars` is `IsStrongOnto`. -/
theorem Hom.isStrongOntoVars_iff_restrictVars {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    (h : γ₁.Hom γ₂) : h.IsStrongOntoVars ↔ h.restrictVars.IsStrongOnto := by
  rw [Hom.isStrongOnto_iff]
  constructor
  · rintro ⟨hvars, hatoms⟩
    refine ⟨fun ⟨y, hy⟩ _ ↦ ?_, fun atom₂ hatom₂ ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hvars y hy
      exact ⟨⟨x, hx⟩, (restrictVars_vars γ₁).symm ▸ Set.mem_univ _, Subtype.ext rfl⟩
    · rw [mem_restrictVars_atoms_iff] at hatom₂
      obtain ⟨atom₁, hatom₁, heq⟩ := hatoms _ hatom₂
      refine ⟨(⟨atom₁.1, γ₁.fst_mem_vars hatom₁⟩, atom₁.2.1, ⟨atom₁.2.2, γ₁.snd_mem_vars hatom₁⟩),
        (mem_restrictVars_atoms_iff γ₁ _).mpr hatom₁, ?_⟩
      rcases atom₂ with ⟨⟨u, hu⟩, L, ⟨v, hv⟩⟩
      simp only [Hom.restrictVars_apply, Prod.mk.injEq, Subtype.ext_iff] at heq ⊢
      exact ⟨heq.1, heq.2.1, heq.2.2⟩
  · rintro ⟨hsurj, hatoms⟩
    refine ⟨fun y hy ↦ ?_, fun atom₂ hatom₂ ↦ ?_⟩
    · obtain ⟨⟨x, hx⟩, -, hxy⟩ := hsurj ⟨y, hy⟩ ((restrictVars_vars γ₂).symm ▸ Set.mem_univ _)
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
    · obtain ⟨atom₁, hatom₁, heq⟩ :=
        hatoms (⟨atom₂.1, γ₂.fst_mem_vars hatom₂⟩, atom₂.2.1, ⟨atom₂.2.2, γ₂.snd_mem_vars hatom₂⟩)
          ((mem_restrictVars_atoms_iff γ₂ _).mpr hatom₂)
      rw [mem_restrictVars_atoms_iff] at hatom₁
      refine ⟨(atom₁.1.1, atom₁.2.1, atom₁.2.2.1), hatom₁, ?_⟩
      simp only [Hom.restrictVars_apply, Prod.mk.injEq, Subtype.ext_iff] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)

end StrongOntoAndRestrict

end C2RPQ

section EqualityCollapse

variable {Var : Type u} {A : Type v} {V : Type w} {n : ℕ}

/-- A `C2RPQ` augmented with a finite list of variable equality atoms `(x, y)`. -/
@[ext]
structure EqC2RPQ (Var : Type u) (A : Type v) (n : ℕ) : Type (max u v) where
  /-- Underlying `C2RPQ` of regular path atoms and output variables. -/
  base : C2RPQ Var A n
  /-- Conjunction of equality atoms `x = y`. -/
  eqAtoms : List (Var × Var)

namespace EqC2RPQ

/-- Equivalence relation on `Var` generated by the equality atoms `γ.eqAtoms`. -/
def Rel (γ : EqC2RPQ Var A n) : Var → Var → Prop :=
  Relation.EqvGen fun x y ↦ (x, y) ∈ γ.eqAtoms

/-- Definitional unfolding of `EqC2RPQ.Rel`. -/
theorem rel_def (γ : EqC2RPQ Var A n) :
    γ.Rel = Relation.EqvGen fun x y ↦ (x, y) ∈ γ.eqAtoms := by rfl

/-- Reflexivity of `EqC2RPQ.Rel`. -/
theorem rel_refl (γ : EqC2RPQ Var A n) (x : Var) : γ.Rel x x := Relation.EqvGen.refl x

/-- Symmetry of `EqC2RPQ.Rel`. -/
theorem rel_symm (γ : EqC2RPQ Var A n) {x y : Var} (h : γ.Rel x y) : γ.Rel y x :=
  Relation.EqvGen.symm x y h

/-- Transitivity of `EqC2RPQ.Rel`. -/
theorem rel_trans (γ : EqC2RPQ Var A n) {x y z : Var} (hxy : γ.Rel x y) (hyz : γ.Rel y z) :
    γ.Rel x z := Relation.EqvGen.trans x y z hxy hyz

/-- Every equality atom `(x, y) ∈ γ.eqAtoms` induces `γ.Rel x y`. -/
theorem rel_of_mem (γ : EqC2RPQ Var A n) {x y : Var} (h : (x, y) ∈ γ.eqAtoms) : γ.Rel x y :=
  Relation.EqvGen.rel x y h

/-- Characterization of equality in `Quot γ.Rel` via `γ.Rel`. -/
theorem quot_mk_eq_iff (γ : EqC2RPQ Var A n) (x y : Var) :
    Quot.mk γ.Rel x = Quot.mk γ.Rel y ↔ γ.Rel x y := by
  constructor
  · intro h
    have heq := Quot.eq.mp h
    clear h
    induction heq with
    | rel _ _ hrel => exact hrel
    | refl _ => exact γ.rel_refl _
    | symm _ _ _ ih => exact γ.rel_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact γ.rel_trans ih₁ ih₂
  · exact Quot.sound

/-- Quotient collapse of `γ : EqC2RPQ Var A n` into a `C2RPQ (Quot γ.Rel) A n`. -/
def collapse (γ : EqC2RPQ Var A n) : C2RPQ (Quot γ.Rel) A n := γ.base.mapVars (Quot.mk γ.Rel)

/-- Definitional unfolding of `EqC2RPQ.collapse`. -/
theorem collapse_def (γ : EqC2RPQ Var A n) : γ.collapse = γ.base.mapVars (Quot.mk γ.Rel) := by rfl

@[simp]
theorem collapse_outVars (γ : EqC2RPQ Var A n) (i : Fin n) :
    γ.collapse.outVars i = Quot.mk γ.Rel (γ.base.outVars i) := by
  rw [collapse_def, C2RPQ.mapVars_outVars]

@[simp]
theorem collapse_atoms (γ : EqC2RPQ Var A n) :
    γ.collapse.atoms =
      γ.base.atoms.map fun atom ↦ (Quot.mk γ.Rel atom.1, atom.2.1, Quot.mk γ.Rel atom.2.2) := by
  rw [collapse_def, C2RPQ.mapVars_atoms]

/-- Semantics of `γ : EqC2RPQ Var A n` on a graph database `G` at answer tuple `u`: existence of a
valuation `μ` satisfying `γ.base` and all equality atoms `μ p.1 = μ p.2`. -/
def Satisfies (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) : Prop :=
  ∃ μ : Var → V,
    (∀ i : Fin n, μ (γ.base.outVars i) = u i) ∧
      (∀ atom ∈ γ.base.atoms, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)) ∧
      ∀ p ∈ γ.eqAtoms, μ p.1 = μ p.2

/-- Definitional unfolding of `EqC2RPQ.Satisfies`. -/
theorem satisfies_def (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    γ.Satisfies G u =
      ∃ μ : Var → V,
        (∀ i : Fin n, μ (γ.base.outVars i) = u i) ∧
          (∀ atom ∈ γ.base.atoms, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)) ∧
          ∀ p ∈ γ.eqAtoms, μ p.1 = μ p.2 := by rfl

@[grind =]
theorem satisfies_iff (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    γ.Satisfies G u ↔
      ∃ μ : Var → V,
        (∀ i : Fin n, μ (γ.base.outVars i) = u i) ∧
          (∀ atom ∈ γ.base.atoms, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)) ∧
          ∀ p ∈ γ.eqAtoms, μ p.1 = μ p.2 := by rfl

/-- Evaluation relation `{u | γ.Satisfies G u}` of `γ : EqC2RPQ Var A n` on `G`. -/
def eval (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) : Set (Fin n → V) := {u | γ.Satisfies G u}

/-- Definitional unfolding of `EqC2RPQ.eval`. -/
theorem eval_def (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) :
    γ.eval G = {u | γ.Satisfies G u} := by rfl

@[simp, grind =]
theorem mem_eval_iff (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    u ∈ γ.eval G ↔ γ.Satisfies G u := by rfl

/-- Quotient collapse `γ.collapse` has identical satisfaction semantics to `γ`. -/
theorem collapse_satisfies_iff (γ : EqC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    γ.collapse.Satisfies G u ↔ γ.Satisfies G u := by
  simp only [C2RPQ.satisfies_iff, satisfies_iff, collapse_outVars, collapse_atoms, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨μq, hout, hatoms⟩
    refine ⟨fun x ↦ μq (Quot.mk γ.Rel x), hout, hatoms, fun ⟨x, y⟩ hxy ↦ ?_⟩
    dsimp only; rw [Quot.sound (γ.rel_of_mem hxy)]
  · rintro ⟨μ, hout, hatoms, heqs⟩
    have hrel : ∀ ⦃x y : Var⦄, γ.Rel x y → μ x = μ y := fun x y h ↦ by
      induction h with
      | rel a b hab => exact heqs (a, b) hab
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact ⟨Quot.lift μ hrel, hout, hatoms⟩

private lemma quot_eq_of_eqAtoms_nil {Var' : Type u₁} {A' : Type v} {n' : ℕ}
    (γeq : EqC2RPQ Var' A' n') (heq : γeq.eqAtoms = []) :
    ∀ ⦃u v : Var'⦄, Quot.mk γeq.Rel u = Quot.mk γeq.Rel v → u = v := by
  intro u v huv
  have hrel := (EqC2RPQ.quot_mk_eq_iff γeq u v).mp huv
  clear huv
  induction hrel with
  | rel a b hab => rw [heq] at hab; cases hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end EqC2RPQ

end EqualityCollapse

section Refinements

namespace EffectiveC2RPQ

variable {Var : Type u} {A : Type v} {V : Type w} {n : ℕ}

/-- A single `EffectiveC2RPQ` atom `(x, M, y)` refines with chain length bound `m` into
`(chain, eqs)` if either `[] ∈ M.accepts` with `chain = []` and `eqs = [(x, y)]`, or `eqs = []`,
`chain.length ≤ m`, and `chain` is a `PaperLib.FinNFA.AtomChain` from a start state of `M` to an
accepting state of `M`. -/
def IsAtomRefinementLe {Var' : Type u₁} (m : ℕ)
    (eatom : Var' × FinNFA (TwoWayLetter A) × Var')
    (chain : List (Var' × Language (TwoWayLetter A) × Var'))
    (eqs : List (Var' × Var')) : Prop :=
  (([] : List (TwoWayLetter A)) ∈ eatom.2.1.accepts ∧
      chain = [] ∧ eqs = [(eatom.1, eatom.2.2)]) ∨
    (eqs = [] ∧ chain.length ≤ m ∧
      ∃ q₀ ∈ eatom.2.1.start, ∃ qₙ ∈ eatom.2.1.accept,
        PaperLib.FinNFA.AtomChain eatom.2.1 q₀ eatom.1 chain eatom.2.2 qₙ)

/-- Definitional unfolding of `EffectiveC2RPQ.IsAtomRefinementLe`. -/
theorem isAtomRefinementLe_def {Var' : Type u₁} (m : ℕ)
    (eatom : Var' × FinNFA (TwoWayLetter A) × Var')
    (chain : List (Var' × Language (TwoWayLetter A) × Var'))
    (eqs : List (Var' × Var')) :
    IsAtomRefinementLe m eatom chain eqs =
      ((([] : List (TwoWayLetter A)) ∈ eatom.2.1.accepts ∧
          chain = [] ∧ eqs = [(eatom.1, eatom.2.2)]) ∨
        (eqs = [] ∧ chain.length ≤ m ∧
          ∃ q₀ ∈ eatom.2.1.start, ∃ qₙ ∈ eatom.2.1.accept,
            PaperLib.FinNFA.AtomChain eatom.2.1 q₀ eatom.1 chain eatom.2.2 qₙ)) := by rfl

@[grind =]
theorem isAtomRefinementLe_iff {Var' : Type u₁} (m : ℕ)
    (eatom : Var' × FinNFA (TwoWayLetter A) × Var')
    (chain : List (Var' × Language (TwoWayLetter A) × Var'))
    (eqs : List (Var' × Var')) :
    IsAtomRefinementLe m eatom chain eqs ↔
      (([] : List (TwoWayLetter A)) ∈ eatom.2.1.accepts ∧
          chain = [] ∧ eqs = [(eatom.1, eatom.2.2)]) ∨
        (eqs = [] ∧ chain.length ≤ m ∧
          ∃ q₀ ∈ eatom.2.1.start, ∃ qₙ ∈ eatom.2.1.accept,
            PaperLib.FinNFA.AtomChain eatom.2.1 q₀ eatom.1 chain eatom.2.2 qₙ) := by rfl

/-- Monotonicity of `IsAtomRefinementLe` in the chain-length bound `m`. -/
theorem IsAtomRefinementLe.mono {Var' : Type u₁} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {eatom : Var' × FinNFA (TwoWayLetter A) × Var'}
    {chain : List (Var' × Language (TwoWayLetter A) × Var')} {eqs : List (Var' × Var')}
    (h : IsAtomRefinementLe m₁ eatom chain eqs) :
    IsAtomRefinementLe m₂ eatom chain eqs := by
  rcases h with h0 | ⟨heqs, hlen, hchain⟩
  · exact Or.inl h0
  · exact Or.inr ⟨heqs, hlen.trans hm, hchain⟩

/-- `ρ : C2RPQ (Var ⊕ ℕ) A n` is a refinement of `E : EffectiveC2RPQ Var A n` of atom-chain length
at most `m` if `ρ` arises by refining each atom of `E` within length bound `m` using fresh,
pairwise distinct intermediate variables in `Sum.inr`, collapsing the generated equality atoms via
`EqC2RPQ.collapse`, and injectively mapping quotient variables into `Var ⊕ ℕ`. -/
def IsRefinementLe (E : EffectiveC2RPQ Var A n) (m : ℕ) (ρ : C2RPQ (Var ⊕ ℕ) A n) : Prop :=
  ∃ (γeq : EqC2RPQ (Var ⊕ ℕ) A n) (f : Quot γeq.Rel → Var ⊕ ℕ),
    Function.Injective f ∧
    ρ = γeq.collapse.mapVars f ∧
    γeq.base.outVars = Sum.inl ∘ E.outVars ∧
    ∃ pieces : List
        (List ((Var ⊕ ℕ) × Language (TwoWayLetter A) × (Var ⊕ ℕ)) ×
          List ((Var ⊕ ℕ) × (Var ⊕ ℕ))),
      γeq.base.atoms = (pieces.map Prod.fst).flatten ∧
      γeq.eqAtoms = (pieces.map Prod.snd).flatten ∧
      (∀ v ∈ (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten,
        v ∈ Set.range (Sum.inr : ℕ → Var ⊕ ℕ)) ∧
      (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten.Nodup ∧
      List.Forall₂
        (fun eatom pe ↦
          IsAtomRefinementLe m (Sum.inl eatom.1, eatom.2.1, Sum.inl eatom.2.2) pe.1 pe.2)
        E.atoms pieces

/-- Definitional unfolding of `EffectiveC2RPQ.IsRefinementLe`. -/
theorem isRefinementLe_def (E : EffectiveC2RPQ Var A n) (m : ℕ) (ρ : C2RPQ (Var ⊕ ℕ) A n) :
    E.IsRefinementLe m ρ =
      ∃ (γeq : EqC2RPQ (Var ⊕ ℕ) A n) (f : Quot γeq.Rel → Var ⊕ ℕ),
        Function.Injective f ∧
        ρ = γeq.collapse.mapVars f ∧
        γeq.base.outVars = Sum.inl ∘ E.outVars ∧
        ∃ pieces : List
            (List ((Var ⊕ ℕ) × Language (TwoWayLetter A) × (Var ⊕ ℕ)) ×
              List ((Var ⊕ ℕ) × (Var ⊕ ℕ))),
          γeq.base.atoms = (pieces.map Prod.fst).flatten ∧
          γeq.eqAtoms = (pieces.map Prod.snd).flatten ∧
          (∀ v ∈ (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten,
            v ∈ Set.range (Sum.inr : ℕ → Var ⊕ ℕ)) ∧
          (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten.Nodup ∧
          List.Forall₂
            (fun eatom pe ↦
              IsAtomRefinementLe m (Sum.inl eatom.1, eatom.2.1, Sum.inl eatom.2.2) pe.1 pe.2)
            E.atoms pieces := by rfl

@[grind =]
theorem isRefinementLe_iff (E : EffectiveC2RPQ Var A n) (m : ℕ) (ρ : C2RPQ (Var ⊕ ℕ) A n) :
    E.IsRefinementLe m ρ ↔
      ∃ (γeq : EqC2RPQ (Var ⊕ ℕ) A n) (f : Quot γeq.Rel → Var ⊕ ℕ),
        Function.Injective f ∧
        ρ = γeq.collapse.mapVars f ∧
        γeq.base.outVars = Sum.inl ∘ E.outVars ∧
        ∃ pieces : List
            (List ((Var ⊕ ℕ) × Language (TwoWayLetter A) × (Var ⊕ ℕ)) ×
              List ((Var ⊕ ℕ) × (Var ⊕ ℕ))),
          γeq.base.atoms = (pieces.map Prod.fst).flatten ∧
          γeq.eqAtoms = (pieces.map Prod.snd).flatten ∧
          (∀ v ∈ (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten,
            v ∈ Set.range (Sum.inr : ℕ → Var ⊕ ℕ)) ∧
          (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten.Nodup ∧
          List.Forall₂
            (fun eatom pe ↦
              IsAtomRefinementLe m (Sum.inl eatom.1, eatom.2.1, Sum.inl eatom.2.2) pe.1 pe.2)
            E.atoms pieces := by rfl

/-- Monotonicity of `IsRefinementLe` in the chain-length bound `m`. -/
theorem IsRefinementLe.mono {E : EffectiveC2RPQ Var A n} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {ρ : C2RPQ (Var ⊕ ℕ) A n} (h : E.IsRefinementLe m₁ ρ) : E.IsRefinementLe m₂ ρ := by
  obtain ⟨γeq, f, hfinj, hρ, hout, pieces, hatoms, heqs, hfresh, hnodup, hfa⟩ := h
  exact ⟨γeq, f, hfinj, hρ, hout, pieces, hatoms, heqs, hfresh, hnodup,
    hfa.imp fun _ _ hpe ↦ hpe.mono hm⟩

/-- `ρ : C2RPQ (Var ⊕ ℕ) A n` is a refinement of `E : EffectiveC2RPQ Var A n` if it is a refinement
of some finite atom-chain length bound `m`. -/
def IsRefinement (E : EffectiveC2RPQ Var A n) (ρ : C2RPQ (Var ⊕ ℕ) A n) : Prop :=
  ∃ m : ℕ, E.IsRefinementLe m ρ

/-- Definitional unfolding of `EffectiveC2RPQ.IsRefinement`. -/
theorem isRefinement_def (E : EffectiveC2RPQ Var A n) (ρ : C2RPQ (Var ⊕ ℕ) A n) :
    E.IsRefinement ρ = ∃ m : ℕ, E.IsRefinementLe m ρ := by rfl

@[grind =]
theorem isRefinement_iff (E : EffectiveC2RPQ Var A n) (ρ : C2RPQ (Var ⊕ ℕ) A n) :
    E.IsRefinement ρ ↔ ∃ m : ℕ, E.IsRefinementLe m ρ := by rfl

/-- Every bounded refinement is a refinement. -/
theorem IsRefinementLe.isRefinement {E : EffectiveC2RPQ Var A n} {m : ℕ}
    {ρ : C2RPQ (Var ⊕ ℕ) A n} (h : E.IsRefinementLe m ρ) : E.IsRefinement ρ := ⟨m, h⟩

/-- The set of all refinements of `E` of atom-chain length at most `m`. -/
def refinementsLe (E : EffectiveC2RPQ Var A n) (m : ℕ) : Set (C2RPQ (Var ⊕ ℕ) A n) :=
  {ρ | E.IsRefinementLe m ρ}

/-- Definitional unfolding of `EffectiveC2RPQ.refinementsLe`. -/
theorem refinementsLe_def (E : EffectiveC2RPQ Var A n) (m : ℕ) :
    E.refinementsLe m = {ρ | E.IsRefinementLe m ρ} := by rfl

@[simp, grind =]
theorem mem_refinementsLe_iff (E : EffectiveC2RPQ Var A n) (m : ℕ) (ρ : C2RPQ (Var ⊕ ℕ) A n) :
    ρ ∈ E.refinementsLe m ↔ E.IsRefinementLe m ρ := by rfl

/-- The set of all refinements of `E`. -/
def refinements (E : EffectiveC2RPQ Var A n) : Set (C2RPQ (Var ⊕ ℕ) A n) :=
  {ρ | E.IsRefinement ρ}

/-- Definitional unfolding of `EffectiveC2RPQ.refinements`. -/
theorem refinements_def (E : EffectiveC2RPQ Var A n) :
    E.refinements = {ρ | E.IsRefinement ρ} := by rfl

@[simp, grind =]
theorem mem_refinements_iff (E : EffectiveC2RPQ Var A n) (ρ : C2RPQ (Var ⊕ ℕ) A n) :
    ρ ∈ E.refinements ↔ E.IsRefinement ρ := by rfl

/-- Bounded refinements are included in all refinements. -/
theorem refinementsLe_subset_refinements (E : EffectiveC2RPQ Var A n) (m : ℕ) :
    E.refinementsLe m ⊆ E.refinements := fun _ h ↦ h.isRefinement

/-- `E.refinements` equals the union of `E.refinementsLe m` over `m : ℕ`. -/
theorem refinements_eq_iUnion (E : EffectiveC2RPQ Var A n) :
    E.refinements = ⋃ m : ℕ, E.refinementsLe m := by
  ext ρ; simp [mem_refinements_iff, mem_refinementsLe_iff, isRefinement_iff]

private lemma collapse_mapVars_satisfies {Var' : Type u₁} {A' : Type v} {V' : Type w} {n' : ℕ}
    (γeq : EqC2RPQ Var' A' n') (f : Quot γeq.Rel → Var')
    {G : GraphDatabase V' A'} {ans : Fin n' → V'}
    (h : (γeq.collapse.mapVars f).Satisfies G ans) : γeq.Satisfies G ans := by
  rw [← EqC2RPQ.collapse_satisfies_iff]
  rw [C2RPQ.satisfies_iff] at h ⊢
  obtain ⟨μ, hout, hsat⟩ := h
  refine ⟨μ ∘ f, fun i ↦ ?_, fun atom hatom ↦ ?_⟩
  · have := hout i; rwa [C2RPQ.mapVars_outVars] at this
  · exact hsat (f atom.1, atom.2.1, f atom.2.2)
      (by rw [C2RPQ.mapVars_atoms, List.mem_map]; exact ⟨atom, hatom, rfl⟩)

/-- Soundness of query refinement: every refinement `ρ` of `E` is contained in `E.toC2RPQ`. -/
theorem IsRefinement.contained {E : EffectiveC2RPQ Var A n} {ρ : C2RPQ (Var ⊕ ℕ) A n}
    (h : E.IsRefinement ρ) : C2RPQ.Contained.{u, u, v, w} ρ E.toC2RPQ := by
  rw [C2RPQ.contained_iff]
  intro V _ G ans hρ
  obtain ⟨m, γeq, f, -, rfl, hout_eq, pieces, hatoms_eq, heqs_eq, -, -, hfa⟩ := h
  obtain ⟨μ, hout, hsat, heqs⟩ := (EqC2RPQ.satisfies_iff γeq G ans).mp
    (collapse_mapVars_satisfies γeq f hρ)
  rw [C2RPQ.satisfies_iff]
  refine ⟨fun x ↦ μ (.inl x), fun i ↦ ?_, fun atom hatom ↦ ?_⟩
  · have hi := hout i; rwa [hout_eq, ← toC2RPQ_outVars] at hi
  · rw [toC2RPQ_atoms, List.mem_map] at hatom
    obtain ⟨eatom, heatom, rfl⟩ := hatom
    obtain ⟨i, hi, heq_eatom⟩ := List.getElem_of_mem heatom
    have hlen := (List.forall₂_iff_get.mp hfa).1
    have hpe := (List.forall₂_iff_get.mp hfa).2 i hi (hlen ▸ hi)
    simp only [List.get_eq_getElem] at hpe
    rw [heq_eatom] at hpe
    rcases hpe with ⟨hnil, -, hpe2⟩ | ⟨-, -, q₀, hq₀, qₙ, hqₙ, hchain⟩
    · have hmem_eq : (Sum.inl eatom.1, Sum.inl eatom.2.2) ∈ γeq.eqAtoms := by
        rw [heqs_eq, List.mem_flatten]
        exact ⟨pieces[i].2, List.mem_map_of_mem (List.getElem_mem _), hpe2 ▸ List.mem_cons_self⟩
      dsimp only
      rw [heqs _ hmem_eq]
      exact GraphDatabase.PathInLang.nil_of_one_mem hnil _
    · have hchain_sat : ∀ a ∈ pieces[i].1, G.twoWay.PathInLang a.2.1 (μ a.1) (μ a.2.2) :=
        fun a ha ↦ hsat a (hatoms_eq ▸ List.mem_flatten.mpr
          ⟨pieces[i].1, List.mem_map_of_mem (List.getElem_mem _), ha⟩)
      exact (hchain.pathWord hchain_sat).mono fun w hw ↦
        (FinNFA.mem_accepts_iff_exists_sublanguage eatom.2.1 w).mpr ⟨q₀, hq₀, qₙ, hqₙ, hw⟩

private lemma atomChain_of_wordChain {Var' : Type u₁} (M : FinNFA (TwoWayLetter A))
    {q₀ qₙ : Fin M.stateCount} {x y : Var'} {w : List (TwoWayLetter A)}
    {chain : List (Var' × Language (TwoWayLetter A) × Var')}
    (hwne : w ≠ []) (hw : w ∈ M.sublanguage q₀ qₙ) (hwc : C2RPQ.WordChain x w y chain) :
    PaperLib.FinNFA.AtomChain M q₀ x chain y qₙ ∧ chain.length = w.length := by
  induction hwc generalizing q₀ with
  | nil _ => exact False.elim (hwne rfl)
  | @cons x r z c w' chain' htail ih =>
    rw [FinNFA.cons_mem_sublanguage_iff] at hw
    obtain ⟨q₁, hq₁, hw'⟩ := hw
    have hc_sub : [c] ∈ M.sublanguage q₀ q₁ :=
      (FinNFA.singleton_mem_sublanguage_iff M q₀ q₁ c).mpr hq₁
    have hstep : PaperLib.FinNFA.AtomStep M q₀ {[c]} q₁ := by
      cases c with
      | fwd a => exact PaperLib.FinNFA.AtomStep.fwd hc_sub
      | bwd a => exact PaperLib.FinNFA.AtomStep.bwd hc_sub
    cases w' with
    | nil =>
      cases htail
      rw [FinNFA.nil_mem_sublanguage_iff] at hw'
      subst hw'
      exact ⟨PaperLib.FinNFA.AtomChain.single hstep, rfl⟩
    | cons c' w'' =>
      obtain ⟨hchain', hlen'⟩ := ih (List.cons_ne_nil _ _) hw'
      exact ⟨PaperLib.FinNFA.AtomChain.cons hstep hchain', congrArg Nat.succ hlen'⟩

private lemma exists_pieces_of_expansion
    (g : Var → Var ⊕ ℕ)
    (eatoms : List (Var × FinNFA (TwoWayLetter A) × Var))
    (chains : List (List (Var × Language (TwoWayLetter A) × Var)))
    (hfa : List.Forall₂
      (fun eatom chain ↦
        ∃ w ∈ eatom.2.1.accepts, C2RPQ.WordChain eatom.1 w eatom.2.2 chain)
      eatoms chains)
    (hfix : ∀ eatom ∈ eatoms, g eatom.1 = Sum.inl eatom.1 ∧ g eatom.2.2 = Sum.inl eatom.2.2) :
    ∀ m : ℕ, chains.flatten.length ≤ m →
      ∃ pieces : List
          (List ((Var ⊕ ℕ) × Language (TwoWayLetter A) × (Var ⊕ ℕ)) ×
            List ((Var ⊕ ℕ) × (Var ⊕ ℕ))),
        (pieces.map Prod.fst).flatten =
          chains.flatten.map (fun a ↦ (g a.1, a.2.1, g a.2.2)) ∧
        (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1) =
          chains.map (fun c ↦ (C2RPQ.chainInternalVars c).map g) ∧
        (∀ p ∈ (pieces.map Prod.snd).flatten, p.1 = p.2) ∧
        List.Forall₂
          (fun eatom pe ↦
            IsAtomRefinementLe m (Sum.inl eatom.1, eatom.2.1, Sum.inl eatom.2.2) pe.1 pe.2)
          eatoms pieces := by
  induction hfa with
  | nil =>
    intro m _
    exact ⟨[], rfl, rfl, fun _ h ↦ False.elim (List.not_mem_nil h), List.Forall₂.nil⟩
  | @cons eatom chain eatoms' chains' hhead htail ih =>
    intro m hm
    rw [List.flatten_cons, List.length_append] at hm
    obtain ⟨pieces', hfst', hint', hsnd', hfa'⟩ :=
      ih (fun e he ↦ hfix e (List.mem_cons_of_mem _ he)) m (le_trans (Nat.le_add_left _ _) hm)
    obtain ⟨w, hw_acc, hwc⟩ := hhead
    obtain ⟨hg1, hg2⟩ := hfix eatom List.mem_cons_self
    rcases eatom with ⟨x, M, y⟩
    dsimp only at hw_acc hwc hg1 hg2
    cases w with
    | nil =>
      cases hwc
      refine ⟨([], [(Sum.inl x, Sum.inl x)]) :: pieces',
        by simp [hfst'], by simp [hint'], ?_, List.Forall₂.cons (Or.inl ⟨hw_acc, rfl, rfl⟩) hfa'⟩
      intro p hp
      simp only [List.map_cons, List.flatten_cons, List.mem_append, List.mem_singleton] at hp
      exact hp.elim (fun h ↦ by rw [h]) (hsnd' p)
    | cons c w' =>
      obtain ⟨q₀, hq₀, qₙ, hqₙ, hw_sub⟩ :=
        (FinNFA.mem_accepts_iff_exists_sublanguage M (c :: w')).mp hw_acc
      obtain ⟨hchain, hlen_eq⟩ := atomChain_of_wordChain M (List.cons_ne_nil _ _) hw_sub hwc
      have hchain_g : PaperLib.FinNFA.AtomChain M q₀ (Sum.inl x)
          (chain.map fun a ↦ (g a.1, a.2.1, g a.2.2)) (Sum.inl y) qₙ := by
        rw [← hg1, ← hg2]; exact hchain.mapVars g
      refine ⟨(chain.map fun a ↦ (g a.1, a.2.1, g a.2.2), []) :: pieces', ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.map_append]; exact congrArg _ hfst'
      · simp only [List.map_cons, C2RPQ.chainInternalVars_map, List.cons.injEq, true_and]
        exact hint'
      · simp only [List.map_cons, List.flatten_cons, List.nil_append]; exact hsnd'
      · refine List.Forall₂.cons
          (Or.inr ⟨rfl, ?_, q₀, hq₀, qₙ, hqₙ, hchain_g⟩) hfa'
        rw [List.length_map]
        exact le_trans (Nat.le_add_right _ _) hm

/-- Bounded-length version of `isExpansion_isRefinement`: every expansion `ξ` of `E.toC2RPQ`
embeds along `Sum.inl` into `E.refinementsLe ξ.atoms.length`. -/
theorem isExpansion_isRefinementLe {E : EffectiveC2RPQ Var A n} {ξ : C2RPQ Var A n}
    (h : ξ.IsExpansion E.toC2RPQ) :
    E.IsRefinementLe ξ.atoms.length (ξ.mapVars Sum.inl) := by
  classical
  rw [C2RPQ.isExpansion_iff] at h
  obtain ⟨hout, chains, hatoms, hfresh, hnodup, hfa⟩ := h
  rw [toC2RPQ_atoms, List.forall₂_map_left_iff] at hfa
  let allInt : List Var := (chains.map C2RPQ.chainInternalVars).flatten
  let invMap : Var ⊕ ℕ → Var ⊕ ℕ
    | .inl x => if hx : x ∈ allInt then .inr (allInt.idxOf x) else .inl x
    | .inr k => if hk : k < allInt.length then .inl (allInt[k]'hk) else .inr k
  have hinv_invol : ∀ u : Var ⊕ ℕ, invMap (invMap u) = u := by
    intro u
    cases u with
    | inl x =>
      dsimp only [invMap]
      by_cases hx : x ∈ allInt
      · have hlt : allInt.idxOf x < allInt.length := List.idxOf_lt_length_iff.mpr hx
        rw [dite_eq_left_of_eq_true (eq_true hx)]
        dsimp only [invMap]
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        exact congrArg Sum.inl (List.getElem_idxOf hlt)
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        dsimp only [invMap]
        rw [dite_eq_right_of_eq_false (eq_false hx)]
    | inr k =>
      dsimp only [invMap]
      by_cases hk : k < allInt.length
      · have hmem : allInt[k] ∈ allInt := List.getElem_mem hk
        rw [dite_eq_left_of_eq_true (eq_true hk)]
        dsimp only [invMap]
        rw [dite_eq_left_of_eq_true (eq_true hmem)]
        exact congrArg Sum.inr (hnodup.idxOf_getElem k hk)
      · rw [dite_eq_right_of_eq_false (eq_false hk)]
        dsimp only [invMap]
        rw [dite_eq_right_of_eq_false (eq_false hk)]
  have hinv_inj : Function.Injective invMap := fun u v huv ↦ by
    have := congrArg invMap huv
    rwa [hinv_invol u, hinv_invol v] at this
  have hfix : ∀ eatom ∈ E.atoms,
      invMap (.inl eatom.1) = .inl eatom.1 ∧ invMap (.inl eatom.2.2) = .inl eatom.2.2 := by
    intro eatom heatom
    have hatom_mem : (eatom.1, eatom.2.1.accepts, eatom.2.2) ∈ E.toC2RPQ.atoms :=
      toC2RPQ_atoms E ▸ List.mem_map_of_mem heatom
    exact ⟨dite_eq_right_of_eq_false (eq_false fun h1 ↦
        hfresh eatom.1 h1 (E.toC2RPQ.fst_mem_vars hatom_mem)),
      dite_eq_right_of_eq_false (eq_false fun h2 ↦
        hfresh eatom.2.2 h2 (E.toC2RPQ.snd_mem_vars hatom_mem))⟩
  obtain ⟨pieces, hfst, hint, hsnd, hpieces⟩ :=
    exists_pieces_of_expansion (fun x ↦ invMap (.inl x)) E.atoms chains hfa hfix
      ξ.atoms.length (by rw [hatoms])
  let γeq : EqC2RPQ (Var ⊕ ℕ) A n :=
    { base := ξ.mapVars (fun x ↦ invMap (.inl x))
      eqAtoms := (pieces.map Prod.snd).flatten }
  have hrel_eq : ∀ ⦃u v : Var ⊕ ℕ⦄, γeq.Rel u v → invMap u = invMap v := fun u v huv ↦ by
    induction huv with
    | rel a b hab => exact congrArg invMap (hsnd (a, b) hab)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let f : Quot γeq.Rel → Var ⊕ ℕ := Quot.lift invMap hrel_eq
  have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
    obtain ⟨u₁, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨u₂, rfl⟩ := Quot.exists_rep c₂
    exact congrArg (Quot.mk γeq.Rel) (hinv_inj heq)
  have hf_mk : ∀ u : Var ⊕ ℕ, f (Quot.mk γeq.Rel u) = invMap u := fun _ ↦ rfl
  have hcollapse : ξ.mapVars Sum.inl = γeq.collapse.mapVars f := by
    apply C2RPQ.ext
    · ext i
      rw [C2RPQ.mapVars_outVars, C2RPQ.mapVars_outVars, EqC2RPQ.collapse_outVars, hf_mk]
      change Sum.inl (ξ.outVars i) = invMap ((ξ.mapVars (fun x ↦ invMap (.inl x))).outVars i)
      rw [C2RPQ.mapVars_outVars]
      exact (hinv_invol (.inl (ξ.outVars i))).symm
    · have hbase : γeq.base.atoms = (ξ.mapVars (fun x ↦ invMap (.inl x))).atoms := rfl
      rw [EqC2RPQ.collapse_def, C2RPQ.mapVars_atoms, C2RPQ.mapVars_atoms,
        C2RPQ.mapVars_atoms, hbase, C2RPQ.mapVars_atoms, List.map_map, List.map_map]
      refine List.map_congr_left fun a _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [hf_mk, hf_mk, hinv_invol (.inl a.1), hinv_invol (.inl a.2.2)]
  have hint_flat : (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten =
      allInt.map (fun x ↦ invMap (.inl x)) := by
    rw [hint, List.map_flatten, List.map_map]; rfl
  have hp_fresh : ∀ v ∈ (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten,
      v ∈ Set.range (Sum.inr : ℕ → Var ⊕ ℕ) := by
    intro v hv
    rw [hint_flat, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    dsimp only [invMap]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact ⟨allInt.idxOf x, rfl⟩
  have hp_nodup : (pieces.map fun pe ↦ C2RPQ.chainInternalVars pe.1).flatten.Nodup := by
    rw [hint_flat]; exact hnodup.map (fun x y hxy ↦ Sum.inl.inj (hinv_inj hxy))
  refine ⟨γeq, f, hf_inj, hcollapse, ?_, pieces, ?_, rfl, hp_fresh, hp_nodup, hpieces⟩
  · ext i
    change (ξ.mapVars (fun x ↦ invMap (.inl x))).outVars i = Sum.inl (E.outVars i)
    rw [C2RPQ.mapVars_outVars, hout, toC2RPQ_outVars]
    have hmem : E.outVars i ∈ E.toC2RPQ.vars := by
      have := E.toC2RPQ.outVars_mem_vars i
      rwa [toC2RPQ_outVars] at this
    exact dite_eq_right_of_eq_false (eq_false fun hi ↦ hfresh (E.outVars i) hi hmem)
  · change (ξ.mapVars (fun x ↦ invMap (.inl x))).atoms = _
    rw [C2RPQ.mapVars_atoms, hatoms, hfst]

/-- Every expansion `ξ` of `E.toC2RPQ` is a refinement of `E` up to variable embedding into
`Var ⊕ ℕ`. -/
theorem isExpansion_isRefinement {E : EffectiveC2RPQ Var A n} {ξ : C2RPQ Var A n}
    (h : ξ.IsExpansion E.toC2RPQ) :
    E.IsRefinement (ξ.mapVars Sum.inl) :=
  (isExpansion_isRefinementLe h).isRefinement

end EffectiveC2RPQ

end Refinements

namespace C2RPQ

section SymmetrizeAndCollapsedExpansions

variable {Var : Type u} {A : Type v} {V : Type w} {n : ℕ}

/-- Two-way symmetrization `γ.symmetrize`, appending `(y, L.inv, x)` for every atom `(x, L, y)`
of `γ`. -/
def symmetrize (γ : C2RPQ Var A n) : C2RPQ Var A n where
  outVars := γ.outVars
  atoms := γ.atoms ++ γ.atoms.map fun atom ↦ (atom.2.2, atom.2.1.inv, atom.1)

/-- Definitional unfolding of `C2RPQ.symmetrize`. -/
theorem symmetrize_def (γ : C2RPQ Var A n) :
    γ.symmetrize =
      { outVars := γ.outVars
        atoms := γ.atoms ++ γ.atoms.map fun atom ↦ (atom.2.2, atom.2.1.inv, atom.1) } := by
  rfl

@[simp]
theorem symmetrize_outVars (γ : C2RPQ Var A n) : γ.symmetrize.outVars = γ.outVars := by
  rfl

@[simp]
theorem symmetrize_atoms (γ : C2RPQ Var A n) :
    γ.symmetrize.atoms = γ.atoms ++ γ.atoms.map fun atom ↦ (atom.2.2, atom.2.1.inv, atom.1) := by
  rfl

@[simp]
theorem symmetrize_vars (γ : C2RPQ Var A n) : γ.symmetrize.vars = γ.vars := by
  ext x
  simp only [mem_vars_iff, symmetrize_outVars, symmetrize_atoms, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨atom, hmem | ⟨a, ha, rfl⟩, hxy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨atom, hmem, hxy⟩
    · exact Or.inr ⟨a, ha, hxy.symm⟩
  · rintro (h | ⟨atom, hatom, hxy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨atom, Or.inl hatom, hxy⟩

/-- Satisfaction is preserved by symmetrizing a `C2RPQ`. -/
theorem symmetrize_satisfies_iff (γ : C2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    γ.symmetrize.Satisfies G u ↔ γ.Satisfies G u := by
  simp only [satisfies_iff, symmetrize_outVars, symmetrize_atoms, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨μ, hout, hsat⟩
    exact ⟨μ, hout, fun atom hatom ↦ hsat atom (Or.inl hatom)⟩
  · rintro ⟨μ, hout, hsat⟩
    refine ⟨μ, hout, fun atom hatom ↦ ?_⟩
    rcases hatom with hatom | ⟨a, ha, rfl⟩
    · exact hsat atom hatom
    · exact (GraphDatabase.pathInLang_twoWay_inv_iff G a.2.1 (μ a.2.2) (μ a.1)).mpr (hsat a ha)

/-- `γ.symmetrize` is semantically equivalent to `γ`. -/
theorem symmetrize_semEquiv (γ : C2RPQ Var A n) :
    SemEquiv.{u, u, v, w} γ.symmetrize γ := by
  rw [semEquiv_iff, contained_iff, contained_iff]
  exact ⟨fun _ _ G u h ↦ (symmetrize_satisfies_iff γ G u).mp h,
    fun _ _ G u h ↦ (symmetrize_satisfies_iff γ G u).mpr h⟩

private def symmetrizeSimpleGraphIso (γ : C2RPQ Var A n) :
    γ.symmetrize.toMultigraph.toSimpleGraph ≃g γ.toMultigraph.toSimpleGraph where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, γ.symmetrize_vars ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, γ.symmetrize_vars.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    change γ.toMultigraph.toSimpleGraph.Adj ⟨u, γ.symmetrize_vars ▸ hu⟩
      ⟨v, γ.symmetrize_vars ▸ hv⟩ ↔ γ.symmetrize.toMultigraph.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff,
      Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff]
    constructor
    · rintro ⟨hne, e, he⟩
      refine ⟨fun heq ↦ hne (Subtype.ext (congrArg (Subtype.val : {x // x ∈ γ.symmetrize.vars} →
        Var) heq)), ?_⟩
      rw [toMultigraph_ends] at he
      have hi : e.1 < γ.symmetrize.atoms.length := Nat.lt_of_lt_of_le e.isLt
        (by rw [symmetrize_atoms, List.length_append]; exact Nat.le_add_right _ _)
      have hget : γ.symmetrize.atoms[e.1] = γ.atoms[e.1] := by
        simp only [symmetrize_atoms]; exact List.getElem_append_left e.isLt
      have he' := congrArg (Sym2.map Subtype.val) he
      simp only [Sym2.map_mk] at he'
      have he'' : s(γ.symmetrize.atoms[e.1].1, γ.symmetrize.atoms[e.1].2.2) = s(u, v) :=
        hget ▸ he'
      refine ⟨⟨e.1, hi⟩, ?_⟩
      rw [toMultigraph_ends, Sym2.eq_iff]
      rcases Sym2.eq_iff.mp he'' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · rintro ⟨hne, e, he⟩
      refine ⟨fun heq ↦ hne (Subtype.ext (congrArg (Subtype.val : {x // x ∈ γ.vars} →
        Var) heq)), ?_⟩
      rw [toMultigraph_ends] at he
      have he' := congrArg (Sym2.map Subtype.val) he
      simp only [Sym2.map_mk] at he'
      have hmem : γ.symmetrize.atoms[e.1] ∈
          γ.atoms ++ γ.atoms.map fun atom ↦ (atom.2.2, atom.2.1.inv, atom.1) := by
        rw [← symmetrize_atoms]; exact List.getElem_mem e.isLt
      have hex : ∃ i, ∃ hi : i < γ.atoms.length, s(γ.atoms[i].1, γ.atoms[i].2.2) = s(u, v) := by
        rcases List.mem_append.mp hmem with hmem | hmap
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem; exact ⟨i, hi, heq ▸ he'⟩
        · obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmap
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hb
          refine ⟨i, hi, ?_⟩
          calc s(γ.atoms[i].1, γ.atoms[i].2.2) = s(b.1, b.2.2) := by rw [heq]
            _ = s(b.2.2, b.1) := Sym2.eq_swap
            _ = s(γ.symmetrize.atoms[e.1].1, γ.symmetrize.atoms[e.1].2.2) := by rw [← hbeq]
            _ = s(u, v) := he'
      obtain ⟨i, hi, he''⟩ := hex
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [toMultigraph_ends, Sym2.eq_iff]
      rcases Sym2.eq_iff.mp he'' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

/-- `γ.symmetrize` has the exact same syntactic treewidth bound `HasTreewidthLe k` as `γ`. -/
theorem symmetrize_hasTreewidthLe_iff (γ : C2RPQ Var A n) (k : ℕ) :
    γ.symmetrize.HasTreewidthLe k ↔ γ.HasTreewidthLe k := by
  rw [hasTreewidthLe_iff, hasTreewidthLe_iff, Combinatorics.Multigraph.hasTreewidthLe_iff,
    Combinatorics.Multigraph.hasTreewidthLe_iff]
  exact (symmetrizeSimpleGraphIso γ).hasTreewidthLe_iff

/-- `γ.symmetrize` has the exact same syntactic pathwidth bound `HasPathwidthLe k` as `γ`. -/
theorem symmetrize_hasPathwidthLe_iff (γ : C2RPQ Var A n) (k : ℕ) :
    γ.symmetrize.HasPathwidthLe k ↔ γ.HasPathwidthLe k := by
  rw [hasPathwidthLe_iff, hasPathwidthLe_iff, Combinatorics.Multigraph.hasPathwidthLe_iff,
    Combinatorics.Multigraph.hasPathwidthLe_iff]
  exact (symmetrizeSimpleGraphIso γ).hasPathwidthLe_iff

/-- `ξ : C2RPQ Var A n` is a collapsed expansion of `γ : C2RPQ Var A n` if each atom `(x, L, y)`
of `γ` is replaced either by an equality atom `(x, y)` (when `[] ∈ L`) or by a `WordChain` for a
word `w ∈ L` using fresh, pairwise distinct intermediate variables disjoint from `γ.vars`, the
resulting equality relation is quotient-collapsed via `EqC2RPQ.collapse`, and quotient classes are
injectively embedded back into `Var`. -/
def IsCollapsedExpansion (ξ γ : C2RPQ Var A n) : Prop :=
  ∃ (γeq : EqC2RPQ Var A n) (f : Quot γeq.Rel → Var),
    Function.Injective f ∧
    ξ = γeq.collapse.mapVars f ∧
    γeq.base.outVars = γ.outVars ∧
    ∃ pieces : List (List (Var × Language (TwoWayLetter A) × Var) × List (Var × Var)),
      γeq.base.atoms = (pieces.map Prod.fst).flatten ∧
      γeq.eqAtoms = (pieces.map Prod.snd).flatten ∧
      (∀ v ∈ (pieces.map fun pe ↦ chainInternalVars pe.1).flatten, v ∉ γ.vars) ∧
      (pieces.map fun pe ↦ chainInternalVars pe.1).flatten.Nodup ∧
      List.Forall₂
        (fun atom pe ↦
          (([] : List (TwoWayLetter A)) ∈ atom.2.1 ∧ pe.1 = [] ∧ pe.2 = [(atom.1, atom.2.2)]) ∨
            (pe.2 = [] ∧ ∃ w ∈ atom.2.1, WordChain atom.1 w atom.2.2 pe.1))
        γ.atoms pieces

/-- Definitional unfolding of `C2RPQ.IsCollapsedExpansion`. -/
theorem isCollapsedExpansion_def (ξ γ : C2RPQ Var A n) :
    ξ.IsCollapsedExpansion γ =
      ∃ (γeq : EqC2RPQ Var A n) (f : Quot γeq.Rel → Var),
        Function.Injective f ∧
        ξ = γeq.collapse.mapVars f ∧
        γeq.base.outVars = γ.outVars ∧
        ∃ pieces : List (List (Var × Language (TwoWayLetter A) × Var) × List (Var × Var)),
          γeq.base.atoms = (pieces.map Prod.fst).flatten ∧
          γeq.eqAtoms = (pieces.map Prod.snd).flatten ∧
          (∀ v ∈ (pieces.map fun pe ↦ chainInternalVars pe.1).flatten, v ∉ γ.vars) ∧
          (pieces.map fun pe ↦ chainInternalVars pe.1).flatten.Nodup ∧
          List.Forall₂
            (fun atom pe ↦
              (([] : List (TwoWayLetter A)) ∈ atom.2.1 ∧
                  pe.1 = [] ∧ pe.2 = [(atom.1, atom.2.2)]) ∨
                (pe.2 = [] ∧ ∃ w ∈ atom.2.1, WordChain atom.1 w atom.2.2 pe.1))
            γ.atoms pieces := by
  rfl

@[grind =]
theorem isCollapsedExpansion_iff (ξ γ : C2RPQ Var A n) :
    ξ.IsCollapsedExpansion γ ↔
      ∃ (γeq : EqC2RPQ Var A n) (f : Quot γeq.Rel → Var),
        Function.Injective f ∧
        ξ = γeq.collapse.mapVars f ∧
        γeq.base.outVars = γ.outVars ∧
        ∃ pieces : List (List (Var × Language (TwoWayLetter A) × Var) × List (Var × Var)),
          γeq.base.atoms = (pieces.map Prod.fst).flatten ∧
          γeq.eqAtoms = (pieces.map Prod.snd).flatten ∧
          (∀ v ∈ (pieces.map fun pe ↦ chainInternalVars pe.1).flatten, v ∉ γ.vars) ∧
          (pieces.map fun pe ↦ chainInternalVars pe.1).flatten.Nodup ∧
          List.Forall₂
            (fun atom pe ↦
              (([] : List (TwoWayLetter A)) ∈ atom.2.1 ∧
                  pe.1 = [] ∧ pe.2 = [(atom.1, atom.2.2)]) ∨
                (pe.2 = [] ∧ ∃ w ∈ atom.2.1, WordChain atom.1 w atom.2.2 pe.1))
            γ.atoms pieces := by
  rfl

/-- Every `C2RPQ.IsExpansion` is a `C2RPQ.IsCollapsedExpansion`. -/
theorem IsExpansion.isCollapsedExpansion {ξ γ : C2RPQ Var A n} (h : ξ.IsExpansion γ) :
    ξ.IsCollapsedExpansion γ := by
  rw [isExpansion_iff] at h
  obtain ⟨hout, chains, hatoms, hfresh, hnodup, hfa⟩ := h
  let pieces := chains.map fun c ↦ (c, ([] : List (Var × Var)))
  let γeq : EqC2RPQ Var A n := { base := ξ, eqAtoms := [] }
  let f : Quot γeq.Rel → Var :=
    Quot.lift id fun _ _ hrel ↦ EqC2RPQ.quot_eq_of_eqAtoms_nil γeq rfl (Quot.sound hrel)
  have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
    obtain ⟨u₁, rfl⟩ := Quot.exists_rep c₁; obtain ⟨u₂, rfl⟩ := Quot.exists_rep c₂
    exact congrArg (Quot.mk γeq.Rel) heq
  have hcol : ξ = γeq.collapse.mapVars f := by
    apply C2RPQ.ext
    · ext i; rw [mapVars_outVars, EqC2RPQ.collapse_outVars]; rfl
    · rw [mapVars_atoms, EqC2RPQ.collapse_atoms, List.map_map]
      exact (List.map_id' ξ.atoms).symm
  have heq_empty : (pieces.map Prod.snd).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    rcases List.mem_map.mp hl with ⟨_, hpe, rfl⟩
    rcases List.mem_map.mp hpe with ⟨_, _, rfl⟩; rfl
  have hint_eq : (pieces.map fun pe ↦ chainInternalVars pe.1) = chains.map chainInternalVars := by
    dsimp only [pieces]; rw [List.map_map]; rfl
  refine ⟨γeq, f, hf_inj, hcol, hout, pieces, ?_, heq_empty.symm, ?_, ?_, ?_⟩
  · change ξ.atoms = ((chains.map fun c ↦ (c, ([] : List (Var × Var)))).map Prod.fst).flatten
    rw [List.map_map]
    exact hatoms.trans (congrArg List.flatten (List.map_id' chains).symm)
  · rw [hint_eq]; exact hfresh
  · rw [hint_eq]; exact hnodup
  · rw [List.forall₂_map_right_iff]; exact hfa.imp fun _ _ hw ↦ Or.inr ⟨rfl, hw⟩

private lemma IsCollapsedExpansion.exists_piece_atom {ξ γ : C2RPQ Var A n}
    (h : ξ.IsCollapsedExpansion γ) {atom : Var × Language (TwoWayLetter A) × Var}
    (hatom : atom ∈ ξ.atoms) :
    ∃ (i : ℕ) (hi : i < γ.atoms.length) (w : List (TwoWayLetter A))
      (batom : Var × Language (TwoWayLetter A) × Var), w ∈ γ.atoms[i].2.1 ∧
      ∃ chain : List (Var × Language (TwoWayLetter A) × Var),
        WordChain γ.atoms[i].1 w γ.atoms[i].2.2 chain ∧
        batom ∈ chain ∧ batom.2.1 = atom.2.1 := by
  obtain ⟨γeq, f, -, rfl, -, pieces, hatoms, -, -, -, hfa⟩ := h
  rw [mapVars_atoms, EqC2RPQ.collapse_atoms, List.mem_map] at hatom
  obtain ⟨qatom, hqatom, rfl⟩ := hatom; rw [List.mem_map] at hqatom
  obtain ⟨batom, hbatom, rfl⟩ := hqatom; rw [hatoms, List.mem_flatten] at hbatom
  obtain ⟨chain, hchain_mem, hbatom_chain⟩ := hbatom; rw [List.mem_map] at hchain_mem
  obtain ⟨pe, hpe_mem, rfl⟩ := hchain_mem; obtain ⟨i, hi, hpe_eq⟩ := List.getElem_of_mem hpe_mem
  have hlen := (List.forall₂_iff_get.mp hfa).1
  have hitem := (List.forall₂_iff_get.mp hfa).2 i (hlen ▸ hi) hi
  simp only [List.get_eq_getElem] at hitem; rw [hpe_eq] at hitem
  rcases hitem with ⟨-, hpe1, -⟩ | ⟨-, w, hw, hwc⟩
  · rw [hpe1] at hbatom_chain; cases hbatom_chain
  · exact ⟨i, hlen ▸ hi, w, batom, hw, pe.1, hwc, hbatom_chain, rfl⟩

/-- Every collapsed expansion `ξ` of `γ` is a two-way conjunctive query (`IsConjunctiveQuery`). -/
theorem IsCollapsedExpansion.isConjunctiveQuery {ξ γ : C2RPQ Var A n}
    (h : ξ.IsCollapsedExpansion γ) : ξ.IsConjunctiveQuery := by
  rw [isConjunctiveQuery_iff]; intro atom hatom
  obtain ⟨_, _, _, batom, _, _, hwc, hbatom, hlang⟩ := h.exists_piece_atom hatom
  rw [← hlang]; exact hwc.mem_singleton batom hbatom

/-- Every collapsed expansion `ξ` of a one-way query `γ` is one-way (`IsOneWay`). -/
theorem IsCollapsedExpansion.isOneWay {ξ γ : C2RPQ Var A n} (h : ξ.IsCollapsedExpansion γ)
    (h1w : γ.IsOneWay) : ξ.IsOneWay := by
  rw [isOneWay_iff] at h1w ⊢; intro atom hatom
  obtain ⟨i, hi, w, batom, hw, _, hwc, hbatom, hlang⟩ := h.exists_piece_atom hatom
  have h1 := h1w γ.atoms[i] (List.getElem_mem hi); rw [Language.isOneWay_iff] at h1
  rw [← hlang]; exact hwc.isOneWay (h1 w hw) batom hbatom

/-- Containment soundness for collapsed expansions: `ξ` is contained in `γ`. -/
theorem IsCollapsedExpansion.contained {ξ γ : C2RPQ Var A n} (h : ξ.IsCollapsedExpansion γ) :
    Contained.{u, u, v, w} ξ γ := by
  rw [contained_iff]; intro V _ G ans hξ
  obtain ⟨γeq, f, -, rfl, hout_eq, pieces, hatoms, heqs, -, -, hfa⟩ := h
  obtain ⟨μ, hout, hsat, heq_sat⟩ := (EqC2RPQ.satisfies_iff γeq G ans).mp
    (EffectiveC2RPQ.collapse_mapVars_satisfies γeq f hξ)
  rw [satisfies_iff]; refine ⟨μ, fun i ↦ by rw [← hout_eq]; exact hout i, fun atom hatom ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hatom
  have hlen := (List.forall₂_iff_get.mp hfa).1
  have hitem := (List.forall₂_iff_get.mp hfa).2 i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem] at hitem
  rcases hitem with ⟨hnil, -, hpe2⟩ | ⟨-, w, hw, hwc⟩
  · have hmem_eq : (γ.atoms[i].1, γ.atoms[i].2.2) ∈ γeq.eqAtoms := by
      rw [heqs, List.mem_flatten]
      exact ⟨pieces[i].2, List.mem_map_of_mem (List.getElem_mem _), hpe2 ▸ List.mem_cons_self⟩
    rw [heq_sat _ hmem_eq]; exact GraphDatabase.PathInLang.nil_of_one_mem hnil _
  · have hchain_sat : ∀ a ∈ pieces[i].1, G.twoWay.PathInLang a.2.1 (μ a.1) (μ a.2.2) :=
      fun a ha ↦ hsat a (hatoms ▸ List.mem_flatten.mpr
        ⟨pieces[i].1, List.mem_map_of_mem (List.getElem_mem _), ha⟩)
    exact (GraphDatabase.pathInLang_iff G.twoWay _ _ _).mpr ⟨w, hw, hwc.pathWord hchain_sat⟩

/-- Closure of a query set `𝒞 : Set (C2RPQ Var A n)` under two-way word expansions
(`C2RPQ.IsExpansion`). -/
def IsClosedUnderExpansions (𝒞 : Set (C2RPQ Var A n)) : Prop :=
  ∀ ⦃ξ γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → ξ.IsExpansion γ → ξ ∈ 𝒞

/-- Definitional unfolding of `C2RPQ.IsClosedUnderExpansions`. -/
theorem isClosedUnderExpansions_def (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderExpansions 𝒞 = ∀ ⦃ξ γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → ξ.IsExpansion γ → ξ ∈ 𝒞 := by rfl

@[grind =] theorem isClosedUnderExpansions_iff (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderExpansions 𝒞 ↔ ∀ ⦃ξ γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → ξ.IsExpansion γ → ξ ∈ 𝒞 := by rfl

/-- Closure of a query set `𝒞 : Set (C2RPQ Var A n)` under collapsed expansions
(`C2RPQ.IsCollapsedExpansion`). -/
def IsClosedUnderCollapsedExpansions (𝒞 : Set (C2RPQ Var A n)) : Prop :=
  ∀ ⦃ξ γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → ξ.IsCollapsedExpansion γ → ξ ∈ 𝒞

/-- Definitional unfolding of `C2RPQ.IsClosedUnderCollapsedExpansions`. -/
theorem isClosedUnderCollapsedExpansions_def (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderCollapsedExpansions 𝒞 =
      ∀ ⦃ξ γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → ξ.IsCollapsedExpansion γ → ξ ∈ 𝒞 := by rfl

@[grind =] theorem isClosedUnderCollapsedExpansions_iff (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderCollapsedExpansions 𝒞 ↔
      ∀ ⦃ξ γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → ξ.IsCollapsedExpansion γ → ξ ∈ 𝒞 := by rfl

/-- Closure under collapsed expansions implies closure under `C2RPQ.IsExpansion`. -/
theorem IsClosedUnderCollapsedExpansions.isClosedUnderExpansions
    {𝒞 : Set (C2RPQ Var A n)} (h : IsClosedUnderCollapsedExpansions 𝒞) :
    IsClosedUnderExpansions 𝒞 :=
  fun _ _ hγ hξ ↦ h hγ hξ.isCollapsedExpansion

/-- Closure of a query set `𝒞 : Set (C2RPQ Var A n)` under subqueries (`C2RPQ.IsSubquery`). -/
def IsClosedUnderSubqueries (𝒞 : Set (C2RPQ Var A n)) : Prop :=
  ∀ ⦃γ' γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → γ'.IsSubquery γ → γ' ∈ 𝒞

/-- Definitional unfolding of `C2RPQ.IsClosedUnderSubqueries`. -/
theorem isClosedUnderSubqueries_def (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderSubqueries 𝒞 = ∀ ⦃γ' γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → γ'.IsSubquery γ → γ' ∈ 𝒞 := by
  rfl

@[grind =] theorem isClosedUnderSubqueries_iff (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderSubqueries 𝒞 ↔ ∀ ⦃γ' γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → γ'.IsSubquery γ → γ' ∈ 𝒞 := by
  rfl

/-- Closure of a query set `𝒞 : Set (C2RPQ Var A n)` under two-way atom symmetrization of
conjunctive queries (`C2RPQ.symmetrize`). -/
def IsClosedUnderSymmetrize (𝒞 : Set (C2RPQ Var A n)) : Prop :=
  ∀ ⦃γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → γ.IsConjunctiveQuery → γ.symmetrize ∈ 𝒞

/-- Definitional unfolding of `C2RPQ.IsClosedUnderSymmetrize`. -/
theorem isClosedUnderSymmetrize_def (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderSymmetrize 𝒞 =
      ∀ ⦃γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → γ.IsConjunctiveQuery → γ.symmetrize ∈ 𝒞 := by rfl

@[grind =] theorem isClosedUnderSymmetrize_iff (𝒞 : Set (C2RPQ Var A n)) :
    IsClosedUnderSymmetrize 𝒞 ↔
      ∀ ⦃γ : C2RPQ Var A n⦄, γ ∈ 𝒞 → γ.IsConjunctiveQuery → γ.symmetrize ∈ 𝒞 := by rfl

end SymmetrizeAndCollapsedExpansions

section Witnesses

variable {Var : Type u} {A : Type v} {n : ℕ}

/-- Two-step forward automaton over `Unit` accepting `[TwoWayLetter.fwd (), TwoWayLetter.fwd ()]`.
-/
@[expose]
noncomputable def twoStepFwdNFA : FinNFA (TwoWayLetter Unit) where
  stateCount := 3
  step q x :=
    if x = .fwd () then
      if q = 0 then {1} else if q = 1 then {2} else ∅
    else ∅
  start := {0}
  accept := {2}

private lemma twoStepFwdNFA_start : twoStepFwdNFA.start = {⟨0, by decide⟩} := rfl

private lemma twoStepFwdNFA_accept : twoStepFwdNFA.accept = {⟨2, by decide⟩} := rfl

private lemma mem_step_twoStepFwdNFA (q r : Fin 3) (x : TwoWayLetter Unit) :
    r ∈ twoStepFwdNFA.step q x ↔
      x = .fwd () ∧ ((q = 0 ∧ r = 1) ∨ (q = 1 ∧ r = 2)) := by
  change r ∈ (if x = .fwd () then
    if q = 0 then ({1} : Finset (Fin 3)) else if q = 1 then {2} else ∅ else ∅) ↔ _
  split_ifs with hx h0 h1 <;> simp_all [Finset.mem_singleton]

/-- Witness effective query with a single two-step atom `(0, twoStepFwdNFA, 1)`. -/
@[expose]
noncomputable def twoStepEffectiveQuery : EffectiveC2RPQ (Fin 2) Unit 2 where
  outVars := id
  atoms := [(0, twoStepFwdNFA, 1)]

private lemma twoStepEffectiveQuery_atoms :
    twoStepEffectiveQuery.atoms = [(0, twoStepFwdNFA, 1)] := rfl

/-- Witness refined query expanding `(0, twoStepFwdNFA, 1)` via fresh intermediate variable
`Sum.inr 0`. -/
@[expose]
def twoStepRefinedQuery : C2RPQ (Fin 2 ⊕ ℕ) Unit 2 where
  outVars := Sum.inl
  atoms :=
    [(.inl 0, {[TwoWayLetter.fwd ()]}, .inr 0), (.inr 0, {[TwoWayLetter.fwd ()]}, .inl 1)]

/-- Witness non-fresh query attempting to expand `(0, twoStepFwdNFA, 1)` by reusing `Sum.inl 0`
as the intermediate variable. -/
@[expose]
def twoStepNonFreshQuery : C2RPQ (Fin 2 ⊕ ℕ) Unit 2 where
  outVars := Sum.inl
  atoms :=
    [(.inl 0, {[TwoWayLetter.fwd ()]}, .inl 0), (.inl 0, {[TwoWayLetter.fwd ()]}, .inl 1)]

private lemma twoStepNonFreshQuery_atoms :
    twoStepNonFreshQuery.atoms =
      [(.inl 0, {[TwoWayLetter.fwd ()]}, .inl 0), (.inl 0, {[TwoWayLetter.fwd ()]}, .inl 1)] := rfl

/-- Positive witness for `EffectiveC2RPQ.IsRefinementLe`: refining the two-step automaton atom
`(0, twoStepFwdNFA, 1)` into a length-2 chain with fresh intermediate variable `Sum.inr 0`
belongs to `twoStepEffectiveQuery.refinementsLe 2`. -/
theorem twoStepRefinedQuery_mem_refinementsLe :
    twoStepRefinedQuery ∈ twoStepEffectiveQuery.refinementsLe 2 := by
  rw [EffectiveC2RPQ.mem_refinementsLe_iff, EffectiveC2RPQ.isRefinementLe_iff]
  let γeq : EqC2RPQ (Fin 2 ⊕ ℕ) Unit 2 := { base := twoStepRefinedQuery, eqAtoms := [] }
  let f : Quot γeq.Rel → Fin 2 ⊕ ℕ :=
    Quot.lift id fun _ _ h ↦ EqC2RPQ.quot_eq_of_eqAtoms_nil γeq rfl (Quot.sound h)
  have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
    obtain ⟨u₁, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨u₂, rfl⟩ := Quot.exists_rep c₂
    exact congrArg (Quot.mk γeq.Rel) heq
  have hcol : twoStepRefinedQuery = γeq.collapse.mapVars f := by
    apply C2RPQ.ext
    · ext i; rw [mapVars_outVars, EqC2RPQ.collapse_outVars]; rfl
    · rw [EqC2RPQ.collapse_def, mapVars_atoms, mapVars_atoms, List.map_map]
      exact (List.map_id' twoStepRefinedQuery.atoms).symm
  let chain : List ((Fin 2 ⊕ ℕ) × Language (TwoWayLetter Unit) × (Fin 2 ⊕ ℕ)) :=
    [(.inl 0, {[TwoWayLetter.fwd ()]}, .inr 0), (.inr 0, {[TwoWayLetter.fwd ()]}, .inl 1)]
  let q₀ : Fin twoStepFwdNFA.stateCount := ⟨0, by decide⟩
  let q₁ : Fin twoStepFwdNFA.stateCount := ⟨1, by decide⟩
  let q₂ : Fin twoStepFwdNFA.stateCount := ⟨2, by decide⟩
  have hs01 : PaperLib.FinNFA.AtomStep twoStepFwdNFA q₀ {[TwoWayLetter.fwd ()]} q₁ :=
    PaperLib.FinNFA.AtomStep.fwd
      ((FinNFA.singleton_mem_sublanguage_iff twoStepFwdNFA q₀ q₁ (.fwd ())).mpr
        ((mem_step_twoStepFwdNFA 0 1 (.fwd ())).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
  have hs12 : PaperLib.FinNFA.AtomStep twoStepFwdNFA q₁ {[TwoWayLetter.fwd ()]} q₂ :=
    PaperLib.FinNFA.AtomStep.fwd
      ((FinNFA.singleton_mem_sublanguage_iff twoStepFwdNFA q₁ q₂ (.fwd ())).mpr
        ((mem_step_twoStepFwdNFA 1 2 (.fwd ())).mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
  refine ⟨γeq, f, hf_inj, hcol, rfl, [(chain, [])], rfl, rfl, by simp [chain], by simp [chain], ?_⟩
  rw [twoStepEffectiveQuery_atoms]
  exact List.Forall₂.cons
    (Or.inr ⟨rfl, le_rfl, q₀, twoStepFwdNFA_start ▸ Finset.mem_singleton_self _, q₂,
      twoStepFwdNFA_accept ▸ Finset.mem_singleton_self _,
      PaperLib.FinNFA.AtomChain.cons hs01 (PaperLib.FinNFA.AtomChain.single hs12)⟩)
    List.Forall₂.nil

/-- Negative witness for `EffectiveC2RPQ.IsRefinementLe`: reusing the input variable `Sum.inl 0`
as the intermediate variable of a 2-step refinement fails `twoStepEffectiveQuery.refinementsLe 2`
because internal chain variables must lie in `Sum.inr`. -/
theorem twoStepNonFreshQuery_not_mem_refinementsLe :
    twoStepNonFreshQuery ∉ twoStepEffectiveQuery.refinementsLe 2 := by
  rw [EffectiveC2RPQ.mem_refinementsLe_iff, EffectiveC2RPQ.isRefinementLe_iff]
  rintro ⟨γeq, f, hf_inj, hcol, -, pieces, hatoms, heqs, hfresh, -, hfa⟩
  rw [twoStepEffectiveQuery_atoms, List.forall₂_cons_left_iff] at hfa
  rcases hfa with ⟨⟨pe1, pe2⟩, pieces', hhead, htail, rfl⟩
  cases htail; dsimp only at hhead
  have hat : twoStepNonFreshQuery.atoms =
      pe1.map fun atom ↦ (f (Quot.mk γeq.Rel atom.1), atom.2.1, f (Quot.mk γeq.Rel atom.2.2)) := by
    have := congrArg C2RPQ.atoms hcol
    simpa [mapVars_atoms, EqC2RPQ.collapse_atoms, hatoms, List.map_map, Function.comp_def] using
      this
  rcases hhead with ⟨-, rfl, -⟩ | ⟨rfl, -, q₀, -, qₙ, -, hchain⟩
  · rw [twoStepNonFreshQuery_atoms] at hat; cases hat
  · cases hchain with
    | single _ =>
      have hlen := congrArg List.length hat
      rw [twoStepNonFreshQuery_atoms] at hlen; cases hlen
    | @cons _ q₁ _ _ y _ L₁ chain' _ hrest =>
      cases hrest with
      | single _ =>
        obtain ⟨k, rfl⟩ : y ∈ Set.range (Sum.inr : ℕ → Fin 2 ⊕ ℕ) :=
          hfresh y (by simp [chainInternalVars_cons_cons, chainInternalVars_singleton])
        rw [twoStepNonFreshQuery_atoms] at hat
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hat
        rcases hat with ⟨⟨hx0, -, -⟩, ⟨hy1, -, -⟩⟩
        have heq_empty : γeq.eqAtoms = [] := by rw [heqs]; rfl
        have hcontr := EqC2RPQ.quot_eq_of_eqAtoms_nil γeq heq_empty (hf_inj (hy1.symm.trans hx0))
        cases hcontr
      | @cons _ _ _ _ _ z L₂ chain'' _ hrest' =>
        have hlen := congrArg List.length hat
        rw [twoStepNonFreshQuery_atoms] at hlen
        cases hrest' <;> cases hlen

/-- Positive witness for `IsClosedUnderCollapsedExpansions` and `IsClosedUnderExpansions`: the
class of one-way queries `{γ | γ.IsOneWay}` is closed under collapsed expansions and hence under
ordinary expansions. -/
theorem isOneWay_isClosedUnderCollapsedExpansions :
    IsClosedUnderCollapsedExpansions {γ : C2RPQ Var A n | γ.IsOneWay} :=
  fun _ _ hγ hξ ↦ hξ.isOneWay hγ

/-- Positive witness for `IsClosedUnderSubqueries`: the class of conjunctive queries
`{γ | γ.IsConjunctiveQuery}` is closed under taking subqueries. -/
theorem isConjunctiveQuery_isClosedUnderSubqueries :
    IsClosedUnderSubqueries {γ : C2RPQ Var A n | γ.IsConjunctiveQuery} := by
  intro γ' γ hγ hsub; change γ'.IsConjunctiveQuery; change γ.IsConjunctiveQuery at hγ
  rw [isConjunctiveQuery_iff] at hγ ⊢
  exact fun atom hatom ↦ hγ atom (((isSubquery_iff γ' γ).mp hsub).2 atom hatom)

/-- Positive witness for `IsClosedUnderSymmetrize`: for every `k`, the class of queries of
syntactic treewidth at most `k` is closed under two-way symmetrization. -/
theorem hasTreewidthLe_isClosedUnderSymmetrize (k : ℕ) :
    IsClosedUnderSymmetrize {γ : C2RPQ Var A n | γ.HasTreewidthLe k} :=
  fun γ hγ _ ↦ (symmetrize_hasTreewidthLe_iff γ k).mpr hγ

end Witnesses

end C2RPQ

end PaperLib.ModelTheory
