module

public import PaperLib.ModelTheory.MultiSorted.Syntax

/-!
# Bottom-Up Deterministic Tree Automata over Multi-Sorted Languages

This module develops bottom-up deterministic tree automata (DTAs) and relational tree automata over
arbitrary multi-sorted first-order languages `FirstOrder.MSLanguage`, building directly on
`FirstOrder.MSLanguage.MSTerm` and `FirstOrder.MSLanguage.MSStructure`.

## Main definitions

- `PaperLib.FirstOrder.MSLanguage.GroundTerm`,
  `PaperLib.FirstOrder.MSLanguage.GroundTerm.instMSStructure`: closed multi-sorted ground terms
  `L.MSTerm (fun _ ↦ Empty)` and the syntactic ground term structure.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.run`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.lang`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.accepts`,
  `PaperLib.FirstOrder.MSLanguage.IsRegularGroundSet`: bottom-up deterministic tree automata,
  bottom-up run evaluation, state languages, accepted languages, and recognizable (regular) sets
  of ground terms.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.runHom`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.reindex`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.prod`: initial run homomorphism, state-relabelling
  transport, and product automata.
- `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton`,
  `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton.herbrandRel`,
  `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton.reindex`: relational tree automata, their
  recognized Herbrand interpretations, and state-relabelling transport.

## Main results

- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.existsUnique_mem_lang`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.hom_eq_runHom`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.run_subst`: completeness and determinism,
  initiality of the ground term algebra, and composition with ground substitutions.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.run_reindex`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.run_prod`,
  `PaperLib.FirstOrder.MSLanguage.IsRegularGroundSet.compl`,
  `PaperLib.FirstOrder.MSLanguage.IsRegularGroundSet.inter`,
  `PaperLib.FirstOrder.MSLanguage.IsRegularGroundSet.union`: state-relabelling equivariance,
  product runs, and Boolean closure of regular ground term sets.
- `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton.herbrandRel_reindex`: invariance of the
  recognized Herbrand interpretation under state relabelling.

## References

- F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest (1984), arXiv:1509.06233.
- J. W. Thatcher and J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*, Math. Systems Theory 2 (1968), 57–81,
  doi:10.1007/bf01691346.
- J. Doner, *Tree acceptors and some of their applications*, J. Comput. System Sci. 4 (1970),
  406–451, doi:10.1016/s0022-0000(70)80041-1.
- H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, and
  M. Tommasi, *Tree Automata Techniques and Applications* (2007).

## Tags

tree automata, multi-sorted logic, ground terms, regular tree languages, herbrand interpretations
-/

public section

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder
open _root_.FirstOrder.MSLanguage hiding Equiv

universe u v w w₁ w₂ z₁

section GroundTerms

variable {S : Type w} (L : MSLanguage.{u, v, w} S)

/-- Ground (variable-free) multi-sorted `L`-terms of sort `s`. -/
abbrev GroundTerm (s : S) : Type (max u w) := L.MSTerm (fun _ ↦ Empty) s

namespace GroundTerm

/-- The syntactic ground term `L`-structure on `GroundTerm L`, interpreting each function symbol by
term formation and every relation symbol as empty. -/
instance instMSStructure : L.MSStructure (GroundTerm L) where
  funMap f ts := MSTerm.func f ts
  relMap _ := ∅

/-- Function symbols act on `GroundTerm L` syntactically via `MSTerm.func`. -/
@[simp, grind =] lemma funMap_eq {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (ts : ∀ i : Fin n, GroundTerm L (σ i)) :
    MSStructure.funMap (L := L) (M := GroundTerm L) f ts = MSTerm.func f ts := rfl

/-- Relation symbols on `GroundTerm L` are identically empty. -/
@[simp, grind =] lemma relMap_eq {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) :
    MSStructure.relMap (L := L) (M := GroundTerm L) R = ∅ := rfl

/-- Ground terms have no free-variable occurrences, so realizing a ground term in any
`L`-structure is independent of the variable assignment. -/
lemma realize_eq {M : S → Type w₁} [L.MSStructure M] {s : S}
    (v₁ v₂ : ∀ s', Empty → M s') (t : GroundTerm L s) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var a => exact a.elim
  | func f ts ih =>
    rw [MSTerm.realize_func, MSTerm.realize_func]
    congr 1
    funext i
    exact ih i

end GroundTerm

end GroundTerms

section TreeAutomatonCore

variable {S : Type w}

/-- A bottom-up deterministic tree automaton (DTA) over a multi-sorted language `L` on a
sort-indexed state family `Q : S → Type w₁`, assigning a deterministic transition map
`delta f : (∀ i, Q (σ i)) → Q s` to every function symbol `f : L.Functions n σ s`. -/
@[ext] structure TreeAutomaton (L : MSLanguage.{u, v, w} S) (Q : S → Type w₁) :
    Type (max u w w₁) where
  /-- Deterministic bottom-up transition map for each function symbol. -/
  delta : ∀ {n : ℕ} {σ : Fin n → S} {s : S}, L.Functions n σ s → (∀ i : Fin n, Q (σ i)) → Q s

namespace TreeAutomaton

variable {L : MSLanguage.{u, v, w} S} {Q : S → Type w₁} {Q' : S → Type w₂}

/-- Algebraic `L`-structure induced by a bottom-up DTA `A` on its state family `Q` (with empty
relations). -/
@[expose, instance_reducible] def toMSStructure (A : TreeAutomaton L Q) : L.MSStructure Q where
  funMap f qs := A.delta f qs
  relMap _ := ∅

/-- Definitional unfolding of `TreeAutomaton.toMSStructure`. -/
lemma toMSStructure_def (A : TreeAutomaton L Q) :
    A.toMSStructure = ⟨fun f qs ↦ A.delta f qs, fun _ ↦ ∅⟩ := rfl

/-- Function interpretation of `A.toMSStructure` coincides with `A.delta`. -/
lemma funMap_toMSStructure (A : TreeAutomaton L Q)
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (qs : ∀ i : Fin n, Q (σ i)) :
    @MSStructure.funMap S L Q A.toMSStructure n σ s f qs = A.delta f qs := rfl

/-- Relation interpretation of `A.toMSStructure` is empty. -/
lemma relMap_toMSStructure (A : TreeAutomaton L Q)
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) :
    @MSStructure.relMap S L Q A.toMSStructure n σ R = ∅ := rfl

/-- Bottom-up run evaluation of a ground term `t : GroundTerm L s` in a DTA `A`. -/
@[expose] def run (A : TreeAutomaton L Q) : ∀ {s : S}, GroundTerm L s → Q s
  | _, .var a => a.elim
  | _, .func f ts => A.delta f (fun i ↦ A.run (ts i))

/-- Bottom-up run evaluation on a constructor application `MSTerm.func f ts`. -/
@[simp, grind =] lemma run_func (A : TreeAutomaton L Q) {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (ts : ∀ i : Fin n, GroundTerm L (σ i)) :
    A.run (MSTerm.func f ts) = A.delta f (fun i ↦ A.run (ts i)) := rfl

/-- Bottom-up run evaluation equals term realization in `A.toMSStructure`. -/
lemma run_eq_realize (A : TreeAutomaton L Q) {s : S} (t : GroundTerm L s) :
    A.run t = @MSTerm.realize S L Q A.toMSStructure (fun _ ↦ Empty)
      (fun _ a ↦ a.elim) s t := by
  induction t with
  | var a => exact a.elim
  | func f ts ih =>
    let _ : L.MSStructure Q := A.toMSStructure
    rw [run_func, MSTerm.realize_func, funMap_toMSStructure]
    congr 1
    funext i
    exact ih i

/-- Evaluation of an open multi-sorted term `t : L.MSTerm α s` under a state assignment
`ρ : ∀ s', α s' → Q s'`. -/
@[expose] def evalTerm (A : TreeAutomaton L Q) {α : S → Type z₁} (ρ : ∀ s', α s' → Q s') :
    ∀ {s : S}, L.MSTerm α s → Q s
  | _, .var a => ρ _ a
  | _, .func f ts => A.delta f (fun i ↦ A.evalTerm ρ (ts i))

/-- Evaluating a variable term under `ρ` returns `ρ s a`. -/
@[simp, grind =] lemma evalTerm_var (A : TreeAutomaton L Q) {α : S → Type z₁}
    (ρ : ∀ s', α s' → Q s') {s : S} (a : α s) :
    A.evalTerm ρ (MSTerm.var a) = ρ s a := rfl

/-- Evaluating a constructor term under `ρ` applies `A.delta`. -/
@[simp, grind =] lemma evalTerm_func (A : TreeAutomaton L Q) {α : S → Type z₁}
    (ρ : ∀ s', α s' → Q s') {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (ts : ∀ i : Fin n, L.MSTerm α (σ i)) :
    A.evalTerm ρ (MSTerm.func f ts) = A.delta f (fun i ↦ A.evalTerm ρ (ts i)) := rfl

/-- Open-term evaluation `A.evalTerm ρ` agrees with `MSTerm.realize` in `A.toMSStructure`. -/
lemma evalTerm_eq_realize (A : TreeAutomaton L Q) {α : S → Type z₁}
    (ρ : ∀ s', α s' → Q s') {s : S} (t : L.MSTerm α s) :
    A.evalTerm ρ t = @MSTerm.realize S L Q A.toMSStructure α ρ s t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    let _ : L.MSStructure Q := A.toMSStructure
    rw [evalTerm_func, MSTerm.realize_func, funMap_toMSStructure]
    congr 1
    funext i
    exact ih i

/-- Running `A` on a grounded substitution `t.subst θ` equals evaluating `t` under `A.run ∘ θ`. -/
@[simp, grind =] theorem run_subst (A : TreeAutomaton L Q) {α : S → Type z₁}
    (θ : ∀ ⦃s'⦄, α s' → GroundTerm L s') {s : S} (t : L.MSTerm α s) :
    A.run (t.subst θ) = A.evalTerm (fun _ a ↦ A.run (θ a)) t := by
  let _ : L.MSStructure Q := A.toMSStructure
  rw [run_eq_realize, MSTerm.realize_subst, evalTerm_eq_realize]
  congr 1
  funext s' a
  exact (run_eq_realize A (θ a)).symm

/-- The language of ground terms of sort `s` recognized by state `q : Q s`. -/
@[expose] def lang (A : TreeAutomaton L Q) {s : S} (q : Q s) : Set (GroundTerm L s) :=
  {t | A.run t = q}

/-- Definitional unfolding of `TreeAutomaton.lang`. -/
lemma lang_def (A : TreeAutomaton L Q) {s : S} (q : Q s) :
    A.lang q = {t | A.run t = q} := rfl

/-- Membership characterization for `TreeAutomaton.lang`. -/
@[simp, grind =] lemma mem_lang_iff (A : TreeAutomaton L Q) {s : S} {q : Q s}
    {t : GroundTerm L s} : t ∈ A.lang q ↔ A.run t = q := Iff.rfl

/-- Completeness and determinism: every ground term is recognized by a unique state. -/
theorem existsUnique_mem_lang (A : TreeAutomaton L Q) {s : S} (t : GroundTerm L s) :
    ∃! q : Q s, t ∈ A.lang q :=
  ⟨A.run t, rfl, fun _ hq ↦ hq.symm⟩

/-- Distinct states recognize disjoint ground-term languages. -/
theorem disjoint_lang_of_ne (A : TreeAutomaton L Q) {s : S} {q₁ q₂ : Q s} (hne : q₁ ≠ q₂) :
    Disjoint (A.lang q₁) (A.lang q₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The state languages of sort `s` cover all ground terms of sort `s`. -/
theorem iUnion_lang_eq_univ (A : TreeAutomaton L Q) (s : S) :
    (⋃ q : Q s, A.lang q) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, mem_lang_iff, Set.mem_univ, iff_true]
  exact ⟨A.run t, rfl⟩

/-- Ground-term language accepted by a subset `F : Set (Q s)` of accepting states. -/
@[expose] def accepts (A : TreeAutomaton L Q) {s : S} (F : Set (Q s)) : Set (GroundTerm L s) :=
  {t | A.run t ∈ F}

/-- Definitional unfolding of `TreeAutomaton.accepts`. -/
lemma accepts_def (A : TreeAutomaton L Q) {s : S} (F : Set (Q s)) :
    A.accepts F = {t | A.run t ∈ F} := rfl

/-- Membership characterization for `TreeAutomaton.accepts`. -/
@[simp, grind =] lemma mem_accepts_iff (A : TreeAutomaton L Q) {s : S} {F : Set (Q s)}
    {t : GroundTerm L s} : t ∈ A.accepts F ↔ A.run t ∈ F := Iff.rfl

/-- The run homomorphism from the ground term structure `GroundTerm L` to `A.toMSStructure`. -/
@[expose] def runHom (A : TreeAutomaton L Q) :
    let _ : L.MSStructure Q := A.toMSStructure
    GroundTerm L →[L] Q :=
  let _ : L.MSStructure Q := A.toMSStructure
  { toFun := fun _ t ↦ A.run t
    map_fun' := fun _ _ ↦ rfl
    map_rel' := fun _ _ h ↦ False.elim h }

/-- Applying `A.runHom` evaluates `A.run`. -/
@[simp] lemma runHom_apply (A : TreeAutomaton L Q) {s : S} (t : GroundTerm L s) :
    @Hom.toFun S L (GroundTerm L) Q (GroundTerm.instMSStructure L) A.toMSStructure A.runHom s t =
      A.run t := rfl

/-- Initiality of the ground term algebra: `A.runHom` is the unique `L`-homomorphism from
`GroundTerm L` to `A.toMSStructure`. -/
theorem hom_eq_runHom (A : TreeAutomaton L Q)
    (h : @Hom S L (GroundTerm L) Q (GroundTerm.instMSStructure L) A.toMSStructure) :
    h = A.runHom := by
  let _ : L.MSStructure Q := A.toMSStructure
  ext s t
  induction t with
  | var a => exact a.elim
  | func f ts ih =>
    have hmap := h.map_fun' f ts
    simp only [GroundTerm.funMap_eq, funMap_toMSStructure] at hmap
    rw [hmap]
    exact congrArg (A.delta f) (funext ih)

/-- State-relabelling transport of a DTA along a sort-indexed family of bijections
`π : ∀ s, Q s ≃ Q' s`. -/
@[expose] def reindex (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) : TreeAutomaton L Q' where
  delta f qs := π _ (A.delta f (fun i ↦ (π _).symm (qs i)))

/-- Transition rule of `A.reindex π`. -/
@[simp, grind =] lemma reindex_delta (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (qs : ∀ i : Fin n, Q' (σ i)) :
    (A.reindex π).delta f qs = π s (A.delta f (fun i ↦ (π (σ i)).symm (qs i))) := rfl

/-- Equivariance of bottom-up runs under state relabelling. -/
@[simp, grind =] theorem run_reindex (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {s : S} (t : GroundTerm L s) :
    (A.reindex π).run t = π s (A.run t) := by
  induction t with
  | var a => exact a.elim
  | func f ts ih =>
    simp only [run_func, reindex_delta]
    congr 2
    funext i
    rw [ih i, _root_.Equiv.symm_apply_apply]

/-- Equivariance of open-term evaluation under state relabelling. -/
@[simp] theorem evalTerm_reindex (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {α : S → Type z₁} (ρ : ∀ s', α s' → Q s') {s : S} (t : L.MSTerm α s) :
    (A.reindex π).evalTerm (fun s' a ↦ π s' (ρ s' a)) t = π s (A.evalTerm ρ t) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [evalTerm_func, reindex_delta]
    congr 2
    funext i
    rw [ih i, _root_.Equiv.symm_apply_apply]

/-- State languages are invariant under state relabelling. -/
@[simp, grind =] theorem lang_reindex (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {s : S} (q : Q s) :
    (A.reindex π).lang (π s q) = A.lang q := by
  ext t
  simp only [mem_lang_iff, run_reindex, EmbeddingLike.apply_eq_iff_eq]

/-- Relabelling by the identity equivalence leaves the automaton unchanged. -/
@[simp, grind =] lemma reindex_refl (A : TreeAutomaton L Q) :
    A.reindex (fun _ ↦ _root_.Equiv.refl _) = A := by
  ext n σ s f qs
  rfl

/-- Relabelling is functorial under composition of state equivalences. -/
lemma reindex_trans {Q'' : S → Type*} (A : TreeAutomaton L Q) (π₁ : ∀ s, Q s ≃ Q' s)
    (π₂ : ∀ s, Q' s ≃ Q'' s) :
    (A.reindex π₁).reindex π₂ = A.reindex (fun s ↦ (π₁ s).trans (π₂ s)) := by
  ext n σ s f qs
  rfl

/-- Product of two bottom-up deterministic tree automata on the coordinatewise product state
family `fun s ↦ Q s × Q' s`. -/
@[expose] def prod (A : TreeAutomaton L Q) (B : TreeAutomaton L Q') :
    TreeAutomaton L (fun s ↦ Q s × Q' s) where
  delta f qs := (A.delta f (fun i ↦ (qs i).1), B.delta f (fun i ↦ (qs i).2))

/-- Transition rule of the product automaton `A.prod B`. -/
@[simp, grind =] lemma prod_delta (A : TreeAutomaton L Q) (B : TreeAutomaton L Q')
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (qs : ∀ i : Fin n, Q (σ i) × Q' (σ i)) :
    (A.prod B).delta f qs = (A.delta f (fun i ↦ (qs i).1), B.delta f (fun i ↦ (qs i).2)) := rfl

/-- Runs of the product automaton compute coordinatewise runs. -/
@[simp, grind =] theorem run_prod (A : TreeAutomaton L Q) (B : TreeAutomaton L Q')
    {s : S} (t : GroundTerm L s) :
    (A.prod B).run t = (A.run t, B.run t) := by
  induction t with
  | var a => exact a.elim
  | func f ts ih =>
    simp only [run_func, prod_delta]
    congr 1 <;> (congr 1; funext i; rw [ih i])

/-- Trivial one-state bottom-up deterministic tree automaton on `fun _ ↦ PUnit`. -/
@[expose] def trivial (L : MSLanguage.{u, v, w} S) :
    TreeAutomaton L (fun _ ↦ PUnit.{w₁ + 1}) where
  delta _ _ := PUnit.unit

/-- Every ground term evaluates to `PUnit.unit` in `TreeAutomaton.trivial L`. -/
@[simp, grind =] lemma run_trivial (L : MSLanguage.{u, v, w} S) {s : S} (t : GroundTerm L s) :
    (TreeAutomaton.trivial.{u, v, w, w₁} L).run t = PUnit.unit := rfl

end TreeAutomaton

/-- A set of ground terms `T : Set (GroundTerm L s)` is regular (recognizable) if it is accepted
by some finite-state bottom-up deterministic tree automaton over `L` (with `Q s' : Type 0` finite
for every sort `s'`). -/
def IsRegularGroundSet {L : MSLanguage.{u, v, w} S} {s : S} (T : Set (GroundTerm L s)) : Prop :=
  ∃ (Q : S → Type) (_ : ∀ s', Finite (Q s')) (A : TreeAutomaton L Q) (F : Set (Q s)),
    A.accepts F = T

/-- Unfolding characterization of `IsRegularGroundSet`. -/
lemma isRegularGroundSet_iff {L : MSLanguage.{u, v, w} S} {s : S} {T : Set (GroundTerm L s)} :
    IsRegularGroundSet T ↔
      ∃ (Q : S → Type) (_ : ∀ s', Finite (Q s')) (A : TreeAutomaton L Q) (F : Set (Q s)),
        A.accepts F = T := Iff.rfl

namespace IsRegularGroundSet

variable {L : MSLanguage.{u, v, w} S} {s : S}

/-- The empty set of ground terms is regular. -/
theorem empty : IsRegularGroundSet (∅ : Set (GroundTerm L s)) := by
  refine ⟨fun _ ↦ Unit, fun _ ↦ inferInstance, TreeAutomaton.trivial L, ∅, ?_⟩
  ext t
  simp

/-- The full set of all ground terms of sort `s` is regular. -/
theorem univ : IsRegularGroundSet (Set.univ : Set (GroundTerm L s)) := by
  refine ⟨fun _ ↦ Unit, fun _ ↦ inferInstance, TreeAutomaton.trivial L, Set.univ, ?_⟩
  ext t
  simp

/-- Regular sets of ground terms are closed under complement. -/
theorem compl {T : Set (GroundTerm L s)} (hT : IsRegularGroundSet T) :
    IsRegularGroundSet Tᶜ := by
  rcases hT with ⟨Q, hfin, A, F, rfl⟩
  refine ⟨Q, hfin, A, Fᶜ, ?_⟩
  ext t
  simp

/-- Regular sets of ground terms are closed under binary intersection. -/
theorem inter {T₁ T₂ : Set (GroundTerm L s)}
    (h₁ : IsRegularGroundSet T₁) (h₂ : IsRegularGroundSet T₂) :
    IsRegularGroundSet (T₁ ∩ T₂) := by
  rcases h₁ with ⟨Q₁, hfin₁, A₁, F₁, rfl⟩
  rcases h₂ with ⟨Q₂, hfin₂, A₂, F₂, rfl⟩
  refine ⟨fun s' ↦ Q₁ s' × Q₂ s', fun s' ↦ by have := hfin₁ s'; have := hfin₂ s'; infer_instance,
    A₁.prod A₂, F₁ ×ˢ F₂, ?_⟩
  ext t
  simp

/-- Regular sets of ground terms are closed under binary union. -/
theorem union {T₁ T₂ : Set (GroundTerm L s)}
    (h₁ : IsRegularGroundSet T₁) (h₂ : IsRegularGroundSet T₂) :
    IsRegularGroundSet (T₁ ∪ T₂) := by
  rcases h₁ with ⟨Q₁, hfin₁, A₁, F₁, rfl⟩
  rcases h₂ with ⟨Q₂, hfin₂, A₂, F₂, rfl⟩
  refine ⟨fun s' ↦ Q₁ s' × Q₂ s', fun s' ↦ by have := hfin₁ s'; have := hfin₂ s'; infer_instance,
    A₁.prod A₂, (F₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ F₂), ?_⟩
  ext t
  simp

end IsRegularGroundSet

/-- A relational bottom-up deterministic tree automaton over `L` consists of a DTA `toAutomaton`
on state family `Q` together with a relation interpretation `rel` on state tuples for every relation
symbol of `L`. -/
@[ext] structure RelTreeAutomaton (L : MSLanguage.{u, v, w} S) (Q : S → Type w₁) :
    Type (max u v w w₁) where
  /-- Underlying deterministic bottom-up tree automaton for constructor transitions. -/
  toAutomaton : TreeAutomaton L Q
  /-- Predicate interpretation on state tuples for each relation symbol of `L`. -/
  rel : ∀ {n : ℕ} {σ : Fin n → S}, L.Relations n σ → Set (∀ i : Fin n, Q (σ i))

namespace RelTreeAutomaton

variable {L : MSLanguage.{u, v, w} S} {Q : S → Type w₁} {Q' : S → Type w₂}

/-- Multi-sorted `L`-structure on `Q` induced by a relational tree automaton `A`. -/
@[expose, instance_reducible] def toMSStructure (A : RelTreeAutomaton L Q) : L.MSStructure Q where
  funMap f qs := A.toAutomaton.delta f qs
  relMap R := A.rel R

/-- Definitional unfolding of `RelTreeAutomaton.toMSStructure`. -/
lemma toMSStructure_def (A : RelTreeAutomaton L Q) :
    A.toMSStructure = ⟨fun f qs ↦ A.toAutomaton.delta f qs, fun R ↦ A.rel R⟩ := rfl

/-- Herbrand relation interpretation on `GroundTerm L` recognized by a relational tree automaton:
a ground tuple `ts` belongs to `A.herbrandRel R` iff the tuple of run states belongs to
`A.rel R`. -/
@[expose] def herbrandRel (A : RelTreeAutomaton L Q) {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) : Set (∀ i : Fin n, GroundTerm L (σ i)) :=
  {ts | (fun i ↦ A.toAutomaton.run (ts i)) ∈ A.rel R}

/-- Definitional unfolding of `RelTreeAutomaton.herbrandRel`. -/
lemma herbrandRel_def (A : RelTreeAutomaton L Q) {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) :
    A.herbrandRel R = {ts | (fun i ↦ A.toAutomaton.run (ts i)) ∈ A.rel R} := rfl

/-- Membership characterization for `RelTreeAutomaton.herbrandRel`. -/
@[simp, grind =] lemma mem_herbrandRel_iff (A : RelTreeAutomaton L Q) {n : ℕ} {σ : Fin n → S}
    {R : L.Relations n σ} {ts : ∀ i : Fin n, GroundTerm L (σ i)} :
    ts ∈ A.herbrandRel R ↔ (fun i ↦ A.toAutomaton.run (ts i)) ∈ A.rel R := Iff.rfl

/-- State-relabelling transport of a relational tree automaton along `π : ∀ s, Q s ≃ Q' s`. -/
@[expose] def reindex (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) :
    RelTreeAutomaton L Q' where
  toAutomaton := A.toAutomaton.reindex π
  rel R := {qs | (fun i ↦ (π _).symm (qs i)) ∈ A.rel R}

/-- Underlying automaton of `A.reindex π` is `A.toAutomaton.reindex π`. -/
@[simp, grind =] lemma reindex_toAutomaton (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) :
    (A.reindex π).toAutomaton = A.toAutomaton.reindex π := rfl

/-- Membership in `(A.reindex π).rel R`. -/
@[simp, grind =] lemma mem_reindex_rel_iff (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {n : ℕ} {σ : Fin n → S} {R : L.Relations n σ} {qs : ∀ i : Fin n, Q' (σ i)} :
    qs ∈ (A.reindex π).rel R ↔ (fun i ↦ (π (σ i)).symm (qs i)) ∈ A.rel R := Iff.rfl

/-- State relabelling preserves the recognized Herbrand interpretation identically. -/
@[simp, grind =] theorem herbrandRel_reindex (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) :
    (A.reindex π).herbrandRel R = A.herbrandRel R := by
  ext ts
  simp only [mem_herbrandRel_iff, reindex_toAutomaton, mem_reindex_rel_iff,
    TreeAutomaton.run_reindex, _root_.Equiv.symm_apply_apply]

end RelTreeAutomaton

end TreeAutomatonCore

end PaperLib.FirstOrder.MSLanguage
