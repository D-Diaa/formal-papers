module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Partial Permutation Digraphs, Cycle Components, and Symmetric-Group Completions

Combinatorics of **partial permutation digraphs** on `[Fintype V]` and their completions in
`Equiv.Perm V`:
1. **Structure and cycles**: `Digraph.IsPartialPerm`, deterministic transitions, `induce` and `Iso`
   invariance, `F.arcCount ≤ Fintype.card V`, `Digraph.IsOnPartialCycle`, induced bijection
   `Digraph.IsPartialPerm.partialCyclePerm`, `Digraph.partialCycleSetoid`, cycle count
   `Digraph.partialPermCycleCount`, and evaluations on `⊥` and `Digraph.singleArcDigraph`.
2. **Completions**: `Digraph.partialPermExtensions` with count `(|V| - F.arcCount)!` and orbit sum
   `(|V| - F.arcCount)! * (harmonic (|V| - F.arcCount) + F.partialPermCycleCount)` over `ℚ` and `ℝ`.
3. **Inclusion-exclusion and `Fin 3` benchmarks**: counts and orbit sums for permutations avoiding
   a `2`-cycle (`π a ≠ b ∧ π b ≠ a`) and moving `x₀` (`π x₀ ≠ x₀`).

## Main declarations

- `Digraph.IsPartialPerm`, `Digraph.isPartialPerm_iff_unique_adj`, `Digraph.IsPartialPerm.induce`,
  `Digraph.Iso.isPartialPerm_iff`, `Digraph.IsPartialPerm.arcCount_le_card`,
  `Digraph.IsOnPartialCycle`, `Digraph.IsPartialPerm.partialCyclePerm`,
  `Digraph.partialCycleSetoid`, `Digraph.partialPermCycleCount`,
  `Digraph.Iso.partialPermCycleCount_eq`, `Digraph.singleArcDigraph`
- `Digraph.partialPermExtensions`, `Digraph.IsPartialPerm.card_partialPermExtensions`,
  `Digraph.IsPartialPerm.sum_orbitCount_partialPermExtensions_rat`,
  `Digraph.IsPartialPerm.sum_orbitCount_partialPermExtensions`, `Digraph.card_perm_avoid_twoCycle`,
  `Digraph.card_perm_avoid_twoCycle_eq_mul`, `Digraph.card_perm_avoid_twoCycle_of_three_le`,
  `Digraph.card_perm_avoid_twoCycle_cast_real`, `Digraph.sum_orbitCount_perm_avoid_twoCycle_rat`,
  `Digraph.sum_orbitCount_perm_avoid_twoCycle`, `Digraph.card_perm_apply_ne`,
  `Digraph.sum_orbitCount_perm_apply_ne_rat`, `Digraph.sum_orbitCount_perm_apply_ne`,
  `Digraph.div_card_sum_orbitCount_perm_apply_ne`, `Digraph.exists_fin_three_partialPerm_witnesses`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph
section UnconditionalDefs
variable {V W : Type*}

/-- A vertex `v` lies on a prescribed directed cycle of `F` (of length `≥ 1`, including self-loops)
if it reaches itself in one or more directed steps along `F.Adj`. -/
def IsOnPartialCycle (F : Digraph V) (v : V) : Prop := TransGen F.Adj v v

lemma isOnPartialCycle_def (F : Digraph V) (v : V) :
    F.IsOnPartialCycle v = TransGen F.Adj v v := rfl

@[grind =] theorem isOnPartialCycle_iff {F : Digraph V} {v : V} :
    F.IsOnPartialCycle v ↔ TransGen F.Adj v v := .rfl

@[simp] theorem not_isOnPartialCycle_bot (v : V) : ¬ (⊥ : Digraph V).IsOnPartialCycle v :=
  fun h ↦ (TransGen.head'_iff.mp h).choose_spec.1

/-- Mutual-reachability equivalence relation on `{v : V // F.IsOnPartialCycle v}`. -/
def partialCycleSetoid (F : Digraph V) : Setoid {v : V // F.IsOnPartialCycle v} where
  r x y := ReflTransGen F.Adj x.1 y.1 ∧ ReflTransGen F.Adj y.1 x.1
  iseqv := ⟨fun _ ↦ ⟨.refl, .refl⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

@[simp, grind =] theorem partialCycleSetoid_rel_iff {F : Digraph V}
    {x y : {v : V // F.IsOnPartialCycle v}} :
    partialCycleSetoid F x y ↔ ReflTransGen F.Adj x.1 y.1 ∧ ReflTransGen F.Adj y.1 x.1 := .rfl

/-- Number of prescribed directed cycles (including self-loops as `1`-cycles) in `F`. -/
noncomputable def partialPermCycleCount (F : Digraph V) : ℕ :=
  Nat.card (Quotient (partialCycleSetoid F))

lemma partialPermCycleCount_def (F : Digraph V) :
    F.partialPermCycleCount = Nat.card (Quotient (partialCycleSetoid F)) := rfl

private def partialCycleQuotientMap {D₁ : Digraph V} {D₂ : Digraph W} (f : V → W)
    (hcyc : ∀ x, D₁.IsOnPartialCycle x ↔ D₂.IsOnPartialCycle (f x))
    (hrt : ∀ x y, ReflTransGen D₁.Adj x y ↔ ReflTransGen D₂.Adj (f x) (f y)) :
    Quotient (partialCycleSetoid D₁) → Quotient (partialCycleSetoid D₂) :=
  Quotient.map (sa := partialCycleSetoid D₁) (sb := partialCycleSetoid D₂)
    (fun x ↦ ⟨f x.1, (hcyc x.1).mp x.2⟩) fun x y h ↦ ⟨(hrt x.1 y.1).mp h.1, (hrt y.1 x.1).mp h.2⟩

private lemma injective_partialCycleQuotientMap {D₁ : Digraph V} {D₂ : Digraph W} {f : V → W}
    (hcyc : ∀ x, D₁.IsOnPartialCycle x ↔ D₂.IsOnPartialCycle (f x))
    (hrt : ∀ x y, ReflTransGen D₁.Adj x y ↔ ReflTransGen D₂.Adj (f x) (f y)) :
    Injective (partialCycleQuotientMap f hcyc hrt) :=
  Quotient.ind₂ fun x y hxy ↦ Quotient.sound <| by
    have h := Quotient.exact (s := partialCycleSetoid D₂) hxy
    exact ⟨(hrt x.1 y.1).mpr h.1, (hrt y.1 x.1).mpr h.2⟩

private lemma reflTransGen_and_transGen_of_step {r₁ : V → V → Prop} {r₂ : W → W → Prop} {f : V → W}
    (hstep : ∀ x y, r₁ x y → TransGen r₂ (f x) (f y)) :
    (∀ x y, ReflTransGen r₁ x y → ReflTransGen r₂ (f x) (f y)) ∧
      (∀ x y, TransGen r₁ x y → TransGen r₂ (f x) (f y)) :=
  ⟨fun _ _ h ↦ by induction h with
    | refl => exact .refl | tail _ hbc ih => exact ih.trans (hstep _ _ hbc).to_reflTransGen,
   fun _ _ h ↦ by induction h with
    | single hxy => exact hstep _ _ hxy | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)⟩

/-- Digraph isomorphisms preserve `partialPermCycleCount`. -/
theorem Iso.partialPermCycleCount_eq {F : Digraph V} {E : Digraph W} (φ : F.Iso E) :
    F.partialPermCycleCount = E.partialPermCycleCount := by
  have h1 := reflTransGen_and_transGen_of_step (r₁ := F.Adj) (r₂ := E.Adj) (f := φ)
    fun _ _ h ↦ .single (φ.map_rel_iff.mpr h)
  have h2 := reflTransGen_and_transGen_of_step (r₁ := E.Adj) (r₂ := F.Adj) (f := φ.symm)
    fun _ _ h ↦ .single (φ.symm.map_rel_iff.mpr h)
  have hcyc (x : V) : F.IsOnPartialCycle x ↔ E.IsOnPartialCycle (φ x) :=
    ⟨h1.2 x x, fun h ↦ by simpa [IsOnPartialCycle] using h2.2 (φ x) (φ x) h⟩
  have hrt (x y : V) : ReflTransGen F.Adj x y ↔ ReflTransGen E.Adj (φ x) (φ y) :=
    ⟨h1.1 x y, fun h ↦ by simpa using h2.1 (φ x) (φ y) h⟩
  rw [partialPermCycleCount_def, partialPermCycleCount_def]
  refine Nat.card_congr (Equiv.ofBijective (partialCycleQuotientMap φ hcyc hrt)
    ⟨injective_partialCycleQuotientMap hcyc hrt, fun c ↦ ?_⟩)
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep c
  exact ⟨Quotient.mk _ ⟨φ.symm w, (hcyc (φ.symm w)).mpr (by simpa using hw)⟩,
    congrArg (Quotient.mk _) (Subtype.ext (φ.apply_symm_apply w))⟩

@[simp] theorem partialPermCycleCount_bot : (⊥ : Digraph V).partialPermCycleCount = 0 := by
  rw [partialPermCycleCount_def]
  have _ : IsEmpty {v : V // (⊥ : Digraph V).IsOnPartialCycle v} :=
    ⟨fun x ↦ not_isOnPartialCycle_bot x.1 x.2⟩
  have _ : IsEmpty (Quotient (partialCycleSetoid (⊥ : Digraph V))) := ⟨Quotient.ind isEmptyElim⟩
  exact Nat.card_of_isEmpty

/-- The digraph on `V` containing only the single directed arc `(u, v)`. -/
def singleArcDigraph (u v : V) : Digraph V where Adj x y := x = u ∧ y = v

lemma singleArcDigraph_def (u v : V) : singleArcDigraph u v = ⟨fun x y ↦ x = u ∧ y = v⟩ := rfl

@[simp, grind =] theorem singleArcDigraph_adj (u v x y : V) :
    (singleArcDigraph u v).Adj x y ↔ x = u ∧ y = v := .rfl

private lemma transGen_singleArcDigraph_iff {u v x y : V} :
    TransGen (singleArcDigraph u v).Adj x y ↔ x = u ∧ y = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  induction h with | single hxy => exact hxy | tail _ hbc ih => exact ⟨ih.1, hbc.2⟩

/-- A single self-loop `singleArcDigraph u u` forms `1` prescribed `1`-cycle. -/
@[simp] theorem partialPermCycleCount_singleArcDigraph_self (u : V) :
    (singleArcDigraph u u).partialPermCycleCount = 1 := by
  rw [partialPermCycleCount_def]
  have hcyc (x : V) : (singleArcDigraph u u).IsOnPartialCycle x ↔ x = u := by
    simp [IsOnPartialCycle, transGen_singleArcDigraph_iff]
  let u₀ : {v : V // (singleArcDigraph u u).IsOnPartialCycle v} := ⟨u, (hcyc u).mpr rfl⟩
  let _ : Unique (Quotient (partialCycleSetoid (singleArcDigraph u u))) :=
    { default := Quotient.mk _ u₀
      uniq := Quotient.ind fun x ↦ congrArg (Quotient.mk _) (Subtype.ext ((hcyc x.1).mp x.2)) }
  exact Nat.card_unique

/-- A non-loop single arc `singleArcDigraph u v` (`u ≠ v`) forms `0` prescribed cycles. -/
theorem partialPermCycleCount_singleArcDigraph_of_ne {u v : V} (h : u ≠ v) :
    (singleArcDigraph u v).partialPermCycleCount = 0 := by
  rw [partialPermCycleCount_def]
  have _ : IsEmpty {w : V // (singleArcDigraph u v).IsOnPartialCycle w} :=
    ⟨fun ⟨_, hw⟩ ↦ (h ((transGen_singleArcDigraph_iff.mp hw).1.symm.trans
      (transGen_singleArcDigraph_iff.mp hw).2)).elim⟩
  have _ : IsEmpty (Quotient (partialCycleSetoid (singleArcDigraph u v))) :=
    ⟨Quotient.ind isEmptyElim⟩
  exact Nat.card_of_isEmpty

/-- `singleArcDigraph a b ⊔ singleArcDigraph b a` has `1` prescribed cycle. -/
@[simp] theorem partialPermCycleCount_singleArcDigraph_sup (a b : V) :
    (singleArcDigraph a b ⊔ singleArcDigraph b a).partialPermCycleCount = 1 := by
  set F := singleArcDigraph a b ⊔ singleArcDigraph b a
  have hab_adj : F.Adj a b := .inl ⟨rfl, rfl⟩
  have hba_adj : F.Adj b a := .inr ⟨rfl, rfl⟩
  have hmem (x : V) (hx : F.IsOnPartialCycle x) : x = a ∨ x = b := by
    obtain ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ := TransGen.head'_iff.mp hx; exacts [.inl rfl, .inr rfl]
  rw [partialPermCycleCount_def]
  let _ : Unique (Quotient (partialCycleSetoid F)) :=
    { default := Quotient.mk _ ⟨a, (TransGen.single hab_adj).tail hba_adj⟩
      uniq := Quotient.ind fun ⟨x, hx⟩ ↦ Quotient.sound <| by
        rcases hmem x hx with rfl | rfl
        exacts [⟨.refl, .refl⟩, ⟨.single hba_adj, .single hab_adj⟩] }
  exact Nat.card_unique

private lemma reflTransGen_tail_transGen {r : V → V → Prop} {a b c : V}
    (h₁ : ReflTransGen r a b) (h₂ : r b c) : TransGen r a c := TransGen.tail'_iff.mpr ⟨b, h₁, h₂⟩

private lemma transGen_head_reflTransGen {r : V → V → Prop} {a b c : V}
    (h₁ : r a b) (h₂ : ReflTransGen r b c) : TransGen r a c := TransGen.head'_iff.mpr ⟨b, h₁, h₂⟩
end UnconditionalDefs

section BasicStructure
variable {V W : Type*} [Fintype V]
/-- A digraph `F` on `[Fintype V]` is a partial permutation digraph if every vertex has outdegree
at most `1` and indegree at most `1` (permitting self-loops). -/
def IsPartialPerm (F : Digraph V) : Prop := ∀ v : V, F.outDegree v ≤ 1 ∧ F.inDegree v ≤ 1

lemma isPartialPerm_def (F : Digraph V) :
    F.IsPartialPerm = ∀ v : V, F.outDegree v ≤ 1 ∧ F.inDegree v ≤ 1 := rfl

@[grind =] theorem isPartialPerm_iff {F : Digraph V} :
    F.IsPartialPerm ↔ ∀ v : V, F.outDegree v ≤ 1 ∧ F.inDegree v ≤ 1 := .rfl

/-- Every vertex in a partial permutation digraph has outdegree at most `1`. -/
theorem IsPartialPerm.outDegree_le_one {F : Digraph V} (hF : F.IsPartialPerm) (v : V) :
    F.outDegree v ≤ 1 := (hF v).1

/-- Every vertex in a partial permutation digraph has indegree at most `1`. -/
theorem IsPartialPerm.inDegree_le_one {F : Digraph V} (hF : F.IsPartialPerm) (v : V) :
    F.inDegree v ≤ 1 := (hF v).2

@[simp] theorem isPartialPerm_bot : (⊥ : Digraph V).IsPartialPerm := fun _ ↦ by simp

/-- Being a partial permutation digraph is downward closed under spanning subdigraph inclusion. -/
theorem IsPartialPerm.anti {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) (hF₂ : F₂.IsPartialPerm) :
    F₁.IsPartialPerm :=
  fun v ↦ ⟨(outDegree_mono hle v).trans (hF₂ v).1, (inDegree_mono hle v).trans (hF₂ v).2⟩

@[simp] theorem isPartialPerm_reverse_iff {F : Digraph V} :
    F.reverse.IsPartialPerm ↔ F.IsPartialPerm := by simp [isPartialPerm_iff, and_comm]

/-- `F.IsPartialPerm` holds iff outgoing and incoming neighbors are unique whenever they exist. -/
theorem isPartialPerm_iff_unique_adj {F : Digraph V} :
    F.IsPartialPerm ↔
      (∀ {u v₁ v₂ : V}, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂) ∧
        (∀ {u₁ u₂ v : V}, F.Adj u₁ v → F.Adj u₂ v → u₁ = u₂) := by
  simp_rw [isPartialPerm_iff, outDegree_def, inDegree_def,
    Set.ncard_le_one_iff (Set.toFinite _), mem_outNeighborSet_iff, mem_inNeighborSet_iff]
  exact ⟨fun h ↦ ⟨fun h₁ h₂ ↦ (h _).1 h₁ h₂, fun h₁ h₂ ↦ (h _).2 h₁ h₂⟩,
    fun h v ↦ ⟨fun h₁ h₂ ↦ h.1 h₁ h₂, fun h₁ h₂ ↦ h.2 h₁ h₂⟩⟩

/-- Deterministic forward transition: each vertex in `F` has at most one out-neighbor. -/
theorem IsPartialPerm.eq_of_adj_right {F : Digraph V} (hF : F.IsPartialPerm) {u v₁ v₂ : V}
    (h₁ : F.Adj u v₁) (h₂ : F.Adj u v₂) : v₁ = v₂ := (isPartialPerm_iff_unique_adj.mp hF).1 h₁ h₂

/-- Deterministic backward transition: each vertex in `F` has at most one in-neighbor. -/
theorem IsPartialPerm.eq_of_adj_left {F : Digraph V} (hF : F.IsPartialPerm) {u₁ u₂ v : V}
    (h₁ : F.Adj u₁ v) (h₂ : F.Adj u₂ v) : u₁ = u₂ := (isPartialPerm_iff_unique_adj.mp hF).2 h₁ h₂

/-- Inducing a partial permutation digraph on `S` yields a partial permutation digraph. -/
theorem IsPartialPerm.induce {F : Digraph V} (hF : F.IsPartialPerm) (S : Set V) [Fintype S] :
    (F.induce S).IsPartialPerm :=
  isPartialPerm_iff_unique_adj.mpr
    ⟨fun h₁ h₂ ↦ Subtype.ext (hF.eq_of_adj_right (induce_adj.mp h₁) (induce_adj.mp h₂)),
      fun h₁ h₂ ↦ Subtype.ext (hF.eq_of_adj_left (induce_adj.mp h₁) (induce_adj.mp h₂))⟩

/-- Digraph isomorphisms preserve and reflect `IsPartialPerm`. -/
theorem Iso.isPartialPerm_iff [Fintype W] {F : Digraph V} {E : Digraph W} (φ : F.Iso E) :
    F.IsPartialPerm ↔ E.IsPartialPerm := by
  refine ⟨fun hF w ↦ ?_, fun hE v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w; rw [φ.outDegree_eq v, φ.inDegree_eq v]; exact hF v
  · rw [← φ.outDegree_eq v, ← φ.inDegree_eq v]; exact hE (φ v)

/-- Every partial permutation digraph on `V` has at most `Fintype.card V` arcs. -/
theorem IsPartialPerm.arcCount_le_card {F : Digraph V} (hF : F.IsPartialPerm) :
    F.arcCount ≤ Fintype.card V := by
  rw [← sum_outDegree_eq_arcCount]; exact (Finset.sum_le_sum fun v _ ↦ (hF v).1).trans (by simp)

/-- In a partial permutation digraph, any out-neighbor of a cycle vertex also lies on a cycle. -/
theorem IsPartialPerm.isOnPartialCycle_of_adj_right {F : Digraph V} (hF : F.IsPartialPerm)
    {u v : V} (hu : F.IsOnPartialCycle u) (huv : F.Adj u v) : F.IsOnPartialCycle v := by
  obtain ⟨w, huw, hwu⟩ := TransGen.head'_iff.mp hu
  cases hF.eq_of_adj_right huv huw; exact reflTransGen_tail_transGen hwu huv

/-- In a partial permutation digraph, any in-neighbor of a cycle vertex also lies on a cycle. -/
theorem IsPartialPerm.isOnPartialCycle_of_adj_left {F : Digraph V} (hF : F.IsPartialPerm)
    {u v : V} (hv : F.IsOnPartialCycle v) (huv : F.Adj u v) : F.IsOnPartialCycle u := by
  obtain ⟨w, hvw, hwv⟩ := TransGen.tail'_iff.mp hv
  cases hF.eq_of_adj_left huv hwv; exact transGen_head_reflTransGen huv hvw

/-- Every cycle vertex of a partial permutation digraph has a unique out-neighbor on a cycle. -/
theorem IsPartialPerm.existsUnique_succ_of_isOnPartialCycle {F : Digraph V} (hF : F.IsPartialPerm)
    {v : V} (hv : F.IsOnPartialCycle v) : ∃! w : V, F.Adj v w ∧ F.IsOnPartialCycle w := by
  obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
  exact ⟨w, ⟨hvw, reflTransGen_tail_transGen hwv hvw⟩, fun _ hw' ↦ hF.eq_of_adj_right hw'.1 hvw⟩

/-- Every cycle vertex of a partial permutation digraph has a unique in-neighbor on a cycle. -/
theorem IsPartialPerm.existsUnique_pred_of_isOnPartialCycle {F : Digraph V} (hF : F.IsPartialPerm)
    {v : V} (hv : F.IsOnPartialCycle v) : ∃! u : V, F.Adj u v ∧ F.IsOnPartialCycle u := by
  obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hv
  exact ⟨u, ⟨huv, transGen_head_reflTransGen huv hvu⟩, fun _ hu' ↦ hF.eq_of_adj_left hu'.1 huv⟩

/-- Canonical permutation induced by `hF : F.IsPartialPerm` on `{v : V // F.IsOnPartialCycle v}`. -/
noncomputable def IsPartialPerm.partialCyclePerm {F : Digraph V} (hF : F.IsPartialPerm) :
    Equiv.Perm {v : V // F.IsOnPartialCycle v} :=
  let succ (x : {v : V // F.IsOnPartialCycle v}) : {v : V // F.IsOnPartialCycle v} :=
    ⟨_, (hF.existsUnique_succ_of_isOnPartialCycle x.2).choose_spec.1.2⟩
  let pred (x : {v : V // F.IsOnPartialCycle v}) : {v : V // F.IsOnPartialCycle v} :=
    ⟨_, (hF.existsUnique_pred_of_isOnPartialCycle x.2).choose_spec.1.2⟩
  { toFun := succ, invFun := pred
    left_inv := fun x ↦ Subtype.ext <| hF.eq_of_adj_left
      (hF.existsUnique_pred_of_isOnPartialCycle (succ x).2).choose_spec.1.1
      (hF.existsUnique_succ_of_isOnPartialCycle x.2).choose_spec.1.1
    right_inv := fun x ↦ Subtype.ext <| hF.eq_of_adj_right
      (hF.existsUnique_succ_of_isOnPartialCycle (pred x).2).choose_spec.1.1
      (hF.existsUnique_pred_of_isOnPartialCycle x.2).choose_spec.1.1 }

@[simp, grind =] theorem IsPartialPerm.adj_iff_partialCyclePerm_apply {F : Digraph V}
    (hF : F.IsPartialPerm) (x : {v : V // F.IsOnPartialCycle v}) (w : V) :
    F.Adj x.1 w ↔ w = (hF.partialCyclePerm x).1 :=
  have hspec := (hF.existsUnique_succ_of_isOnPartialCycle x.2).choose_spec.1.1
  ⟨fun h ↦ hF.eq_of_adj_right h hspec, fun h ↦ h ▸ hspec⟩

/-- On a partial permutation digraph, `partialCycleSetoid F` partitions
`{v : V // F.IsOnPartialCycle v}` into the disjoint cycle orbits of `hF.partialCyclePerm`. -/
theorem IsPartialPerm.partialCycleSetoid_iff_sameCycle {F : Digraph V} (hF : F.IsPartialPerm)
    {x y : {v : V // F.IsOnPartialCycle v}} :
    partialCycleSetoid F x y ↔ hF.partialCyclePerm.SameCycle x y := by
  have hpow (a : {v : V // F.IsOnPartialCycle v}) (z : V) :
      ReflTransGen F.Adj a.1 z ↔ ∃ k : ℕ, z = ((hF.partialCyclePerm ^ k) a).1 := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hyz ih =>
        obtain ⟨k, rfl⟩ := ih; rw [hF.adj_iff_partialCyclePerm_apply] at hyz
        exact ⟨k + 1, by rw [hyz, pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨k, rfl⟩; induction k with
      | zero => exact .refl
      | succ k ih =>
        exact ih.tail (by rw [hF.adj_iff_partialCyclePerm_apply, pow_succ', Equiv.Perm.mul_apply])
  rw [partialCycleSetoid_rel_iff, hpow, hpow]
  refine ⟨fun ⟨⟨k, hk⟩, _⟩ ↦ ⟨(k : ℤ), by ext; simpa using hk.symm⟩, fun hsc ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := hsc.exists_pos_pow_eq_of_mem_periodicPts
    (hF.partialCyclePerm.injective.mem_periodicPts x)
  obtain ⟨m, _, hm⟩ := hsc.symm.exists_pos_pow_eq_of_mem_periodicPts
    (hF.partialCyclePerm.injective.mem_periodicPts y)
  exact ⟨⟨k, congrArg Subtype.val hk.symm⟩, ⟨m, congrArg Subtype.val hm.symm⟩⟩

/-- `F.partialPermCycleCount` equals the orbit count of `hF.partialCyclePerm`. -/
theorem IsPartialPerm.partialPermCycleCount_eq_orbitCount {F : Digraph V} (hF : F.IsPartialPerm) :
    F.partialPermCycleCount = TauCeti.orbitCount hF.partialCyclePerm := by
  rw [partialPermCycleCount_def, TauCeti.orbitCount_def]
  exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun _ _ ↦ hF.partialCycleSetoid_iff_sameCycle)

/-- Every single-arc digraph `singleArcDigraph u v` is a partial permutation digraph. -/
theorem isPartialPerm_singleArcDigraph (u v : V) : (singleArcDigraph u v).IsPartialPerm :=
  isPartialPerm_iff_unique_adj.mpr ⟨fun a b ↦ a.2.trans b.2.symm, fun a b ↦ a.1.trans b.1.symm⟩

/-- Every single-arc digraph `singleArcDigraph u v` has arc count `1`. -/
@[simp] theorem arcCount_singleArcDigraph (u v : V) : (singleArcDigraph u v).arcCount = 1 := by
  rw [arcCount_def]
  have heq : (singleArcDigraph u v).arcSet = {(u, v)} := by ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [heq, Set.ncard_singleton]

/-- `singleArcDigraph a b ⊔ singleArcDigraph b a` is always a partial permutation digraph. -/
theorem isPartialPerm_singleArcDigraph_sup (a b : V) :
    (singleArcDigraph a b ⊔ singleArcDigraph b a).IsPartialPerm := by
  by_cases hab : a = b
  · subst hab; rw [sup_idem]; exact isPartialPerm_singleArcDigraph a a
  · refine isPartialPerm_iff_unique_adj.mpr ⟨?_, ?_⟩
    · rintro u v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      exacts [rfl, (hab h1).elim, (hab h1.symm).elim, rfl]
    · rintro u₁ u₂ v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
      exacts [rfl, (hab h2.symm).elim, (hab h2).elim, rfl]

/-- For `a ≠ b`, `singleArcDigraph a b ⊔ singleArcDigraph b a` has arc count `2`. -/
theorem arcCount_singleArcDigraph_sup {a b : V} (hab : a ≠ b) :
    (singleArcDigraph a b ⊔ singleArcDigraph b a).arcCount = 2 := by
  have hdisj : Disjoint (singleArcDigraph a b) (singleArcDigraph b a) := by
    rw [disjoint_iff]; ext x y
    simp only [inf_adj, singleArcDigraph_adj, bot_adj, iff_false, not_and]
    exact fun ⟨hx, _⟩ hx' _ ↦ hab (hx.symm.trans hx')
  rw [arcCount_sup_of_disjoint hdisj, arcCount_singleArcDigraph, arcCount_singleArcDigraph]
end BasicStructure
private lemma orbitCount_ofSubtype_eq_add_one {V : Type*} [Finite V] [DecidableEq V] (u : V)
    (π' : Equiv.Perm {x : V // x ≠ u}) :
    TauCeti.orbitCount (Equiv.Perm.ofSubtype π') = TauCeti.orbitCount π' + 1 :=
  (TauCeti.orbitCount_add_one_eq_of_semiconj (p := u) Subtype.val_injective (fun x ↦ x.2)
    (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) fun x ↦
      (Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ u)) π' x.2).symm).symm
section CompletionTheorem
variable {V : Type*} [Fintype V]
/-- Finset of permutations `π : Equiv.Perm V` extending `F` (`∀ u v, F.Adj u v → π u = v`). -/
noncomputable def partialPermExtensions (F : Digraph V) : Finset (Equiv.Perm V) := by
  classical exact Finset.univ.filter fun π : Equiv.Perm V ↦ ∀ u v, F.Adj u v → π u = v

lemma partialPermExtensions_def [DecidableEq V] (F : Digraph V) [DecidableRel F.Adj] :
    F.partialPermExtensions = Finset.univ.filter fun π ↦ ∀ u v, F.Adj u v → π u = v := by
  ext π; classical simp [partialPermExtensions]

@[simp, grind =] theorem mem_partialPermExtensions_iff {F : Digraph V} {π : Equiv.Perm V} :
    π ∈ F.partialPermExtensions ↔ ∀ u v, F.Adj u v → π u = v := by
  classical simp [partialPermExtensions]

@[simp] theorem partialPermExtensions_bot [DecidableEq V] :
    (⊥ : Digraph V).partialPermExtensions = Finset.univ := by ext π; simp

/-- A permutation extends `singleArcDigraph u v` if and only if it maps `u` to `v`. -/
theorem mem_partialPermExtensions_singleArcDigraph_iff {u v : V} {π : Equiv.Perm V} :
    π ∈ (singleArcDigraph u v).partialPermExtensions ↔ π u = v := by simp

private lemma sum_orbitCount_univ_rat [DecidableEq V] :
    ∑ π : Equiv.Perm V, (TauCeti.orbitCount π : ℚ) =
      ((Fintype.card V).factorial : ℚ) * harmonic (Fintype.card V) := by
  apply Rat.cast_injective (α := ℝ); push_cast
  let _ : MeasurableSpace (Equiv.Perm V) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm V) := ⟨fun _ ↦ trivial⟩
  have hint := Equiv.Perm.integral_totalCycleCount_uniformMeasure (α := V)
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul] at hint
  have hfac : ((Fintype.card V).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (∑ π : Equiv.Perm V, (TauCeti.orbitCount π : ℝ)) =
      ∑ σ : Equiv.Perm V, (σ.totalCycleCount : ℝ) from Finset.sum_congr rfl fun σ _ ↦ by
        rw [TauCeti.orbitCount_def, Equiv.Perm.natCard_quotient_sameCycle],
    ← hint, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

private def contractArcDigraph [DecidableEq V] (F : Digraph V) (u v : V) :
    Digraph {x : V // x ≠ u} where Adj x y := F.Adj x.1 (Equiv.swap u v y.1)

private lemma contractArcDigraph_structure [DecidableEq V] {F : Digraph V} (hF : F.IsPartialPerm)
    {u v : V} (huv : F.Adj u v) :
    let F' := contractArcDigraph F u v
    F'.IsPartialPerm ∧ F.arcCount = F'.arcCount + 1 ∧
      #F.partialPermExtensions = #F'.partialPermExtensions ∧
      (∑ π ∈ F.partialPermExtensions, (TauCeti.orbitCount π : ℚ) =
        ∑ π' ∈ F'.partialPermExtensions,
          (TauCeti.orbitCount (Equiv.swap u v * Equiv.Perm.ofSubtype π') : ℚ)) := by
  intro F'
  have hout_u {z : V} (h : F.Adj u z) : z = v := hF.eq_of_adj_right h huv
  have hin_v {z : V} (h : F.Adj z v) : z = u := hF.eq_of_adj_left h huv
  have hswap_ne {a b : V} (ha : a ≠ u) (hab : F.Adj a b) : Equiv.swap u v b ≠ u := fun h ↦
    ha (hin_v (((Equiv.swap u v).injective (h.trans (Equiv.swap_apply_right u v).symm)) ▸ hab))
  have hF' : F'.IsPartialPerm := isPartialPerm_iff_unique_adj.mpr
    ⟨fun h₁ h₂ ↦ Subtype.ext ((Equiv.swap u v).injective (hF.eq_of_adj_right h₁ h₂)),
      fun h₁ h₂ ↦ Subtype.ext (hF.eq_of_adj_left h₁ h₂)⟩
  have harc : F.arcCount = F'.arcCount + 1 := by
    rw [arcCount_def, arcCount_def]
    let g : {z : V // z ≠ u} × {z : V // z ≠ u} → V × V := fun p ↦ (p.1.1, Equiv.swap u v p.2.1)
    have hins : F.arcSet = insert (u, v) (g '' F'.arcSet) := by
      ext ⟨a, b⟩; simp only [mem_arcSet_iff, Set.mem_insert_iff, Prod.mk.injEq, Set.mem_image, g,
        F', contractArcDigraph]
      refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ huv)
        fun ⟨_, hxy, ha, hb⟩ ↦ ha ▸ hb ▸ hxy⟩
      by_cases ha : a = u
      · subst ha; exact .inl ⟨rfl, hout_u hab⟩
      · exact .inr ⟨(⟨a, ha⟩, ⟨_, hswap_ne ha hab⟩), by simpa using hab, rfl,
          Equiv.swap_apply_self u v b⟩
    have hnotMem : (u, v) ∉ g '' F'.arcSet := fun ⟨p, _, h⟩ ↦ p.1.2 (congrArg Prod.fst h)
    have hinj : Injective g := fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext ((Equiv.swap u v).injective (congrArg Prod.snd h)))
    rw [hins, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
      Set.ncard_image_of_injective _ hinj]
  let fwd (π' : Equiv.Perm {x : V // x ≠ u}) : Equiv.Perm V :=
    Equiv.swap u v * Equiv.Perm.ofSubtype π'
  have hfwd_u (π' : Equiv.Perm {x : V // x ≠ u}) : fwd π' u = v := by
    simp [fwd, Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ u)) π' (not_not.mpr rfl)]
  let eExt : F'.partialPermExtensions ≃ F.partialPermExtensions :=
    { toFun := fun ⟨π', hπ'⟩ ↦ ⟨fwd π', mem_partialPermExtensions_iff.mpr fun a b hab ↦ by
        by_cases ha : a = u
        · subst ha; rw [hout_u hab]; exact hfwd_u π'
        · have hadj' : F'.Adj ⟨a, ha⟩ ⟨Equiv.swap u v b, hswap_ne ha hab⟩ := by
            change F.Adj a (Equiv.swap u v (Equiv.swap u v b)); simpa using hab
          have heq := congrArg Subtype.val ((mem_partialPermExtensions_iff.mp hπ') _ _ hadj')
          change Equiv.swap u v ((Equiv.Perm.ofSubtype π') a) = b
          rw [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ u)) π' ha, heq, Equiv.swap_apply_self]⟩
      invFun := fun ⟨π, hπ⟩ ↦
        have hτu : (Equiv.swap u v * π) u = u := by
          simp [(mem_partialPermExtensions_iff.mp hπ) u v huv]
        ⟨(Equiv.swap u v * π).subtypePerm fun z ↦ ⟨fun hz hzu ↦ hz (hzu ▸ hτu),
          fun hz hτz ↦ hz ((Equiv.swap u v * π).injective (hτz.trans hτu.symm))⟩,
          mem_partialPermExtensions_iff.mpr fun x y hxy ↦ Subtype.ext <| by
            change Equiv.swap u v (π x.1) = y.1
            rw [(mem_partialPermExtensions_iff.mp hπ) x.1 _ hxy, Equiv.swap_apply_self]⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext x; simp [fwd]
      right_inv := fun ⟨π, hπ⟩ ↦ by
        ext z; by_cases hz : z = u
        · subst hz
          simpa [fwd, Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ z)) _ (not_not.mpr rfl)]
            using ((mem_partialPermExtensions_iff.mp hπ) z v huv).symm
        · simp [fwd, Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ u)) _ hz] }
  refine ⟨hF', harc, by rw [← Fintype.card_coe, ← Fintype.card_coe, Fintype.card_congr eExt], ?_⟩
  rw [← Finset.sum_coe_sort F.partialPermExtensions,
    ← Finset.sum_coe_sort F'.partialPermExtensions, ← eExt.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma contractArcDigraph_cycleCount_self [DecidableEq V] {F : Digraph V}
    (hF : F.IsPartialPerm) {u : V} (huu : F.Adj u u) :
    F.partialPermCycleCount = (contractArcDigraph F u u).partialPermCycleCount + 1 := by
  classical
  set F' := contractArcDigraph F u u
  have hin_u {x : V} (h : F.Adj x u) : x = u := hF.eq_of_adj_left h huu
  have hadj' (x y : {z : V // z ≠ u}) : F'.Adj x y ↔ F.Adj x.1 y.1 := by
    simp [F', contractArcDigraph]
  have hrt_u_left {x : V} (h : ReflTransGen F.Adj x u) : x = u := by
    induction h using ReflTransGen.head_induction_on with
    | refl => rfl | head hab _ ih => exact hin_u (ih ▸ hab)
  have hlift := reflTransGen_and_transGen_of_step (r₁ := F'.Adj) (r₂ := F.Adj) (f := Subtype.val)
    fun x y h ↦ .single ((hadj' x y).mp h)
  have hrt (x y : {z : V // z ≠ u}) : ReflTransGen F'.Adj x y ↔ ReflTransGen F.Adj x.1 y.1 := by
    refine ⟨hlift.1 x y, fun h ↦ ?_⟩
    generalize ha : x.1 = a, hb : y.1 = b at h
    induction h generalizing x y with
    | refl => cases Subtype.ext (ha.trans hb.symm); exact .refl
    | @tail c _ hac hcd ih =>
      subst hb
      exact (ih x ⟨c, fun hc ↦ x.2 (ha.trans (hrt_u_left (hc ▸ hac)))⟩ ha rfl).tail
        ((hadj' _ _).mpr hcd)
  have hcyc (x : {z : V // z ≠ u}) : F'.IsOnPartialCycle x ↔ F.IsOnPartialCycle x.1 := by
    refine ⟨hlift.2 x x, fun h ↦ ?_⟩
    obtain ⟨w, hxw, hwx⟩ := TransGen.head'_iff.mp h
    exact transGen_head_reflTransGen
      ((hadj' x ⟨w, fun hw ↦ x.2 (hin_u (hw ▸ hxw))⟩).mpr hxw) ((hrt _ x).mpr hwx)
  let u₀ : {v : V // F.IsOnPartialCycle v} := ⟨u, .single huu⟩
  have key : Quotient (partialCycleSetoid F') ≃
      {c : Quotient (partialCycleSetoid F) // c ≠ Quotient.mk _ u₀} := by
    refine Equiv.ofBijective (fun c ↦ ⟨partialCycleQuotientMap Subtype.val hcyc hrt c, ?_⟩)
      ⟨fun _ _ h ↦ injective_partialCycleQuotientMap hcyc hrt (congrArg Subtype.val h), ?_⟩
    · induction c using Quotient.ind with
      | _ x => exact fun hx ↦ x.1.2 (hrt_u_left (Quotient.exact hx).1)
    · rintro ⟨c, hc⟩; obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep c
      have hzu : z ≠ u := fun h ↦ hc (congrArg (Quotient.mk _) (Subtype.ext h))
      exact ⟨Quotient.mk _ ⟨⟨z, hzu⟩, (hcyc ⟨z, hzu⟩).mpr hz⟩, rfl⟩
  rw [partialPermCycleCount_def, partialPermCycleCount_def,
    ← Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk _ u₀)), Finite.card_option,
    Nat.card_congr key]

private lemma contractArcDigraph_cycleCount_of_ne [DecidableEq V] {F : Digraph V}
    (hF : F.IsPartialPerm) {u v : V} (huv : F.Adj u v) (hne : u ≠ v) :
    F.partialPermCycleCount = (contractArcDigraph F u v).partialPermCycleCount := by
  set F' := contractArcDigraph F u v
  have hout_u {z : V} (h : F.Adj u z) : z = v := hF.eq_of_adj_right h huv
  have hin_v {z : V} (h : F.Adj z v) : z = u := hF.eq_of_adj_left h huv
  let φ (z : V) : {x : V // x ≠ u} := if hz : z = u then ⟨v, hne.symm⟩ else ⟨z, hz⟩
  have hφ_ne {z : V} (hz : z ≠ u) : φ z = ⟨z, hz⟩ := by simp [φ, hz]
  have hφ_u : φ u = ⟨v, hne.symm⟩ := by simp [φ]
  have hlift := reflTransGen_and_transGen_of_step (r₁ := F'.Adj) (r₂ := F.Adj) (f := Subtype.val)
    fun x y h ↦ by
      change F.Adj x.1 (Equiv.swap u v y.1) at h; by_cases hyv : y.1 = v
      · rw [hyv, Equiv.swap_apply_right] at h; exact hyv ▸ (TransGen.single h).tail huv
      · rw [Equiv.swap_apply_of_ne_of_ne y.2 hyv] at h; exact .single h
  have hstep_φ {a b : V} (hab : F.Adj a b) :
      (a = u ∧ b = v) ∨ (a ≠ u ∧ F'.Adj (φ a) (φ b)) := by
    by_cases ha : a = u
    · subst ha; exact .inl ⟨rfl, hout_u hab⟩
    · refine .inr ⟨ha, ?_⟩; rw [hφ_ne ha]; change F.Adj a (Equiv.swap u v (φ b).1)
      by_cases hb : b = u
      · subst hb; simpa [hφ_u] using hab
      · rwa [hφ_ne hb, Equiv.swap_apply_of_ne_of_ne hb (fun hbv : b = v ↦ ha (hin_v (hbv ▸ hab)))]
  have hrt_φ {a b : V} (h : ReflTransGen F.Adj a b) : ReflTransGen F'.Adj (φ a) (φ b) := by
    induction h with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      rcases hstep_φ hcd with ⟨hc_eq, hd_eq⟩ | ⟨_, hadj'⟩
      · subst hc_eq; subst hd_eq; rw [hφ_u] at ih; rwa [hφ_ne hne.symm]
      · exact ih.tail hadj'
  have hcyc (x : {z : V // z ≠ u}) : F'.IsOnPartialCycle x ↔ F.IsOnPartialCycle x.1 :=
    ⟨hlift.2 x x, fun h ↦ by
      obtain ⟨c, hxc, hcb⟩ := TransGen.head'_iff.mp h
      rcases hstep_φ hxc with ⟨hx_eq, _⟩ | ⟨_, hxc'⟩
      · exact (x.2 hx_eq).elim
      · have hcb' := hrt_φ hcb; rw [hφ_ne x.2] at hxc' hcb'
        exact transGen_head_reflTransGen hxc' hcb'⟩
  have hrt (x y : {z : V // z ≠ u}) : ReflTransGen F'.Adj x y ↔ ReflTransGen F.Adj x.1 y.1 :=
    ⟨hlift.1 x y, fun h ↦ by have h' := hrt_φ h; rwa [hφ_ne x.2, hφ_ne y.2] at h'⟩
  rw [partialPermCycleCount_def, partialPermCycleCount_def]
  refine (Nat.card_congr (Equiv.ofBijective (partialCycleQuotientMap Subtype.val hcyc hrt)
    ⟨injective_partialCycleQuotientMap hcyc hrt, fun c ↦ ?_⟩)).symm
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep c
  by_cases hzu : z = u
  · subst hzu; obtain ⟨w, huw, hwu⟩ := TransGen.head'_iff.mp hz; cases hout_u huw
    exact ⟨Quotient.mk _ ⟨⟨v, hne.symm⟩, (hcyc _).mpr (reflTransGen_tail_transGen hwu huv)⟩,
      @Quotient.sound _ (partialCycleSetoid F) _ _ ⟨hwu, .single huv⟩⟩
  · exact ⟨Quotient.mk _ ⟨⟨z, hzu⟩, (hcyc ⟨z, hzu⟩).mpr hz⟩, rfl⟩

private lemma completion_master {n : ℕ} :
    ∀ {W : Type*} [Fintype W] (F : Digraph W), F.IsPartialPerm → F.arcCount = n →
      #F.partialPermExtensions = (Fintype.card W - n).factorial ∧
        ∑ π ∈ F.partialPermExtensions, (TauCeti.orbitCount π : ℚ) =
          ((Fintype.card W - n).factorial : ℚ) *
            (harmonic (Fintype.card W - n) + (F.partialPermCycleCount : ℚ)) := by
  induction n with
  | zero =>
    intro W _ F _ hn
    classical
    cases arcCount_eq_zero_iff.mp hn
    simpa [partialPermExtensions_bot, Fintype.card_perm] using sum_orbitCount_univ_rat
  | succ n ih =>
    intro W _ F hF hn
    classical
    obtain ⟨u, v, huv⟩ : ∃ u v : W, F.Adj u v := arcCount_pos_iff.mp (hn ▸ Nat.succ_pos n)
    have hcard_sub : Fintype.card {x : W // x ≠ u} = Fintype.card W - 1 := by
      rw [Fintype.card_of_subtype ({u}ᶜ : Finset W) (by simp), Finset.card_compl,
        Finset.card_singleton]
    have hsub_eq : Fintype.card {x : W // x ≠ u} - n = Fintype.card W - (n + 1) := by omega
    obtain ⟨hF', harc, hcard_ext, hsum_ext⟩ := contractArcDigraph_structure hF huv
    set F' := contractArcDigraph F u v
    obtain ⟨ih_card, ih_sum⟩ := ih F' hF' (by omega)
    refine ⟨by rw [hcard_ext, ih_card, hsub_eq], ?_⟩
    by_cases hne : u = v
    · subst hne
      have hterm : ∀ π' ∈ F'.partialPermExtensions,
          (TauCeti.orbitCount (Equiv.swap u u * Equiv.Perm.ofSubtype π') : ℚ) =
            (TauCeti.orbitCount π' : ℚ) + 1 := fun π' _ ↦ by
        rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, orbitCount_ofSubtype_eq_add_one u π',
          Nat.cast_add, Nat.cast_one]
      rw [hsum_ext, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, ih_sum, ih_card, hsub_eq,
        contractArcDigraph_cycleCount_self hF huv, Nat.cast_add, Nat.cast_one]; ring
    · have hterm : ∀ π' ∈ F'.partialPermExtensions,
          (TauCeti.orbitCount (Equiv.swap u v * Equiv.Perm.ofSubtype π') : ℚ) =
            (TauCeti.orbitCount π' : ℚ) := fun π' _ ↦ by
        set π := Equiv.swap u v * Equiv.Perm.ofSubtype π'
        have hπu : π u = v := by
          simp [π, Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ u)) π' (not_not.mpr rfl)]
        have hsplit := TauCeti.orbitCount_swap_mul_of_sameCycle (σ := π) hne ⟨1, by simpa⟩
        rw [show Equiv.swap u v * π = Equiv.Perm.ofSubtype π' by simp [π],
          orbitCount_ofSubtype_eq_add_one u π'] at hsplit
        exact congrArg Nat.cast (by omega)
      rw [hsum_ext, Finset.sum_congr rfl hterm, ih_sum, hsub_eq,
        contractArcDigraph_cycleCount_of_ne hF huv hne]

/-- **Partial permutation completion count**: `#F.partialPermExtensions = (|V| - F.arcCount)!`. -/
theorem IsPartialPerm.card_partialPermExtensions {F : Digraph V} (hF : F.IsPartialPerm) :
    #F.partialPermExtensions = (Fintype.card V - F.arcCount).factorial :=
  (completion_master F hF rfl).1

/-- **Partial permutation cycle-sum theorem (`ℚ`)**: summing `TauCeti.orbitCount` over all
extensions of `F` yields `(|V| - F.arcCount)! * (harmonic (|V| - F.arcCount) + q(F))`. -/
theorem IsPartialPerm.sum_orbitCount_partialPermExtensions_rat {F : Digraph V}
    (hF : F.IsPartialPerm) :
    ∑ π ∈ F.partialPermExtensions, (TauCeti.orbitCount π : ℚ) =
      ((Fintype.card V - F.arcCount).factorial : ℚ) *
        (harmonic (Fintype.card V - F.arcCount) + (F.partialPermCycleCount : ℚ)) :=
  (completion_master F hF rfl).2

/-- **Partial permutation cycle-sum theorem (`ℝ`)**: summing `TauCeti.orbitCount` over all
extensions of `F` yields `(|V| - F.arcCount)! * (harmonic (|V| - F.arcCount) + q(F))`. -/
theorem IsPartialPerm.sum_orbitCount_partialPermExtensions {F : Digraph V}
    (hF : F.IsPartialPerm) :
    ∑ π ∈ F.partialPermExtensions, (TauCeti.orbitCount π : ℝ) =
      ((Fintype.card V - F.arcCount).factorial : ℝ) *
        ((harmonic (Fintype.card V - F.arcCount) : ℝ) + (F.partialPermCycleCount : ℝ)) := by
  simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast] using
    congrArg (Rat.cast : ℚ → ℝ) hF.sum_orbitCount_partialPermExtensions_rat
end CompletionTheorem

section InclusionExclusion
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma filter_avoid_twoCycle_sdiff {a b : V} :
    Finset.univ.filter (fun π : Equiv.Perm V ↦ π a ≠ b ∧ π b ≠ a) =
      Finset.univ \ ((singleArcDigraph a b).partialPermExtensions ∪
        (singleArcDigraph b a).partialPermExtensions) := by ext π; simp [not_or]

private lemma inter_partialPermExtensions_twoCycle {a b : V} :
    (singleArcDigraph a b).partialPermExtensions ∩ (singleArcDigraph b a).partialPermExtensions =
      (singleArcDigraph a b ⊔ singleArcDigraph b a).partialPermExtensions := by
  ext π; rw [mem_inter, mem_partialPermExtensions_singleArcDigraph_iff,
    mem_partialPermExtensions_singleArcDigraph_iff, mem_partialPermExtensions_iff]
  exact ⟨fun ⟨hab, hba⟩ u v h ↦ h.elim (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hab)
      (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hba),
    fun h ↦ ⟨h a b (.inl ⟨rfl, rfl⟩), h b a (.inr ⟨rfl, rfl⟩)⟩⟩

private lemma sum_univ_sdiff_eq {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℚ) :
    ∑ x ∈ Finset.univ \ s, f x = (∑ x : α, f x) - ∑ x ∈ s, f x :=
  eq_sub_of_add_eq (Finset.sum_sdiff (Finset.subset_univ s))

/-- **Inclusion-exclusion count for avoiding two opposite arcs**: for `a ≠ b` (`d = |V| ≥ 2`),
`#{π : Equiv.Perm V | π a ≠ b ∧ π b ≠ a} = d! - 2 * (d - 1)! + (d - 2)!`. -/
theorem card_perm_avoid_twoCycle {a b : V} (hab : a ≠ b) :
    #{π : Equiv.Perm V | π a ≠ b ∧ π b ≠ a} =
      (Fintype.card V).factorial - 2 * (Fintype.card V - 1).factorial +
        (Fintype.card V - 2).factorial := by
  have _ : Nontrivial V := ⟨a, b, hab⟩
  have hd2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  set A₁ := (singleArcDigraph a b).partialPermExtensions
  set A₂ := (singleArcDigraph b a).partialPermExtensions
  have hA₁ : #A₁ = (Fintype.card V - 1).factorial := by
    simpa using (isPartialPerm_singleArcDigraph a b).card_partialPermExtensions
  have hA₂ : #A₂ = (Fintype.card V - 1).factorial := by
    simpa using (isPartialPerm_singleArcDigraph b a).card_partialPermExtensions
  have hA₁₂ : #(A₁ ∩ A₂) = (Fintype.card V - 2).factorial := by
    rw [inter_partialPermExtensions_twoCycle,
      (isPartialPerm_singleArcDigraph_sup a b).card_partialPermExtensions,
      arcCount_singleArcDigraph_sup hab]
  have hunion_inter := Finset.card_union_add_card_inter A₁ A₂
  have hle_univ := (Finset.card_le_univ (A₁ ∪ A₂)).trans_eq Fintype.card_perm
  have hfac_ge : 2 * (Fintype.card V - 1).factorial ≤ (Fintype.card V).factorial :=
    (Nat.mul_le_mul_right _ hd2).trans_eq (Nat.mul_factorial_pred (by omega))
  have hle_inter := Finset.card_le_card (Finset.inter_subset_left (s₁ := A₁) (s₂ := A₂))
  rw [filter_avoid_twoCycle_sdiff]; change #(Finset.univ \ (A₁ ∪ A₂)) = _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_perm]
  omega

/-- Factored natural-number form of `card_perm_avoid_twoCycle` valid for all `a ≠ b`:
`#{π | π a ≠ b ∧ π b ≠ a} = (d - 2)! * ((d - 1) * (d - 2) + 1)`. -/
theorem card_perm_avoid_twoCycle_eq_mul {a b : V} (hab : a ≠ b) :
    #{π : Equiv.Perm V | π a ≠ b ∧ π b ≠ a} =
      (Fintype.card V - 2).factorial * ((Fintype.card V - 1) * (Fintype.card V - 2) + 1) := by
  have _ : Nontrivial V := ⟨a, b, hab⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card (α := V))
  rw [card_perm_avoid_twoCycle hab, hm, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  have hle : 2 * ((m + 1) * m.factorial) ≤ (m + 2) * ((m + 1) * m.factorial) :=
    Nat.mul_le_mul_right _ (by omega)
  zify [hle]; ring

/-- Polynomial factored form of `card_perm_avoid_twoCycle` for `3 ≤ Fintype.card V`:
`#{π | π a ≠ b ∧ π b ≠ a} = (d - 2)! * (d ^ 2 - 3 * d + 3)`. -/
theorem card_perm_avoid_twoCycle_of_three_le {a b : V} (hab : a ≠ b) (hd : 3 ≤ Fintype.card V) :
    #{π : Equiv.Perm V | π a ≠ b ∧ π b ≠ a} =
      (Fintype.card V - 2).factorial * (Fintype.card V ^ 2 - 3 * Fintype.card V + 3) := by
  rw [card_perm_avoid_twoCycle_eq_mul hab]; congr 1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd
  rw [hk, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
  have hle : 3 * (k + 3) ≤ (k + 3) ^ 2 := by nlinarith
  zify [hle]; ring

/-- Real-cast polynomial identity for `card_perm_avoid_twoCycle` valid for all `a ≠ b`. -/
theorem card_perm_avoid_twoCycle_cast_real {a b : V} (hab : a ≠ b) :
    ((#{π : Equiv.Perm V | π a ≠ b ∧ π b ≠ a} : ℕ) : ℝ) =
      ((Fintype.card V - 2).factorial : ℝ) *
        ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) + 3) := by
  have _ : Nontrivial V := ⟨a, b, hab⟩
  have hd2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [card_perm_avoid_twoCycle_eq_mul hab, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_sub hd2, Nat.cast_one, Nat.cast_ofNat]; ring

/-- **Inclusion-exclusion orbit-count sum (`ℚ`) for avoiding two opposite arcs**. -/
theorem sum_orbitCount_perm_avoid_twoCycle_rat {a b : V} (hab : a ≠ b) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π a ≠ b ∧ π b ≠ a),
      (TauCeti.orbitCount π : ℚ)) =
      ((Fintype.card V).factorial : ℚ) * harmonic (Fintype.card V) -
        2 * ((Fintype.card V - 1).factorial : ℚ) * harmonic (Fintype.card V - 1) +
        ((Fintype.card V - 2).factorial : ℚ) * (harmonic (Fintype.card V - 2) + 1) := by
  have hunion := eq_sub_of_add_eq (Finset.sum_union_inter
    (s₁ := (singleArcDigraph a b).partialPermExtensions)
    (s₂ := (singleArcDigraph b a).partialPermExtensions) (f := fun π ↦ (TauCeti.orbitCount π : ℚ)))
  rw [filter_avoid_twoCycle_sdiff, sum_univ_sdiff_eq, hunion, inter_partialPermExtensions_twoCycle,
    sum_orbitCount_univ_rat,
    (isPartialPerm_singleArcDigraph a b).sum_orbitCount_partialPermExtensions_rat,
    (isPartialPerm_singleArcDigraph b a).sum_orbitCount_partialPermExtensions_rat,
    (isPartialPerm_singleArcDigraph_sup a b).sum_orbitCount_partialPermExtensions_rat,
    arcCount_singleArcDigraph, arcCount_singleArcDigraph, arcCount_singleArcDigraph_sup hab,
    partialPermCycleCount_singleArcDigraph_of_ne hab,
    partialPermCycleCount_singleArcDigraph_of_ne hab.symm,
    partialPermCycleCount_singleArcDigraph_sup]; push_cast; ring

/-- **Inclusion-exclusion orbit-count sum (`ℝ`) for avoiding two opposite arcs**. -/
theorem sum_orbitCount_perm_avoid_twoCycle {a b : V} (hab : a ≠ b) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π a ≠ b ∧ π b ≠ a),
      (TauCeti.orbitCount π : ℝ)) =
      ((Fintype.card V).factorial : ℝ) * (harmonic (Fintype.card V) : ℝ) -
        2 * ((Fintype.card V - 1).factorial : ℝ) * (harmonic (Fintype.card V - 1) : ℝ) +
        ((Fintype.card V - 2).factorial : ℝ) * ((harmonic (Fintype.card V - 2) : ℝ) + 1) := by
  simpa [Rat.cast_sum, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast] using
    congrArg (Rat.cast : ℚ → ℝ) (sum_orbitCount_perm_avoid_twoCycle_rat hab)

private lemma filter_apply_ne_sdiff (x₀ : V) :
    Finset.univ.filter (fun π : Equiv.Perm V ↦ π x₀ ≠ x₀) =
      Finset.univ \ (singleArcDigraph x₀ x₀).partialPermExtensions := by ext π; simp

/-- **Count of permutations moving `x₀`**: `#{π | π x₀ ≠ x₀} = (|V| - 1)! * (|V| - 1)`. -/
theorem card_perm_apply_ne (x₀ : V) :
    #{π : Equiv.Perm V | π x₀ ≠ x₀} = (Fintype.card V - 1).factorial * (Fintype.card V - 1) := by
  have _ : Nonempty V := ⟨x₀⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := V))
  have hfix : #(singleArcDigraph x₀ x₀).partialPermExtensions = (Fintype.card V - 1).factorial := by
    simpa using (isPartialPerm_singleArcDigraph x₀ x₀).card_partialPermExtensions
  rw [filter_apply_ne_sdiff x₀, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_perm, hfix, hm, Nat.add_sub_cancel, Nat.factorial_succ]
  have hle : m.factorial ≤ (m + 1) * m.factorial := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  zify [hle]; ring

/-- **Orbit-count sum (`ℚ`) over permutations moving `x₀`**. -/
theorem sum_orbitCount_perm_apply_ne_rat (x₀ : V) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π x₀ ≠ x₀), (TauCeti.orbitCount π : ℚ)) =
      (((Fintype.card V - 1).factorial * (Fintype.card V - 1) : ℕ) : ℚ) *
        harmonic (Fintype.card V - 1) := by
  have _ : Nonempty V := ⟨x₀⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := V))
  rw [filter_apply_ne_sdiff x₀, sum_univ_sdiff_eq, sum_orbitCount_univ_rat,
    (isPartialPerm_singleArcDigraph x₀ x₀).sum_orbitCount_partialPermExtensions_rat,
    arcCount_singleArcDigraph, partialPermCycleCount_singleArcDigraph_self, hm,
    Nat.add_sub_cancel, Nat.factorial_succ, harmonic_succ]; push_cast
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hm1]; ring

/-- **Orbit-count sum (`ℝ`) over permutations moving `x₀`**. -/
theorem sum_orbitCount_perm_apply_ne (x₀ : V) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π x₀ ≠ x₀), (TauCeti.orbitCount π : ℝ)) =
      (((Fintype.card V - 1).factorial * (Fintype.card V - 1) : ℕ) : ℝ) *
        (harmonic (Fintype.card V - 1) : ℝ) := by
  simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using
    congrArg (Rat.cast : ℚ → ℝ) (sum_orbitCount_perm_apply_ne_rat x₀)

/-- Conditional mean orbit count (`ℝ`) under `π x₀ ≠ x₀` when `2 ≤ Fintype.card V`. -/
theorem div_card_sum_orbitCount_perm_apply_ne {x₀ : V} (hcard : 2 ≤ Fintype.card V) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π x₀ ≠ x₀), (TauCeti.orbitCount π : ℝ)) /
      (#{π : Equiv.Perm V | π x₀ ≠ x₀} : ℝ) = (harmonic (Fintype.card V - 1) : ℝ) := by
  rw [sum_orbitCount_perm_apply_ne x₀, card_perm_apply_ne x₀]
  exact mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (by omega)))
end InclusionExclusion
section FinThreeWitnesses
/-- Concrete benchmark and hypothesis-sharpness witnesses on `Fin 3`. -/
theorem exists_fin_three_partialPerm_witnesses :
    (let F := singleArcDigraph (0 : Fin 3) 1 ⊔ singleArcDigraph 1 0;
      F.IsPartialPerm ∧ F.arcCount = 2 ∧ F.partialPermCycleCount = 1 ∧
        #F.partialPermExtensions = 1 ∧
        ∑ π ∈ F.partialPermExtensions, (TauCeti.orbitCount π : ℝ) = 2) ∧
      #{π : Equiv.Perm (Fin 3) | π 0 ≠ 1 ∧ π 1 ≠ 0} = 3 ∧
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 3) ↦ π 0 ≠ 1 ∧ π 1 ≠ 0),
        (TauCeti.orbitCount π : ℝ)) = 7 ∧
      #{π : Equiv.Perm (Fin 3) | π 0 ≠ 0} = 4 ∧
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 3) ↦ π 0 ≠ 0),
        (TauCeti.orbitCount π : ℝ)) = 6 ∧
      ∃ E : Digraph (Fin 3), ¬ E.IsPartialPerm ∧ E.arcCount = 2 ∧ #E.partialPermExtensions = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨⟨isPartialPerm_singleArcDigraph_sup 0 1, arcCount_singleArcDigraph_sup h01,
      partialPermCycleCount_singleArcDigraph_sup 0 1, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    singleArcDigraph 0 1 ⊔ singleArcDigraph 0 2, ?_, ?_, ?_⟩
  · rw [(isPartialPerm_singleArcDigraph_sup 0 1).card_partialPermExtensions,
      arcCount_singleArcDigraph_sup h01, Fintype.card_fin]; norm_num
  · rw [(isPartialPerm_singleArcDigraph_sup 0 1).sum_orbitCount_partialPermExtensions,
      arcCount_singleArcDigraph_sup h01, partialPermCycleCount_singleArcDigraph_sup,
      Fintype.card_fin]; norm_num [harmonic_succ]
  · rw [card_perm_avoid_twoCycle h01, Fintype.card_fin]; norm_num
  · rw [sum_orbitCount_perm_avoid_twoCycle h01, Fintype.card_fin]; norm_num [harmonic_succ]
  · rw [card_perm_apply_ne (0 : Fin 3), Fintype.card_fin]; norm_num
  · rw [sum_orbitCount_perm_apply_ne (0 : Fin 3), Fintype.card_fin]; norm_num [harmonic_succ]
  · exact fun hE ↦ absurd (hE.eq_of_adj_right (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)) (by decide)
  · have hdisj : Disjoint (singleArcDigraph (0 : Fin 3) 1) (singleArcDigraph 0 2) := by
      rw [disjoint_iff]; ext x y
      simp only [inf_adj, singleArcDigraph_adj, bot_adj, iff_false, not_and]
      exact fun ⟨_, hy⟩ _ hy' ↦ absurd (hy.symm.trans hy') (by decide)
    rw [arcCount_sup_of_disjoint hdisj, arcCount_singleArcDigraph, arcCount_singleArcDigraph]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro π hπ
    have h1 := (mem_partialPermExtensions_iff.mp hπ) 0 1 (.inl ⟨rfl, rfl⟩)
    have h2 := (mem_partialPermExtensions_iff.mp hπ) 0 2 (.inr ⟨rfl, rfl⟩)
    exact absurd (h1.symm.trans h2) (by decide)
end FinThreeWitnesses
end Digraph
