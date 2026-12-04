module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rooted Connected Vertex Subsets in Bounded-Degree Graphs

Combinatorial enumeration bounds for connected induced vertex subsets of prescribed cardinality
containing a fixed root vertex in bounded-degree simple graphs. For any finite simple graph `G`
of maximum degree at most `Δ`, every root vertex `v` belongs to at most `(Δ * s).choose (s - 1)`
connected vertex subsets of cardinality `s ≥ 1`, and hence at most `e * (e * Δ) ^ (s - 1)`.

These estimates form the graph-theoretic input for verifying the Kotecký–Preiss convergence
criterion when polymers are realized as connected defect subsets of a bounded-degree graph.

## Main declarations

- **Fixed-size rooted connected subsets**:
  `PaperLib.SimpleGraph.sizedRootedConnectedSets`,
  `PaperLib.SimpleGraph.sizedRootedConnectedSets_def`,
  `PaperLib.SimpleGraph.mem_sizedRootedConnectedSets`,
  `PaperLib.SimpleGraph.sizedRootedConnectedSets_mono`,
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_mono`.
- **Small-size and degree-zero base cases**:
  `PaperLib.SimpleGraph.sizedRootedConnectedSets_zero`,
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_zero`,
  `PaperLib.SimpleGraph.sizedRootedConnectedSets_one`,
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_one`,
  `PaperLib.SimpleGraph.sizedRootedConnectedSets_eq_empty_of_degree_zero`.
- **Binomial and exponential upper bounds**:
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_le_choose`,
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_le_exp_mul_pow`,
  `PaperLib.SimpleGraph.ncard_setOf_subset_connected_le_choose`,
  `PaperLib.SimpleGraph.ncard_setOf_subset_connected_le_exp_mul_pow`,
  `PaperLib.SimpleGraph.card_filter_powersetCard_connected_le_exp_mul_pow`.
- **Concrete evaluations on `Fin 3`**:
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_bot_fin_three`,
  `PaperLib.SimpleGraph.card_sizedRootedConnectedSets_top_fin_three`.
-/

public section

open scoped Nat

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Rooted Connected Vertex Subsets of Fixed Size and Base Cases -/

section DefsAndBaseCases
variable {V : Type*}

/-- The finite family `𝒞_s(G, v)` of vertex subsets `S : Finset V` of cardinality `s` containing
the root vertex `v` whose induced subgraph `G.induce (S : Set V)` is connected. -/
noncomputable def sizedRootedConnectedSets [Fintype V] (G : SimpleGraph V) (v : V) (s : ℕ) :
    Finset (Finset V) :=
  @Finset.filter _ (fun S : Finset V ↦ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected)
    (Classical.decPred _) Finset.univ

theorem sizedRootedConnectedSets_def [Fintype V] (G : SimpleGraph V) (v : V) (s : ℕ) :
    sizedRootedConnectedSets G v s =
      @Finset.filter _ (fun S : Finset V ↦ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_sizedRootedConnectedSets [Fintype V] {G : SimpleGraph V} {v : V} {s : ℕ}
    {S : Finset V} :
    S ∈ sizedRootedConnectedSets G v s ↔
      v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected := by
  simp [sizedRootedConnectedSets_def]

/-- Adding edges to `G` preserves all rooted connected vertex subsets of size `s`. -/
theorem sizedRootedConnectedSets_mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) (v : V)
    (s : ℕ) :
    sizedRootedConnectedSets G v s ⊆ sizedRootedConnectedSets H v s := by
  intro S hS
  obtain ⟨hv, hcard, hconn⟩ := mem_sizedRootedConnectedSets.mp hS
  exact mem_sizedRootedConnectedSets.mpr
    ⟨hv, hcard, Connected.mono (comap_monotone _ hle) hconn⟩

/-- Adding edges to `G` can only increase `|𝒞_s(G, v)|`. -/
theorem card_sizedRootedConnectedSets_mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (v : V) (s : ℕ) :
    (sizedRootedConnectedSets G v s).card ≤ (sizedRootedConnectedSets H v s).card :=
  Finset.card_le_card (sizedRootedConnectedSets_mono hle v s)

/-- No subset containing `v` has cardinality `0`, so `𝒞_0(G, v) = ∅`. -/
@[simp]
theorem sizedRootedConnectedSets_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    sizedRootedConnectedSets G v 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun S hS ↦ ?_
  obtain ⟨hv, hcard, -⟩ := mem_sizedRootedConnectedSets.mp hS
  rw [Finset.card_eq_zero] at hcard
  subst hcard
  exact Finset.notMem_empty v hv

/-- The empty size `0` family has cardinality `0`. -/
theorem card_sizedRootedConnectedSets_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    (sizedRootedConnectedSets G v 0).card = 0 := by
  simp

/-- The unique rooted connected vertex subset of cardinality `1` at `v` is `{v}`. -/
@[simp]
theorem sizedRootedConnectedSets_one [Fintype V] (G : SimpleGraph V) (v : V) :
    sizedRootedConnectedSets G v 1 = {{v}} := by
  ext S
  simp only [mem_sizedRootedConnectedSets, Finset.mem_singleton]
  refine ⟨fun ⟨hv, hcard, _⟩ ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.mem_singleton.mp hv]
  · subst hS
    exact ⟨Finset.mem_singleton_self v, Finset.card_singleton v, by
      rw [Finset.coe_singleton]
      exact (isConnectedSet_iff).mp (isConnectedSet_singleton G v)⟩

/-- At size `1`, `{v}` is the unique rooted connected vertex subset containing `v`. -/
theorem card_sizedRootedConnectedSets_one [Fintype V] (G : SimpleGraph V) (v : V) :
    (sizedRootedConnectedSets G v 1).card = 1 := by
  simp

/-- If every vertex of `G` has degree `0`, then `G` has no rooted connected vertex subsets of
cardinality `s ≥ 2`. -/
theorem sizedRootedConnectedSets_eq_empty_of_degree_zero [Fintype V] {G : SimpleGraph V} {v : V}
    {s : ℕ} (hdeg : ∀ u : V, (G.neighborSet u).ncard = 0) (hs : 2 ≤ s) :
    sizedRootedConnectedSets G v s = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun S hS ↦ ?_
  obtain ⟨hv, hcard, hconn⟩ := mem_sizedRootedConnectedSets.mp hS
  have hlt : 1 < S.card := by omega
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hlt v
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact hwv.symm rfl
  | @cons _ z _ hadj _ =>
    have hz : z.1 ∈ G.neighborSet v := hadj
    have hemp : G.neighborSet v = ∅ :=
      (Set.ncard_eq_zero (s := G.neighborSet v) (hs := Set.toFinite _)).mp (hdeg v)
    rw [hemp] at hz
    exact hz

end DefsAndBaseCases

/-! ### 2. Breadth-First Queue Encoding and the Binomial Upper Bound -/

section BinomialBound
variable {V : Type*} [Fintype V]

/-- Finite neighbor finset of `u` in `G`. -/
private noncomputable def nbrFinset (G : SimpleGraph V) (u : V) : Finset V :=
  (Set.toFinite (G.neighborSet u)).toFinset

private lemma mem_nbrFinset {G : SimpleGraph V} {u w : V} :
    w ∈ nbrFinset G u ↔ G.Adj u w := by
  simp [nbrFinset]

private lemma card_nbrFinset_le {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (u : V) :
    (nbrFinset G u).card ≤ Δ := by
  have heq : (G.neighborSet u).ncard = (nbrFinset G u).card :=
    Set.ncard_eq_toFinset_card (G.neighborSet u) (Set.toFinite (G.neighborSet u))
  have hle := hΔ u
  omega

/-- Canonical injection from the neighbor set of `u` into `Fin Δ` when maximum degree is `≤ Δ`. -/
private noncomputable def nbrIdx {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (u : V) :
    ↥(nbrFinset G u) ↪ Fin Δ :=
  (Finset.equivFin (nbrFinset G u)).toEmbedding.trans (Fin.castLEEmb (card_nbrFinset_le hΔ u))

/-- Partial inverse recovering the neighbor of `u` with label `j : Fin Δ`, if any. -/
private noncomputable def nbrOfIdx {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (u : V) (j : Fin Δ) : Option V :=
  if h : ∃ w : ↥(nbrFinset G u), nbrIdx hΔ u w = j then some (Classical.choose h).1 else none

private lemma nbrOfIdx_nbrIdx {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (u : V) (w : ↥(nbrFinset G u)) :
    nbrOfIdx hΔ u (nbrIdx hΔ u w) = some w.1 := by
  have hex : ∃ w' : ↥(nbrFinset G u), nbrIdx hΔ u w' = nbrIdx hΔ u w := ⟨w, rfl⟩
  simp only [nbrOfIdx, hex, ↓reduceDIte]
  exact congrArg (fun z : ↥(nbrFinset G u) ↦ some z.1)
    ((nbrIdx hΔ u).injective (Classical.choose_spec hex))

/-- Ordered list of newly discovered neighbors of `u` decoded from a label subset `C`. -/
private noncomputable def decodeNbrList {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (u : V) (C : Finset (Fin Δ)) : List V :=
  have _ : DecidableEq (Fin Δ) := inferInstance
  (List.finRange Δ).filterMap fun j ↦ if j ∈ C then nbrOfIdx hΔ u j else none

/-- Single breadth-first transition step driven solely by a label subset `C ⊆ Fin Δ`. -/
private noncomputable def bfsStep [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (state : List V × Finset V)
    (C : Finset (Fin Δ)) : List V × Finset V :=
  match state.1 with
  | [] => ([], state.2)
  | u :: tl =>
    let newList := decodeNbrList hΔ u C
    (tl ++ newList, state.2 ∪ newList.toFinset)

/-- Full breadth-first run from `([v], {v})` driven by a sequence of label codes. -/
private noncomputable def bfsRun [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) (codes : ℕ → Finset (Fin Δ)) :
    ℕ → List V × Finset V
  | 0 => ([v], {v})
  | r + 1 => bfsStep hΔ (bfsRun hΔ v codes r) (codes r)

/-- Label subset encoding the unvisited `S`-neighbors of the head vertex of `state.1`. -/
private noncomputable def stepCode [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (S : Finset V)
    (state : List V × Finset V) : Finset (Fin Δ) :=
  match state.1 with
  | [] => ∅
  | u :: _ =>
    ((nbrFinset G u).attach.filter fun w ↦ w.1 ∈ S ∧ w.1 ∉ state.2).image (nbrIdx hΔ u)

/-- Breadth-first exploration trajectory `(queue_r, seen_r)` of a target vertex set `S`. -/
private noncomputable def encState [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) (S : Finset V) :
    ℕ → List V × Finset V
  | 0 => ([v], {v})
  | r + 1 =>
    let st := encState hΔ v S r
    bfsStep hΔ st (stepCode hΔ S st)

private lemma mem_decodeNbrList_stepCode [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) {S seen : Finset V} {u : V} {tl : List V}
    {x : V} :
    x ∈ decodeNbrList hΔ u (stepCode hΔ S (u :: tl, seen)) ↔
      x ∈ nbrFinset G u ∧ x ∈ S ∧ x ∉ seen := by
  simp only [decodeNbrList, stepCode, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    split_ifs at hj with hjC
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hjC
    rw [nbrOfIdx_nbrIdx] at hj
    cases hj
    obtain ⟨_, hwS, hwSeen⟩ := Finset.mem_filter.mp hw
    exact ⟨w.2, hwS, hwSeen⟩
  · rintro ⟨hxN, hxS, hxSeen⟩
    let w : ↥(nbrFinset G u) := ⟨x, hxN⟩
    refine ⟨nbrIdx hΔ u w, ?_⟩
    have hwC : nbrIdx hΔ u w ∈
        ((nbrFinset G u).attach.filter fun w' ↦ w'.1 ∈ S ∧ w'.1 ∉ seen).image (nbrIdx hΔ u) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ w, hxS, hxSeen⟩)
    simp only [hwC, ↓reduceIte, nbrOfIdx_nbrIdx]
    rfl

private lemma nodup_decodeNbrList_stepCode [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (S seen : Finset V) (u : V) (tl : List V) :
    (decodeNbrList hΔ u (stepCode hΔ S (u :: tl, seen))).Nodup := by
  refine List.Nodup.filterMap (fun j₁ j₂ x h₁ h₂ ↦ ?_) (List.nodup_finRange Δ)
  split_ifs at h₁ with hj₁
  · split_ifs at h₂ with hj₂
    · obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hj₁
      obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hj₂
      rw [nbrOfIdx_nbrIdx] at h₁
      rw [nbrOfIdx_nbrIdx] at h₂
      have hw12 : w₁ = w₂ := Subtype.ext (Option.some.inj (h₁.trans h₂.symm))
      exact congrArg (nbrIdx hΔ u) hw12
    · simp at h₂
  · simp at h₁

private lemma card_stepCode_eq_length [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (S seen : Finset V) (u : V) (tl : List V) :
    (stepCode hΔ S (u :: tl, seen)).card =
      (decodeNbrList hΔ u (stepCode hΔ S (u :: tl, seen))).length := by
  let A := (nbrFinset G u).attach.filter fun w ↦ w.1 ∈ S ∧ w.1 ∉ seen
  let L := decodeNbrList hΔ u (stepCode hΔ S (u :: tl, seen))
  have hcardC : (stepCode hΔ S (u :: tl, seen)).card = A.card :=
    Finset.card_image_of_injective A (nbrIdx hΔ u).injective
  have hmap : A.map (Function.Embedding.subtype _) = L.toFinset := by
    ext x
    simp only [A, L, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, List.mem_toFinset, mem_decodeNbrList_stepCode]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ ⟨w.2, hw⟩,
      fun ⟨hxN, hxS, hxSeen⟩ ↦ ⟨⟨x, hxN⟩, ⟨hxS, hxSeen⟩, rfl⟩⟩
  have hcardL : L.toFinset.card = L.length :=
    List.toFinset_card_of_nodup (nodup_decodeNbrList_stepCode hΔ S seen u tl)
  rw [hcardC, ← Finset.card_map (Function.Embedding.subtype _), hmap, hcardL]

private lemma card_seen_succ [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) (S : Finset V) (r : ℕ) :
    (encState hΔ v S (r + 1)).2.card =
      (encState hΔ v S r).2.card + (stepCode hΔ S (encState hΔ v S r)).card := by
  simp only [encState]
  rcases hst : encState hΔ v S r with ⟨q, seen⟩
  cases q with
  | nil => simp [bfsStep, stepCode]
  | cons u tl =>
    simp only [bfsStep]
    let L := decodeNbrList hΔ u (stepCode hΔ S (u :: tl, seen))
    have hdisj : Disjoint seen L.toFinset := by
      rw [Finset.disjoint_right]
      intro x hxL
      exact ((mem_decodeNbrList_stepCode hΔ).mp (List.mem_toFinset.mp hxL)).2.2
    rw [Finset.card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup (nodup_decodeNbrList_stepCode hΔ S seen u tl),
      card_stepCode_eq_length]

private lemma sum_card_stepCode [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) (S : Finset V) (n : ℕ) :
    1 + ∑ r ∈ Finset.range n, (stepCode hΔ S (encState hΔ v S r)).card =
      (encState hΔ v S n).2.card := by
  induction n with
  | zero => simp [encState]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, card_seen_succ]

private lemma encState_invariants [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) {v : V} {S : Finset V} (hv : v ∈ S) (r : ℕ) :
    let st := encState hΔ v S r
    st.2 ⊆ S ∧
      v ∈ st.2 ∧
      (∀ x ∈ st.1, x ∈ st.2) ∧
      st.1.Nodup ∧
      (∀ x ∈ st.2, x ∉ st.1 → ∀ y ∈ S, G.Adj x y → y ∈ st.2) := by
  induction r with
  | zero =>
    refine ⟨Finset.singleton_subset_iff.mpr hv, Finset.mem_singleton_self v, ?_,
      List.nodup_singleton v, ?_⟩
    · intro x hx
      simp only [encState, List.mem_singleton, Finset.mem_singleton] at hx ⊢
      exact hx
    · intro x hx hxnot
      exact (hxnot (List.mem_singleton.mpr (Finset.mem_singleton.mp hx))).elim
  | succ r ih =>
    obtain ⟨hsub, hv_mem, hq_mem, hq_nodup, hclosed⟩ := ih
    simp only [encState]
    rcases hst : encState hΔ v S r with ⟨q, seen⟩
    rw [hst] at hsub hv_mem hq_mem hq_nodup hclosed
    cases q with
    | nil =>
      simp only [bfsStep]
      exact ⟨hsub, hv_mem, hq_mem, hq_nodup, hclosed⟩
    | cons u tl =>
      simp only [bfsStep]
      let L := decodeNbrList hΔ u (stepCode hΔ S (u :: tl, seen))
      refine ⟨?_, Finset.mem_union_left _ hv_mem, ?_, ?_, ?_⟩
      · refine Finset.union_subset hsub fun x hx ↦ ?_
        exact ((mem_decodeNbrList_stepCode hΔ).mp (List.mem_toFinset.mp hx)).2.1
      · intro x hx
        rcases List.mem_append.mp hx with hxtl | hxL
        · exact Finset.mem_union_left _ (hq_mem x (List.mem_cons_of_mem u hxtl))
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hxL)
      · obtain ⟨_, htl_nodup⟩ := List.nodup_cons.mp hq_nodup
        refine List.nodup_append.mpr
          ⟨htl_nodup, nodup_decodeNbrList_stepCode hΔ S seen u tl, fun x hxtl y hyL hxy ↦ ?_⟩
        subst hxy
        exact ((mem_decodeNbrList_stepCode (S := S) (seen := seen) (u := u) (tl := tl)
          hΔ).mp hyL).2.2 (hq_mem x (List.mem_cons_of_mem u hxtl))
      · intro x hx hxnot y hyS hadj
        have hxtl : x ∉ tl := fun h ↦ hxnot (List.mem_append_left _ h)
        have hxL : x ∉ L := fun h ↦ hxnot (List.mem_append_right _ h)
        have hxSeen : x ∈ seen := by
          rcases Finset.mem_union.mp hx with h | h
          · exact h
          · exact (hxL (List.mem_toFinset.mp h)).elim
        by_cases hxu : x = u
        · subst hxu
          by_cases hySeen : y ∈ seen
          · exact Finset.mem_union_left _ hySeen
          · have hyL : y ∈ L :=
              (mem_decodeNbrList_stepCode hΔ).mpr ⟨mem_nbrFinset.mpr hadj, hyS, hySeen⟩
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr hyL)
        · have hxq : x ∉ u :: tl := fun h ↦ by
            rcases List.mem_cons.mp h with rfl | htl
            · exact hxu rfl
            · exact hxtl htl
          exact Finset.mem_union_left _ (hclosed x hxSeen hxq y hyS hadj)

private lemma encState_seen_eq_of_nil [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) {v : V} {S : Finset V} (hv : v ∈ S)
    (hconn : (G.induce (S : Set V)).Connected) {r : ℕ}
    (hnil : (encState hΔ v S r).1 = []) :
    (encState hΔ v S r).2 = S := by
  obtain ⟨hsub, hv_mem, -, -, hclosed⟩ := encState_invariants hΔ hv r
  refine Finset.Subset.antisymm hsub fun y hyS ↦ ?_
  have hwalk : ∀ {a b : ↥(S : Set V)},
      (G.induce (S : Set V)).Walk a b → a.1 ∈ (encState hΔ v S r).2 →
        b.1 ∈ (encState hΔ v S r).2 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x c _ hadj _ ihp =>
      intro hx
      have hnot : x.1 ∉ (encState hΔ v S r).1 := by simp [hnil]
      exact ihp (hclosed x.1 hx hnot c.1 c.2 hadj)
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨y, hyS⟩
  exact hwalk p hv_mem

private lemma add_length_encState_eq_card [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) {v : V} {s : ℕ} {S : Finset V}
    (hS : S ∈ sizedRootedConnectedSets G v s) :
    ∀ r ≤ s, r + (encState hΔ v S r).1.length = (encState hΔ v S r).2.card := by
  obtain ⟨hv, hcardS, hconn⟩ := mem_sizedRootedConnectedSets.mp hS
  intro r
  induction r with
  | zero =>
    intro _
    simp [encState]
  | succ r ih =>
    intro hr1
    have ih_r := ih (Nat.le_of_succ_le hr1)
    have hcard_next := card_seen_succ hΔ v S r
    simp only [encState] at hcard_next ⊢
    rcases hst : encState hΔ v S r with ⟨q, seen⟩
    rw [hst] at ih_r hcard_next
    cases q with
    | nil =>
      have hnil : (encState hΔ v S r).1 = [] := by rw [hst]
      have hseenS : seen = S := by
        simpa [hst] using encState_seen_eq_of_nil hΔ hv hconn hnil
      simp only [List.length_nil, add_zero] at ih_r
      have hsc : seen.card = s := by rw [hseenS, hcardS]
      omega
    | cons u tl =>
      simp only [bfsStep, List.length_append] at hcard_next ⊢
      have hlen := card_stepCode_eq_length hΔ S seen u tl
      simp only [List.length_cons] at ih_r
      omega

private noncomputable def bfsEncode [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) (s : ℕ) (S : Finset V) :
    Finset (Fin s × Fin Δ) :=
  Finset.univ.biUnion fun r : Fin s ↦
    (stepCode hΔ S (encState hΔ v S r.1)).map
      ⟨fun j ↦ (r, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private noncomputable def bfsDecodeCode {Δ s : ℕ} (E : Finset (Fin s × Fin Δ)) (r : ℕ) :
    Finset (Fin Δ) :=
  have _ : DecidableEq (Fin s × Fin Δ) := inferInstance
  if hr : r < s then Finset.univ.filter fun j : Fin Δ ↦ (⟨r, hr⟩, j) ∈ E else ∅

private lemma bfsDecodeCode_bfsEncode [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) {s : ℕ} (S : Finset V)
    {r : ℕ} (hr : r < s) :
    bfsDecodeCode (bfsEncode hΔ v s S) r = stepCode hΔ S (encState hΔ v S r) := by
  ext j
  simp only [bfsDecodeCode, hr, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
    bfsEncode, Finset.mem_biUnion, Finset.mem_map]
  refine ⟨?_, fun hj ↦ ⟨⟨r, hr⟩, j, hj, rfl⟩⟩
  rintro ⟨r', j', hj', heq⟩
  obtain ⟨hr_eq, rfl⟩ := Prod.mk.inj heq
  have hval : r'.1 = r := congrArg Fin.val hr_eq
  simpa [hval] using hj'

private lemma bfsRun_bfsDecodeCode_eq_encState [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) {s : ℕ} (S : Finset V) :
    ∀ r ≤ s, bfsRun hΔ v (bfsDecodeCode (bfsEncode hΔ v s S)) r = encState hΔ v S r := by
  intro r
  induction r with
  | zero =>
    intro _
    rfl
  | succ r ih =>
    intro hr1
    simp only [bfsRun, encState]
    rw [ih (Nat.le_of_succ_le hr1), bfsDecodeCode_bfsEncode hΔ v S (Nat.lt_of_succ_le hr1)]

/-- **Binomial upper bound on rooted connected vertex subsets**: if every vertex of a finite
simple graph `G` has degree at most `Δ`, then for every root vertex `v` and size `s ≥ 1`,
`|𝒞_s(G, v)| ≤ (Δ * s).choose (s - 1)`. -/
theorem card_sizedRootedConnectedSets_le_choose (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) {s : ℕ} (hs : 1 ≤ s) :
    (sizedRootedConnectedSets G v s).card ≤ (Δ * s).choose (s - 1) := by
  classical
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp
  · have henc_mem : ∀ S ∈ sizedRootedConnectedSets G v s,
        bfsEncode hΔ v s S ∈
          (Finset.univ : Finset (Fin s × Fin Δ)).powersetCard (s - 1) := by
      intro S hS
      obtain ⟨hv, hcardS, -⟩ := mem_sizedRootedConnectedSets.mp hS
      have hlen_s := add_length_encState_eq_card hΔ hS s le_rfl
      have hsub_s : (encState hΔ v S s).2 ⊆ S := (encState_invariants hΔ hv s).1
      have hcard_le : (encState hΔ v S s).2.card ≤ s :=
        (Finset.card_le_card hsub_s).trans_eq hcardS
      have hcard_eq : (encState hΔ v S s).2.card = s := by omega
      have hdisj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint fun r : Fin s ↦
          (stepCode hΔ S (encState hΔ v S r.1)).map
            ⟨fun j : Fin Δ ↦ (r, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hp₁
        obtain ⟨j₂, -, heq⟩ := Finset.mem_map.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm
      have hcard_enc : (bfsEncode hΔ v s S).card = s - 1 := by
        rw [bfsEncode, Finset.card_biUnion hdisj]
        have hsum : (∑ r : Fin s,
            ((stepCode hΔ S (encState hΔ v S r.1)).map
              ⟨fun j ↦ (r, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card) =
            ∑ r ∈ Finset.range s, (stepCode hΔ S (encState hΔ v S r)).card := by
          simp_rw [Finset.card_map]
          exact Fin.sum_univ_eq_sum_range (fun r ↦ (stepCode hΔ S (encState hΔ v S r)).card) s
        have htot := sum_card_stepCode hΔ v S s
        omega
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_enc⟩
    have hrec : ∀ S ∈ sizedRootedConnectedSets G v s,
        (bfsRun hΔ v (bfsDecodeCode (bfsEncode hΔ v s S)) s).2 = S := by
      intro S hS
      obtain ⟨hv, hcardS, -⟩ := mem_sizedRootedConnectedSets.mp hS
      have hlen_s := add_length_encState_eq_card hΔ hS s le_rfl
      have hsub_s : (encState hΔ v S s).2 ⊆ S := (encState_invariants hΔ hv s).1
      have _hcard_le : (encState hΔ v S s).2.card ≤ s :=
        (Finset.card_le_card hsub_s).trans_eq hcardS
      have hcard_ge : S.card ≤ (encState hΔ v S s).2.card := by omega
      rw [bfsRun_bfsDecodeCode_eq_encState hΔ v S s le_rfl]
      exact Finset.eq_of_subset_of_card_le hsub_s hcard_ge
    have hinj : Set.InjOn (bfsEncode hΔ v s) (sizedRootedConnectedSets G v s) := by
      intro S₁ hS₁ S₂ hS₂ heq
      rw [← hrec S₁ hS₁, ← hrec S₂ hS₂, heq]
    calc (sizedRootedConnectedSets G v s).card
        ≤ ((Finset.univ : Finset (Fin s × Fin Δ)).powersetCard (s - 1)).card :=
          Finset.card_le_card_of_injOn (bfsEncode hΔ v s) henc_mem hinj
      _ = (Δ * s).choose (s - 1) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

end BinomialBound

/-! ### 3. Exponential Upper Bound and Ambient-Finset Corollaries -/

section ExponentialBound

private lemma choose_mul_pred_le_exp_mul_pow (Δ : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ((Δ * s).choose (s - 1) : ℝ) ≤ Real.exp 1 * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
    have hk : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    simp only [Nat.add_sub_cancel]
    have hbin := Real.choose_le_exp_mul_div_pow (Δ * (k + 1)) hk
    have hrew : Real.exp 1 * ↑(Δ * (k + 1)) / (k : ℝ) =
        (Real.exp 1 * (Δ : ℝ)) * (1 + 1 / (k : ℝ)) := by
      push_cast
      field_simp [hk_ne]
    have h1x : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (k : ℝ))]
    have hpow : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      calc (1 + 1 / (k : ℝ)) ^ k
          ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1x k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul (1 / (k : ℝ)) k).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_ne]
    calc ((Δ * (k + 1)).choose k : ℝ)
        ≤ (Real.exp 1 * ↑(Δ * (k + 1)) / (k : ℝ)) ^ k := hbin
      _ = (Real.exp 1 * (Δ : ℝ)) ^ k * (1 + 1 / (k : ℝ)) ^ k := by rw [hrew, mul_pow]
      _ ≤ (Real.exp 1 * (Δ : ℝ)) ^ k * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.exp 1 * (Real.exp 1 * (Δ : ℝ)) ^ k := mul_comm _ _

/-- **Exponential upper bound on rooted connected vertex subsets**: if every vertex of a finite
simple graph `G` has degree at most `Δ`, then for every root vertex `v` and size `s ≥ 1`,
`(|𝒞_s(G, v)| : ℝ) ≤ e * (e * Δ) ^ (s - 1)`. -/
theorem card_sizedRootedConnectedSets_le_exp_mul_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (v : V) {s : ℕ} (hs : 1 ≤ s) :
    ((sizedRootedConnectedSets G v s).card : ℝ) ≤
      Real.exp 1 * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  have hbin : ((sizedRootedConnectedSets G v s).card : ℝ) ≤ ((Δ * s).choose (s - 1) : ℝ) := by
    exact_mod_cast card_sizedRootedConnectedSets_le_choose G hΔ v hs
  exact hbin.trans (choose_mul_pred_le_exp_mul_pow Δ hs)

/-- **Ambient-finset binomial bound** (requiring no global `Fintype V` or `DecidableEq V`):
inside any finite vertex set `Z : Finset V` in which `G.induce Z` has maximum degree at most `Δ`,
every vertex `v ∈ Z` belongs to at most `(Δ * s).choose (s - 1)` connected induced subsets `S ⊆ Z`
of cardinality `s ≥ 1`. -/
theorem ncard_setOf_subset_connected_le_choose {V : Type*} (G : SimpleGraph V) (Z : Finset V)
    {Δ : ℕ} (hΔ : ∀ u ∈ Z, (G.neighborSet u ∩ (Z : Set V)).ncard ≤ Δ)
    {v : V} (hv : v ∈ Z) {s : ℕ} (hs : 1 ≤ s) :
    {S : Finset V |
      S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected}.ncard ≤
      (Δ * s).choose (s - 1) := by
  let G' : SimpleGraph ↥(Z : Set V) := G.induce (Z : Set V)
  let v' : ↥(Z : Set V) := ⟨v, hv⟩
  have hΔ' : ∀ u : ↥(Z : Set V), (G'.neighborSet u).ncard ≤ Δ := by
    intro u
    have himg : Subtype.val '' G'.neighborSet u = G.neighborSet u.1 ∩ (Z : Set V) := by
      ext x
      simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff, Finset.mem_coe]
      exact ⟨fun ⟨w, hadj, hwx⟩ ↦ hwx ▸ ⟨hadj, w.2⟩,
        fun ⟨hadj, hxZ⟩ ↦ ⟨⟨x, hxZ⟩, hadj, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hΔ u.1 u.2
  let lift : Finset ↥(Z : Set V) → Finset V := Finset.map (Function.Embedding.subtype _)
  have hsub : {S : Finset V |
        S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected} ⊆
      lift '' (sizedRootedConnectedSets G' v' s : Set (Finset ↥(Z : Set V))) := by
    rintro S ⟨hSZ, hvS, hcardS, hconnS⟩
    let S' : Finset ↥(Z : Set V) :=
      @Finset.filter ↥(Z : Set V) (fun w ↦ w.1 ∈ S) (Classical.decPred _) Finset.univ
    have hlift : lift S' = S := by
      ext x
      simp only [lift, S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      exact ⟨fun ⟨_, hwS, hwx⟩ ↦ hwx ▸ hwS, fun hxS ↦ ⟨⟨x, hSZ hxS⟩, hxS, rfl⟩⟩
    have hiso : G'.induce (S' : Set ↥(Z : Set V)) ≃g G.induce (S : Set V) :=
      { toEquiv :=
          { toFun := fun w ↦ ⟨w.1.1, by
              have hw := w.2
              simp only [Finset.mem_coe, S', Finset.mem_filter, Finset.mem_univ, true_and] at hw
              exact hw⟩
            invFun := fun x ↦ ⟨⟨x.1, hSZ x.2⟩, by
              simp only [Finset.mem_coe, S', Finset.mem_filter, Finset.mem_univ, true_and]
              exact x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    have hv' : v' ∈ S' := by simp [S', v', hvS]
    have hcard' : S'.card = s := by
      have h1 : (lift S').card = S'.card := Finset.card_map _
      rw [← h1, hlift, hcardS]
    exact ⟨S', Finset.mem_coe.mpr (mem_sizedRootedConnectedSets.mpr
      ⟨hv', hcard', hiso.connected_iff.mpr hconnS⟩), hlift⟩
  have hfin : (lift '' (sizedRootedConnectedSets G' v' s :
      Set (Finset ↥(Z : Set V)))).Finite :=
    (Finset.finite_toSet _).image lift
  calc {S : Finset V |
        S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected}.ncard
      ≤ (lift '' (sizedRootedConnectedSets G' v' s : Set (Finset ↥(Z : Set V)))).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ (sizedRootedConnectedSets G' v' s : Set (Finset ↥(Z : Set V))).ncard :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = (sizedRootedConnectedSets G' v' s).card := Set.ncard_coe_finset _
    _ ≤ (Δ * s).choose (s - 1) := card_sizedRootedConnectedSets_le_choose G' hΔ' v' hs

/-- **Ambient-finset exponential bound** (requiring no global `Fintype V` or `DecidableEq V`). -/
theorem ncard_setOf_subset_connected_le_exp_mul_pow {V : Type*} (G : SimpleGraph V)
    (Z : Finset V) {Δ : ℕ} (hΔ : ∀ u ∈ Z, (G.neighborSet u ∩ (Z : Set V)).ncard ≤ Δ)
    {v : V} (hv : v ∈ Z) {s : ℕ} (hs : 1 ≤ s) :
    ({S : Finset V |
      S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected}.ncard : ℝ) ≤
      Real.exp 1 * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  have hbin : ({S : Finset V |
      S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected}.ncard : ℝ) ≤
      ((Δ * s).choose (s - 1) : ℝ) := by
    exact_mod_cast ncard_setOf_subset_connected_le_choose G Z hΔ hv hs
  exact hbin.trans (choose_mul_pred_le_exp_mul_pow Δ hs)

/-- **`Finset.powersetCard` filtering version of the exponential bound** on any ambient
`Z : Finset V` (requiring no global `Fintype V` or `DecidableEq V`). -/
theorem card_filter_powersetCard_connected_le_exp_mul_pow {V : Type*} (G : SimpleGraph V)
    (Z : Finset V) {v : V} {s : ℕ}
    [DecidablePred fun S : Finset V ↦ v ∈ S ∧ (G.induce (S : Set V)).Connected]
    {Δ : ℕ} (hΔ : ∀ u ∈ Z, (G.neighborSet u ∩ (Z : Set V)).ncard ≤ Δ)
    (hv : v ∈ Z) (hs : 1 ≤ s) :
    (((Z.powersetCard s).filter fun S : Finset V ↦
        v ∈ S ∧ (G.induce (S : Set V)).Connected).card : ℝ) ≤
      Real.exp 1 * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  have heq : (((Z.powersetCard s).filter fun S : Finset V ↦
        v ∈ S ∧ (G.induce (S : Set V)).Connected : Finset (Finset V)) : Set (Finset V)) =
      {S : Finset V | S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected} := by
    ext S
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    tauto
  have hcard : ((Z.powersetCard s).filter fun S : Finset V ↦
        v ∈ S ∧ (G.induce (S : Set V)).Connected).card =
      {S : Finset V | S ⊆ Z ∧ v ∈ S ∧ S.card = s ∧ (G.induce (S : Set V)).Connected}.ncard := by
    rw [← heq, Set.ncard_coe_finset]
  rw [hcard]
  exact ncard_setOf_subset_connected_le_exp_mul_pow G Z hΔ hv hs

end ExponentialBound

/-! ### 4. Concrete Benchmark Evaluations and Sharpness Witnesses on `Fin 3` -/

section Benchmarks

private lemma connected_induce_top {V : Type*} {S : Finset V} (hS : S.Nonempty) :
    ((⊤ : SimpleGraph V).induce (S : Set V)).Connected := by
  obtain ⟨v₀, hv₀⟩ := hS
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  by_cases hab : a = b
  · subst hab
    exact Reachable.refl a
  · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    exact Adj.reachable hne

/-- On the edgeless graph `⊥` on `Fin 3`, no rooted connected subset of size `2` contains `0`. -/
theorem card_sizedRootedConnectedSets_bot_fin_three :
    (sizedRootedConnectedSets (⊥ : SimpleGraph (Fin 3)) 0 2).card = 0 := by
  rw [sizedRootedConnectedSets_eq_empty_of_degree_zero (by simp) (by decide), Finset.card_empty]

/-- On the complete graph `⊤` on `Fin 3`, exactly two connected subsets of size `2` contain `0`
(namely `{0, 1}` and `{0, 2}`). -/
theorem card_sizedRootedConnectedSets_top_fin_three :
    (sizedRootedConnectedSets (⊤ : SimpleGraph (Fin 3)) 0 2).card = 2 := by
  have heq : sizedRootedConnectedSets (⊤ : SimpleGraph (Fin 3)) 0 2 = {{0, 1}, {0, 2}} := by
    ext S
    simp only [mem_sizedRootedConnectedSets, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h0, hcard, _⟩ ↦ ?_, ?_⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      match a, b with
      | 0, 0 => exact (hab rfl).elim
      | 0, 1 => exact Or.inl rfl
      | 0, 2 => exact Or.inr rfl
      | 1, 0 =>
        left
        ext x
        simp [or_comm]
      | 1, 1 => exact (hab rfl).elim
      | 1, 2 => simp at h0
      | 2, 0 =>
        right
        ext x
        simp [or_comm]
      | 2, 1 => simp at h0
      | 2, 2 => exact (hab rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨by decide, by decide, connected_induce_top ⟨0, by decide⟩⟩
      · exact ⟨by decide, by decide, connected_induce_top ⟨0, by decide⟩⟩
  rw [heq]
  decide

/-- Concrete witness on `Fin 3` verifying the small-order sharpness and degree hypotheses of the
binomial rooted connected subset bound for both edgeless (`Δ = 0`) and complete (`Δ = 2`) graphs. -/
private theorem exists_sizedRootedConnectedSets_witness :
    ∃ (G₀ G₁ : SimpleGraph (Fin 3)) (v : Fin 3),
      (∀ u : Fin 3, (G₀.neighborSet u).ncard ≤ 0) ∧
      (∀ u : Fin 3, (G₁.neighborSet u).ncard ≤ 2) ∧
      (sizedRootedConnectedSets G₀ v 1).card = (0 * 1).choose 0 ∧
      (sizedRootedConnectedSets G₀ v 2).card = (0 * 2).choose 1 ∧
      (sizedRootedConnectedSets G₁ v 2).card = 2 ∧
      (sizedRootedConnectedSets G₁ v 2).card ≤ (2 * 2).choose 1 := by
  refine ⟨⊥, ⊤, 0, ?_, ?_, ?_, ?_, card_sizedRootedConnectedSets_top_fin_three, ?_⟩
  · intro u
    simp
  · intro u
    have hsub : (⊤ : SimpleGraph (Fin 3)).neighborSet u ⊆ ↑(Finset.univ.erase u) := by
      intro w hw
      simp [Ne.symm hw]
    calc ((⊤ : SimpleGraph (Fin 3)).neighborSet u).ncard
        ≤ ((Finset.univ.erase u : Finset (Fin 3)) : Set (Fin 3)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = 2 := by
        rw [Set.ncard_coe_finset]
        fin_cases u <;> decide
  · simp
  · rw [card_sizedRootedConnectedSets_bot_fin_three]
    decide
  · rw [card_sizedRootedConnectedSets_top_fin_three]
    decide

end Benchmarks

end PaperLib.SimpleGraph
