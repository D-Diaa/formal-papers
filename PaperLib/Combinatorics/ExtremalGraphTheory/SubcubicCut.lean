module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance

/-!
# Bondy–Locke 4/5 Cut Theorem for Triangle-Free Subcubic Graphs

This module proves the Bondy–Locke theorem (1986) that every finite triangle-free simple graph
`G` of maximum degree at most `3` admits a bipartite subgraph (cut) containing at least `4 / 5`
of its edges (`4 * #G.edgeFinset ≤ 5 * G.maxCutSize`), via a two-step discharging argument on a
global maximum cut:

1. **Coloring cut optimality and subset flips**: reformulating a global maximum cut as a coloring
   `c : V → Bool` and proving the exact cut-change formula for flipping any finite vertex subset
   `S : Finset V`, which yields `dSame ≤ 1`, the partition `V = M ⊔ F`, the 2-flip bound
   `dCut x = 2` across cut edges inside `M`, and the pivot lemma `1 ≤ dF x` for every `x ∈ M`.
2. **Step 1 discharging and overloaded-vertex classification**: distributing `4 - dCut x` from
   every `x ∈ M` equally among its `F`-neighbors (in `{1, 2, 3}`) and classifying every
   overloaded vertex `y ∈ F` (`G.degree y < charge1 y`) into three exact local types `(O1)`,
   `(O2)`, `(O3)`, each with `charge1 y = G.degree y + 1` and a unique `F`-neighbor `z`.
3. **Step 2 forwarding and absorption**: shifting any overloaded `y ∈ F` via a zero-deficit local
   flip `T(y)` to another global maximum cut in which `z` enters `M`, proving that overloaded
   vertices cannot be adjacent and every `z ∈ F` absorbs `1` unit from each overloaded neighbor,
   establishing `4 * #G.edgeFinset ≤ 5 * G.maxCutSize`.
4. **Public theorems and tightness/sharpness witnesses**:
   `SimpleGraph.four_mul_card_edgeFinset_le_five_mul_maxCutSize`,
   `SimpleGraph.four_fifths_mul_card_edgeFinset_le_maxCutSize`,
   `SimpleGraph.exists_isBipartite_le_four_mul_card_edgeFinset_le_five_mul`, tightness on
   `cycleGraph 5`, and sharpness of triangle-freeness on `completeGraph (Fin 4)`.

## Main declarations

- `SimpleGraph.four_mul_card_edgeFinset_le_five_mul_maxCutSize`: integer Bondy–Locke bound
  `4 * #G.edgeFinset ≤ 5 * G.maxCutSize` under `G.CliqueFree 3` and `∀ v, G.degree v ≤ 3`.
- `SimpleGraph.four_fifths_mul_card_edgeFinset_le_maxCutSize`: real-valued bound
  `(4 / 5 : ℝ) * #G.edgeFinset ≤ G.maxCutSize` under `G.CliqueFree 3` and `G.maxDegree ≤ 3`.
- `SimpleGraph.exists_isBipartite_le_four_mul_card_edgeFinset_le_five_mul`: existence of a
  spanning bipartite subgraph `B ≤ G` with `4 * #G.edgeFinset ≤ 5 * #B.edgeFinset`.
- `SimpleGraph.subcubic_cut_tight_cycleGraph_five`,
  `SimpleGraph.subcubic_cut_sharp_completeGraph_four`: concrete `[Nontrivial]` tightness and
  hypothesis-sharpness witnesses.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Coloring Cuts, Same/Cut Neighborhoods, and Subset-Flip Optimality -/

section Helpers

private lemma bool_eq_of_ne_of_ne {a b d : Bool} (h1 : a ≠ d) (h2 : b ≠ d) : a = b := by
  cases a <;> cases b <;> cases d <;> simp_all
private lemma bool_ne_of_eq_of_ne {a b d : Bool} (h1 : a = d) (h2 : b ≠ d) : a ≠ b := by
  cases a <;> cases b <;> cases d <;> simp_all
private lemma bool_ne_of_ne_of_eq {a b d : Bool} (h1 : a ≠ d) (h2 : b = d) : a ≠ b := by
  cases a <;> cases b <;> cases d <;> simp_all
private lemma not_adj_of_adj_adj {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) : ¬ G.Adj a b := by
  by_cases hab : a = b; · subst hab; exact G.loopless.irrefl a
  exact G.isIndepSet_neighborSet_of_triangleFree hcf v hva hvb hab
private lemma sum_insert_le {V : Type*} [DecidableEq V] (f : V → ℕ) (a : V) (T : Finset V) :
    ∑ u ∈ insert a T, f u ≤ f a + ∑ u ∈ T, f u := by
  by_cases h : a ∈ T; · rw [Finset.insert_eq_of_mem h]; omega
  rw [Finset.sum_insert h]
private lemma sum_pair_le_of_eq {V : Type*} [DecidableEq V] (f : V → ℕ) {S : Finset V} {a b : V}
    (hS : S = {a, b}) : ∑ u ∈ S, f u ≤ f a + f b := by subst hS; simpa using sum_insert_le f a {b}
private lemma sum_triple_le_of_eq {V : Type*} [DecidableEq V] (f : V → ℕ) {S : Finset V}
    {a b d : V} (hS : S = {a, b, d}) : ∑ u ∈ S, f u ≤ f a + f b + f d := by
  subst hS; have := sum_insert_le f a {b, d}; have := sum_pair_le_of_eq f (S := {b, d}) rfl; omega
private lemma sum_quad_le_of_eq {V : Type*} [DecidableEq V] (f : V → ℕ) {S : Finset V}
    {a b d e : V} (hS : S = {a, b, d, e}) : ∑ u ∈ S, f u ≤ f a + f b + f d + f e := by
  subst hS; have := sum_insert_le f a {b, d, e}
  have := sum_triple_le_of_eq f (S := {b, d, e}) rfl; omega
private lemma sum_quint_le_of_eq {V : Type*} [DecidableEq V] (f : V → ℕ) {S : Finset V}
    {a b d e g : V} (hS : S = {a, b, d, e, g}) : ∑ u ∈ S, f u ≤ f a + f b + f d + f e + f g := by
  subst hS; have := sum_insert_le f a {b, d, e, g}
  have := sum_quad_le_of_eq f (S := {b, d, e, g}) rfl; omega
private lemma sum_pair_mem_le {V : Type*} {f : V → ℕ} (S : Finset V) {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : f a + f b ≤ ∑ u ∈ S, f u := by
  classical
  exact (Finset.sum_pair hab).symm.trans_le
    (Finset.sum_le_sum_of_subset (by simp [Finset.insert_subset_iff, ha, hb]))
private lemma sum_triple_mem_le {V : Type*} {f : V → ℕ} (S : Finset V) {a b d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    f a + f b + f d ≤ ∑ u ∈ S, f u := by
  classical
  have h1 : f a + f b + f d = ∑ u ∈ ({a, b, d} : Finset V), f u := by
    rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]; omega
  exact h1.trans_le (Finset.sum_le_sum_of_subset (by simp [Finset.insert_subset_iff, ha, hb, hd]))
private lemma sum_quad_mem_le {V : Type*} {f : V → ℕ} (S : Finset V) {a b d e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) :
    f a + f b + f d + f e ≤ ∑ u ∈ S, f u := by
  classical
  have h1 : f a + f b + f d + f e = ∑ u ∈ ({a, b, d, e} : Finset V), f u := by
    rw [Finset.sum_insert (by simp [hab, had, hae]),
      Finset.sum_insert (by simp [hbd, hbe]), Finset.sum_pair hde]; omega
  exact h1.trans_le
    (Finset.sum_le_sum_of_subset (by simp [Finset.insert_subset_iff, ha, hb, hd, he]))

end Helpers

section ColoringCut

variable {V : Type*} [Fintype V]

private def partTrue (c : V → Bool) : Finset V := Finset.univ.filter fun v ↦ c v = true
private def partFalse (c : V → Bool) : Finset V := Finset.univ.filter fun v ↦ c v = false
private lemma isBipartition_parts [DecidableEq V] (c : V → Bool) :
    IsBipartition (partTrue c) (partFalse c) :=
  ⟨Finset.disjoint_left.mpr fun v h1 h2 ↦ by simp_all [partTrue, partFalse],
   by ext v; simp only [partTrue, partFalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; cases c v <;> simp⟩
private def cutCount (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : ℕ :=
  G.cutEdgeCount (partTrue c) (partFalse c)
private def IsMaxCutColoring (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : Prop :=
  ∀ c' : V → Bool, cutCount G c' ≤ cutCount G c
private def flipSet [DecidableEq V] (c : V → Bool) (S : Finset V) : V → Bool :=
  fun v ↦ if v ∈ S then !(c v) else c v
private def sameNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ c w = c v
private def cutNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ c w ≠ c v
private def dSame (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) : ℕ :=
  (sameNbrs G c v).card
private def dCut (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) : ℕ :=
  (cutNbrs G c v).card
private lemma mem_sameNbrs {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {v w : V} :
    w ∈ sameNbrs G c v ↔ G.Adj v w ∧ c w = c v := by simp [sameNbrs, mem_neighborFinset]
private lemma mem_cutNbrs {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {v w : V} :
    w ∈ cutNbrs G c v ↔ G.Adj v w ∧ c w ≠ c v := by simp [cutNbrs, mem_neighborFinset]
private lemma dSame_add_dCut (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) :
    dSame G c v + dCut G c v = G.degree v := by
  rw [dSame, dCut, sameNbrs, cutNbrs, Finset.card_filter_add_card_filter_not,
    G.card_neighborFinset_eq_degree]
private lemma sum_dCut_eq_two_mul_cutCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) : ∑ v : V, dCut G c v = 2 * cutCount G c := by
  classical
  have hbip := isBipartition_parts c
  have hT : ∑ v ∈ partTrue c, dCut G c v = cutCount G c := by
    rw [cutCount, G.cutEdgeCount_eq_sum_degreeIn_left]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [partTrue, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [degreeIn_def, dCut]; congr 1; ext w
    simp [mem_neighborFinsetIn, partFalse, mem_cutNbrs, hv, and_comm]
  have hF : ∑ v ∈ partFalse c, dCut G c v = cutCount G c := by
    rw [cutCount, G.cutEdgeCount_eq_sum_degreeIn_right]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [partFalse, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [degreeIn_def, dCut]; congr 1; ext w
    simp [mem_neighborFinsetIn, partTrue, mem_cutNbrs, hv, and_comm]
  rw [← hbip.2, Finset.sum_union hbip.1, hT, hF, two_mul]
private lemma isMaxCutColoring_of_isMaxCut [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (h : G.IsMaxCut X Y) :
    IsMaxCutColoring G (fun v ↦ decide (v ∈ X)) ∧
      cutCount G (fun v ↦ decide (v ∈ X)) = G.maxCutSize := by
  let c : V → Bool := fun v ↦ decide (v ∈ X)
  have hX : partTrue c = X := by ext v; simp [partTrue, c]
  have hY : partFalse c = Y := by
    ext v; simp only [partFalse, Finset.mem_filter, Finset.mem_univ, true_and, c,
      decide_eq_false_iff_not]
    exact ⟨fun hv ↦ (h.1.mem_or_mem v).resolve_left hv, fun hv ↦ Finset.disjoint_right.mp h.1.1 hv⟩
  have hcut : cutCount G c = G.maxCutSize := by
    rw [cutCount, hX, hY, ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp h).2]
  exact ⟨fun c' ↦ by
      rw [hcut, cutCount]; exact G.cutEdgeCount_le_maxCutSize (isBipartition_parts c'),
    hcut⟩
private lemma dCut_flipSet_mem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → Bool) {S : Finset V} {u : V} (hu : u ∈ S) :
    dCut G (flipSet c S) u = (cutNbrs G c u ∩ S).card + (sameNbrs G c u \ S).card := by
  have hp : cutNbrs G (flipSet c S) u = (cutNbrs G c u ∩ S) ∪ (sameNbrs G c u \ S) := by
    ext w; simp only [mem_cutNbrs, mem_sameNbrs, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff, flipSet, hu, ↓reduceIte]; by_cases hw : w ∈ S <;> simp [hw]
  rw [dCut, hp, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
private lemma dCut_flipSet_notMem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → Bool) {S : Finset V} {w : V} (hw : w ∉ S) :
    dCut G (flipSet c S) w = (sameNbrs G c w ∩ S).card + (cutNbrs G c w \ S).card := by
  have hp : cutNbrs G (flipSet c S) w = (sameNbrs G c w ∩ S) ∪ (cutNbrs G c w \ S) := by
    ext u; simp only [mem_cutNbrs, mem_sameNbrs, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff, flipSet, hw, ↓reduceIte]; by_cases hu : u ∈ S <;> simp [hu, eq_comm]
  rw [dCut, hp, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
private lemma sum_nbrs_compl_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : V → V → Prop) [DecidableRel P] :
    ∑ w ∈ Sᶜ, (S.filter (fun u ↦ G.Adj u w ∧ P w u)).card =
      ∑ u ∈ S, (Sᶜ.filter (fun w ↦ G.Adj u w ∧ P w u)).card := by
  have hL : ∀ w ∈ Sᶜ, (S.filter (fun u ↦ G.Adj u w ∧ P w u)).card =
      ∑ u ∈ S, if G.Adj u w ∧ P w u then 1 else 0 :=
    fun w _ ↦ by rw [Finset.card_eq_sum_ones, ← Finset.sum_filter, Finset.sum_filter]
  have hR : ∀ u ∈ S, (Sᶜ.filter (fun w ↦ G.Adj u w ∧ P w u)).card =
      ∑ w ∈ Sᶜ, if G.Adj u w ∧ P w u then 1 else 0 :=
    fun u _ ↦ by rw [Finset.card_eq_sum_ones, ← Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
private lemma cutCount_flipSet_add [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → Bool) (S : Finset V) :
    cutCount G (flipSet c S) + ∑ u ∈ S, (cutNbrs G c u \ S).card =
      cutCount G c + ∑ u ∈ S, (sameNbrs G c u \ S).card := by
  have hsplit : ∀ u : V, dCut G c u = (cutNbrs G c u ∩ S).card + (cutNbrs G c u \ S).card :=
    fun u ↦ by rw [dCut, Finset.card_inter_add_card_sdiff]
  have h1 : 2 * cutCount G (flipSet c S) = ∑ u ∈ S, (cutNbrs G c u ∩ S).card +
      ∑ u ∈ S, (sameNbrs G c u \ S).card +
      (∑ w ∈ Sᶜ, (sameNbrs G c w ∩ S).card + ∑ w ∈ Sᶜ, (cutNbrs G c w \ S).card) := by
    rw [← sum_dCut_eq_two_mul_cutCount, ← Finset.sum_add_sum_compl S,
      Finset.sum_congr rfl fun u hu ↦ dCut_flipSet_mem c hu,
      Finset.sum_congr rfl fun w hw ↦ dCut_flipSet_notMem c (Finset.mem_compl.mp hw),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h2 : 2 * cutCount G c = ∑ u ∈ S, (cutNbrs G c u ∩ S).card +
      ∑ u ∈ S, (cutNbrs G c u \ S).card +
      (∑ w ∈ Sᶜ, (cutNbrs G c w ∩ S).card + ∑ w ∈ Sᶜ, (cutNbrs G c w \ S).card) := by
    rw [← sum_dCut_eq_two_mul_cutCount, ← Finset.sum_add_sum_compl S,
      Finset.sum_congr rfl fun u _ ↦ hsplit u, Finset.sum_congr rfl fun w _ ↦ hsplit w,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ w ∈ Sᶜ, (sameNbrs G c w ∩ S).card = ∑ u ∈ S, (sameNbrs G c u \ S).card := by
    have hL : ∀ w ∈ Sᶜ, (sameNbrs G c w ∩ S).card =
        (S.filter (fun u ↦ G.Adj u w ∧ c w = c u)).card :=
      fun w _ ↦ congrArg Finset.card (by ext u; simp [mem_sameNbrs, G.adj_comm, eq_comm, and_comm])
    have hR : ∀ u ∈ S, (sameNbrs G c u \ S).card =
        (Sᶜ.filter (fun w ↦ G.Adj u w ∧ c w = c u)).card :=
      fun u _ ↦ congrArg Finset.card (by ext w; simp [mem_sameNbrs, Finset.mem_compl, and_comm])
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    exact sum_nbrs_compl_eq G S (fun u w ↦ c u = c w)
  have hs2 : ∑ w ∈ Sᶜ, (cutNbrs G c w ∩ S).card = ∑ u ∈ S, (cutNbrs G c u \ S).card := by
    have hL : ∀ w ∈ Sᶜ, (cutNbrs G c w ∩ S).card =
        (S.filter (fun u ↦ G.Adj u w ∧ c w ≠ c u)).card :=
      fun w _ ↦ congrArg Finset.card (by ext u; simp [mem_cutNbrs, G.adj_comm, ne_comm, and_comm])
    have hR : ∀ u ∈ S, (cutNbrs G c u \ S).card =
        (Sᶜ.filter (fun w ↦ G.Adj u w ∧ c w ≠ c u)).card :=
      fun u _ ↦ congrArg Finset.card (by ext w; simp [mem_cutNbrs, Finset.mem_compl, and_comm])
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    exact sum_nbrs_compl_eq G S (fun u w ↦ c u ≠ c w)
  rw [hs1] at h1; rw [hs2] at h2; omega
private lemma maxCut_flip_sum_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (S : Finset V) :
    ∑ u ∈ S, (sameNbrs G c u \ S).card ≤ ∑ u ∈ S, (cutNbrs G c u \ S).card := by
  have := cutCount_flipSet_add (G := G) c S; have := hc (flipSet c S); omega
private lemma isMaxCutColoring_flip_of_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) {S : Finset V}
    (hle : ∑ u ∈ S, (cutNbrs G c u \ S).card ≤ ∑ u ∈ S, (sameNbrs G c u \ S).card) :
    IsMaxCutColoring G (flipSet c S) := by
  intro c'; have := cutCount_flipSet_add (G := G) c S; have := hc c'; omega

end ColoringCut

/-! ### 2. Matched/Free Partition, 2-Flip Bound, and Pivot Lemma A -/

section MatchingFree

variable {V : Type*} [Fintype V]
private lemma dSame_le_dCut {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (v : V) : dSame G c v ≤ dCut G c v := by
  classical
  have h := maxCut_flip_sum_le hc {v}
  simp only [Finset.sum_singleton] at h
  have hs : sameNbrs G c v \ {v} = sameNbrs G c v := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_sameNbrs, and_iff_left_iff_imp]
    rintro ⟨h1, -⟩; exact h1.ne'
  have hcut : cutNbrs G c v \ {v} = cutNbrs G c v := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_cutNbrs, and_iff_left_iff_imp]
    rintro ⟨h1, -⟩; exact h1.ne'
  rwa [hs, hcut] at h
private lemma dSame_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3) (v : V) :
    dSame G c v ≤ 1 := by
  have := dSame_le_dCut hc v; have := dSame_add_dCut G c v; have := hdeg v; omega

private def matchedSet (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ dSame G c v = 1
private def freeSet (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ dSame G c v = 0
private lemma mem_matchedSet {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {v : V} :
    v ∈ matchedSet G c ↔ dSame G c v = 1 := by simp [matchedSet]
private lemma mem_freeSet {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {v : V} :
    v ∈ freeSet G c ↔ dSame G c v = 0 := by simp [freeSet]
private lemma ne_of_matched_free {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {x y : V} (hx : x ∈ matchedSet G c) (hy : y ∈ freeSet G c) : x ≠ y := by
  intro h; subst h; rw [mem_matchedSet] at hx; rw [mem_freeSet] at hy; omega
private lemma disjoint_matched_free (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    Disjoint (matchedSet G c) (freeSet G c) :=
  Finset.disjoint_left.mpr fun _ hM hF ↦ ne_of_matched_free hM hF rfl
private lemma union_matched_free [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3) :
    matchedSet G c ∪ freeSet G c = Finset.univ := by
  ext v; simp only [Finset.mem_union, mem_matchedSet, mem_freeSet, Finset.mem_univ, iff_true]
  have := dSame_le_one hc hdeg v; omega
private lemma mem_matchedSet_or_freeSet {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3) (v : V) :
    v ∈ matchedSet G c ∨ v ∈ freeSet G c := by
  rw [mem_matchedSet, mem_freeSet]; have := dSame_le_one hc hdeg v; omega
private lemma mem_freeSet_ne_color {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {u y : V} (hy : y ∈ freeSet G c) (hadj : G.Adj u y) : c u ≠ c y := fun heq ↦ by
  have hy0 : dSame G c y = 0 := mem_freeSet.mp hy
  have hmem : u ∈ sameNbrs G c y := mem_sameNbrs.mpr ⟨hadj.symm, heq⟩
  rw [dSame, Finset.card_eq_zero] at hy0; rw [hy0] at hmem; exact Finset.notMem_empty u hmem
private lemma dCut_eq_degree_of_mem_freeSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {y : V} (hy : y ∈ freeSet G c) : dCut G c y = G.degree y := by
  have := dSame_add_dCut G c y; have := mem_freeSet.mp hy; omega
private lemma dCut_mem_matchedSet_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3) {x : V}
    (hx : x ∈ matchedSet G c) : dCut G c x = 1 ∨ dCut G c x = 2 := by
  have := dSame_le_dCut hc x; have := dSame_add_dCut G c x
  have := hdeg x; have := mem_matchedSet.mp hx; omega
private lemma sameNbrs_eq_singleton_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {x x' : V} (hx : x ∈ matchedSet G c) (hadj : G.Adj x x') (hcol : c x' = c x) :
    sameNbrs G c x = {x'} := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (mem_matchedSet.mp hx)
  have hmem : x' ∈ sameNbrs G c x := mem_sameNbrs.mpr ⟨hadj, hcol⟩
  rw [hp, Finset.mem_singleton] at hmem; rw [hp, hmem]
private lemma card_sameNbrs_sdiff_of_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {S : Finset V} {x px : V} (hpx : sameNbrs G c x = {px}) (hnot : px ∉ S) :
    (sameNbrs G c x \ S).card = 1 := by
  rw [hpx, Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_singleton_left.mpr hnot),
    Finset.card_singleton]
private lemma card_sameNbrs_sdiff_of_forall [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {S : Finset V} {x : V} (hx : x ∈ matchedSet G c)
    (hno : ∀ s ∈ S, G.Adj x s → c s ≠ c x) : (sameNbrs G c x \ S).card = 1 := by
  obtain ⟨px, hpx⟩ := Finset.card_eq_one.mp (mem_matchedSet.mp hx)
  have hmem := mem_sameNbrs.mp (hpx ▸ Finset.mem_singleton_self px)
  exact card_sameNbrs_sdiff_of_eq hpx fun hs ↦ hno px hs hmem.1 hmem.2
private lemma csdiff2 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {S : Finset V} {x a b : V} (hS : S = {a, b}) (hx : x ∈ matchedSet G c)
    (h1 : G.Adj x a → c a ≠ c x) (h2 : G.Adj x b → c b ≠ c x) :
    (sameNbrs G c x \ S).card = 1 :=
  card_sameNbrs_sdiff_of_forall hx fun s hs ha ↦ by
    rw [hS] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> [exact h1 ha; exact h2 ha]
private lemma csdiff3 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {S : Finset V} {x a b d : V} (hS : S = {a, b, d}) (hx : x ∈ matchedSet G c)
    (h1 : G.Adj x a → c a ≠ c x) (h2 : G.Adj x b → c b ≠ c x) (h3 : G.Adj x d → c d ≠ c x) :
    (sameNbrs G c x \ S).card = 1 :=
  card_sameNbrs_sdiff_of_forall hx fun s hs ha ↦ by
    rw [hS] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> [exact h1 ha; exact h2 ha; exact h3 ha]
private lemma csdiff4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {S : Finset V} {x a b d e : V} (hS : S = {a, b, d, e}) (hx : x ∈ matchedSet G c)
    (h1 : G.Adj x a → c a ≠ c x) (h2 : G.Adj x b → c b ≠ c x)
    (h3 : G.Adj x d → c d ≠ c x) (h4 : G.Adj x e → c e ≠ c x) :
    (sameNbrs G c x \ S).card = 1 :=
  card_sameNbrs_sdiff_of_forall hx fun s hs ha ↦ by
    rw [hS] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> [exact h1 ha; exact h2 ha; exact h3 ha; exact h4 ha]
private lemma csdiff5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {S : Finset V} {x a b d e g : V} (hS : S = {a, b, d, e, g}) (hx : x ∈ matchedSet G c)
    (h1 : G.Adj x a → c a ≠ c x) (h2 : G.Adj x b → c b ≠ c x)
    (h3 : G.Adj x d → c d ≠ c x) (h4 : G.Adj x e → c e ≠ c x)
    (h5 : G.Adj x g → c g ≠ c x) : (sameNbrs G c x \ S).card = 1 :=
  card_sameNbrs_sdiff_of_forall hx fun s hs ha ↦ by
    rw [hS] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      [exact h1 ha; exact h2 ha; exact h3 ha; exact h4 ha; exact h5 ha]
private lemma card_sameNbrs_sdiff_eq_zero_of_free [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} {y : V} (hy : y ∈ freeSet G c) (S : Finset V) :
    (sameNbrs G c y \ S).card = 0 := by
  rw [Finset.card_eq_zero.mp (mem_freeSet.mp hy), Finset.empty_sdiff, Finset.card_empty]
private lemma card_cutNbrs_sdiff_le_of_subset [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} {u : V} {T S : Finset V}
    (hTS : T ⊆ S) (hTu : T ⊆ cutNbrs G c u) :
    (cutNbrs G c u \ S).card ≤ dCut G c u - T.card :=
  (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hTS)).trans_eq
    (Finset.card_sdiff_of_subset hTu)
private lemma card_cutNbrs_sdiff_le_one [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {u w : V} (S : Finset V) (hwS : w ∈ S) (hadj : G.Adj u w)
    (hcol : c w ≠ c u) : (cutNbrs G c u \ S).card ≤ dCut G c u - 1 := by
  simpa using card_cutNbrs_sdiff_le_of_subset (Finset.singleton_subset_iff.mpr hwS)
    (Finset.singleton_subset_iff.mpr (mem_cutNbrs.mpr ⟨hadj, hcol⟩))
private lemma card_cutNbrs_sdiff_le_two [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {u w₁ w₂ : V} (S : Finset V) (hne : w₁ ≠ w₂) (h1S : w₁ ∈ S) (h2S : w₂ ∈ S)
    (ha1 : G.Adj u w₁) (hc1 : c w₁ ≠ c u) (ha2 : G.Adj u w₂) (hc2 : c w₂ ≠ c u) :
    (cutNbrs G c u \ S).card ≤ dCut G c u - 2 := by
  have h := card_cutNbrs_sdiff_le_of_subset (T := {w₁, w₂}) (S := S)
    (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h1S, h2S⟩)
    (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨mem_cutNbrs.mpr ⟨ha1, hc1⟩, mem_cutNbrs.mpr ⟨ha2, hc2⟩⟩)
  rwa [Finset.card_pair hne] at h
private lemma card_cutNbrs_sdiff_le_three [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {u w₁ w₂ w₃ : V} (S : Finset V) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃)
    (h23 : w₂ ≠ w₃) (h1S : w₁ ∈ S) (h2S : w₂ ∈ S) (h3S : w₃ ∈ S)
    (ha1 : G.Adj u w₁) (hc1 : c w₁ ≠ c u) (ha2 : G.Adj u w₂) (hc2 : c w₂ ≠ c u)
    (ha3 : G.Adj u w₃) (hc3 : c w₃ ≠ c u) :
    (cutNbrs G c u \ S).card ≤ dCut G c u - 3 := by
  have h := card_cutNbrs_sdiff_le_of_subset (T := {w₁, w₂, w₃}) (S := S)
    (by rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h1S, h2S, h3S⟩)
    (by rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨mem_cutNbrs.mpr ⟨ha1, hc1⟩, mem_cutNbrs.mpr ⟨ha2, hc2⟩,
          mem_cutNbrs.mpr ⟨ha3, hc3⟩⟩)
  have hcard : ({w₁, w₂, w₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
  rwa [hcard] at h
private lemma dCut_eq_two_of_adj_matched {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3) {x u : V}
    (hx : x ∈ matchedSet G c) (hu : u ∈ matchedSet G c) (hadj : G.Adj x u) (hcol : c x ≠ c u) :
    dCut G c x = 2 ∧ dCut G c u = 2 := by
  classical
  let S : Finset V := {x, u}
  have := csdiff2 (S := S) rfl hx (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun _ ↦ hcol.symm)
  have := csdiff2 (S := S) rfl hu (fun _ ↦ hcol) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
  have := maxCut_flip_sum_le hc S
  have := sum_pair_mem_le (f := fun v ↦ (sameNbrs G c v \ S).card) S
    (by simp [S]) (by simp [S]) hadj.ne
  have := sum_pair_le_of_eq (fun v ↦ (cutNbrs G c v \ S).card) (S := S) rfl
  have := card_cutNbrs_sdiff_le_one S (by simp [S]) hadj hcol.symm
  have := card_cutNbrs_sdiff_le_one S (by simp [S]) hadj.symm hcol
  have := dCut_mem_matchedSet_bounds hc hdeg hx
  have := dCut_mem_matchedSet_bounds hc hdeg hu; omega
private def dF (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) : ℕ :=
  ((freeSet G c).filter (G.Adj v)).card
private def dM (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) : ℕ :=
  ((matchedSet G c).filter (G.Adj v)).card
private lemma filter_freeSet_eq_cutNbrs_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    (freeSet G c).filter (G.Adj v) = (cutNbrs G c v).filter (fun w ↦ dSame G c w = 0) := by
  ext y; simp only [Finset.mem_filter, mem_cutNbrs, mem_freeSet]
  exact ⟨fun ⟨hy, hadj⟩ ↦ ⟨⟨hadj, (mem_freeSet_ne_color (mem_freeSet.mpr hy) hadj).symm⟩, hy⟩,
    fun ⟨⟨hadj, _⟩, hy⟩ ↦ ⟨hy, hadj⟩⟩
private lemma dF_le_dCut (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) :
    dF G c v ≤ dCut G c v := by
  rw [dF, filter_freeSet_eq_cutNbrs_filter, dCut]; exact Finset.card_filter_le _ _
private lemma dM_add_dF_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3) (v : V) :
    dM G c v + dF G c v = G.degree v := by
  classical
  rw [dM, dF, ← Finset.card_union_of_disjoint, ← Finset.filter_union,
    union_matched_free hc hdeg, ← G.card_neighborFinset_eq_degree]
  · congr 1; ext w; simp [mem_neighborFinset]
  · exact (disjoint_matched_free G c).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
private lemma mem_freeSet_of_dF_eq_dCut {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    {u w : V} (hd : dF G c u = dCut G c u) (hadj : G.Adj u w) (hcol : c w ≠ c u) :
    w ∈ freeSet G c := by
  have heq : (cutNbrs G c u).filter (fun z ↦ dSame G c z = 0) = cutNbrs G c u :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [← filter_freeSet_eq_cutNbrs_filter, ← dF, ← dCut, hd])
  have hmem : w ∈ (cutNbrs G c u).filter (fun z ↦ dSame G c z = 0) := by
    rw [heq]; exact mem_cutNbrs.mpr ⟨hadj, hcol⟩
  exact mem_freeSet.mpr (Finset.mem_filter.mp hmem).2
private lemma one_le_dF_of_mem_matchedSet {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3)
    {x : V} (hx : x ∈ matchedSet G c) : 1 ≤ dF G c x := by
  classical
  by_contra h0
  have hdF0 : dF G c x = 0 := by omega
  have hsubM : ∀ u ∈ cutNbrs G c x, u ∈ matchedSet G c := fun u hu ↦
    (mem_matchedSet_or_freeSet hc hdeg u).resolve_right fun hF ↦ by
      have : 0 < dF G c x :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hF, (mem_cutNbrs.mp hu).1⟩⟩
      omega
  rcases dCut_mem_matchedSet_bounds hc hdeg hx with hd1 | hd2
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hd1
    have humem : u ∈ cutNbrs G c x := hu ▸ Finset.mem_singleton_self u
    obtain ⟨hadj, hcol⟩ := mem_cutNbrs.mp humem
    have := (dCut_eq_two_of_adj_matched hc hdeg hx (hsubM u humem) hadj hcol.symm).1; omega
  · obtain ⟨u₁, u₂, hu12, hu_eq⟩ := Finset.card_eq_two.mp hd2
    have hu1m : u₁ ∈ cutNbrs G c x := hu_eq ▸ Finset.mem_insert_self _ _
    have hu2m : u₂ ∈ cutNbrs G c x := hu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨hadj1, hcol1⟩ := mem_cutNbrs.mp hu1m; obtain ⟨hadj2, hcol2⟩ := mem_cutNbrs.mp hu2m
    have hu1M := hsubM u₁ hu1m; have hu2M := hsubM u₂ hu2m
    have hno12 : ¬ G.Adj u₁ u₂ := not_adj_of_adj_adj hcf hadj1 hadj2
    let S : Finset V := {x, u₁, u₂}
    have := csdiff3 (S := S) rfl hx (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
      (fun _ ↦ hcol1) (fun _ ↦ hcol2)
    have := csdiff3 (S := S) rfl hu1M (fun _ ↦ hcol1.symm)
      (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun ha ↦ False.elim (hno12 ha))
    have := csdiff3 (S := S) rfl hu2M (fun _ ↦ hcol2.symm)
      (fun ha ↦ False.elim (hno12 ha.symm)) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
    have := maxCut_flip_sum_le hc S
    have := sum_triple_mem_le (f := fun v ↦ (sameNbrs G c v \ S).card) S
      (by simp [S]) (by simp [S]) (by simp [S]) hadj1.ne hadj2.ne hu12
    have := sum_triple_le_of_eq (fun v ↦ (cutNbrs G c v \ S).card) (S := S) rfl
    have := card_cutNbrs_sdiff_le_two S hu12 (by simp [S]) (by simp [S]) hadj1 hcol1 hadj2 hcol2
    have := card_cutNbrs_sdiff_le_one S (by simp [S]) hadj1.symm hcol1.symm
    have := card_cutNbrs_sdiff_le_one S (by simp [S]) hadj2.symm hcol2.symm
    have := (dCut_eq_two_of_adj_matched hc hdeg hx hu1M hadj1 hcol1.symm).2
    have := (dCut_eq_two_of_adj_matched hc hdeg hx hu2M hadj2 hcol2.symm).2; omega
private lemma exists_other_cut_of_dF_eq_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} (hc : IsMaxCutColoring G c) (hdeg : ∀ v : V, G.degree v ≤ 3)
    {x y : V} (hx : x ∈ matchedSet G c) (hy : y ∈ freeSet G c) (hadj : G.Adj x y)
    (hdc : dCut G c x = 2) (hdF : dF G c x = 1) :
    ∃ v : V, v ∈ matchedSet G c ∧ cutNbrs G c x = {y, v} ∧ y ≠ v ∧
      G.Adj x v ∧ c v ≠ c x ∧ dCut G c v = 2 := by
  obtain ⟨u₁, u₂, hu12, hcut⟩ := Finset.card_eq_two.mp hdc
  have hy_mem : y ∈ cutNbrs G c x := mem_cutNbrs.mpr ⟨hadj, (mem_freeSet_ne_color hy hadj).symm⟩
  have hF_eq : (cutNbrs G c x).filter (fun w ↦ dSame G c w = 0) = {y} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨hy_mem, mem_freeSet.mp hy⟩, fun z hz ↦ ?_⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show ((cutNbrs G c x).filter _).card = 1 by
      rwa [← filter_freeSet_eq_cutNbrs_filter])
    have hyw : y = w :=
      Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨hy_mem, mem_freeSet.mp hy⟩)
    exact (Finset.mem_singleton.mp (hw ▸ hz)).trans hyw.symm
  rw [hcut] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
  have pick : ∀ {a b : V}, a ≠ b → y = a → cutNbrs G c x = {a, b} →
      ∃ v : V, v ∈ matchedSet G c ∧ cutNbrs G c x = {y, v} ∧ y ≠ v ∧
        G.Adj x v ∧ c v ≠ c x ∧ dCut G c v = 2 := by
    intro a b hab rfl hpair
    have hb_mem : b ∈ cutNbrs G c x :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hb_notF : b ∉ freeSet G c := fun hbF ↦ hab (Finset.mem_singleton.mp
      (hF_eq ▸ Finset.mem_filter.mpr ⟨hb_mem, mem_freeSet.mp hbF⟩)).symm
    have hbM := (mem_matchedSet_or_freeSet hc hdeg b).resolve_right hb_notF
    obtain ⟨hb_adj, hb_col⟩ := mem_cutNbrs.mp hb_mem
    exact ⟨b, hbM, hpair, hab, hb_adj, hb_col,
      (dCut_eq_two_of_adj_matched hc hdeg hx hbM hb_adj hb_col.symm).2⟩
  rcases hy_mem with rfl | rfl
  · exact pick hu12 rfl hcut
  · rw [Finset.pair_comm] at hcut; exact pick hu12.symm rfl hcut

end MatchingFree

/-! ### 3. Step 1 Discharging and Overloaded-Vertex Classification -/

section Step1

variable {V : Type*} [Fintype V]

private def w1Val (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (x : V) : ℕ :=
  if dCut G c x = 1 then 3 else if dF G c x = 1 then 2 else 1
private def charge1 (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (y : V) : ℕ :=
  ∑ x ∈ (matchedSet G c).filter (G.Adj y), w1Val G c x
private lemma sum_charge1_eq {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3) :
    ∑ y ∈ freeSet G c, charge1 G c y = ∑ x ∈ matchedSet G c, (4 - dCut G c x) := by
  have hrew : ∀ y ∈ freeSet G c, charge1 G c y =
      ∑ x ∈ matchedSet G c, if G.Adj x y then w1Val G c x else 0 := fun y _ ↦ by
    rw [charge1, show (matchedSet G c).filter (G.Adj y) =
      (matchedSet G c).filter (fun x ↦ G.Adj x y) from by ext x; simp [G.adj_comm],
      ← Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [show ∑ y ∈ freeSet G c, (if G.Adj x y then w1Val G c x else 0) =
      dF G c x * w1Val G c x from by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, dF]]
  have := one_le_dF_of_mem_matchedSet hc hcf hdeg hx; have := dF_le_dCut G c x
  rcases dCut_mem_matchedSet_bounds hc hdeg hx with hd1 | hd2
  · have hdf : dF G c x = 1 := by omega
    simp [w1Val, hd1, hdf]
  · rcases (by omega : dF G c x = 1 ∨ dF G c x = 2) with hdf1 | hdf2 <;> simp [w1Val, *]
private lemma w1Val_le_two_of_dCut_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {x : V} (hx : dCut G c x = 2) : w1Val G c x ≤ 2 := by
  simp only [w1Val, hx]; split_ifs <;> omega
private lemma w1Val_le_three (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (x : V) :
    w1Val G c x ≤ 3 := by simp only [w1Val]; split_ifs <;> omega
private lemma nbr_of_adj_dCut_one_free {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3)
    {x y u : V} (hx : x ∈ matchedSet G c) (hy : y ∈ freeSet G c) (hu : u ∈ matchedSet G c)
    (hxu : x ≠ u) (hxy_a : G.Adj x y) (huy_a : G.Adj u y) (hdc : dCut G c x = 1) :
    G.degree y = 3 ∧ dCut G c u = 2 ∧ dF G c u = 2 := by
  classical
  have hno_xu : ¬ G.Adj x u := not_adj_of_adj_adj hcf hxy_a.symm huy_a.symm
  have hcyx : c y ≠ c x := (mem_freeSet_ne_color hy hxy_a).symm
  have hcyu : c y ≠ c u := (mem_freeSet_ne_color hy huy_a).symm
  let S : Finset V := {x, y, u}
  have := csdiff3 (S := S) rfl hx (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
    (fun _ ↦ hcyx) (fun ha ↦ False.elim (hno_xu ha))
  have := csdiff3 (S := S) rfl hu (fun ha ↦ False.elim (hno_xu ha.symm))
    (fun _ ↦ hcyu) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
  have := maxCut_flip_sum_le hc S
  have := sum_pair_mem_le (f := fun v ↦ (sameNbrs G c v \ S).card) S (by simp [S]) (by simp [S]) hxu
  have := sum_triple_le_of_eq (fun v ↦ (cutNbrs G c v \ S).card) (S := S) rfl
  have := card_cutNbrs_sdiff_le_one S (by simp [S]) hxy_a hcyx
  have := card_cutNbrs_sdiff_le_two S hxu (by simp [S]) (by simp [S])
    hxy_a.symm hcyx.symm huy_a.symm hcyu.symm
  have := card_cutNbrs_sdiff_le_one S (by simp [S]) huy_a hcyu
  have := dCut_eq_degree_of_mem_freeSet hy; have := hdeg y
  have := dCut_mem_matchedSet_bounds hc hdeg hu
  have hdeg_y : G.degree y = 3 := by omega
  have hdu_2 : dCut G c u = 2 := by omega
  have := one_le_dF_of_mem_matchedSet hc hcf hdeg hu; have := dF_le_dCut G c u
  by_cases hdf : dF G c u = 2; · exact ⟨hdeg_y, hdu_2, hdf⟩
  exfalso
  obtain ⟨v, hvM, _, hyv, huv_a, hcvu, _⟩ :=
    exists_other_cut_of_dF_eq_one hc hdeg hu hy huy_a hdu_2 (by omega)
  have hvx : v ≠ x := fun h ↦ by
    subst h
    have hsub : ({y, u} : Finset V) ⊆ cutNbrs G c v := by
      simp [Finset.insert_subset_iff, mem_cutNbrs, hxy_a, hcyx, huv_a.symm, hcvu.symm]
    have := (Finset.card_pair huy_a.ne.symm).symm.trans_le (Finset.card_le_card hsub); omega
  have hcvx : c v ≠ c x := bool_ne_of_ne_of_eq hcvu (bool_eq_of_ne_of_ne hcyx.symm hcyu.symm)
  let S4 : Finset V := {x, y, u, v}
  have := csdiff4 (S := S4) rfl hx (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
    (fun _ ↦ hcyx) (fun ha ↦ False.elim (hno_xu ha)) (fun _ ↦ hcvx)
  have := csdiff4 (S := S4) rfl hu (fun ha ↦ False.elim (hno_xu ha.symm))
    (fun _ ↦ hcyu) (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun _ ↦ hcvu)
  have := csdiff4 (S := S4) rfl hvM (fun _ ↦ hcvx.symm)
    (fun ha ↦ (mem_freeSet_ne_color hy ha).symm)
    (fun _ ↦ hcvu.symm) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
  have := maxCut_flip_sum_le hc S4
  have := sum_triple_mem_le (f := fun w ↦ (sameNbrs G c w \ S4).card) S4
    (by simp [S4]) (by simp [S4]) (by simp [S4]) hxu hvx.symm huv_a.ne
  have := sum_quad_le_of_eq (fun w ↦ (cutNbrs G c w \ S4).card) (S := S4) rfl
  have := card_cutNbrs_sdiff_le_one S4 (by simp [S4]) hxy_a hcyx
  have := card_cutNbrs_sdiff_le_two S4 hxu (by simp [S4]) (by simp [S4])
    hxy_a.symm hcyx.symm huy_a.symm hcyu.symm
  have := card_cutNbrs_sdiff_le_two S4 hyv (by simp [S4]) (by simp [S4]) huy_a hcyu huv_a hcvu
  have := card_cutNbrs_sdiff_le_one S4 (by simp [S4]) huv_a.symm hcvu.symm
  have := (dCut_eq_two_of_adj_matched hc hdeg hu hvM huv_a hcvu.symm).2; omega
private lemma dCut_eq_two_dF_eq_two_of_dF_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, G.degree v ≤ 3) {y u : V} (hy : y ∈ freeSet G c)
    (hdFy0 : dF G c y = 0) (hu : u ∈ matchedSet G c) (huy : G.Adj u y) :
    dCut G c u = 2 ∧ dF G c u = 2 := by
  classical
  have hsubM : G.neighborFinset y ⊆ matchedSet G c := fun w hw ↦
    (mem_matchedSet_or_freeSet hc hdeg w).resolve_right fun hF ↦ by
      have : 0 < dF G c y :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hF, (G.mem_neighborFinset y w).mp hw⟩⟩
      omega
  have hy_notN : y ∉ G.neighborFinset y := G.notMem_neighborFinset_self y
  have hno_nbr : ∀ a ∈ G.neighborFinset y, ∀ b ∈ G.neighborFinset y, ¬ G.Adj a b := fun a ha b hb ↦
    not_adj_of_adj_adj hcf ((G.mem_neighborFinset y a).mp ha) ((G.mem_neighborFinset y b).mp hb)
  let S : Finset V := insert y (G.neighborFinset y)
  have hsum_same_N : ∑ w ∈ G.neighborFinset y, (sameNbrs G c w \ S).card = G.degree y := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w hw ↦ card_sameNbrs_sdiff_of_forall (hsubM hw) fun s hs ha ↦ ?_
    rcases Finset.mem_insert.mp hs with hsy | hsN <;> [
      (rw [hsy]; exact (mem_freeSet_ne_color hy ((G.mem_neighborFinset y w).mp hw).symm).symm);
      exact False.elim (hno_nbr w hw s hsN ha)]
  have hsum_cut_le : ∀ {w : V},
      w ∈ G.neighborFinset y → (cutNbrs G c w \ S).card ≤ dCut G c w - 1 := fun {w} hw ↦
    card_cutNbrs_sdiff_le_one S (Finset.mem_insert_self y _) ((G.mem_neighborFinset y w).mp hw).symm
      (mem_freeSet_ne_color hy ((G.mem_neighborFinset y w).mp hw).symm).symm
  have hcy_cut0 : (cutNbrs G c y \ S).card = 0 := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact (Finset.filter_subset _ _).trans (Finset.subset_insert _ _)
  have hdc_all : ∀ w ∈ G.neighborFinset y, dCut G c w = 2 := fun w hw ↦ by
    rcases dCut_mem_matchedSet_bounds hc hdeg (hsubM hw) with h1 | h2
    · exfalso; have hflip := maxCut_flip_sum_le hc S
      rw [Finset.sum_insert hy_notN, Finset.sum_insert hy_notN,
        card_sameNbrs_sdiff_eq_zero_of_free hy, hsum_same_N, hcy_cut0, zero_add, zero_add] at hflip
      have hle_sum : ∑ z ∈ G.neighborFinset y, (cutNbrs G c z \ S).card ≤
          ∑ z ∈ G.neighborFinset y, (if z = w then 0 else 1) := Finset.sum_le_sum fun z hz ↦ by
        split_ifs with hzw
        · subst hzw; have := hsum_cut_le hw; omega
        · have := hsum_cut_le hz
          rcases dCut_mem_matchedSet_bounds hc hdeg (hsubM hz) with h | h <;> omega
      have hlt_sum : ∑ z ∈ G.neighborFinset y, (if z = w then (0 : ℕ) else 1) < G.degree y := by
        rw [← Finset.add_sum_erase (G.neighborFinset y) _ hw,
          ← G.card_neighborFinset_eq_degree, ← Finset.card_erase_add_one hw]
        simp only [↓reduceIte, zero_add]
        have : ∑ z ∈ (G.neighborFinset y).erase w, (if z = w then 0 else 1) ≤
            ((G.neighborFinset y).erase w).card := by
          calc ∑ z ∈ (G.neighborFinset y).erase w, (if z = w then 0 else 1)
              ≤ ∑ _ ∈ (G.neighborFinset y).erase w, 1 :=
                Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = ((G.neighborFinset y).erase w).card := by simp
        omega
      omega
    · exact h2
  have hu_mem : u ∈ G.neighborFinset y := (G.mem_neighborFinset y u).mpr huy.symm
  have hdy_pos : 1 ≤ G.degree y :=
    (G.card_neighborFinset_eq_degree y) ▸ Finset.card_pos.mpr ⟨u, hu_mem⟩
  have hdc_u : dCut G c u = 2 := hdc_all u hu_mem
  have := one_le_dF_of_mem_matchedSet hc hcf hdeg hu; have := dF_le_dCut G c u
  by_cases hdf : dF G c u = 2; · exact ⟨hdc_u, hdf⟩
  exfalso
  obtain ⟨v, hvM, _, hyv, huv, hcvu, _⟩ :=
    exists_other_cut_of_dF_eq_one hc hdeg hu hy huy hdc_u (by omega)
  have hcv_y : c v = c y := bool_eq_of_ne_of_ne hcvu (mem_freeSet_ne_color hy huy).symm
  have hv_notS : v ∉ S := by
    simp only [S, Finset.mem_insert, not_or]
    exact ⟨hyv.symm, fun h ↦ mem_freeSet_ne_color hy ((G.mem_neighborFinset y v).mp h).symm hcv_y⟩
  let S' : Finset V := insert v S
  have hs_v : (sameNbrs G c v \ S').card = 1 := card_sameNbrs_sdiff_of_forall hvM fun s hs ha ↦ by
    rcases Finset.mem_insert.mp hs with hsv | hs'
    · rw [hsv] at ha; exact False.elim (G.loopless.irrefl _ ha)
    · rcases Finset.mem_insert.mp hs' with hsy | hsN
      · rw [hsy]; exact (mem_freeSet_ne_color hy (hsy ▸ ha)).symm
      · exact bool_ne_of_ne_of_eq
          (mem_freeSet_ne_color hy ((G.mem_neighborFinset y s).mp hsN).symm) hcv_y
  have hsum_same_N' : ∑ w ∈ G.neighborFinset y, (sameNbrs G c w \ S').card = G.degree y := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w hw ↦
      card_sameNbrs_sdiff_of_forall (hsubM hw) fun s hs ha ↦ ?_
    rcases Finset.mem_insert.mp hs with hsv | hs'
    · rw [hsv]; exact bool_ne_of_eq_of_ne hcv_y
        (mem_freeSet_ne_color hy ((G.mem_neighborFinset y w).mp hw).symm)
    · rcases Finset.mem_insert.mp hs' with hsy | hsN
      · rw [hsy]; exact (mem_freeSet_ne_color hy ((G.mem_neighborFinset y w).mp hw).symm).symm
      · exact False.elim (hno_nbr w hw s hsN ha)
  have hcy_cut0' : (cutNbrs G c y \ S').card = 0 := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact (Finset.filter_subset _ _).trans ((Finset.subset_insert _ _).trans
      (Finset.subset_insert _ _))
  have := card_cutNbrs_sdiff_le_one S' (by simp [S', S, hu_mem]) huv.symm hcvu.symm
  have := (dCut_eq_two_of_adj_matched hc hdeg hu hvM huv hcvu.symm).2
  have hcu_0 : (cutNbrs G c u \ S').card = 0 := by
    have := card_cutNbrs_sdiff_le_two S' hyv (by simp [S', S]) (by simp [S'])
      huy (mem_freeSet_ne_color hy huy).symm huv hcvu; omega
  have hsum_cut_N' : ∑ w ∈ G.neighborFinset y, (cutNbrs G c w \ S').card ≤ G.degree y - 1 := by
    rw [← Finset.add_sum_erase (G.neighborFinset y) _ hu_mem, hcu_0, zero_add]
    calc ∑ w ∈ (G.neighborFinset y).erase u, (cutNbrs G c w \ S').card
        ≤ ∑ _ ∈ (G.neighborFinset y).erase u, 1 := Finset.sum_le_sum fun w hw ↦ by
          have hwN := (Finset.mem_erase.mp hw).2
          have := card_cutNbrs_sdiff_le_one S' (by simp [S', S])
            ((G.mem_neighborFinset y w).mp hwN).symm
            (mem_freeSet_ne_color hy ((G.mem_neighborFinset y w).mp hwN).symm).symm
          have := hdc_all w hwN; omega
      _ = G.degree y - 1 := by
        simp [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree]
  have hflip := maxCut_flip_sum_le hc S'
  rw [Finset.sum_insert hv_notS, Finset.sum_insert hy_notN,
    Finset.sum_insert hv_notS, Finset.sum_insert hy_notN,
    hs_v, card_sameNbrs_sdiff_eq_zero_of_free hy, hsum_same_N', hcy_cut0', zero_add] at hflip
  omega

private inductive OverloadedType (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (y z : V) : Prop where
  | o1 (x : V) (hx : x ∈ matchedSet G c) (hxy : G.Adj x y) (hdc : dCut G c x = 1)
      (hdy : G.degree y = 2) : OverloadedType G c y z
  | o2 (x u : V) (hx : x ∈ matchedSet G c) (hu : u ∈ matchedSet G c) (hxu : x ≠ u)
      (hxy : G.Adj x y) (huy : G.Adj u y) (hdcx : dCut G c x = 1) (hdcu : dCut G c u = 2)
      (hdfu : dF G c u = 2) (hdy : G.degree y = 3) : OverloadedType G c y z
  | o3 (u₁ u₂ : V) (hu1 : u₁ ∈ matchedSet G c) (hu2 : u₂ ∈ matchedSet G c) (h12 : u₁ ≠ u₂)
      (h1y : G.Adj u₁ y) (h2y : G.Adj u₂ y) (hdc1 : dCut G c u₁ = 2) (hdf1 : dF G c u₁ = 1)
      (hdc2 : dCut G c u₂ = 2) (hdf2 : dF G c u₂ = 1) (hdy : G.degree y = 3) :
      OverloadedType G c y z
private lemma overloaded_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, G.degree v ≤ 3) {y : V} (hy : y ∈ freeSet G c) :
    charge1 G c y ≤ G.degree y ∨ (charge1 G c y = G.degree y + 1 ∧ dF G c y = 1 ∧
      ∃ z ∈ freeSet G c, G.Adj y z ∧ OverloadedType G c y z) := by
  classical
  have hsum := dM_add_dF_eq_degree hc hdeg y; have hdy := hdeg y
  by_cases hm0 : dM G c y = 0
  · left; simp [charge1, Finset.card_eq_zero.mp hm0]
  · by_cases hm1 : dM G c y = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hm1
      have hxm := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      have hchg : charge1 G c y = w1Val G c x := by rw [charge1, hx, Finset.sum_singleton]
      rcases (by omega : dF G c y = 0 ∨ dF G c y = 1 ∨ dF G c y = 2) with hdf0 | hdf1 | hdf2
      · left; have ⟨hc2, hf2⟩ :=
          dCut_eq_two_dF_eq_two_of_dF_zero hc hcf hdeg hy hdf0 hxm.1 hxm.2.symm
        simp [hchg, w1Val, hc2, hf2]; omega
      · by_cases hdc1 : dCut G c x = 1
        · right; have hd2 : G.degree y = 2 := by omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdf1
          have hzm := Finset.mem_filter.mp (hz ▸ Finset.mem_singleton_self z)
          exact ⟨by simp [hchg, w1Val, hdc1, hd2], hdf1, z, hzm.1, hzm.2,
            OverloadedType.o1 x hxm.1 hxm.2.symm hdc1 hd2⟩
        · left; have := w1Val_le_two_of_dCut_eq_two
            ((dCut_mem_matchedSet_bounds hc hdeg hxm.1).resolve_left hdc1); omega
      · left; have := w1Val_le_three G c x; omega
    · by_cases hm2 : dM G c y = 2
      · obtain ⟨u₁, u₂, h12, hu⟩ := Finset.card_eq_two.mp hm2
        have h1m := Finset.mem_filter.mp (hu ▸ Finset.mem_insert_self _ _)
        have h2m := Finset.mem_filter.mp
          (hu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hchg : charge1 G c y = w1Val G c u₁ + w1Val G c u₂ := by
          rw [charge1, hu, Finset.sum_pair h12]
        rcases (by omega : dF G c y = 0 ∨ dF G c y = 1) with hdf0 | hdf1
        · left
          have ⟨hc1, hf1⟩ := dCut_eq_two_dF_eq_two_of_dF_zero hc hcf hdeg hy hdf0 h1m.1 h1m.2.symm
          have ⟨hc2, hf2⟩ := dCut_eq_two_dF_eq_two_of_dF_zero hc hcf hdeg hy hdf0 h2m.1 h2m.2.symm
          simp [hchg, w1Val, hc1, hf1, hc2, hf2]; omega
        · have hd3 : G.degree y = 3 := by omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdf1
          have hzm := Finset.mem_filter.mp (hz ▸ Finset.mem_singleton_self z)
          by_cases hdc1 : dCut G c u₁ = 1
          · right; have ⟨_, hdc2, hdf2'⟩ := nbr_of_adj_dCut_one_free hc hcf hdeg
              h1m.1 hy h2m.1 h12 h1m.2.symm h2m.2.symm hdc1
            exact ⟨by simp [hchg, w1Val, hdc1, hdc2, hdf2', hd3], hdf1, z, hzm.1, hzm.2,
              OverloadedType.o2 u₁ u₂ h1m.1 h2m.1 h12 h1m.2.symm h2m.2.symm hdc1 hdc2 hdf2' hd3⟩
          · by_cases hdc2 : dCut G c u₂ = 1
            · right; have ⟨_, hdc1', hdf1'⟩ := nbr_of_adj_dCut_one_free hc hcf hdeg
                h2m.1 hy h1m.1 h12.symm h2m.2.symm h1m.2.symm hdc2
              exact ⟨by simp [hchg, w1Val, hdc2, hdc1', hdf1', hd3], hdf1, z, hzm.1, hzm.2,
                OverloadedType.o2 u₂ u₁ h2m.1 h1m.1 h12.symm h2m.2.symm h1m.2.symm
                  hdc2 hdc1' hdf1' hd3⟩
            · have hdc1' := (dCut_mem_matchedSet_bounds hc hdeg h1m.1).resolve_left hdc1
              have hdc2' := (dCut_mem_matchedSet_bounds hc hdeg h2m.1).resolve_left hdc2
              have := dF_le_dCut G c u₁; have := dF_le_dCut G c u₂
              have := one_le_dF_of_mem_matchedSet hc hcf hdeg h1m.1
              have := one_le_dF_of_mem_matchedSet hc hcf hdeg h2m.1
              by_cases hboth : dF G c u₁ = 1 ∧ dF G c u₂ = 1
              · right; exact ⟨by simp [hchg, w1Val, hdc1', hdc2', hboth.1, hboth.2, hd3], hdf1,
                  z, hzm.1, hzm.2, OverloadedType.o3 u₁ u₂ h1m.1 h2m.1 h12 h1m.2.symm
                    h2m.2.symm hdc1' hboth.1 hdc2' hboth.2 hd3⟩
              · left; have := w1Val_le_two_of_dCut_eq_two hdc1'
                have := w1Val_le_two_of_dCut_eq_two hdc2'
                have hor : w1Val G c u₁ = 1 ∨ w1Val G c u₂ = 1 := by
                  simp only [w1Val, hdc1', hdc2']
                  by_cases h1 : dF G c u₁ = 1 <;> by_cases h2 : dF G c u₂ = 1 <;> simp_all
                omega
      · left; have hm3 : dM G c y = 3 := by omega
        have hdf0 : dF G c y = 0 := by omega
        obtain ⟨u₁, u₂, u₃, h12, h13, h23, hu⟩ := Finset.card_eq_three.mp hm3
        have h1m := Finset.mem_filter.mp (hu ▸ Finset.mem_insert_self _ _)
        have h2m := Finset.mem_filter.mp
          (hu ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have h3m := Finset.mem_filter.mp (hu ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have ⟨hc1, hf1⟩ := dCut_eq_two_dF_eq_two_of_dF_zero hc hcf hdeg hy hdf0 h1m.1 h1m.2.symm
        have ⟨hc2, hf2⟩ := dCut_eq_two_dF_eq_two_of_dF_zero hc hcf hdeg hy hdf0 h2m.1 h2m.2.symm
        have ⟨hc3, hf3⟩ := dCut_eq_two_dF_eq_two_of_dF_zero hc hcf hdeg hy hdf0 h3m.1 h3m.2.symm
        have hchg : charge1 G c y = w1Val G c u₁ + w1Val G c u₂ + w1Val G c u₃ := by
          rw [charge1, hu, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
        simp [hchg, w1Val, hc1, hf1, hc2, hf2, hc3, hf3]; omega

end Step1

/-! ### 4. Overloaded Gadget Shift and Step 2 Discharging -/

section Step2

variable {V : Type*} [Fintype V]
private lemma cutNbrs_eq_singleton_of_dCut_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {a b : V} (hb : b ∈ freeSet G c) (hab : G.Adj a b) (hdc : dCut G c a = 1) :
    cutNbrs G c a = {b} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_cutNbrs.mpr ⟨hab, (mem_freeSet_ne_color hb hab).symm⟩,
    fun w hw ↦ by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdc
      have h1 : b = q := Finset.mem_singleton.mp
        (hq ▸ mem_cutNbrs.mpr ⟨hab, (mem_freeSet_ne_color hb hab).symm⟩)
      exact (Finset.mem_singleton.mp (hq ▸ hw)).trans h1.symm⟩
private lemma o3_pentagon_structure [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, G.degree v ≤ 3) {y z u₁ u₂ : V} (hy : y ∈ freeSet G c)
    (hz : z ∈ freeSet G c) (hyz : G.Adj y z) (hu1 : u₁ ∈ matchedSet G c)
    (hu2 : u₂ ∈ matchedSet G c) (h12 : u₁ ≠ u₂) (h1y : G.Adj u₁ y) (h2y : G.Adj u₂ y)
    (hdc1 : dCut G c u₁ = 2) (hdf1 : dF G c u₁ = 1)
    (hdc2 : dCut G c u₂ = 2) (hdf2 : dF G c u₂ = 1) :
    ∃ v₁ v₂ : V, v₁ ∈ matchedSet G c ∧ v₂ ∈ matchedSet G c ∧ v₁ ≠ v₂ ∧
      cutNbrs G c u₁ = {y, v₁} ∧ cutNbrs G c u₂ = {y, v₂} ∧
      sameNbrs G c v₁ = {v₂} ∧ sameNbrs G c v₂ = {v₁} ∧
      dCut G c v₁ = 2 ∧ dCut G c v₂ = 2 ∧ ¬ G.Adj v₁ z ∧ ¬ G.Adj v₂ z := by
  obtain ⟨v₁, hv1M, hcut1, hyv1, h1v1, hcv1, hdv1⟩ :=
    exists_other_cut_of_dF_eq_one hc hdeg hu1 hy h1y hdc1 hdf1
  obtain ⟨v₂, hv2M, hcut2, hyv2, h2v2, hcv2, hdv2⟩ :=
    exists_other_cut_of_dF_eq_one hc hdeg hu2 hy h2y hdc2 hdf2
  have hno12 : ¬ G.Adj u₁ u₂ := not_adj_of_adj_adj hcf h1y.symm h2y.symm
  have hcy1 : c y ≠ c u₁ := (mem_freeSet_ne_color hy h1y).symm
  have hcy2 : c y ≠ c u₂ := (mem_freeSet_ne_color hy h2y).symm
  have hc12 : c u₁ = c u₂ := bool_eq_of_ne_of_ne hcy1.symm hcy2.symm
  have hcv1_2 : c v₁ ≠ c u₂ := bool_ne_of_ne_of_eq hcv1 hc12.symm
  have hcv2_1 : c v₂ ≠ c u₁ := bool_ne_of_ne_of_eq hcv2 hc12
  have hcv1_y : c v₁ = c y := bool_eq_of_ne_of_ne hcv1 hcy1
  have hcv2_y : c v₂ = c y := bool_eq_of_ne_of_ne hcv2 hcy2
  have hv12 : v₁ ≠ v₂ := by
    intro h; subst h; let S : Finset V := {y, u₁, u₂, v₁}
    have := csdiff4 (S := S) rfl hu1 (fun _ ↦ hcy1) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
      (fun ha ↦ False.elim (hno12 ha)) (fun _ ↦ hcv1)
    have := csdiff4 (S := S) rfl hu2 (fun _ ↦ hcy2) (fun ha ↦ False.elim (hno12 ha.symm))
      (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun _ ↦ hcv2)
    have := csdiff4 (S := S) rfl hv1M (fun ha ↦ (mem_freeSet_ne_color hy ha).symm)
      (fun _ ↦ hcv1.symm) (fun _ ↦ hcv2.symm) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
    have := maxCut_flip_sum_le hc S
    have := sum_triple_mem_le (f := fun v ↦ (sameNbrs G c v \ S).card) S
      (by simp [S]) (by simp [S]) (by simp [S]) h12 h1v1.ne h2v2.ne
    have := sum_quad_le_of_eq (fun v ↦ (cutNbrs G c v \ S).card) (S := S) rfl
    have := card_cutNbrs_sdiff_le_two S h12 (by simp [S]) (by simp [S])
      h1y.symm hcy1.symm h2y.symm hcy2.symm
    have := card_cutNbrs_sdiff_le_two S hyv1 (by simp [S]) (by simp [S]) h1y hcy1 h1v1 hcv1
    have := card_cutNbrs_sdiff_le_two S hyv1 (by simp [S]) (by simp [S]) h2y hcy2 h2v2 hcv2
    have := card_cutNbrs_sdiff_le_two S h12 (by simp [S]) (by simp [S])
      h1v1.symm hcv1.symm h2v2.symm hcv2.symm
    have := dCut_eq_degree_of_mem_freeSet hy; have := hdeg y; omega
  have hno_v1u2 : ¬ G.Adj v₁ u₂ := fun h ↦ by
    rcases Finset.mem_insert.mp (hcut2 ▸ mem_cutNbrs.mpr ⟨h.symm, hcv1_2⟩) with rfl | h' <;>
      [exact hyv1 rfl; exact hv12 (Finset.mem_singleton.mp h')]
  have hno_v2u1 : ¬ G.Adj v₂ u₁ := fun h ↦ by
    rcases Finset.mem_insert.mp (hcut1 ▸ mem_cutNbrs.mpr ⟨h.symm, hcv2_1⟩) with rfl | h' <;>
      [exact hyv2 rfl; exact hv12 (Finset.mem_singleton.mp h').symm]
  have hadj_v12 : G.Adj v₁ v₂ := by
    by_contra hno_v12; let S : Finset V := {y, u₁, u₂, v₁, v₂}
    have := csdiff5 (S := S) rfl hu1 (fun _ ↦ hcy1) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
      (fun ha ↦ False.elim (hno12 ha)) (fun _ ↦ hcv1) (fun _ ↦ hcv2_1)
    have := csdiff5 (S := S) rfl hu2 (fun _ ↦ hcy2) (fun ha ↦ False.elim (hno12 ha.symm))
      (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun _ ↦ hcv1_2) (fun _ ↦ hcv2)
    have := csdiff5 (S := S) rfl hv1M (fun ha ↦ (mem_freeSet_ne_color hy ha).symm)
      (fun _ ↦ hcv1.symm) (fun _ ↦ hcv1_2.symm)
      (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun ha ↦ False.elim (hno_v12 ha))
    have := csdiff5 (S := S) rfl hv2M (fun ha ↦ (mem_freeSet_ne_color hy ha).symm)
      (fun _ ↦ hcv2_1.symm) (fun _ ↦ hcv2.symm)
      (fun ha ↦ False.elim (hno_v12 ha.symm)) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
    have := maxCut_flip_sum_le hc S
    have := sum_quad_mem_le (f := fun v ↦ (sameNbrs G c v \ S).card) S
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S]) h12 h1v1.ne
      (fun h ↦ hcv2_1 (congrArg c h).symm) (fun h ↦ hcv1_2 (congrArg c h).symm) h2v2.ne hv12
    have := sum_quint_le_of_eq (fun v ↦ (cutNbrs G c v \ S).card) (S := S) rfl
    have := card_cutNbrs_sdiff_le_two S h12 (by simp [S]) (by simp [S])
      h1y.symm hcy1.symm h2y.symm hcy2.symm
    have := card_cutNbrs_sdiff_le_two S hyv1 (by simp [S]) (by simp [S]) h1y hcy1 h1v1 hcv1
    have := card_cutNbrs_sdiff_le_two S hyv2 (by simp [S]) (by simp [S]) h2y hcy2 h2v2 hcv2
    have := card_cutNbrs_sdiff_le_one S (by simp [S]) h1v1.symm hcv1.symm
    have := card_cutNbrs_sdiff_le_one S (by simp [S]) h2v2.symm hcv2.symm
    have := dCut_eq_degree_of_mem_freeSet hy; have := hdeg y; omega
  have hcv12 : c v₂ = c v₁ := hcv2_y.trans hcv1_y.symm
  have hs_v1 := sameNbrs_eq_singleton_of_adj hv1M hadj_v12 hcv12
  have hs_v2 := sameNbrs_eq_singleton_of_adj hv2M hadj_v12.symm hcv12.symm
  have no_adj_z : ∀ {a b ua ub : V}, a ∈ matchedSet G c → b ∈ matchedSet G c →
      ua ∈ matchedSet G c → ub ∈ matchedSet G c → ua ≠ ub → a ≠ b →
      G.Adj ua y → G.Adj ub y → G.Adj ua a → G.Adj ub b → ¬ G.Adj ua ub → ¬ G.Adj a ub →
      sameNbrs G c a = {b} → dCut G c ua = 2 → dCut G c a = 2 →
      c a ≠ c ua → c b ≠ c ub → ¬ G.Adj a z := by
    intro a b ua ub haM hbM huaM hubM hua_ub hab hay hby huaa hubb hno_u hno_au hs_a hdcua hdca
      hcaua hcbub haz
    have hyz_col : c z ≠ c y := mem_freeSet_ne_color hy hyz.symm
    have hbz : b ≠ z := fun h ↦ hyz_col (h ▸ bool_eq_of_ne_of_ne hcbub
      (mem_freeSet_ne_color hy hby).symm)
    have hua_b_ne : ua ≠ b := fun h ↦ hcbub (by
      have := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hy hay) (mem_freeSet_ne_color hy hby)
      rw [← h, this])
    let S : Finset V := {y, ua, ub, a, z}
    have := csdiff5 (S := S) rfl huaM (fun _ ↦ (mem_freeSet_ne_color hy hay).symm)
      (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun ha ↦ False.elim (hno_u ha))
      (fun _ ↦ hcaua) (fun ha ↦ (mem_freeSet_ne_color hz ha).symm)
    have := csdiff5 (S := S) rfl hubM (fun _ ↦ (mem_freeSet_ne_color hy hby).symm)
      (fun ha ↦ False.elim (hno_u ha.symm)) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
      (fun ha ↦ False.elim (hno_au ha.symm)) (fun ha ↦ (mem_freeSet_ne_color hz ha).symm)
    have hb_notS : b ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_matched_free hbM hy, hua_b_ne.symm, fun h ↦ hcbub (congrArg c h), hab.symm, hbz⟩
    have := card_sameNbrs_sdiff_of_eq hs_a hb_notS; have := maxCut_flip_sum_le hc S
    have := sum_triple_mem_le (f := fun v ↦ (sameNbrs G c v \ S).card) S
      (by simp [S]) (by simp [S]) (by simp [S]) hua_ub huaa.ne fun h ↦ hcbub
        ((mem_sameNbrs.mp (hs_a ▸ Finset.mem_singleton_self b)).2.trans (congrArg c h.symm))
    have := sum_quint_le_of_eq (fun v ↦ (cutNbrs G c v \ S).card) (S := S) rfl
    have := card_cutNbrs_sdiff_le_three S hua_ub (ne_of_matched_free huaM hz)
      (ne_of_matched_free hubM hz) (by simp [S]) (by simp [S]) (by simp [S])
      hay.symm (mem_freeSet_ne_color hy hay) hby.symm (mem_freeSet_ne_color hy hby)
      hyz (mem_freeSet_ne_color hz hyz).symm
    have := card_cutNbrs_sdiff_le_two S (ne_of_matched_free haM hy).symm
      (by simp [S]) (by simp [S]) hay (mem_freeSet_ne_color hy hay).symm huaa hcaua
    have := card_cutNbrs_sdiff_le_one S (by simp [S]) hby (mem_freeSet_ne_color hy hby).symm
    have := card_cutNbrs_sdiff_le_two S (ne_of_matched_free huaM hz)
      (by simp [S]) (by simp [S]) huaa.symm hcaua.symm haz (mem_freeSet_ne_color hz haz).symm
    have := card_cutNbrs_sdiff_le_two S (ne_of_matched_free haM hy).symm (by simp [S]) (by simp [S])
      hyz.symm (mem_freeSet_ne_color hz hyz) haz.symm (mem_freeSet_ne_color hz haz)
    have := dCut_mem_matchedSet_bounds hc hdeg hubM
    have := dCut_eq_degree_of_mem_freeSet hy; have := dCut_eq_degree_of_mem_freeSet hz
    have := hdeg y; have := hdeg z; omega
  refine ⟨v₁, v₂, hv1M, hv2M, hv12, hcut1, hcut2, hs_v1, hs_v2, hdv1, hdv2,
    no_adj_z hv1M hv2M hu1 hu2 h12 hv12 h1y h2y h1v1 h2v2 hno12 hno_v1u2 hs_v1 hdc1 hdv1 hcv1 hcv2,
    no_adj_z hv2M hv1M hu2 hu1 h12.symm hv12.symm h2y h1y h2v2 h1v1 (fun ha ↦ hno12 ha.symm)
      hno_v2u1 hs_v2 hdc2 hdv2 hcv2 hcv1⟩
private lemma shift_of_overloaded [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, G.degree v ≤ 3) {y z : V} (hy : y ∈ freeSet G c)
    (hz : z ∈ freeSet G c) (hyz : G.Adj y z) (ho : OverloadedType G c y z) :
    ∃ T : Finset V, IsMaxCutColoring G (flipSet c T) ∧
      (∀ w ∈ T, w = y ∨ w ∈ matchedSet G c) ∧
      (∀ w ∈ T, c w = c z → (dCut G c w = 1 ∧ cutNbrs G c w = {y}) ∨
        (dCut G c w = 2 ∧ dF G c w = 2 ∧ G.Adj w y) ∨
        (dCut G c w = 2 ∧ dF G c w = 1 ∧ ∃ v ∈ matchedSet G c,
          cutNbrs G c w = {y, v} ∧ ¬ G.Adj v z)) ∧
      z ∈ matchedSet G (flipSet c T) ∧ dCut G (flipSet c T) z = G.degree z - 1 ∧ z ∉ T ∧
      ∀ x' ∈ matchedSet G c, G.Adj z x' → x' ∉ T ∧ (∀ w ∈ T, ¬ G.Adj x' w) ∧
        x' ∈ matchedSet G (flipSet c T) ∧ dCut G (flipSet c T) x' = dCut G c x' ∧
        flipSet c T z ≠ flipSet c T x' := by
  have hyz_col' : c z ≠ c y := mem_freeSet_ne_color hy hyz.symm
  have hflip_exists : ∃ T : Finset V, IsMaxCutColoring G (flipSet c T) ∧ y ∈ T ∧ z ∉ T ∧
      (∀ w ∈ T, w = y ∨ w ∈ matchedSet G c) ∧ (∀ w ∈ T, G.Adj z w → w = y) ∧
      (∀ w ∈ T, c w = c z → (dCut G c w = 1 ∧ cutNbrs G c w = {y}) ∨
        (dCut G c w = 2 ∧ dF G c w = 2 ∧ G.Adj w y) ∨
        (dCut G c w = 2 ∧ dF G c w = 1 ∧ ∃ v ∈ matchedSet G c,
          cutNbrs G c w = {y, v} ∧ ¬ G.Adj v z)) ∧
      (∀ w ∈ T, c w = c y → w = y ∨
        (¬ G.Adj w z ∧ ∃ v', sameNbrs G c w = {v'} ∧ ¬ G.Adj v' z)) := by
    rcases ho with ⟨x, hxM, hxy, hdcx, _⟩ | ⟨x, u, hxM, huM, hxu, hxy, huy, hdcx, hdcu, hdfu, _⟩ |
        ⟨u₁, u₂, hu1M, hu2M, h12, h1y, h2y, hdc1, hdf1, hdc2, hdf2, _⟩
    · have hcutx := cutNbrs_eq_singleton_of_dCut_one hy hxy hdcx
      have hcx_z : c x = c z := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hy hxy) hyz_col'
      let T : Finset V := {y, x}
      have hsx := csdiff2 (S := T) rfl hxM
        (fun _ ↦ (mem_freeSet_ne_color hy hxy).symm) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
      have hmax : IsMaxCutColoring G (flipSet c T) := by
        refine isMaxCutColoring_flip_of_le hc ?_
        rw [Finset.sum_pair hxy.ne.symm, Finset.sum_pair hxy.ne.symm,
          card_sameNbrs_sdiff_eq_zero_of_free hy, hsx]
        have := card_cutNbrs_sdiff_le_one T (by simp [T]) hxy.symm (mem_freeSet_ne_color hy hxy)
        have hcx : (cutNbrs G c x \ T).card = 0 := by
          rw [hcutx, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
            Finset.singleton_subset_iff]; simp [T]
        have := dCut_eq_degree_of_mem_freeSet hy; omega
      refine ⟨T, hmax, by simp [T], by simp [T, hyz.ne.symm, (ne_of_matched_free hxM hz).symm],
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ Or.inl h)
          (fun h ↦ Or.inr ((Finset.mem_singleton.mp h) ▸ hxM)),
        fun w hw hzw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h)
          (fun h ↦ False.elim ((mem_freeSet_ne_color hz hzw.symm)
            ((Finset.mem_singleton.mp h) ▸ hcx_z))),
        fun w hw hwz ↦ (Finset.mem_insert.mp hw).elim
          (fun h ↦ False.elim (hyz_col' (h ▸ hwz.symm)))
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ Or.inl ⟨hdcx, hcutx⟩),
        fun w hw hwy ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ Or.inl h)
          (fun h ↦ False.elim (hyz_col' (hcx_z.symm.trans ((Finset.mem_singleton.mp h) ▸ hwy))))⟩
    · have hcutx := cutNbrs_eq_singleton_of_dCut_one hy hxy hdcx
      have hno_xu : ¬ G.Adj x u := not_adj_of_adj_adj hcf hxy.symm huy.symm
      have hcx_z : c x = c z := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hy hxy) hyz_col'
      have hcu_z : c u = c z := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hy huy) hyz_col'
      let T : Finset V := {y, x, u}
      have := csdiff3 (S := T) rfl hxM (fun _ ↦ (mem_freeSet_ne_color hy hxy).symm)
        (fun ha ↦ False.elim (G.loopless.irrefl _ ha)) (fun ha ↦ False.elim (hno_xu ha))
      have := csdiff3 (S := T) rfl huM (fun _ ↦ (mem_freeSet_ne_color hy huy).symm)
        (fun ha ↦ False.elim (hno_xu ha.symm)) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
      have hmax : IsMaxCutColoring G (flipSet c T) := by
        refine isMaxCutColoring_flip_of_le hc ?_
        have := sum_pair_mem_le (f := fun v ↦ (sameNbrs G c v \ T).card)
          T (by simp [T]) (by simp [T]) hxu
        have := sum_triple_le_of_eq (fun v ↦ (cutNbrs G c v \ T).card) (S := T) rfl
        have := card_cutNbrs_sdiff_le_two T hxu (by simp [T]) (by simp [T])
          hxy.symm (mem_freeSet_ne_color hy hxy) huy.symm (mem_freeSet_ne_color hy huy)
        have hcx : (cutNbrs G c x \ T).card = 0 := by
          rw [hcutx, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
            Finset.singleton_subset_iff]; simp [T]
        have := card_cutNbrs_sdiff_le_one T (by simp [T]) huy (mem_freeSet_ne_color hy huy).symm
        have := dCut_eq_degree_of_mem_freeSet hy; omega
      refine ⟨T, hmax, by simp [T], by simp [T, hyz.ne.symm,
          (ne_of_matched_free hxM hz).symm, (ne_of_matched_free huM hz).symm],
        fun w hw ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            [exact Or.inl rfl; exact Or.inr hxM; exact Or.inr huM]),
        fun w hw hzw ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> [rfl;
            exact False.elim ((mem_freeSet_ne_color hz hzw.symm) hcx_z);
            exact False.elim ((mem_freeSet_ne_color hz hzw.symm) hcu_z)]),
        fun w hw hwz ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> [exact False.elim (hyz_col' hwz.symm);
            exact Or.inl ⟨hdcx, hcutx⟩; exact Or.inr (Or.inl ⟨hdcu, hdfu, huy⟩)]),
        fun w hw hwy ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> [exact Or.inl rfl;
            exact False.elim (hyz_col' (hcx_z.symm.trans hwy));
            exact False.elim (hyz_col' (hcu_z.symm.trans hwy))])⟩
    · obtain ⟨v₁, v₂, hv1M, hv2M, hv12, hcut1, hcut2, hsv1, _, _, _, hno_v1z, hno_v2z⟩ :=
        o3_pentagon_structure hc hcf hdeg hy hz hyz hu1M hu2M h12 h1y h2y hdc1 hdf1 hdc2 hdf2
      have hno12 : ¬ G.Adj u₁ u₂ := not_adj_of_adj_adj hcf h1y.symm h2y.symm
      have hc1_z : c u₁ = c z := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hy h1y) hyz_col'
      have hc2_z : c u₂ = c z := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hy h2y) hyz_col'
      have h1v1 := mem_cutNbrs.mp (hcut1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h2v2 := mem_cutNbrs.mp (hcut2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hcv1_y : c v₁ = c y := bool_eq_of_ne_of_ne h1v1.2 (mem_freeSet_ne_color hy h1y).symm
      have hcv2_y : c v₂ = c y := bool_eq_of_ne_of_ne h2v2.2 (mem_freeSet_ne_color hy h2y).symm
      let T : Finset V := {y, u₁, u₂, v₁}
      have := csdiff4 (S := T) rfl hu1M (fun _ ↦ (mem_freeSet_ne_color hy h1y).symm)
        (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
        (fun ha ↦ False.elim (hno12 ha)) (fun _ ↦ h1v1.2)
      have := csdiff4 (S := T) rfl hu2M (fun _ ↦ (mem_freeSet_ne_color hy h2y).symm)
        (fun ha ↦ False.elim (hno12 ha.symm)) (fun ha ↦ False.elim (G.loopless.irrefl _ ha))
        (fun _ ↦ bool_ne_of_eq_of_ne hcv1_y (mem_freeSet_ne_color hy h2y))
      have hv2_notT : v₂ ∉ T := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_matched_free hv2M hy, fun h ↦ hyz_col' (hc1_z.symm.trans
          ((congrArg c h).symm.trans hcv2_y)), fun h ↦ h2v2.2 (congrArg c h), hv12.symm⟩
      have := card_sameNbrs_sdiff_of_eq hsv1 hv2_notT
      have hmax : IsMaxCutColoring G (flipSet c T) := by
        refine isMaxCutColoring_flip_of_le hc ?_
        have := sum_triple_mem_le (f := fun v ↦ (sameNbrs G c v \ T).card) T
          (by simp [T]) (by simp [T]) (by simp [T]) h12 h1v1.1.ne
          fun h ↦ h1v1.2 (h.symm ▸ hc2_z.trans hc1_z.symm)
        have := sum_quad_le_of_eq (fun v ↦ (cutNbrs G c v \ T).card) (S := T) rfl
        have := card_cutNbrs_sdiff_le_two T h12 (by simp [T]) (by simp [T])
          h1y.symm (mem_freeSet_ne_color hy h1y) h2y.symm (mem_freeSet_ne_color hy h2y)
        have hcu1 : (cutNbrs G c u₁ \ T).card = 0 := by
          rw [hcut1, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
            Finset.insert_subset_iff, Finset.singleton_subset_iff]; simp [T]
        have := card_cutNbrs_sdiff_le_one T (by simp [T]) h2y (mem_freeSet_ne_color hy h2y).symm
        have := card_cutNbrs_sdiff_le_one T (by simp [T]) h1v1.1.symm h1v1.2.symm
        have := dCut_eq_degree_of_mem_freeSet hy; omega
      refine ⟨T, hmax, by simp [T],
        by simp [T, hyz.ne.symm, (ne_of_matched_free hu1M hz).symm,
          (ne_of_matched_free hu2M hz).symm, (ne_of_matched_free hv1M hz).symm],
        fun w hw ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;>
            [exact Or.inl rfl; exact Or.inr hu1M; exact Or.inr hu2M; exact Or.inr hv1M]),
        fun w hw hzw ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> [rfl;
            exact False.elim ((mem_freeSet_ne_color hz hzw.symm) hc1_z);
            exact False.elim ((mem_freeSet_ne_color hz hzw.symm) hc2_z);
            exact False.elim (hno_v1z hzw.symm)]),
        fun w hw hwz ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> [exact False.elim (hyz_col' hwz.symm);
            exact Or.inr (Or.inr ⟨hdc1, hdf1, v₁, hv1M, hcut1, hno_v1z⟩);
            exact Or.inr (Or.inr ⟨hdc2, hdf2, v₂, hv2M, hcut2, hno_v2z⟩);
            exact False.elim (hyz_col' (hwz.symm.trans hcv1_y))]),
        fun w hw hwy ↦ (by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> [exact Or.inl rfl;
            exact False.elim (hyz_col' (hc1_z.symm.trans hwy));
            exact False.elim (hyz_col' (hc2_z.symm.trans hwy));
            exact Or.inr ⟨hno_v1z, v₂, hsv1, hno_v2z⟩])⟩
  obtain ⟨T, hmax, hyT, hzT, hTsub, hzNbr, hTz, hTy⟩ := hflip_exists
  let c' := flipSet c T; have hyz_col : c y ≠ c z := hyz_col'.symm
  have hsz : sameNbrs G c' z = {y} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_sameNbrs.mpr ⟨hyz.symm, by
      simp only [c', flipSet, hyT, hzT, ↓reduceIte]
      cases hcy : c y <;> cases hcz : c z <;> simp_all⟩,
    fun w hw ↦ by
      obtain ⟨hzw, hcol⟩ := mem_sameNbrs.mp hw
      by_cases hwT : w ∈ T; · exact hzNbr w hwT hzw
      exfalso; simp only [c', flipSet, hwT, hzT, ↓reduceIte] at hcol
      exact mem_freeSet_ne_color hz hzw.symm hcol⟩
  have hzM' : z ∈ matchedSet G c' := mem_matchedSet.mpr (by rw [dSame, hsz, Finset.card_singleton])
  have hdz' : dCut G c' z = G.degree z - 1 := by
    have := dSame_add_dCut G c' z; have := mem_matchedSet.mp hzM'; omega
  refine ⟨T, hmax, hTsub, hTz, hzM', hdz', hzT, fun x' hx' hzx' ↦ ?_⟩
  have hx'y_col : c x' = c y := bool_eq_of_ne_of_ne (mem_freeSet_ne_color hz hzx'.symm) hyz_col
  have hx'T : x' ∉ T := fun hx'T ↦ (hTy x' hx'T hx'y_col).elim
    (fun h ↦ ne_of_matched_free hx' hy h) (fun ⟨hno, _⟩ ↦ hno hzx'.symm)
  have hnoT : ∀ w ∈ T, ¬ G.Adj x' w := fun w hw haw ↦ by
    by_cases hwy : c w = c y
    · rcases hTy w hw hwy with rfl | ⟨_, v', hsv', hnov'⟩
      · exact (mem_freeSet_ne_color hy haw) hx'y_col
      · exact hnov' ((Finset.mem_singleton.mp (hsv' ▸ mem_sameNbrs.mpr
          ⟨haw.symm, hx'y_col.trans hwy.symm⟩)) ▸ hzx'.symm)
    · have hcx'w : c x' ≠ c w := bool_ne_of_eq_of_ne hx'y_col hwy
      rcases hTz w hw (bool_eq_of_ne_of_ne hwy hyz_col.symm) with
        ⟨_, hcutw⟩ | ⟨hdcu, hdfu, _⟩ | ⟨_, _, v, _, hcutw, hnov⟩
      · exact ne_of_matched_free hx' hy
          (Finset.mem_singleton.mp (hcutw ▸ mem_cutNbrs.mpr ⟨haw.symm, hcx'w⟩))
      · exact ne_of_matched_free hx'
          (mem_freeSet_of_dF_eq_dCut (hdfu.trans hdcu.symm) haw.symm hcx'w) rfl
      · rcases Finset.mem_insert.mp (hcutw ▸ mem_cutNbrs.mpr ⟨haw.symm, hcx'w⟩) with rfl | h' <;>
          [exact ne_of_matched_free hx' hy rfl;
           exact hnov ((Finset.mem_singleton.mp h') ▸ hzx'.symm)]
  have hpT : ∀ p ∈ sameNbrs G c x', p ∉ T := fun p hp hpT ↦ by
    obtain ⟨hax'p, hcp⟩ := mem_sameNbrs.mp hp
    rcases hTy p hpT (hcp.trans hx'y_col) with rfl | ⟨_, v', hsv', hnov'⟩
    · exact (mem_freeSet_ne_color hy hax'p) hcp.symm
    · exact hnov'
        ((Finset.mem_singleton.mp (hsv' ▸ mem_sameNbrs.mpr ⟨hax'p.symm, hcp.symm⟩)) ▸ hzx'.symm)
  have hsx' : sameNbrs G c' x' = sameNbrs G c x' := by
    ext w; simp only [mem_sameNbrs, c', flipSet, hx'T, ↓reduceIte]
    exact ⟨fun ⟨ha, hcol⟩ ↦ ⟨ha, by
        have hwT : w ∉ T := fun h ↦ hnoT w h ha; simp only [hwT, ↓reduceIte] at hcol; exact hcol⟩,
      fun ⟨ha, hcol⟩ ↦ ⟨ha, by
        have hwT : w ∉ T := hpT w (mem_sameNbrs.mpr ⟨ha, hcol⟩)
        simp only [hwT, ↓reduceIte]; exact hcol⟩⟩
  have hx'M' : x' ∈ matchedSet G c' :=
    mem_matchedSet.mpr (by rw [dSame, hsx']; exact mem_matchedSet.mp hx')
  have hdx' : dCut G c' x' = dCut G c x' := by
    have := dSame_add_dCut G c' x'; have := dSame_add_dCut G c x'
    have := mem_matchedSet.mp hx'M'; have := mem_matchedSet.mp hx'; omega
  exact ⟨hx'T, hnoT, hx'M', hdx', by
    simp only [flipSet, hzT, hx'T, ↓reduceIte]; exact (mem_freeSet_ne_color hz hzx'.symm).symm⟩
private lemma not_caseIIIb_of_overloaded {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3)
    {y y₂ z x' : V} (hy : y ∈ freeSet G c) (hy2 : y₂ ∈ freeSet G c) (hy12 : y ≠ y₂)
    (hz : z ∈ freeSet G c) (hyz : G.Adj y z) (hy2z : G.Adj y₂ z)
    (ho1 : OverloadedType G c y z) (ho2 : OverloadedType G c y₂ z)
    (hdz : G.degree z = 3) (hx' : x' ∈ matchedSet G c) (hzx' : G.Adj z x')
    (hdx' : dCut G c x' = 2) (hdfx' : dF G c x' = 1) : False := by
  classical
  obtain ⟨v', hv'M, _, hzv', hx'v', hcv'x', _⟩ :=
    exists_other_cut_of_dF_eq_one hc hdeg hx' hz hzx'.symm hdx' hdfx'
  obtain ⟨pv', hpv'⟩ := Finset.card_eq_one.mp (mem_matchedSet.mp hv'M)
  obtain ⟨hpv'_a, hpv'_c⟩ := mem_sameNbrs.mp (hpv' ▸ Finset.mem_singleton_self pv')
  have hcv'_z : c v' = c z := bool_eq_of_ne_of_ne hcv'x' (mem_freeSet_ne_color hz hzx'.symm).symm
  have helper : ∀ {a b : V}, a ∈ freeSet G c → b ∈ freeSet G c → a ≠ b →
      G.Adj a z → G.Adj b z → OverloadedType G c a z →
      ∃ Ta : Finset V, (∀ w ∈ Ta, ¬ G.Adj w b) ∧ pv' ∈ Ta ∧ (∀ w ∈ Ta, c w = c z → G.Adj w a) := by
    intro a b ha hb hab haz hbz hoa
    obtain ⟨Ta, hmaxa, hTa_sub, hTz_a, hzMa, hdza, hzTa, hx'Prop_a⟩ :=
      shift_of_overloaded hc hcf hdeg ha hz haz hoa
    obtain ⟨hx'Ta, hno_Tax', hx'Ma, hdx'a, hcolxa⟩ := hx'Prop_a x' hx' hzx'
    have hno_Tab : ∀ w ∈ Ta, ¬ G.Adj w b := fun w hw hawb ↦ by
      have hb_notTa : b ∉ Ta := fun h ↦ (hTa_sub b h).elim (fun h1 ↦ hab h1.symm)
        (fun hbM ↦ ne_of_matched_free hbM hb rfl)
      have hbMa : b ∈ matchedSet G (flipSet c Ta) := by
        have : 0 < dSame G (flipSet c Ta) b := Finset.card_pos.mpr ⟨w, mem_sameNbrs.mpr
          ⟨hawb.symm, by
            simp only [flipSet, hw, hb_notTa, ↓reduceIte]
            have hcol_wb : c w ≠ c b := mem_freeSet_ne_color hb hawb
            cases hcw : c w <;> cases hcb : c b <;> simp_all⟩⟩
        have := dSame_le_one hmaxa hdeg b; exact mem_matchedSet.mpr (by omega)
      have hcb_z : flipSet c Ta b ≠ flipSet c Ta z := by
        simp only [flipSet, hb_notTa, hzTa, ↓reduceIte]; exact mem_freeSet_ne_color hz hbz
      have hcutz : cutNbrs G (flipSet c Ta) z = {x', b} := (Finset.eq_of_subset_of_card_le
        (fun q hq ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> [exact mem_cutNbrs.mpr ⟨hzx', hcolxa.symm⟩;
            exact mem_cutNbrs.mpr ⟨hbz.symm, hcb_z⟩])
        (by rw [Finset.card_pair (ne_of_matched_free hx' hb), ← dCut, hdza, hdz])).symm
      have hdFz := one_le_dF_of_mem_matchedSet hmaxa hcf hdeg hzMa
      rw [dF, filter_freeSet_eq_cutNbrs_filter, hcutz] at hdFz
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hdFz
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq.1 with rfl | rfl <;> [exact ne_of_matched_free hx'Ma (mem_freeSet.mpr hq.2) rfl;
        exact ne_of_matched_free hbMa (mem_freeSet.mpr hq.2) rfl]
    have hv'notTa : v' ∉ Ta := fun hv'Ta ↦ hno_Tax' v' hv'Ta hx'v'
    have hv'Fa : v' ∈ freeSet G (flipSet c Ta) := by
      have hdFx' := one_le_dF_of_mem_matchedSet hmaxa hcf hdeg hx'Ma
      have hcv'a : flipSet c Ta v' ≠ flipSet c Ta x' := by
        simp only [flipSet, hv'notTa, hx'Ta, ↓reduceIte]; exact hcv'x'
      have hcutx'a : cutNbrs G (flipSet c Ta) x' = {z, v'} := (Finset.eq_of_subset_of_card_le
        (fun q hq ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> [exact mem_cutNbrs.mpr ⟨hzx'.symm, hcolxa⟩;
            exact mem_cutNbrs.mpr ⟨hx'v', hcv'a⟩])
        (by rw [Finset.card_pair hzv', ← dCut, hdx'a, hdx'])).symm
      rw [dF, filter_freeSet_eq_cutNbrs_filter, hcutx'a] at hdFx'
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hdFx'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq.1 with rfl | rfl <;> [exact False.elim (ne_of_matched_free hzMa
        (mem_freeSet.mpr hq.2) rfl); exact mem_freeSet.mpr hq.2]
    have hpv'Ta : pv' ∈ Ta := by
      by_contra hnot
      have : 0 < dSame G (flipSet c Ta) v' := Finset.card_pos.mpr ⟨pv', mem_sameNbrs.mpr ⟨hpv'_a, by
        simp only [flipSet, hnot, hv'notTa, ↓reduceIte, hpv'_c]⟩⟩
      have := dSame_le_one hmaxa hdeg v'
      exact ne_of_matched_free (mem_matchedSet.mpr (by omega)) hv'Fa rfl
    refine ⟨Ta, hno_Tab, hpv'Ta, fun w hw hwz ↦ ?_⟩
    rcases hTz_a w hw hwz with ⟨_, hcutw⟩ | ⟨_, _, hwa⟩ | ⟨_, _, v, _, hcutw, _⟩ <;>
      [exact (mem_cutNbrs.mp (hcutw ▸ Finset.mem_singleton_self a)).1; exact hwa;
       exact (mem_cutNbrs.mp (hcutw ▸ Finset.mem_insert_self a _)).1]
  obtain ⟨T₁, hno_T1y2, hpv'T1, _⟩ := helper hy hy2 hy12 hyz hy2z ho1
  obtain ⟨T₂, _, hpv'T2, hT2_adj⟩ := helper hy2 hy hy12.symm hy2z hyz ho2
  exact hno_T1y2 pv' hpv'T1 (hT2_adj pv' hpv'T2 (hpv'_c.trans hcv'_z))

private def overF (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : Finset V :=
  (freeSet G c).filter fun y ↦ G.degree y < charge1 G c y
private lemma overloaded_type_of_mem_overF {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, G.degree v ≤ 3) {y z : V} (hy : y ∈ overF G c)
    (hz : z ∈ freeSet G c) (hyz : G.Adj y z) :
    charge1 G c y = G.degree y + 1 ∧ dF G c y = 1 ∧ OverloadedType G c y z := by
  classical
  have hyF := (Finset.mem_filter.mp hy).1; have := (Finset.mem_filter.mp hy).2
  rcases overloaded_classification hc hcf hdeg hyF with hle | ⟨hchg, hdf1, z', hz'F, hyz', ho⟩
  · omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdf1
    have h1 : z = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr ⟨hz, hyz⟩)
    have h2 : z' = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr ⟨hz'F, hyz'⟩)
    have hzz' : z = z' := h1.trans h2.symm; subst hzz'; exact ⟨hchg, hdf1, ho⟩
private lemma overNbrs_bound {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3)
    {z : V} (hz : z ∈ freeSet G c) (hne : ((overF G c).filter (G.Adj z)).Nonempty) :
    charge1 G c z + ((overF G c).filter (G.Adj z)).card ≤ G.degree z := by
  classical
  obtain ⟨y, hy_mem⟩ := hne; obtain ⟨hy_over, hzy⟩ := Finset.mem_filter.mp hy_mem
  have hyF := (Finset.mem_filter.mp hy_over).1
  obtain ⟨_, _, ho⟩ := overloaded_type_of_mem_overF hc hcf hdeg hy_over hz hzy.symm
  have hk_le : ((overF G c).filter (G.Adj z)).card ≤ dF G c z :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hk_pos : 1 ≤ ((overF G c).filter (G.Adj z)).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy_over, hzy⟩⟩
  have := dM_add_dF_eq_degree hc hdeg z; have := hdeg z
  by_cases hm0 : dM G c z = 0; · simp [charge1, Finset.card_eq_zero.mp hm0]; omega
  by_cases hm1 : dM G c z = 1
  · obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hm1
    have hx'm := Finset.mem_filter.mp (hx' ▸ Finset.mem_singleton_self x')
    have hchg : charge1 G c z = w1Val G c x' := by rw [charge1, hx', Finset.sum_singleton]
    obtain ⟨T, hmax', _, _, hzM', _, _, hx'Prop⟩ :=
      shift_of_overloaded hc hcf hdeg hyF hz hzy.symm ho
    obtain ⟨_, _, hx'M', _, hcol'⟩ := hx'Prop x' hx'm.1 hx'm.2
    have hdz2_false : G.degree z ≠ 2 := fun hdz2 ↦ by
      have := (dCut_eq_two_of_adj_matched hmax' hdeg hzM' hx'M' hx'm.2 hcol').1; omega
    have hdx'_ne1 : dCut G c x' ≠ 1 := fun h1 ↦ by
      have := (dCut_eq_two_of_adj_matched hmax' hdeg hx'M' hzM' hx'm.2.symm hcol'.symm).1; omega
    have hdx'2 := (dCut_mem_matchedSet_bounds hc hdeg hx'm.1).resolve_left hdx'_ne1
    rcases (by omega : ((overF G c).filter (G.Adj z)).card = 1 ∨
        ((overF G c).filter (G.Adj z)).card = 2) with hk1 | hk2
    · have := w1Val_le_two_of_dCut_eq_two hdx'2; omega
    · obtain ⟨a, b, hab, hfilt_eq⟩ := Finset.card_eq_two.mp hk2
      have ha_mem := Finset.mem_filter.mp (hfilt_eq ▸ Finset.mem_insert_self _ _)
      have hb_mem := Finset.mem_filter.mp
        (hfilt_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hoa := (overloaded_type_of_mem_overF hc hcf hdeg ha_mem.1 hz ha_mem.2.symm).2.2
      have hob := (overloaded_type_of_mem_overF hc hcf hdeg hb_mem.1 hz hb_mem.2.symm).2.2
      have hdf_x'_ne1 : dF G c x' ≠ 1 := fun h1 ↦
        not_caseIIIb_of_overloaded hc hcf hdeg (Finset.mem_filter.mp ha_mem.1).1
          (Finset.mem_filter.mp hb_mem.1).1 hab hz ha_mem.2.symm hb_mem.2.symm
          hoa hob (by omega) hx'm.1 hx'm.2 hdx'2 h1
      have := one_le_dF_of_mem_matchedSet hc hcf hdeg hx'm.1; have := dF_le_dCut G c x'
      have hdf2 : dF G c x' = 2 := by omega
      simp [hchg, w1Val, hdx'2, hdf2, hk2]; omega
  have hm2 : dM G c z = 2 := by omega
  have hdz3' : G.degree z = 3 := by omega
  obtain ⟨x₁, x₂, h12, hx⟩ := Finset.card_eq_two.mp hm2
  have h1m := Finset.mem_filter.mp (hx ▸ Finset.mem_insert_self _ _)
  have h2m := Finset.mem_filter.mp (hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨T, hmax', _, _, hzM', hdz', _, hx'Prop⟩ :=
    shift_of_overloaded hc hcf hdeg hyF hz hzy.symm ho
  obtain ⟨_, _, hx1M', _, hcol1'⟩ := hx'Prop x₁ h1m.1 h1m.2
  obtain ⟨_, _, hx2M', _, hcol2'⟩ := hx'Prop x₂ h2m.1 h2m.2
  have hcutz : cutNbrs G (flipSet c T) z = {x₁, x₂} := (Finset.eq_of_subset_of_card_le
    (fun w hw ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> [exact mem_cutNbrs.mpr ⟨h1m.2, hcol1'.symm⟩;
        exact mem_cutNbrs.mpr ⟨h2m.2, hcol2'.symm⟩])
    (by rw [Finset.card_pair h12, ← dCut, hdz', hdz3'])).symm
  have hdF1 := one_le_dF_of_mem_matchedSet hmax' hcf hdeg hzM'
  rw [dF, filter_freeSet_eq_cutNbrs_filter, hcutz] at hdF1
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdF1
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw.1 with rfl | rfl <;>
    [exact False.elim (ne_of_matched_free hx1M' (mem_freeSet.mpr hw.2) rfl);
     exact False.elim (ne_of_matched_free hx2M' (mem_freeSet.mpr hw.2) rfl)]
private def charge2 (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (z : V) : ℕ :=
  if G.degree z < charge1 G c z then charge1 G c z - 1
  else charge1 G c z + ((overF G c).filter (G.Adj z)).card
private lemma sum_four_sub_dCut_le_sum_degree_freeSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} (hc : IsMaxCutColoring G c) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, G.degree v ≤ 3) :
    ∑ x ∈ matchedSet G c, (4 - dCut G c x) ≤ ∑ y ∈ freeSet G c, G.degree y := by
  classical
  have hle_deg : ∀ z ∈ freeSet G c, charge2 G c z ≤ G.degree z := fun z hz ↦ by
    simp only [charge2]; split_ifs with hzo
    · rcases overloaded_classification hc hcf hdeg hz with hle | ⟨hchg, -⟩ <;> omega
    · by_cases hne : ((overF G c).filter (G.Adj z)).Nonempty
      · exact overNbrs_bound hc hcf hdeg hz hne
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty, add_zero]; omega
  have hover_adj_empty : ∀ y ∈ overF G c, ((overF G c).filter (G.Adj y)).card = 0 := fun y hy ↦ by
    by_contra hne0
    have := overNbrs_bound hc hcf hdeg (Finset.mem_filter.mp hy).1
      (Finset.card_pos.mp (Nat.pos_of_ne_zero hne0))
    have := (Finset.mem_filter.mp hy).2; omega
  have hsum_over : ∑ z ∈ freeSet G c, ((overF G c).filter (G.Adj z)).card = (overF G c).card := by
    have hL : ∀ z ∈ freeSet G c, ((overF G c).filter (G.Adj z)).card =
        ∑ y ∈ overF G c, if G.Adj y z then 1 else 0 := fun z _ ↦ by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext y; simp [G.adj_comm]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    calc ∑ y ∈ overF G c, ∑ z ∈ freeSet G c, (if G.Adj y z then 1 else 0)
        = ∑ y ∈ overF G c, dF G c y := Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_one, dF]
      _ = ∑ _ ∈ overF G c, 1 := Finset.sum_congr rfl fun y hy ↦ by
          rcases overloaded_classification hc hcf hdeg (Finset.mem_filter.mp hy).1 with
            hle | ⟨_, hdf1, _⟩ <;> [ (have := (Finset.mem_filter.mp hy).2; omega); exact hdf1 ]
      _ = (overF G c).card := by simp
  have hover_sub : overF G c ⊆ freeSet G c := Finset.filter_subset _ _
  have hsum_eq : ∑ z ∈ freeSet G c, charge2 G c z + (overF G c).card =
      ∑ z ∈ freeSet G c, charge1 G c z +
        ∑ z ∈ freeSet G c, ((overF G c).filter (G.Adj z)).card := by
    have hs2 : ∑ z ∈ freeSet G c, charge2 G c z = ∑ z ∈ overF G c, (charge1 G c z - 1) +
        ∑ z ∈ freeSet G c \ overF G c, (charge1 G c z + ((overF G c).filter (G.Adj z)).card) := by
      rw [← Finset.sum_sdiff hover_sub, add_comm]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun z hz ↦ by simp [charge2, (Finset.mem_filter.mp hz).2])
        (Finset.sum_congr rfl fun z hz ↦ by
          have hnot : ¬ G.degree z < charge1 G c z := fun hlt ↦
            (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hlt⟩)
          simp [charge2, hnot])
    have hs1 := (Finset.sum_sdiff hover_sub (f := charge1 G c)).symm.trans (add_comm _ _)
    have hsa := (Finset.sum_sdiff hover_sub (f := fun z ↦ ((overF G c).filter (G.Adj z)).card)).symm
    have hzero : ∑ z ∈ overF G c, ((overF G c).filter (G.Adj z)).card = 0 :=
      Finset.sum_eq_zero hover_adj_empty
    have hadd1 : ∑ z ∈ overF G c, (charge1 G c z - 1) + (overF G c).card =
        ∑ z ∈ overF G c, charge1 G c z := by
      rw [show (overF G c).card = ∑ _ ∈ overF G c, 1 from by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z hz ↦ by have := (Finset.mem_filter.mp hz).2; omega
    rw [hs2, hs1, hsa, add_comm (∑ z ∈ freeSet G c \ overF G c, _), hzero, zero_add,
      Finset.sum_add_distrib]; omega
  rw [hsum_over] at hsum_eq
  calc ∑ x ∈ matchedSet G c, (4 - dCut G c x)
      = ∑ y ∈ freeSet G c, charge1 G c y := (sum_charge1_eq hc hcf hdeg).symm
    _ = ∑ z ∈ freeSet G c, charge2 G c z := by omega
    _ ≤ ∑ z ∈ freeSet G c, G.degree z := Finset.sum_le_sum hle_deg

end Step2

/-! ### 5. Bondy–Locke Subcubic Cut Theorems and Witnesses -/

section MainTheorems

/-- **Bondy–Locke `4/5` cut theorem (integer form)**: every finite triangle-free simple graph `G`
with all vertex degrees at most `3` satisfies `4 * #G.edgeFinset ≤ 5 * G.maxCutSize`. -/
theorem four_mul_card_edgeFinset_le_five_mul_maxCutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3) :
    4 * G.edgeFinset.card ≤ 5 * G.maxCutSize := by
  obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
  obtain ⟨hc, hcut_eq⟩ := isMaxCutColoring_of_isMaxCut hXY
  set c : V → Bool := fun v ↦ decide (v ∈ X)
  have hdisj := disjoint_matched_free G c; have hunion := union_matched_free hc hdeg
  have hsum_same : ∑ v : V, dSame G c v = (matchedSet G c).card := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_eq_zero (fun y hy ↦ mem_freeSet.mp hy), add_zero,
      Finset.sum_congr rfl fun x hx ↦ mem_matchedSet.mp hx, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_cut : ∑ v : V, dCut G c v =
      ∑ x ∈ matchedSet G c, dCut G c x + ∑ y ∈ freeSet G c, G.degree y := by
    rw [← hunion, Finset.sum_union hdisj]
    exact congrArg _ (Finset.sum_congr rfl fun y hy ↦ dCut_eq_degree_of_mem_freeSet hy)
  have hdeg_sum : ∑ v : V, (dSame G c v + dCut G c v) = 2 * G.edgeFinset.card := by
    rw [Finset.sum_congr rfl fun v _ ↦ dSame_add_dCut G c v, G.sum_degrees_eq_twice_card_edges]
  rw [Finset.sum_add_distrib, hsum_same, sum_dCut_eq_two_mul_cutCount] at hdeg_sum
  have hcut_eq_sum : 2 * cutCount G c =
      ∑ x ∈ matchedSet G c, dCut G c x + ∑ y ∈ freeSet G c, G.degree y := by
    rw [← sum_dCut_eq_two_mul_cutCount, hsum_cut]
  have hstep2 := sum_four_sub_dCut_le_sum_degree_freeSet hc hcf hdeg
  have hadd_M : ∑ x ∈ matchedSet G c, (4 - dCut G c x) + ∑ x ∈ matchedSet G c, dCut G c x =
      4 * (matchedSet G c).card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x hx ↦ by
      rcases dCut_mem_matchedSet_bounds hc hdeg hx with h1 | h2 <;> [rw [h1]; rw [h2]],
      Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Bondy–Locke `4/5` cut theorem (real form)**: every finite triangle-free simple graph `G`
with `G.maxDegree ≤ 3` satisfies `(4 / 5 : ℝ) * #G.edgeFinset ≤ G.maxCutSize`. -/
theorem four_fifths_mul_card_edgeFinset_le_maxCutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : G.maxDegree ≤ 3) :
    (4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) ≤ (G.maxCutSize : ℝ) := by
  have hreal : (4 : ℝ) * (G.edgeFinset.card : ℝ) ≤ 5 * (G.maxCutSize : ℝ) := by
    exact_mod_cast G.four_mul_card_edgeFinset_le_five_mul_maxCutSize hcf
      fun v ↦ (G.degree_le_maxDegree v).trans hdeg
  linarith

/-- **Bondy–Locke `4/5` bipartite subgraph**: every finite triangle-free simple graph `G` with all
vertex degrees at most `3` contains a spanning bipartite subgraph `B ≤ G` with
`4 * #G.edgeFinset ≤ 5 * #B.edgeFinset`. -/
theorem exists_isBipartite_le_four_mul_card_edgeFinset_le_five_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 3) :
    ∃ (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B ≤ G ∧ B.IsBipartite ∧ 4 * G.edgeFinset.card ≤ 5 * B.edgeFinset.card := by
  classical
  obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
  let B : SimpleGraph V := G.between (X : Set V) (Y : Set V)
  refine ⟨B, inferInstance, between_le, between_isBipartite (Finset.disjoint_coe.mpr hXY.1.1), ?_⟩
  have hcut : B.edgeFinset.card = G.maxCutSize := by
    rw [← G.cutEdgeCount_eq_card_edgeFinset_between hXY.1.1,
      ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY).2]
  rw [hcut]; exact G.four_mul_card_edgeFinset_le_five_mul_maxCutSize hcf hdeg

end MainTheorems

/-! ### 6. Tightness and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Tightness witness on the nontrivial carrier `Fin 5`: `cycleGraph 5` is triangle-free and
subcubic (`degree ≤ 2 ≤ 3`), with `4 * #edgeFinset = 20 = 5 * maxCutSize`. -/
theorem subcubic_cut_tight_cycleGraph_five :
    Nontrivial (Fin 5) ∧ (cycleGraph 5).CliqueFree 3 ∧
      (∀ v : Fin 5, (cycleGraph 5).degree v ≤ 3) ∧
      (cycleGraph 5).edgeFinset.card = 5 ∧ (cycleGraph 5).maxCutSize = 4 ∧
      4 * (cycleGraph 5).edgeFinset.card = 5 * (cycleGraph 5).maxCutSize := by
  have hcf : (cycleGraph 5).CliqueFree 3 := fun s hs ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs; revert a b c hab hac hbc; decide
  have hedge : (cycleGraph 5).edgeFinset.card = 5 := by decide
  have hcut : (cycleGraph 5).maxCutSize = 4 := by
    have := ((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 1).mp
      isCloseToBipartite_witness_pos
    have : ¬ (cycleGraph 5).bipartiteDist ≤ 0 := fun h0 ↦ isCloseToBipartite_witness_neg
      (((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 0).mpr h0)
    have := (cycleGraph 5).bipartiteDist_add_maxCutSize; omega
  refine ⟨inferInstance, hcf, by decide, hedge, hcut, ?_⟩; omega

/-- Sharpness witness showing triangle-freeness (`G.CliqueFree 3`) cannot be omitted:
`completeGraph (Fin 4)` is subcubic (`∀ v, degree v ≤ 3`), has `6` edges and `maxCutSize = 4`,
violating `4 * #edgeFinset ≤ 5 * maxCutSize` (`24 > 20`). -/
theorem subcubic_cut_sharp_completeGraph_four :
    Nontrivial (Fin 4) ∧ ¬ (completeGraph (Fin 4)).CliqueFree 3 ∧
      (∀ v : Fin 4, (completeGraph (Fin 4)).degree v ≤ 3) ∧
      (completeGraph (Fin 4)).edgeFinset.card = 6 ∧ (completeGraph (Fin 4)).maxCutSize = 4 ∧
      5 * (completeGraph (Fin 4)).maxCutSize < 4 * (completeGraph (Fin 4)).edgeFinset.card := by
  have hedge : (completeGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have hcut : (completeGraph (Fin 4)).maxCutSize = 4 := by
    have hmax : (completeGraph (Fin 4)).IsMaxCut {0, 1} {2, 3} := by
      have h0 := isMaxCut_witness_pos; convert h0 using 2
    have heq := ((completeGraph (Fin 4)).isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hmax).2
    have hval : (completeGraph (Fin 4)).cutEdgeCount {0, 1} {2, 3} = 4 := by decide
    rw [← heq, hval]
  refine ⟨inferInstance, fun h ↦ h {0, 1, 2} (by decide), by decide, hedge, hcut, ?_⟩; omega

end Witnesses

end SimpleGraph
