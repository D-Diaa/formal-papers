module

public import PaperLib.Combinatorics.SimpleGraph.CriticalCliqueHomogeneity
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Trivially Perfect Graphs, Wolk's Theorem, and Maximal-Clique Nested Reconstruction

This module develops trivially perfect graphs (`PaperLib.SimpleGraph.IsTriviallyPerfect`,
`{P₄, C₄}`-free graphs) on `SimpleGraph` under standard Lean axioms:

1. **Definition and closure properties**: 4-vertex universal characterization, decidability,
   closure under `⊥`, `⊤`, induced embeddings, induced subgraphs, isomorphisms, disjoint sums,
   complete-clique joins, chordality, Berge perfection, closed-twin extension, and clique-module
   substitution, together with specializations of critical-clique homogeneity to
   `IsTriviallyPerfect`.
2. **Wolk's universal-vertex theorem and recursive generation**: Wolk's theorem
   `IsTriviallyPerfect.exists_isUniversal_of_connected` and the Yan–Chen–Chang recursive
   characterization `IsTriviallyPerfectInd` (`isTriviallyPerfect_iff_isTriviallyPerfectInd`).
3. **Maximal-clique nested reconstruction**: nested set families `IsNestedFamily` and
   `isTriviallyPerfect_iff_of_maximalClique`.

## Main definitions

* `PaperLib.SimpleGraph.IsTriviallyPerfect`, `PaperLib.SimpleGraph.IsTriviallyPerfectInd`,
  `PaperLib.SimpleGraph.IsNestedFamily`

## Main results

* `PaperLib.SimpleGraph.IsTriviallyPerfect.isChordal`,
  `PaperLib.SimpleGraph.IsTriviallyPerfect.isPerfect`,
  `PaperLib.SimpleGraph.IsTriviallyPerfect.areClosedTwins_ext`,
  `PaperLib.SimpleGraph.IsTriviallyPerfect.of_isModule_isClique_externalNeighborSet`,
  `PaperLib.SimpleGraph.IsTriviallyPerfect.subst_clique_module`
* `PaperLib.SimpleGraph.exists_min_homogeneous_edgeSet_isTriviallyPerfect`,
  `PaperLib.SimpleGraph.exists_min_homogeneous_completionSet_isTriviallyPerfect`,
  `PaperLib.SimpleGraph.exists_min_homogeneous_deletionSet_isTriviallyPerfect`
* `PaperLib.SimpleGraph.IsTriviallyPerfect.exists_isUniversal_of_connected`,
  `PaperLib.SimpleGraph.isTriviallyPerfect_iff_isTriviallyPerfectInd`,
  `PaperLib.SimpleGraph.isTriviallyPerfect_iff_of_maximalClique`

## References

* E. S. Wolk, *The comparability graph of a tree*, Proc. Amer. Math. Soc. **13** (1962), 789–795,
  `doi:10.1090/S0002-9939-1962-0172273-0`.
* M. C. Golumbic, *Trivially perfect graphs*, Discrete Math. **24** (1978), 105–107,
  `doi:10.1016/0012-365X(78)90178-4`.
* J.-H. Yan, J.-J. Chen, and G. J. Chang, *Quasi-threshold graphs*, Discrete Appl. Math. **69**
  (1996), 247–255, `doi:10.1016/0166-218X(96)00094-7`.
* S. Bessy, C. Paul, and A. Perez, *Polynomial kernels for 3-leaf power graph modification
  problems*, Discrete Appl. Math. **158** (2010), 1732–1744, `doi:10.1016/j.dam.2010.07.002`.
-/

public section

open Function SimpleGraph

universe u

namespace PaperLib.SimpleGraph

/-! ### 1. Trivially perfect graphs: definition, closure, and extensions -/

section TriviallyPerfectDefs
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is *trivially perfect* if it is `{P₄, C₄}`-free. -/
def IsTriviallyPerfect (G : SimpleGraph V) : Prop := G.IsCograph ∧ IsEmpty (cycleGraph 4 ↪g G)

/-- Logical characterization of `IsTriviallyPerfect`. -/
theorem isTriviallyPerfect_iff :
    IsTriviallyPerfect G ↔ G.IsCograph ∧ IsEmpty (cycleGraph 4 ↪g G) := Iff.rfl

/-- Obstruction characterization of `¬ IsTriviallyPerfect G`. -/
theorem not_isTriviallyPerfect_iff :
    ¬ IsTriviallyPerfect G ↔ Nonempty (pathGraph 4 ↪g G) ∨ Nonempty (cycleGraph 4 ↪g G) := by
  rw [isTriviallyPerfect_iff, not_and_or, not_isCograph_iff, not_isEmpty_iff]

private def fin4Embed (H : SimpleGraph (Fin 4)) (f : Fin 4 → V) (hinj : Injective f)
    (hrel : ∀ i j : Fin 4, i ≠ j → (G.Adj (f i) (f j) ↔ H.Adj i j)) : H ↪g G where
  toFun := f; inj' := hinj
  map_rel_iff' {i j} := (eq_or_ne i j).elim (fun h ↦ by subst h; simp) (hrel i j)

private def pathGraphFourEmbed {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : pathGraph 4 ↪g G :=
  let f : Fin 4 → V := fun | 0 => a | 1 => b | 2 => c | 3 => d
  fin4Embed (pathGraph 4) f (fun i j hij ↦ by
    by_contra hne; have h01 := hab.ne; have h12 := hbc.ne; have h23 := hcd.ne
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm])
    (fun i j _ ↦ by
      fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj, hab, hab.symm, hbc, hbc.symm,
        hcd, hcd.symm, hnac, (mt Adj.symm hnac), hnad, (mt Adj.symm hnad),
        hnbd, (mt Adj.symm hnbd)])

private def cycleGraphFourEmbed {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ↪g G :=
  let f : Fin 4 → V := fun | 0 => a | 1 => b | 2 => c | 3 => d
  fin4Embed (cycleGraph 4) f (fun i j hij ↦ by
    by_contra hne; have h01 := hab.ne; have h12 := hbc.ne; have h23 := hcd.ne; have h30 := hda.ne
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm])
    (fun i j _ ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [f, Fin.isValue, Fin.reduceFinMk, cycleGraph_adj, hab, hab.symm, hbc, hbc.symm,
          hcd, hcd.symm, hda, hda.symm, hnac, (mt Adj.symm hnac), hnbd, (mt Adj.symm hnbd),
          G.loopless.irrefl, true_iff, false_iff] <;> decide)

/-- Explicit `4`-vertex universal characterization of `IsTriviallyPerfect`. -/
theorem isTriviallyPerfect_iff_forall_four : IsTriviallyPerfect G ↔
    (∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)) ∧
    (∀ a b c d : V, ¬ (a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ¬ G.Adj a c ∧ ¬ G.Adj b d)) := by
  rw [isTriviallyPerfect_iff, isCograph_iff_forall_four]
  refine and_congr_right fun _ ↦
    ⟨fun hG a b c d ⟨hac, hbd, hab, hbc, hcd, hda, hnac, hnbd⟩ ↦
        hG.false (cycleGraphFourEmbed hab hbc hcd hda hnac hnbd hac hbd),
      fun h ↦ ⟨fun e ↦ h (e 0) (e 1) (e 2) (e 3)
        ⟨e.injective.ne (by decide), e.injective.ne (by decide),
          e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
          e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
          mt e.map_adj_iff.mp (by decide), mt e.map_adj_iff.mp (by decide)⟩⟩⟩

/-- Decidability of `IsTriviallyPerfect`. -/
instance instDecidableIsTriviallyPerfect [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable (IsTriviallyPerfect G) :=
  decidable_of_iff' _ isTriviallyPerfect_iff_forall_four

end TriviallyPerfectDefs

section Closure
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every edgeless graph is trivially perfect. -/
@[simp] theorem isTriviallyPerfect_bot : IsTriviallyPerfect (⊥ : SimpleGraph V) :=
  ⟨isCograph_bot, ⟨fun f ↦ f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1)⟩⟩

/-- Every complete graph is trivially perfect. -/
@[simp] theorem isTriviallyPerfect_top : IsTriviallyPerfect (⊤ : SimpleGraph V) :=
  ⟨isCograph_top, ⟨fun f ↦ absurd
    (f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))))
    (by decide)⟩⟩

/-- Every graph on a subsingleton vertex type is trivially perfect. -/
theorem isTriviallyPerfect_of_subsingleton [Subsingleton V] : IsTriviallyPerfect G :=
  ⟨isCograph_of_subsingleton,
    ⟨fun f ↦ absurd (f.injective (Subsingleton.elim (f 0) (f 1))) (by decide)⟩⟩

/-- Every finite graph on at most `3` vertices is trivially perfect. -/
theorem isTriviallyPerfect_of_ncard_le_three [Finite V] (h : Nat.card V ≤ 3) :
    IsTriviallyPerfect G := by
  refine ⟨isCograph_of_ncard_le_three h, ⟨fun f ↦ ?_⟩⟩
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : 4 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f f.injective
  omega

/-- Induced graph embeddings preserve trivial perfection backwards. -/
theorem Embedding.isTriviallyPerfect (f : G ↪g H) (hH : IsTriviallyPerfect H) :
    IsTriviallyPerfect G := ⟨f.isCograph hH.1, ⟨fun e ↦ hH.2.false (f.comp e)⟩⟩

/-- Every induced subgraph of a trivially perfect graph is trivially perfect. -/
theorem IsTriviallyPerfect.induce (hG : IsTriviallyPerfect G) (S : Set V) :
    IsTriviallyPerfect (G.induce S) :=
      Embedding.isTriviallyPerfect (SimpleGraph.Embedding.induce S) hG

/-- Graph isomorphisms preserve and reflect trivial perfection. -/
theorem Iso.isTriviallyPerfect_iff (e : G ≃g H) :
    IsTriviallyPerfect G ↔ IsTriviallyPerfect H :=
  ⟨Embedding.isTriviallyPerfect e.symm.toEmbedding, Embedding.isTriviallyPerfect e.toEmbedding⟩

private lemma exists_inl_of_reachable_sum {u : V} {z : V ⊕ W}
    (hr : (G ⊕g H).Reachable (.inl u) z) : ∃ v : V, z = .inl v :=
  match z, hr with | .inl v, _ => ⟨v, rfl⟩ | .inr w, hr => (not_reachable_sum_inl_inr u w hr).elim

private lemma exists_inr_of_reachable_sum {w : W} {z : V ⊕ W}
    (hr : (G ⊕g H).Reachable (.inr w) z) : ∃ w' : W, z = .inr w' :=
  match z, hr with
  | .inl v, hr => (not_reachable_sum_inl_inr v w hr.symm).elim | .inr w', _ => ⟨w', rfl⟩

/-- The disjoint sum `G ⊕g H` of two trivially perfect graphs is trivially perfect. -/
theorem IsTriviallyPerfect.sum (hG : IsTriviallyPerfect G) (hH : IsTriviallyPerfect H) :
    IsTriviallyPerfect (G ⊕g H) := by
  refine ⟨hG.1.sum hH.1, ⟨fun e ↦ ?_⟩⟩
  have hpre : (cycleGraph 4).Preconnected := preconnected_cycleGraph
  rcases h0 : e 0 with u₀ | w₀
  · have hleft : ∀ i : Fin 4, ∃ v : V, e i = .inl v := fun i ↦
      exists_inl_of_reachable_sum (h0 ▸ (hpre 0 i).map e.toHom)
    choose g hg using hleft
    refine hG.2.false ⟨⟨g, fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ ?_⟩
    change G.Adj (g i) (g j) ↔ _
    rw [← sum_adj_inl (G := G) (H := H), ← hg i, ← hg j, e.map_adj_iff]
  · have hright : ∀ i : Fin 4, ∃ w : W, e i = .inr w := fun i ↦
      exists_inr_of_reachable_sum (h0 ▸ (hpre 0 i).map e.toHom)
    choose g hg using hright
    refine hH.2.false ⟨⟨g, fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ ?_⟩
    change H.Adj (g i) (g j) ↔ _
    rw [← sum_adj_inr (G := G) (H := H), ← hg i, ← hg j, e.map_adj_iff]

/-- A disjoint sum is trivially perfect iff both summands are trivially perfect. -/
@[simp] theorem isTriviallyPerfect_sum_iff :
    IsTriviallyPerfect (G ⊕g H) ↔ IsTriviallyPerfect G ∧ IsTriviallyPerfect H :=
  ⟨fun h ↦ ⟨Embedding.isTriviallyPerfect SimpleGraph.Embedding.sumInl h,
      Embedding.isTriviallyPerfect SimpleGraph.Embedding.sumInr h⟩,
    fun ⟨hG, hH⟩ ↦ hG.sum hH⟩

/-- Joining a trivially perfect graph on the left with `⊤` preserves trivial perfection. -/
theorem IsTriviallyPerfect.join_top_left (hG : IsTriviallyPerfect G) :
    IsTriviallyPerfect (G.join (⊤ : SimpleGraph W)) := by
  refine ⟨hG.1.join isCograph_top, ⟨fun e ↦ ?_⟩⟩
  have hno_inr : ∀ i : Fin 4, ∃ v : V, e i = .inl v := fun i ↦ by
    rcases h : e i with v | w; · exact ⟨v, rfl⟩
    obtain ⟨j, hjne, hjnadj⟩ : ∃ j : Fin 4, j ≠ i ∧ ¬ (cycleGraph 4).Adj i j := by
      fin_cases i; exacts [⟨2, by decide, by decide⟩, ⟨3, by decide, by decide⟩,
        ⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩]
    have huniv : (G.join (⊤ : SimpleGraph W)).IsUniversal (.inr w) := fun x hne ↦ by
      rcases x with u | w'
      · simp
      · simp [Sum.inr.inj_iff.ne.mp hne]
    exact (hjnadj (e.map_adj_iff.mp (h ▸ huniv (h ▸ e.injective.ne hjne.symm)))).elim
  choose g hg using hno_inr
  refine hG.2.false ⟨⟨g, fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ ?_⟩
  change G.Adj (g i) (g j) ↔ _
  rw [← join_adj_inl (G := G) (H := (⊤ : SimpleGraph W)), ← hg i, ← hg j, e.map_adj_iff]

/-- Joining `⊤` on the left with a trivially perfect graph preserves trivial perfection. -/
theorem IsTriviallyPerfect.join_top_right (hH : IsTriviallyPerfect H) :
    IsTriviallyPerfect ((⊤ : SimpleGraph V).join H) :=
  (Iso.isTriviallyPerfect_iff (SimpleGraph.Iso.joinComm (G := H) (H := (⊤ : SimpleGraph V)))).mp
    hH.join_top_left

/-- `G.join ⊤` is trivially perfect iff `G` is trivially perfect. -/
@[simp] theorem isTriviallyPerfect_join_top_left_iff :
    IsTriviallyPerfect (G.join (⊤ : SimpleGraph W)) ↔ IsTriviallyPerfect G :=
  ⟨Embedding.isTriviallyPerfect SimpleGraph.Embedding.joinInl, IsTriviallyPerfect.join_top_left⟩

/-- `⊤.join H` is trivially perfect iff `H` is trivially perfect. -/
@[simp] theorem isTriviallyPerfect_join_top_right_iff :
    IsTriviallyPerfect ((⊤ : SimpleGraph V).join H) ↔ IsTriviallyPerfect H :=
  ⟨Embedding.isTriviallyPerfect SimpleGraph.Embedding.joinInr, IsTriviallyPerfect.join_top_right⟩

private lemma cycleGraph_adj_mk_lt {m a b : ℕ} (hm : 5 ≤ m) (ha : a < 4) (hb : b < 4) :
    (cycleGraph m).Adj ⟨a, by omega⟩ ⟨b, by omega⟩ ↔ a + 1 = b ∨ b + 1 = a := by
  have : NeZero m := ⟨by omega⟩; rw [cycleGraph_adj']
  have sv {x y : ℕ} (hx : x < 4) (hy : y < 4) :
      ((⟨x, by omega⟩ : Fin m) - ⟨y, by omega⟩).val = 1 ↔ y + 1 = x := by
    by_cases hle : y ≤ x
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)]; dsimp; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_of_not_le hle))]; dsimp; omega
  rw [sv ha hb, sv hb ha, or_comm]

private def pathGraphFourEmbeddingCycleGraph {m : ℕ} (hm : 5 ≤ m) :
    pathGraph 4 ↪g cycleGraph m where
  toFun i := ⟨i.val, by omega⟩; inj' _ _ hij := Fin.ext (Fin.mk.inj hij)
  map_rel_iff' {i j} := by
    change (cycleGraph m).Adj ⟨i.val, _⟩ ⟨j.val, _⟩ ↔ _
    rw [cycleGraph_adj_mk_lt hm i.isLt j.isLt, pathGraph_adj]

/-- Every trivially perfect graph is chordal. -/
theorem IsTriviallyPerfect.isChordal (hG : IsTriviallyPerfect G) : G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]; intro m hm
  by_cases hm4 : m = 4; · subst hm4; exact hG.2
  exact ⟨fun f ↦ hG.1.false (f.comp (pathGraphFourEmbeddingCycleGraph (by omega)))⟩

/-- Every trivially perfect graph is Berge-perfect. -/
theorem IsTriviallyPerfect.isPerfect (hG : IsTriviallyPerfect G) : G.IsPerfect :=
  hG.isChordal.isPerfect

private lemma isEmpty_of_areClosedTwins {H : SimpleGraph (Fin 4)}
    (hH : ∀ i j : Fin 4, i ≠ j → H.Adj i j →
      ¬ ∀ k : Fin 4, k ≠ i → k ≠ j → (H.Adj i k ↔ H.Adj j k))
    {u v : V} (huv : AreClosedTwins G u v) (hne : u ≠ v)
    (hdel : IsEmpty (H ↪g G.induce ({v}ᶜ : Set V))) : IsEmpty (H ↪g G) := by
  refine ⟨fun e ↦ ?_⟩
  have hmiss : (∀ i, e i ≠ v) ∨ (∀ i, e i ≠ u) := by
    by_contra! hboth; obtain ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩ := hboth
    refine hH i j (fun heq ↦ hne (heq ▸ hj).symm)
      (e.map_adj_iff.mp (hj ▸ huv.symm.adj_of_ne hne.symm)) fun k hki hkj ↦ ?_
    rw [← e.map_adj_iff, ← e.map_adj_iff, hj]
    exact huv.symm.adj_iff (e.injective.ne hki) (hj ▸ e.injective.ne hkj)
  rcases hmiss with hv_miss | hu_miss
  · exact hdel.false ⟨⟨fun i ↦ ⟨e i, hv_miss i⟩, fun _ _ h ↦ e.injective (congrArg Subtype.val h)⟩,
      fun {i j} ↦ e.map_adj_iff⟩
  · classical
    let r : V → ({v}ᶜ : Set V) := fun x ↦
      if hx : x = v then ⟨u, fun h ↦ hne (Set.mem_singleton_iff.mp h)⟩ else ⟨x, hx⟩
    refine hdel.false ⟨⟨fun i ↦ r (e i), fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      by_cases hi : e i = v <;> by_cases hj : e j = v <;> simp only [r, hi, hj, ↓reduceDIte] at hv
      exacts [e.injective (hi.trans hj.symm), (hu_miss j hv.symm).elim, (hu_miss i hv).elim,
        e.injective hv]⟩, fun {i j} ↦ by
      change G.Adj (r (e i)).1 (r (e j)).1 ↔ H.Adj i j; dsimp only [r]
      by_cases hi : e i = v <;> by_cases hj : e j = v
      · have hij : i = j := e.injective (hi.trans hj.symm); subst hij; simp [hi]
      · simp only [hi, hj, ↓reduceDIte]; rw [← e.map_adj_iff, hi]; exact huv.adj_iff (hu_miss j) hj
      · simp only [hi, hj, ↓reduceDIte]; rw [← e.map_adj_iff, hj, G.adj_comm (e i) u,
          G.adj_comm (e i) v]; exact huv.adj_iff (hu_miss i) hi
      · simp only [hi, hj, ↓reduceDIte, e.map_adj_iff]⟩

/-- Adding a closed twin preserves `IsTriviallyPerfect`. -/
theorem IsTriviallyPerfect.areClosedTwins_ext {u v : V} (huv : AreClosedTwins G u v)
    (hne : u ≠ v) (hdel : IsTriviallyPerfect (G.induce ({v}ᶜ : Set V))) : IsTriviallyPerfect G :=
  ⟨isEmpty_of_areClosedTwins (H := pathGraph 4) (by decide) huv hne hdel.1,
   isEmpty_of_areClosedTwins (H := cycleGraph 4) (by decide) huv hne hdel.2⟩

private lemma isEmpty_of_isModule_isClique_ext {H : SimpleGraph (Fin 4)}
    (hdeg : ∀ j : Fin 4, (∃ i, i ≠ j ∧ H.Adj j i) ∧ (∃ i, i ≠ j ∧ ¬ H.Adj j i))
    (hmod2 : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
      (∀ j : Fin 4, j ≠ i₁ → j ≠ i₂ → (H.Adj j i₁ ↔ H.Adj j i₂)) →
      ∃ j₁ j₂ : Fin 4, j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧ j₁ ≠ j₂ ∧
        H.Adj j₁ i₁ ∧ H.Adj j₂ i₁ ∧ ¬ H.Adj j₁ j₂)
    {M : Set V} (hM : G.IsModule M) {u₀ : V} (hu₀ : u₀ ∈ M)
    (hM_tp : IsEmpty (H ↪g G.induce M)) (hQ_tp : IsEmpty (H ↪g G.induce (Mᶜ ∪ {u₀})))
    (hNcl : G.IsClique {x | x ∉ M ∧ G.Adj x u₀}) : IsEmpty (H ↪g G) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let A : Finset (Fin 4) := Finset.univ.filter fun i ↦ e i ∈ M
  have hle4 : A.card ≤ 4 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 4)
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    exact hQ_tp.false ⟨⟨fun i ↦ ⟨e i, Or.inl fun hm ↦
        Finset.notMem_empty i (hA0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩,
      fun _ _ h ↦ e.injective (congrArg Subtype.val h)⟩, fun {i j} ↦ e.map_adj_iff⟩
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ A := hi₀ ▸ Finset.mem_singleton_self i₀
    have hi₀M : e i₀ ∈ M := (Finset.mem_filter.mp hi₀_mem).2
    have hnotM : ∀ i, i ≠ i₀ → e i ∉ M := fun i hne hm ↦
      hne (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
    let f : Fin 4 → ↥(Mᶜ ∪ {u₀}) := fun i ↦
      if hi : i = i₀ then ⟨u₀, Or.inr rfl⟩ else ⟨e i, Or.inl (hnotM i hi)⟩
    refine hQ_tp.false ⟨⟨f, fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      dsimp only [f] at hv
      split_ifs at hv with hi hj hj <;> dsimp only at hv
      · exact hi.trans hj.symm
      · exact (hnotM j hj (hv ▸ hu₀)).elim
      · exact (hnotM i hi (hv.symm ▸ hu₀)).elim
      · exact e.injective hv⟩, fun {i j} ↦ by
      change G.Adj (f i).1 (f j).1 ↔ H.Adj i j; dsimp only [f]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi hj; simp
      · subst hi; simp only [↓reduceDIte, hj]; rw [← e.map_adj_iff, G.adj_comm u₀, G.adj_comm (e i)]
        exact hM.adj_iff (hnotM j hj) hu₀ hi₀M
      · subst hj; simp only [hi, ↓reduceDIte]; rw [← e.map_adj_iff]
        exact hM.adj_iff (hnotM i hi) hu₀ hi₀M
      · simp only [hi, hj, ↓reduceDIte, e.map_adj_iff]⟩
  · obtain ⟨i₁, i₂, hi₁₂, hAeq⟩ := Finset.card_eq_two.mp h2
    have hi₁ : i₁ ∈ A := hAeq ▸ Finset.mem_insert_self _ _
    have hi₂ : i₂ ∈ A := hAeq ▸ by simp
    have hi₁M : e i₁ ∈ M := (Finset.mem_filter.mp hi₁).2
    have hi₂M : e i₂ ∈ M := (Finset.mem_filter.mp hi₂).2
    have hnotM : ∀ j, j ≠ i₁ → j ≠ i₂ → e j ∉ M := fun j hj₁ hj₂ hm ↦ by
      have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hjA; exact hjA.elim hj₁ hj₂
    obtain ⟨j₁, j₂, hj₁₁, hj₁₂, hj₂₁, hj₂₂, hj₁₂', h1, h2', hnadj⟩ :=
      hmod2 i₁ i₂ hi₁₂ fun j hj₁ hj₂ ↦ by
        rw [← e.map_adj_iff, ← e.map_adj_iff]; exact hM.adj_iff (hnotM j hj₁ hj₂) hi₁M hi₂M
    exact hnadj (e.map_adj_iff.mp (hNcl
      ⟨hnotM j₁ hj₁₁ hj₁₂, (hM.adj_iff (hnotM j₁ hj₁₁ hj₁₂) hi₁M hu₀).mp (e.map_adj_iff.mpr h1)⟩
      ⟨hnotM j₂ hj₂₁ hj₂₂, (hM.adj_iff (hnotM j₂ hj₂₁ hj₂₂) hi₁M hu₀).mp (e.map_adj_iff.mpr h2')⟩
      (e.injective.ne hj₁₂')))
  · have hAc : Aᶜ.card = 1 := by
      have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hAc
    have hjAc : j ∈ Aᶜ := hj ▸ Finset.mem_singleton_self j
    have hjM : e j ∉ M := fun hm ↦
      (Finset.mem_compl.mp hjAc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hiM : ∀ i, i ≠ j → e i ∈ M := fun i hne ↦ by
      by_contra hm; exact hne (Finset.mem_singleton.mp (hj ▸ Finset.mem_compl.mpr fun ha ↦
        hm (Finset.mem_filter.mp ha).2))
    rcases (isModule_iff_forall_or_forall_not.mp hM) hjM with hall | hnone
    · obtain ⟨i, hne, hnadj⟩ := (hdeg j).2; exact hnadj (e.map_adj_iff.mp (hall (e i) (hiM i hne)))
    · obtain ⟨i, hne, hadj⟩ := (hdeg j).1; exact hnone (e i) (hiM i hne) (e.map_adj_iff.mpr hadj)
  · have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simp [h4])
    have hmem : ∀ i, e i ∈ M := fun i ↦ by
      have hiA : i ∈ A := hAu ▸ Finset.mem_univ i; exact (Finset.mem_filter.mp hiA).2
    exact hM_tp.false ⟨⟨fun i ↦ ⟨e i, hmem i⟩, fun _ _ h ↦ e.injective (congrArg Subtype.val h)⟩,
      fun {i j} ↦ e.map_adj_iff⟩

private lemma pathGraph4_mod2 (i₁ i₂ : Fin 4) (hi : i₁ ≠ i₂)
    (h : ∀ j : Fin 4, j ≠ i₁ → j ≠ i₂ → ((pathGraph 4).Adj j i₁ ↔ (pathGraph 4).Adj j i₂)) :
    ∃ j₁ j₂ : Fin 4, j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      (pathGraph 4).Adj j₁ i₁ ∧ (pathGraph 4).Adj j₂ i₁ ∧ ¬ (pathGraph 4).Adj j₁ j₂ := by
  fin_cases i₁ <;> fin_cases i₂
  all_goals first
    | exact (hi rfl).elim | exact absurd (h 0 (by decide) (by decide)) (by decide)
    | exact absurd (h 1 (by decide) (by decide)) (by decide)
    | exact absurd (h 2 (by decide) (by decide)) (by decide)
    | exact absurd (h 3 (by decide) (by decide)) (by decide)

private lemma cycleGraph4_mod2 (i₁ i₂ : Fin 4) (hi : i₁ ≠ i₂)
    (h : ∀ j : Fin 4, j ≠ i₁ → j ≠ i₂ → ((cycleGraph 4).Adj j i₁ ↔ (cycleGraph 4).Adj j i₂)) :
    ∃ j₁ j₂ : Fin 4, j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      (cycleGraph 4).Adj j₁ i₁ ∧ (cycleGraph 4).Adj j₂ i₁ ∧ ¬ (cycleGraph 4).Adj j₁ j₂ := by
  fin_cases i₁ <;> fin_cases i₂
  all_goals first
    | exact (hi rfl).elim | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩
    | exact absurd (h 0 (by decide) (by decide)) (by decide)
    | exact absurd (h 1 (by decide) (by decide)) (by decide)
    | exact absurd (h 2 (by decide) (by decide)) (by decide)

/-- Substituting a trivially perfect graph into a module `M` whose external neighborhood is a
clique preserves trivial perfection. -/
theorem IsTriviallyPerfect.of_isModule_isClique_externalNeighborSet {M : Set V} (hM : G.IsModule M)
    {u₀ : V} (hu₀ : u₀ ∈ M) (hM_tp : IsTriviallyPerfect (G.induce M))
    (hQ_tp : IsTriviallyPerfect (G.induce (Mᶜ ∪ {u₀})))
    (hNcl : G.IsClique {x | x ∉ M ∧ G.Adj x u₀}) : IsTriviallyPerfect G :=
  ⟨isEmpty_of_isModule_isClique_ext (H := pathGraph 4) (by decide) pathGraph4_mod2 hM hu₀
      hM_tp.1 hQ_tp.1 hNcl,
   isEmpty_of_isModule_isClique_ext (H := cycleGraph 4) (by decide) cycleGraph4_mod2 hM hu₀
      hM_tp.2 hQ_tp.2 hNcl⟩

/-- Replacing a simplicial vertex `i₀` of a trivially perfect graph `Q` by a trivially perfect
graph `H i₀` (with all other fibers subsingletons) yields a trivially perfect graph. -/
theorem IsTriviallyPerfect.subst_clique_module {I : Type*} {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i : I, SimpleGraph (W i)} {i₀ : I} (hQ : IsTriviallyPerfect Q)
    (hsim : Q.IsSimplicial i₀) (hHi₀ : IsTriviallyPerfect (H i₀))
    (hsub : ∀ i, i ≠ i₀ → Subsingleton (W i)) : IsTriviallyPerfect (Q.subst H) := by
  by_cases hne : Nonempty (W i₀)
  · obtain ⟨w₀⟩ := hne
    let M : Set (Σ i : I, W i) := Set.range (Sigma.mk i₀); let u₀ : Σ i : I, W i := ⟨i₀, w₀⟩
    have huniq : ∀ x y : ↥(Mᶜ ∪ {u₀}), x.1.1 = y.1.1 → x.1 = y.1 := by
      rintro ⟨⟨i, w⟩, hx⟩ ⟨⟨j, w'⟩, hy⟩ hij; dsimp only at hij; subst hij
      by_cases hi : i = i₀
      · subst hi; exact (hx.elim (fun h ↦ (h ⟨w, rfl⟩).elim) id).trans
          (hy.elim (fun h ↦ (h ⟨w', rfl⟩).elim) id).symm
      · exact Sigma.ext rfl (heq_of_eq ((hsub i hi).elim w w'))
    have hQ_emb : (Q.subst H).induce (Mᶜ ∪ {u₀}) ↪g Q :=
      { toFun := fun x ↦ x.1.1, inj' := fun x y hij ↦ Subtype.ext (huniq x y hij)
        map_rel_iff' := fun {x y} ↦ (eq_or_ne x.1.1 y.1.1).elim
          (fun hij ↦ by have hxy : x = y := Subtype.ext (huniq x y hij); subst hxy; simp)
          (fun hij ↦ (subst_adj_mk_of_ne hij).symm) }
    have hNcl : (Q.subst H).IsClique {x | x ∉ M ∧ (Q.subst H).Adj x u₀} := by
      rintro ⟨i, w⟩ ⟨hiM, hiadj⟩ ⟨j, w'⟩ ⟨hjM, hjadj⟩ hne_xy
      have hii₀ : i ≠ i₀ := fun h ↦ hiM ⟨h ▸ w, by subst h; rfl⟩
      have hji₀ : j ≠ i₀ := fun h ↦ hjM ⟨h ▸ w', by subst h; rfl⟩
      have hij : i ≠ j := fun h ↦ by
        subst h; exact hne_xy (Sigma.ext rfl (heq_of_eq ((hsub i hii₀).elim w w')))
      rw [subst_adj_mk_of_ne hij]
      exact hsim ((subst_adj_mk_of_ne hii₀).mp hiadj).symm
        ((subst_adj_mk_of_ne hji₀).mp hjadj).symm hij
    have hiso := (SimpleGraph.Embedding.substFiber Q H i₀).isoInduceRange.symm
    exact IsTriviallyPerfect.of_isModule_isClique_externalNeighborSet
      (isModule_subst_fiber Q H i₀) ⟨w₀, rfl⟩ ((Iso.isTriviallyPerfect_iff hiso).mpr hHi₀)
      (Embedding.isTriviallyPerfect hQ_emb hQ) hNcl
  · have hsub_all : ∀ i, Subsingleton (W i) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; exact ⟨fun w ↦ (hne ⟨w⟩).elim⟩
      · exact hsub i hi
    let hQ_emb : Q.subst H ↪g Q :=
      { toFun := Sigma.fst
        inj' := fun ⟨i, w⟩ ⟨j, w'⟩ hij ↦ by
          dsimp only at hij; subst hij; exact Sigma.ext rfl (heq_of_eq ((hsub_all i).elim w w'))
        map_rel_iff' := fun {x y} ↦ (eq_or_ne x.1 y.1).elim
          (fun hij ↦ by obtain ⟨i, w⟩ := x; obtain ⟨j, w'⟩ := y; dsimp only at hij; subst hij
                        have heq : w = w' := (hsub_all i).elim w w'; subst heq; simp)
          (fun hij ↦ (subst_adj_mk_of_ne hij).symm) }
    exact Embedding.isTriviallyPerfect hQ_emb hQ

/-- Specialization of `exists_min_homogeneous_edgeSet` to `IsTriviallyPerfect`. -/
theorem exists_min_homogeneous_edgeSet_isTriviallyPerfect {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) (hex : ∃ F : Finset (Sym2 V),
      IsEdgeSet F ∧ F.card ≤ k ∧ IsTriviallyPerfect (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), IsEdgeSet F ∧ F.card ≤ k ∧ IsTriviallyPerfect (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), IsEdgeSet F' → IsTriviallyPerfect (symmDiffEdges G F') →
        F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) :=
  exists_min_homogeneous_edgeSet G k (fun H ↦ IsTriviallyPerfect H)
    (fun e h ↦ (Iso.isTriviallyPerfect_iff e).mp h) (fun S h ↦ h.induce S)
    (fun huv hne h ↦ h.areClosedTwins_ext huv hne) hex

/-- Specialization of `exists_min_homogeneous_completionSet` to `IsTriviallyPerfect`. -/
theorem exists_min_homogeneous_completionSet_isTriviallyPerfect {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) (hex : ∃ F : Finset (Sym2 V),
      IsCompletionSet G F ∧ F.card ≤ k ∧ IsTriviallyPerfect (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), IsCompletionSet G F ∧ F.card ≤ k ∧
      IsTriviallyPerfect (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), IsCompletionSet G F' → IsTriviallyPerfect (symmDiffEdges G F') →
        F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) :=
  exists_min_homogeneous_completionSet G k (fun H ↦ IsTriviallyPerfect H)
    (fun e h ↦ (Iso.isTriviallyPerfect_iff e).mp h) (fun S h ↦ h.induce S)
    (fun huv hne h ↦ h.areClosedTwins_ext huv hne) hex

/-- Specialization of `exists_min_homogeneous_deletionSet` to `IsTriviallyPerfect`. -/
theorem exists_min_homogeneous_deletionSet_isTriviallyPerfect {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) (hex : ∃ F : Finset (Sym2 V),
      IsDeletionSet G F ∧ F.card ≤ k ∧ IsTriviallyPerfect (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), IsDeletionSet G F ∧ F.card ≤ k ∧
      IsTriviallyPerfect (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), IsDeletionSet G F' → IsTriviallyPerfect (symmDiffEdges G F') →
        F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) :=
  exists_min_homogeneous_deletionSet G k (fun H ↦ IsTriviallyPerfect H)
    (fun e h ↦ (Iso.isTriviallyPerfect_iff e).mp h) (fun S h ↦ h.induce S)
    (fun huv hne h ↦ h.areClosedTwins_ext huv hne) hex

end Closure

/-! ### 2. Wolk's universal vertex theorem and recursive characterization ([YCC96]) -/

section WolkAndInductive

/-- **Wolk's Universal Vertex Theorem**: every nonempty finite connected trivially perfect graph
possesses a universal vertex. -/
theorem IsTriviallyPerfect.exists_isUniversal_of_connected {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsTriviallyPerfect G) (hconn : G.Connected) :
    ∃ v : V, G.IsUniversal v := by
  by_cases hsub : Subsingleton V; · exact ⟨Classical.arbitrary V, IsUniversal.of_subsingleton⟩
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
  have hnprecC : ¬ Gᶜ.Preconnected := fun h ↦
    ((hG.1.not_connected_or_not_connected_compl).resolve_left (not_not.mpr hconn)) ⟨h⟩
  simp only [Preconnected, not_forall] at hnprecC; obtain ⟨a₀, b₀, hnr⟩ := hnprecC
  let A : Set V := {w | Gᶜ.Reachable a₀ w}
  have hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v := fun u v hu hv ↦ by
    by_contra hnadj; exact hv (hu.trans (Adj.reachable ⟨fun h ↦ hv (h ▸ hu), hnadj⟩))
  by_cases hA : G.IsClique A
  · exact ⟨a₀, fun w hne ↦ by
      by_cases hw : w ∈ A; exacts [hA Reachable.rfl hw hne, hall Reachable.rfl hw]⟩
  · by_cases hAc : G.IsClique Aᶜ
    · exact ⟨b₀, fun w hne ↦ by
        by_cases hw : w ∈ A; exacts [(hall hw hnr).symm, hAc hnr hw hne]⟩
    · simp only [isClique_iff, Set.Pairwise, not_forall] at hA hAc
      obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂, hna⟩ := hA; obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂, hnb⟩ := hAc
      exact (hG.2.false (cycleGraphFourEmbed (hall ha₁ hb₁) (hall ha₂ hb₁).symm
        (hall ha₂ hb₂) (hall ha₁ hb₂).symm hna hnb ha₁₂ hb₁₂)).elim

/-- Universe-polymorphic recursive characterization of finite trivially perfect graphs
(Yan–Chen–Chang 1996). -/
inductive IsTriviallyPerfectInd : ∀ {V : Type u}, SimpleGraph V → Prop
  /-- Every graph on a subsingleton vertex type belongs to `IsTriviallyPerfectInd`. -/
  | of_subsingleton {V : Type u} [Subsingleton V] (G : SimpleGraph V) : IsTriviallyPerfectInd G
  /-- Disjoint sums preserve `IsTriviallyPerfectInd`. -/
  | sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsTriviallyPerfectInd G → IsTriviallyPerfectInd H → IsTriviallyPerfectInd (G ⊕g H)
  /-- Adding a universal vertex preserves `IsTriviallyPerfectInd`. -/
  | join_top {V : Type u} {G : SimpleGraph V} :
      IsTriviallyPerfectInd G → IsTriviallyPerfectInd (G.join (⊤ : SimpleGraph Unit))
  /-- Graph isomorphisms preserve `IsTriviallyPerfectInd`. -/
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsTriviallyPerfectInd G → IsTriviallyPerfectInd H

/-- Graph isomorphisms preserve and reflect `IsTriviallyPerfectInd`. -/
theorem Iso.isTriviallyPerfectInd_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsTriviallyPerfectInd G ↔ IsTriviallyPerfectInd H := ⟨.of_iso e, .of_iso e.symm⟩

/-- Every recursively generated `IsTriviallyPerfectInd` graph is trivially perfect. -/
theorem IsTriviallyPerfectInd.isTriviallyPerfect {V : Type u} {G : SimpleGraph V}
    (h : IsTriviallyPerfectInd G) : IsTriviallyPerfect G := by
  induction h with
  | of_subsingleton _ => exact isTriviallyPerfect_of_subsingleton
  | sum _ _ ihG ihH => exact ihG.sum ihH
  | join_top _ ihG => exact ihG.join_top_left
  | of_iso e _ ih => exact (Iso.isTriviallyPerfect_iff e).mp ih

private noncomputable def isoJoinUnitOfIsUniversal {V : Type u} (G : SimpleGraph V) (v : V)
    (hv : G.IsUniversal v) : (G.induce ({v}ᶜ : Set V)).join (⊤ : SimpleGraph Unit) ≃g G where
  toFun | .inl x => x.1 | .inr () => v
  invFun x := by classical exact if hx : x = v then .inr () else .inl ⟨x, hx⟩
  left_inv x := by
    classical
    rcases x with ⟨x, hx⟩ | ⟨⟩
    · have hxv : x ≠ v := hx; simp [hxv]
    · simp
  right_inv x := by classical by_cases hx : x = v <;> simp [hx]
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩ | ⟨⟩ <;> rcases y with ⟨y, hy⟩ | ⟨⟩
    · simp
    · have hxv : x ≠ v := hx; change G.Adj x v ↔ _; simp [(hv hxv.symm).symm]
    · have hyv : y ≠ v := hy; change G.Adj v y ↔ _; simp [hv hyv.symm]
    · simp

private lemma isTriviallyPerfectInd_of_isTriviallyPerfect_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → IsTriviallyPerfect H → IsTriviallyPerfectInd H := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hcard hH
    classical
    by_cases hsub : Subsingleton W; · exact .of_subsingleton H
    have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hconn : H.Connected
    · obtain ⟨v, hv⟩ := hH.exists_isUniversal_of_connected hconn
      have hlt : Fintype.card ({v}ᶜ : Set W) < n := by
        subst hcard; exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
          (b := v) fun ⟨x, heq⟩ ↦ x.2 heq
      exact .of_iso (isoJoinUnitOfIsUniversal H v hv)
        (.join_top (ih _ hlt (H.induce {v}ᶜ) rfl (hH.induce {v}ᶜ)))
    · have hnprec : ¬ H.Preconnected := fun h ↦ hconn ⟨h⟩
      simp only [Preconnected, not_forall] at hnprec; obtain ⟨u₀, v₀, hnr⟩ := hnprec
      let A : Set W := {w | H.Reachable u₀ w}
      have hltA : Fintype.card A < n := by
        subst hcard; exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
          (b := v₀) fun ⟨x, heq⟩ ↦ hnr (heq ▸ x.2)
      have hltAc : Fintype.card ↥Aᶜ < n := by
        subst hcard; exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
          (b := u₀) fun ⟨x, heq⟩ ↦ x.2 (heq ▸ Reachable.rfl)
      exact .of_iso (induceComplSumIso H A fun _ _ hx hy hadj ↦ hy (hx.trans hadj.reachable))
        (.sum (ih _ hltA (H.induce A) rfl (hH.induce A))
          (ih _ hltAc (H.induce Aᶜ) rfl (hH.induce Aᶜ)))

/-- Every finite trivially perfect graph satisfies `IsTriviallyPerfectInd`. -/
theorem IsTriviallyPerfect.isTriviallyPerfectInd {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsTriviallyPerfect G) : IsTriviallyPerfectInd G := by
  let _ : Fintype V := Fintype.ofFinite V
  exact isTriviallyPerfectInd_of_isTriviallyPerfect_aux (Fintype.card V) G rfl hG

/-- Equivalence of `IsTriviallyPerfect` and `IsTriviallyPerfectInd` on finite graphs. -/
theorem isTriviallyPerfect_iff_isTriviallyPerfectInd {V : Type u} [Finite V] {G : SimpleGraph V} :
    IsTriviallyPerfect G ↔ IsTriviallyPerfectInd G :=
  ⟨IsTriviallyPerfect.isTriviallyPerfectInd, IsTriviallyPerfectInd.isTriviallyPerfect⟩

end WolkAndInductive

/-! ### 3. Maximal-clique nested reconstruction -/

section NestedReconstruction
variable {V : Type*} {G : SimpleGraph V}

/-- A family `ℱ : Set (Set α)` is *nested* if `A ⊆ B ∨ B ⊆ A` holds for all `A, B ∈ ℱ`. -/
def IsNestedFamily {α : Type*} (ℱ : Set (Set α)) : Prop := ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B ∨ B ⊆ A

/-- Logical characterization of `IsNestedFamily`. -/
theorem isNestedFamily_iff {α : Type*} {ℱ : Set (Set α)} :
    IsNestedFamily ℱ ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B ∨ B ⊆ A := Iff.rfl

/-- `IsNestedFamily ℱ` is equivalent to `IsChain (· ⊆ ·) ℱ`. -/
theorem isNestedFamily_iff_isChain {α : Type*} {ℱ : Set (Set α)} :
    IsNestedFamily ℱ ↔ IsChain (· ⊆ ·) ℱ := by
  simp only [isNestedFamily_iff, IsChain, Set.Pairwise]
  exact ⟨fun h A hA B hB _ ↦ h A hA B hB,
    fun h A hA B hB ↦ (eq_or_ne A B).elim (fun heq ↦ Or.inl heq.subset) (h hA hB)⟩

private lemma tp_recons_forward_iii {S : Set V} (hG : IsTriviallyPerfect G)
    (hScl : G.IsClique S) (hSmax : ∀ T : Set V, S ⊆ T → G.IsClique T → T = S)
    (K : (G.induce Sᶜ).ConnectedComponent) :
    ∀ x ∈ K.supp, ∀ s ∈ S, (∃ y ∈ K.supp, G.Adj s y.1) → G.Adj s x.1 := by
  intro x hx s hs ⟨y₀, hy₀, hsy₀⟩
  have hwalk : ∀ {a b : ↥Sᶜ}, (G.induce Sᶜ).Walk a b → G.Adj s a.1 → G.Adj s b.1 := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a m b ham p ih =>
      intro hsa; refine ih ?_; by_contra hnsm
      have hex_w : ∃ w ∈ S, ¬ G.Adj a.1 w := by
        by_contra! hall
        have hmem : a.1 ∈ insert a.1 S := Set.mem_insert _ _
        rw [hSmax _ (Set.subset_insert _ _) (isClique_insert.mpr ⟨hScl, fun w hw _ ↦ hall w hw⟩)]
          at hmem; exact a.2 hmem
      obtain ⟨w, hwS, hnaw⟩ := hex_w
      have hws : G.Adj w s := hScl hwS hs (fun h ↦ hnaw (h ▸ hsa.symm))
      have ham' : G.Adj a.1 m.1 := ham; have hwa : ¬ G.Adj w a.1 := fun h ↦ hnaw h.symm
      by_cases hwm : G.Adj w m.1
      · exact hG.2.false (cycleGraphFourEmbed hws hsa ham' hwm.symm hwa hnsm
          (fun h ↦ a.2 (h ▸ hwS)) (fun h ↦ m.2 (h ▸ hs)))
      · exact hG.1.false (pathGraphFourEmbed hws hsa ham' hwa hwm hnsm
          (fun h ↦ a.2 (h ▸ hwS)) (fun h ↦ m.2 (h ▸ hwS)) (fun h ↦ m.2 (h ▸ hs)))
  obtain ⟨p⟩ := ConnectedComponent.exact (hy₀.trans hx.symm); exact hwalk p hsy₀

private lemma exists_fourth_ne_fin4 (a b c : Fin 4) : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have hlt : ({a, b, c} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    have : ({a, b, c} : Finset (Fin 4)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd; exact ⟨d, hd.1, hd.2.1, hd.2.2⟩

private lemma tp_recons_reverse_aux {H : SimpleGraph (Fin 4)}
    (hnoK3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ¬ (H.Adj a b ∧ H.Adj a c ∧ H.Adj b c))
    (hnoI3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c)
    (hno_rep : ∀ a b c d : Fin 4, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d ≠ c →
      ¬ H.Adj c a → ¬ H.Adj c b → (H.Adj d a ∨ H.Adj d b) ∧ ¬ (H.Adj d a ↔ H.Adj d b) ∧ H.Adj c d)
    (hno_nest : ∀ s₁ s₂ x₁ x₂ : Fin 4, s₁ ≠ s₂ → x₁ ≠ x₂ → s₁ ≠ x₁ → s₁ ≠ x₂ → s₂ ≠ x₁ →
      s₂ ≠ x₂ → H.Adj s₁ s₂ → ¬ H.Adj x₁ x₂ →
      ¬ ((H.Adj s₁ x₁ → H.Adj s₁ x₂) ∧ (H.Adj s₂ x₁ → H.Adj s₂ x₂)))
    {S : Set V} (hScl : G.IsClique S)
    (hi : ∀ K : (G.induce Sᶜ).ConnectedComponent,
      IsEmpty (H ↪g G.induce (S ∪ Subtype.val '' K.supp)))
    (hii : IsNestedFamily (Set.range fun K : (G.induce Sᶜ).ConnectedComponent ↦
      {s ∈ S | ∃ x ∈ K.supp, G.Adj s x.1}))
    (hiii : ∀ K : (G.induce Sᶜ).ConnectedComponent,
      ∀ x ∈ K.supp, ∀ s ∈ S, (∃ y ∈ K.supp, G.Adj s y.1) → G.Adj s x.1) : IsEmpty (H ↪g G) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let A_S : Finset (Fin 4) := Finset.univ.filter fun i ↦ e i ∈ S
  let comp (i : Fin 4) (hi : e i ∉ S) := (G.induce Sᶜ).connectedComponentMk ⟨e i, hi⟩
  have hcomp_adj : ∀ {i j} (hi : e i ∉ S) (hj : e j ∉ S), comp i hi ≠ comp j hj → ¬ H.Adj i j :=
    fun hi hj hne hadj ↦ hne (ConnectedComponent.sound (Adj.reachable (e.map_adj_iff.mpr hadj)))
  have hno_same_comp : ∀ a b c : Fin 4, a ≠ b → ∀ (ha : e a ∉ S) (hb : e b ∉ S) (hc : e c ∉ S),
      comp a ha = comp b hb → comp c hc = comp a ha := by
    intro a b c hab ha hb hc hcab; by_contra hca
    have hcb : comp c hc ≠ comp b hb := fun h ↦ hca (h.trans hcab.symm)
    obtain ⟨d, hda, hdb, hdc⟩ := exists_fourth_ne_fin4 a b c
    have ht := hno_rep a b c d hab (fun h ↦ hca (h ▸ rfl)) (fun h ↦ hcb (h ▸ rfl)) hda hdb hdc
      (hcomp_adj hc ha hca) (hcomp_adj hc hb hcb)
    by_cases hdS : e d ∈ S
    · refine ht.2.1 ?_; rw [← e.map_adj_iff, ← e.map_adj_iff]
      have ha_s : (⟨e a, ha⟩ : ↥Sᶜ) ∈ (comp a ha).supp := rfl
      have hb_s : (⟨e b, hb⟩ : ↥Sᶜ) ∈ (comp a ha).supp := by
        change comp b hb = comp a ha; exact hcab.symm
      exact ⟨fun h ↦ hiii _ _ hb_s (e d) hdS ⟨_, ha_s, h⟩,
        fun h ↦ hiii _ _ ha_s (e d) hdS ⟨_, hb_s, h⟩⟩
    · by_cases hdc_comp : comp d hdS = comp a ha
      · exact (hcomp_adj hc hdS (fun h ↦ hca (h.trans hdc_comp))) ht.2.2
      · exact ht.1.elim (hcomp_adj hdS ha hdc_comp)
          (hcomp_adj hdS hb (fun h ↦ hdc_comp (h.trans hcab.symm)))
  have h_in_K : ∀ K, (∀ c : Fin 4, (hc : e c ∉ S) → comp c hc = K) → False := fun K hK ↦
    (hi K).false ⟨⟨fun i ↦ ⟨e i, by
        by_cases hc : e i ∈ S; exacts [.inl hc, .inr ⟨⟨_, hc⟩, hK i hc, rfl⟩]⟩,
      fun _ _ h ↦ e.injective (congrArg Subtype.val h)⟩, fun {i j} ↦ e.map_adj_iff⟩
  have hAS_le : A_S.card ≤ 2 := by
    by_contra! hgt; obtain ⟨T, hTA, hT3⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have hS : ∀ x ∈ ({a, b, c} : Finset (Fin 4)), e x ∈ S := fun x hx ↦ by
      have hm : x ∈ A_S := hTA hx; exact (Finset.mem_filter.mp hm).2
    exact hnoK3 a b c hab hac hbc
      ⟨e.map_adj_iff.mp (hScl (hS a (by simp)) (hS b (by simp)) (e.injective.ne hab)),
       e.map_adj_iff.mp (hScl (hS a (by simp)) (hS c (by simp)) (e.injective.ne hac)),
       e.map_adj_iff.mp (hScl (hS b (by simp)) (hS c (by simp)) (e.injective.ne hbc))⟩
  have hAc_le : A_Sᶜ.card ≤ 2 := by
    by_cases hex_eq : ∃ a b : Fin 4, a ≠ b ∧ ∃ (ha : e a ∉ S) (hb : e b ∉ S), comp a ha = comp b hb
    · obtain ⟨a, b, hab, ha, hb, hcab⟩ := hex_eq
      exact (h_in_K (comp a ha) fun c hcS ↦ hno_same_comp a b c hab ha hb hcS hcab).elim
    · push Not at hex_eq; by_contra! hgt
      obtain ⟨T, hTAc, hT3⟩ := Finset.exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
      have hnotS : ∀ i ∈ ({a, b, c} : Finset (Fin 4)), e i ∉ S := fun i hi hm ↦
        (Finset.mem_compl.mp (hTAc hi)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have haS := hnotS a (by simp); have hbS := hnotS b (by simp); have hcS := hnotS c (by simp)
      rcases hnoI3 a b c hab hac hbc with h | h | h
      exacts [hcomp_adj haS hbS (hex_eq a b hab haS hbS) h,
        hcomp_adj haS hcS (hex_eq a c hac haS hcS) h, hcomp_adj hbS hcS (hex_eq b c hbc hbS hcS) h]
  have hsum : A_S.card + A_Sᶜ.card = 4 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  obtain ⟨s₁, s₂, hs₁₂, hASeq⟩ := Finset.card_eq_two.mp (by omega : A_S.card = 2)
  obtain ⟨x₁, x₂, hx₁₂, hAceq⟩ := Finset.card_eq_two.mp (by omega : A_Sᶜ.card = 2)
  have hs₁ : s₁ ∈ A_S := hASeq ▸ Finset.mem_insert_self _ _
  have hs₂ : s₂ ∈ A_S := hASeq ▸ by simp
  have hs₁S : e s₁ ∈ S := (Finset.mem_filter.mp hs₁).2
  have hs₂S : e s₂ ∈ S := (Finset.mem_filter.mp hs₂).2
  have hx₁ : x₁ ∈ A_Sᶜ := hAceq ▸ Finset.mem_insert_self _ _
  have hx₂ : x₂ ∈ A_Sᶜ := hAceq ▸ by simp
  have hx₁S : e x₁ ∉ S := fun hm ↦
    (Finset.mem_compl.mp hx₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  have hx₂S : e x₂ ∉ S := fun hm ↦
    (Finset.mem_compl.mp hx₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  have hK₁₂ : comp x₁ hx₁S ≠ comp x₂ hx₂S := fun h ↦ h_in_K (comp x₁ hx₁S) fun c hcS ↦ by
    have hcAc : c ∈ A_Sᶜ := Finset.mem_compl.mpr fun hm ↦ hcS (Finset.mem_filter.mp hm).2
    rw [hAceq, Finset.mem_insert, Finset.mem_singleton] at hcAc
    rcases hcAc with rfl | rfl; exacts [rfl, h.symm]
  have hs_adj : H.Adj s₁ s₂ := e.map_adj_iff.mp (hScl hs₁S hs₂S (e.injective.ne hs₁₂))
  have hx_nadj : ¬ H.Adj x₁ x₂ := hcomp_adj hx₁S hx₂S hK₁₂
  have hdir : ∀ {y₁ y₂ : Fin 4} (hy₁ : e y₁ ∉ S) (hy₂ : e y₂ ∉ S), y₁ ≠ y₂ → ¬ H.Adj y₁ y₂ →
      {s ∈ S | ∃ x ∈ (comp y₁ hy₁).supp, G.Adj s x.1} ⊆
        {s ∈ S | ∃ x ∈ (comp y₂ hy₂).supp, G.Adj s x.1} → False := by
    intro y₁ y₂ hy₁ hy₂ hy₁₂ hny₁₂ hsub
    exact hno_nest s₁ s₂ y₁ y₂ hs₁₂ hy₁₂ (fun h ↦ hy₁ (h ▸ hs₁S)) (fun h ↦ hy₂ (h ▸ hs₁S))
      (fun h ↦ hy₁ (h ▸ hs₂S)) (fun h ↦ hy₂ (h ▸ hs₂S)) hs_adj hny₁₂
      ⟨fun h1 ↦ e.map_adj_iff.mp (hiii _ _ rfl (e s₁) hs₁S
          (hsub ⟨hs₁S, ⟨e y₁, hy₁⟩, rfl, e.map_adj_iff.mpr h1⟩).2),
       fun h2 ↦ e.map_adj_iff.mp (hiii _ _ rfl (e s₂) hs₂S
          (hsub ⟨hs₂S, ⟨e y₁, hy₁⟩, rfl, e.map_adj_iff.mpr h2⟩).2)⟩
  rcases hii _ ⟨comp x₁ hx₁S, rfl⟩ _ ⟨comp x₂ hx₂S, rfl⟩ with hsub12 | hsub21
  · exact hdir hx₁S hx₂S hx₁₂ hx_nadj hsub12
  · exact hdir hx₂S hx₁S hx₁₂.symm (fun h ↦ hx_nadj h.symm) hsub21

private lemma pathGraph4_no_nest (s₁ s₂ x₁ x₂ : Fin 4)
    (hs : s₁ ≠ s₂) (hx : x₁ ≠ x₂) (h1 : s₁ ≠ x₁) (h2 : s₁ ≠ x₂) (h3 : s₂ ≠ x₁) (h4 : s₂ ≠ x₂)
    (hadj : (pathGraph 4).Adj s₁ s₂) (hnadj : ¬ (pathGraph 4).Adj x₁ x₂) :
    ¬ (((pathGraph 4).Adj s₁ x₁ → (pathGraph 4).Adj s₁ x₂) ∧
      ((pathGraph 4).Adj s₂ x₁ → (pathGraph 4).Adj s₂ x₂)) := by
  fin_cases s₁ <;> fin_cases s₂
  all_goals try exact absurd hadj (by decide)
  all_goals (fin_cases x₁ <;> fin_cases x₂ <;> revert hs hx h1 h2 h3 h4 hnadj <;> decide)

private lemma cycleGraph4_no_nest (s₁ s₂ x₁ x₂ : Fin 4)
    (_hs : s₁ ≠ s₂) (hx : x₁ ≠ x₂) (h1 : s₁ ≠ x₁) (h2 : s₁ ≠ x₂) (h3 : s₂ ≠ x₁) (h4 : s₂ ≠ x₂)
    (hadj : (cycleGraph 4).Adj s₁ s₂) (hnadj : ¬ (cycleGraph 4).Adj x₁ x₂) :
    ¬ (((cycleGraph 4).Adj s₁ x₁ → (cycleGraph 4).Adj s₁ x₂) ∧
      ((cycleGraph 4).Adj s₂ x₁ → (cycleGraph 4).Adj s₂ x₂)) := by
  fin_cases s₁ <;> fin_cases s₂
  all_goals try exact absurd hadj (by decide)
  all_goals (fin_cases x₁ <;> fin_cases x₂ <;> revert hx h1 h2 h3 h4 hnadj <;> decide)

/-- **Maximal-Clique Nested Reconstruction**: for a maximal clique `S` of `G`, `G` is trivially
perfect iff (i) each `G.induce (S ∪ Subtype.val '' K.supp)` is trivially perfect, (ii) the family
of `S`-neighborhoods of components `K` of `G.induce Sᶜ` is nested, and (iii) every `x ∈ K.supp`
is adjacent to every `s ∈ S` in the neighborhood of `K`. -/
theorem isTriviallyPerfect_iff_of_maximalClique {S : Set V}
    (hScl : G.IsClique S) (hSmax : ∀ T : Set V, S ⊆ T → G.IsClique T → T = S) :
    IsTriviallyPerfect G ↔
      (∀ K : (G.induce Sᶜ).ConnectedComponent,
        IsTriviallyPerfect (G.induce (S ∪ Subtype.val '' K.supp))) ∧
      IsNestedFamily (Set.range fun K : (G.induce Sᶜ).ConnectedComponent ↦
        {s ∈ S | ∃ x ∈ K.supp, G.Adj s x.1}) ∧
      (∀ K : (G.induce Sᶜ).ConnectedComponent,
        ∀ x ∈ K.supp, ∀ s ∈ S, (∃ y ∈ K.supp, G.Adj s y.1) → G.Adj s x.1) := by
  refine ⟨fun hG ↦ ?_, fun ⟨hi, hii, hiii⟩ ↦ ?_⟩
  · have hiii := fun K ↦ tp_recons_forward_iii hG hScl hSmax K
    refine ⟨fun K ↦ hG.induce _, ?_, hiii⟩
    rintro _ ⟨K₁, rfl⟩ _ ⟨K₂, rfl⟩; by_contra! hnot
    obtain ⟨s₁, ⟨hs₁S, hx₁⟩, hs₁K₂⟩ := Set.not_subset.mp hnot.1
    obtain ⟨s₂, ⟨hs₂S, hx₂⟩, hs₂K₁⟩ := Set.not_subset.mp hnot.2
    obtain ⟨x₁, hx₁_supp⟩ := K₁.nonempty_supp; obtain ⟨x₂, hx₂_supp⟩ := K₂.nonempty_supp
    have hK₁₂ : K₁ ≠ K₂ := fun h ↦ hs₁K₂ ⟨hs₁S, h ▸ hx₁⟩
    have hs₁₂ : s₁ ≠ s₂ := fun h ↦ hs₁K₂ ⟨hs₁S, h ▸ hx₂⟩
    have hnx₁₂ : ¬ G.Adj x₁.1 x₂.1 := fun h ↦
      hK₁₂ (ConnectedComponent.eq_of_common_vertex
        (K₁.mem_supp_of_adj_mem_supp hx₁_supp h) hx₂_supp)
    exact hG.1.false (pathGraphFourEmbed (hiii K₁ x₁ hx₁_supp s₁ hs₁S hx₁).symm
      (hScl hs₁S hs₂S hs₁₂) (hiii K₂ x₂ hx₂_supp s₂ hs₂S hx₂)
      (fun h ↦ hs₂K₁ ⟨hs₂S, x₁, hx₁_supp, h.symm⟩) hnx₁₂
      (fun h ↦ hs₁K₂ ⟨hs₁S, x₂, hx₂_supp, h⟩) (fun h ↦ x₁.2 (h ▸ hs₂S))
      (fun h ↦ hK₁₂ (ConnectedComponent.eq_of_common_vertex hx₁_supp ((Subtype.ext h) ▸ hx₂_supp)))
      (fun h ↦ x₂.2 (h.symm ▸ hs₁S)))
  · exact ⟨tp_recons_reverse_aux (H := pathGraph 4) (by decide) (by decide) (by decide)
      pathGraph4_no_nest hScl (fun K ↦ (hi K).1) hii hiii,
     tp_recons_reverse_aux (H := cycleGraph 4) (by decide) (by decide) (by decide)
      cycleGraph4_no_nest hScl (fun K ↦ (hi K).2) hii hiii⟩

end NestedReconstruction

/-! ### 4. Benchmark graphs and private homogeneity witness -/

section Benchmarks

private def diamondIsoBotJoinTop :
    diamondGraph ≃g (⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 2)) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1 | 3 => .inl 1
  invFun | .inl 0 => 0 | .inr 0 => 1 | .inr 1 => 2 | .inl 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- The `4`-vertex diamond graph `diamondGraph` is trivially perfect. -/
theorem isTriviallyPerfect_diamondGraph : IsTriviallyPerfect diamondGraph :=
  (Iso.isTriviallyPerfect_iff diamondIsoBotJoinTop).mpr isTriviallyPerfect_bot.join_top_left

/-- `pathGraph 4` is not trivially perfect. -/
theorem not_isTriviallyPerfect_pathGraph_four : ¬ IsTriviallyPerfect (pathGraph 4) :=
  fun h ↦ not_isCograph_pathGraph_four h.1

/-- `cycleGraph 4` is not trivially perfect. -/
theorem not_isTriviallyPerfect_cycleGraph_four : ¬ IsTriviallyPerfect (cycleGraph 4) :=
  fun h ↦ h.2.false SimpleGraph.Embedding.refl

private def c4WithTwinGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    let r : Fin 5 → Fin 4 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (cycleGraph 4).Adj (r u) (r v)
  symm.symm _ _ h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    exacts [.inr (.inl ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩, .inr (.inr h.symm)]
  loopless.irrefl _ h := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
    exacts [absurd h (by decide), absurd h (by decide), (cycleGraph 4).loopless.irrefl _ h]

private local instance instDecidableRelC4WithTwinGraph : DecidableRel c4WithTwinGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem not_isTriviallyPerfect_c4WithTwinGraph : ¬ IsTriviallyPerfect c4WithTwinGraph :=
  fun h ↦ by
    let emb : cycleGraph 4 ↪g c4WithTwinGraph :=
      { toFun := fun i ↦ ⟨i.val, by omega⟩, inj' := fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
        map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }
    exact h.2.false emb

private theorem areClosedTwins_c4WithTwinGraph_zero_four : AreClosedTwins c4WithTwinGraph 0 4 := by
  rw [areClosedTwins_iff_forall]; intro w; fin_cases w <;> decide

private def c4WithTwinCompletedIso :
    symmDiffEdges c4WithTwinGraph (({s(1, 3)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) ≃g
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph Unit)).join (⊤ : SimpleGraph (Fin 2)) where
  toFun | 0 => .inl (.inl 0) | 4 => .inl (.inl 1) | 2 => .inl (.inr ())
        | 1 => .inr 0 | 3 => .inr 1
  invFun | .inl (.inl 0) => 0 | .inl (.inl 1) => 4 | .inl (.inr ()) => 2
         | .inr 0 => 1 | .inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with (i | ⟨⟩) | i
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private theorem exists_min_homogeneous_completionSet_c4WithTwinGraph :
    ∃ F : Finset (Sym2 (Fin 5)), IsCompletionSet c4WithTwinGraph F ∧ F.card = 1 ∧
      IsTriviallyPerfect (symmDiffEdges c4WithTwinGraph F) ∧
      s(0, 4) ∉ F ∧ ∀ w : Fin 5, s(0, w) ∈ F ↔ s(4, w) ∈ F := by
  have hcomp : IsCompletionSet c4WithTwinGraph {s(1, 3)} := by decide
  have htp :
      IsTriviallyPerfect (symmDiffEdges c4WithTwinGraph ({s(1, 3)} : Finset (Sym2 (Fin 5)))) :=
    (Iso.isTriviallyPerfect_iff c4WithTwinCompletedIso).mpr
      (isTriviallyPerfect_top.sum isTriviallyPerfect_top).join_top_left
  obtain ⟨F, hF_comp, hF_le, hF_tp, _, hhom⟩ :=
    exists_min_homogeneous_completionSet_isTriviallyPerfect c4WithTwinGraph 1
      ⟨{s(1, 3)}, hcomp, by decide, htp⟩
  have hF_ne : F ≠ ∅ := by
    rintro rfl; simp only [Finset.coe_empty, symmDiffEdges_empty] at hF_tp
    exact not_isTriviallyPerfect_c4WithTwinGraph hF_tp
  have htw := areClosedTwins_c4WithTwinGraph_zero_four
  refine ⟨F, hF_comp,
    le_antisymm hF_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF_ne)), hF_tp,
    (hhom 0 0 4 4 (AreClosedTwins.refl _ 0) (AreClosedTwins.refl _ 4)).1 htw, fun w ↦ ?_⟩
  by_cases htw_w : AreClosedTwins c4WithTwinGraph 0 w
  · have h1 := (hhom 0 0 w w (AreClosedTwins.refl _ 0) (AreClosedTwins.refl _ w)).1 htw_w
    have h2 := (hhom 4 4 w w (AreClosedTwins.refl _ 4) (AreClosedTwins.refl _ w)).1
      (htw.symm.trans htw_w)
    simp [h1, h2]
  · exact (hhom 0 4 w w htw (AreClosedTwins.refl _ w)).2 htw_w

end Benchmarks

end PaperLib.SimpleGraph
