module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# `[1, j]`-Domination in Simple Graphs

This module develops textbook foundations for `[1, j]`-dominating sets (introduced by Chellali,
Haynes, Hedetniemi, and McRae, 2013; with `[1, 2]`-domination also called quasiperfect domination
by Dejter, 2009) on top of `SimpleGraph.IsDominatingSet`. All results are proved under standard
Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsBoundedDominatingSet`: a vertex set `D` is a `[1, j]`-dominating set of
  `G` if every vertex `v ∉ D` has at least `1` and at most `j` neighbors in `D`.
- `PaperLib.SimpleGraph.boundedDominationNumber`: the `[1, j]`-domination number `γ_{[1, j]}(G)`
  of a finite simple graph.

## Main results

- `PaperLib.SimpleGraph.IsBoundedDominatingSet.isDominatingSet`: every `[1, j]`-dominating set is
  a dominating set.
- `PaperLib.SimpleGraph.boundedDominationNumber_mono_bound`: `γ_{[1, j₂]}(G) ≤ γ_{[1, j₁]}(G)`
  for `j₁ ≤ j₂`.
- `PaperLib.SimpleGraph.boundedDominationNumber_congr`: graph isomorphism invariance of
  `γ_{[1, j]}(G)`.
- `PaperLib.SimpleGraph.isBoundedDominatingSet_two_of_isIndepSet_of_no_claw`: every independent
  dominating set in a claw-free graph is a `[1, 2]`-dominating set.
- `PaperLib.SimpleGraph.exists_isIndepSet_isBoundedDominatingSet_two_le_card_of_no_claw`:
  in every finite claw-free graph, there is an independent `[1, 2]`-dominating set whose
  cardinality is at most that of any dominating `Finset` (Allan–Laskar, 1978; Dejter, 2009;
  Chellali et al., 2013).
- `PaperLib.SimpleGraph.boundedDominationNumber_two_le_card_of_isDominatingSet_of_no_claw`:
  in every finite claw-free graph, `γ_{[1, 2]}(G) ≤ |S|` for every dominating `Finset` `S`.

## References

- M. Chellali, T. W. Haynes, S. T. Hedetniemi, and A. McRae, *[1, 2]-sets in graphs*,
  Discrete Appl. Math. **161** (2013), no. 18, 2885–2893.
- I. J. Dejter, *Quasiperfect domination in triangular lattices*,
  Discuss. Math. Graph Theory **29** (2009), no. 1, 179–198.
- R. B. Allan and R. Laskar, *On domination and independent domination numbers of a graph*,
  Discrete Math. **23** (1978), 73–76.
-/

public section

namespace PaperLib

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. `[1, j]`-Dominating Sets and `[1, j]`-Domination Number -/

section BoundedDomination

/-- A vertex subset `D` is a **`[1, j]`-dominating set** of `G` if every vertex `v ∉ D` has at
least `1` and at most `j` neighbors in `D` (with finiteness of `G.neighborSet v ∩ D` ensured via
`Set.ncard` and an explicit finiteness witness so the predicate is faithful on infinite graphs). -/
def IsBoundedDominatingSet (G : _root_.SimpleGraph V) (j : ℕ) (D : Set V) : Prop :=
  ∀ v : V, v ∉ D →
    (G.neighborSet v ∩ D).Finite ∧
    1 ≤ (G.neighborSet v ∩ D).ncard ∧
    (G.neighborSet v ∩ D).ncard ≤ j

/-- Logical characterization of `IsBoundedDominatingSet`. -/
theorem isBoundedDominatingSet_iff {G : _root_.SimpleGraph V} {j : ℕ} {D : Set V} :
    IsBoundedDominatingSet G j D ↔
      ∀ v : V, v ∉ D →
        (G.neighborSet v ∩ D).Finite ∧
        1 ≤ (G.neighborSet v ∩ D).ncard ∧
        (G.neighborSet v ∩ D).ncard ≤ j :=
  Iff.rfl

/-- On a finite vertex set, `[1, j]`-domination of a `Finset` is expressed via `Finset.card`. -/
theorem isBoundedDominatingSet_finset_iff {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {j : ℕ} {D : Finset V} :
    IsBoundedDominatingSet G j (D : Set V) ↔
      ∀ v : V, v ∉ D → 1 ≤ (D.filter (G.Adj v)).card ∧ (D.filter (G.Adj v)).card ≤ j := by
  refine forall₂_congr fun v _ ↦ ?_
  have heq : G.neighborSet v ∩ (D : Set V) = (D.filter (G.Adj v) : Set V) := by
    ext u
    simp only [Set.mem_inter_iff, _root_.SimpleGraph.mem_neighborSet, Finset.mem_coe,
      Finset.mem_filter, and_comm]
  rw [heq, Set.ncard_coe_finset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite _, h⟩⟩

/-- Computable decidability of `[1, j]`-domination for a `Finset` in a finite graph. -/
instance instDecidableIsBoundedDominatingSetFinset [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) (D : Finset V) :
    Decidable (IsBoundedDominatingSet G j (D : Set V)) :=
  decidable_of_iff
    (∀ v : V, v ∉ D → 1 ≤ (D.filter (G.Adj v)).card ∧ (D.filter (G.Adj v)).card ≤ j)
    isBoundedDominatingSet_finset_iff.symm

/-- The full vertex set `Set.univ` is a `[1, j]`-dominating set of every graph. -/
theorem isBoundedDominatingSet_univ (G : _root_.SimpleGraph V) (j : ℕ) :
    IsBoundedDominatingSet G j Set.univ :=
  fun _ hv ↦ absurd (Set.mem_univ _) hv

/-- Every `[1, j]`-dominating set is a dominating set. -/
theorem IsBoundedDominatingSet.isDominatingSet {G : _root_.SimpleGraph V} {j : ℕ} {D : Set V}
    (hD : IsBoundedDominatingSet G j D) : G.IsDominatingSet D := by
  rw [_root_.SimpleGraph.isDominatingSet_iff]
  intro v
  by_cases hv : v ∈ D
  · exact Or.inl hv
  · obtain ⟨hfin, hpos, _⟩ := hD v hv
    obtain ⟨u, hu⟩ := (Set.ncard_pos hfin).mp (Nat.succ_le_iff.mp hpos)
    exact Or.inr ⟨u, hu.2, hu.1⟩

/-- Monotonicity of `[1, j]`-domination in the upper bound `j`. -/
@[gcongr]
theorem IsBoundedDominatingSet.mono_bound {G : _root_.SimpleGraph V} {j₁ j₂ : ℕ} {D : Set V}
    (hD : IsBoundedDominatingSet G j₁ D) (hj : j₁ ≤ j₂) :
    IsBoundedDominatingSet G j₂ D :=
  fun v hv ↦ let ⟨hf, h1, h2⟩ := hD v hv; ⟨hf, h1, h2.trans hj⟩

/-- Graph isomorphism invariance of `[1, j]`-domination. -/
theorem isBoundedDominatingSet_image_iff {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) (j : ℕ) (D : Set V) :
    IsBoundedDominatingSet H j (e '' D) ↔ IsBoundedDominatingSet G j D := by
  have himg : ∀ v : V, H.neighborSet (e v) ∩ (e '' D) = e '' (G.neighborSet v ∩ D) := by
    intro v; ext w; constructor
    · rintro ⟨hw, u, hu, rfl⟩
      exact ⟨u, ⟨e.map_adj_iff.mp hw, hu⟩, rfl⟩
    · rintro ⟨u, ⟨huG, huD⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr huG, u, huD, rfl⟩
  constructor
  · intro h v hv
    have hev : e v ∉ e '' D := fun ⟨u, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)
    obtain ⟨hfin, h1, h2⟩ := h (e v) hev
    rw [himg v] at hfin h1 h2
    rw [Set.ncard_image_of_injective _ e.injective] at h1 h2
    exact ⟨hfin.of_finite_image e.injective.injOn, h1, h2⟩
  · intro h w hw
    have hv : e.symm w ∉ D := fun hu ↦ hw ⟨e.symm w, hu, e.apply_symm_apply w⟩
    obtain ⟨hfin, h1, h2⟩ := h (e.symm w) hv
    have hw' : w = e (e.symm w) := (e.apply_symm_apply w).symm
    rw [hw', himg (e.symm w)]
    rw [Set.ncard_image_of_injective _ e.injective]
    exact ⟨hfin.image _, h1, h2⟩

/-- The `[1, j]`-domination number `γ_{[1, j]}(G)` of a simple graph: the minimum cardinality
of a finite `[1, j]`-dominating set (`0` if no finite `[1, j]`-dominating set exists). -/
noncomputable def boundedDominationNumber (G : _root_.SimpleGraph V) (j : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, IsBoundedDominatingSet G j (D : Set V) ∧ D.card = n}

/-- Existence of a `[1, j]`-dominating set attaining `boundedDominationNumber G j`. -/
theorem exists_isBoundedDominatingSet_card_eq [Finite V] (G : _root_.SimpleGraph V) (j : ℕ) :
    ∃ D : Finset V, IsBoundedDominatingSet G j (D : Set V) ∧
      D.card = boundedDominationNumber G j := by
  have := Fintype.ofFinite V
  have hne :
      {n : ℕ | ∃ D : Finset V, IsBoundedDominatingSet G j (D : Set V) ∧ D.card = n}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using isBoundedDominatingSet_univ G j, Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `boundedDominationNumber G j` from any `[1, j]`-dominating `Finset`. -/
theorem boundedDominationNumber_le_of_isBoundedDominatingSet
    {G : _root_.SimpleGraph V} {j : ℕ} {D : Finset V}
    (hD : IsBoundedDominatingSet G j (D : Set V)) :
    boundedDominationNumber G j ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- Always `γ_{[1, j]}(G) ≤ |V|`. -/
theorem boundedDominationNumber_le_card [Fintype V] (G : _root_.SimpleGraph V) (j : ℕ) :
    boundedDominationNumber G j ≤ Fintype.card V := by
  simpa using boundedDominationNumber_le_of_isBoundedDominatingSet
    (D := Finset.univ) (by simpa using isBoundedDominatingSet_univ G j)

/-- Antitonicity of `boundedDominationNumber` in the upper bound `j`: if `j₁ ≤ j₂`, then
`γ_{[1, j₂]}(G) ≤ γ_{[1, j₁]}(G)`. -/
@[gcongr]
theorem boundedDominationNumber_mono_bound [Finite V] (G : _root_.SimpleGraph V)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    boundedDominationNumber G j₂ ≤ boundedDominationNumber G j₁ := by
  obtain ⟨D, hD, hcard⟩ := exists_isBoundedDominatingSet_card_eq G j₁
  exact (boundedDominationNumber_le_of_isBoundedDominatingSet (hD.mono_bound hj)).trans hcard.le

private theorem boundedDominationNumber_le_of_iso [Finite V] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (f : G ≃g H) (j : ℕ) :
    boundedDominationNumber H j ≤ boundedDominationNumber G j := by
  classical
  obtain ⟨D, hD, hcard⟩ := exists_isBoundedDominatingSet_card_eq G j
  have hDf : IsBoundedDominatingSet H j
      ((D.map f.toEquiv.toEmbedding : Finset W) : Set W) := by
    have hcoe : ((D.map f.toEquiv.toEmbedding : Finset W) : Set W) = f '' (D : Set V) := by
      simp [Finset.coe_map]
    rw [hcoe, isBoundedDominatingSet_image_iff f]
    exact hD
  calc boundedDominationNumber H j ≤ (D.map f.toEquiv.toEmbedding).card :=
        boundedDominationNumber_le_of_isBoundedDominatingSet hDf
    _ = D.card := Finset.card_map _
    _ = boundedDominationNumber G j := hcard

/-- Graph isomorphism invariance of `boundedDominationNumber`. -/
theorem boundedDominationNumber_congr [Finite V] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) (j : ℕ) :
    boundedDominationNumber G j = boundedDominationNumber H j := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  exact le_antisymm (boundedDominationNumber_le_of_iso e.symm j)
    (boundedDominationNumber_le_of_iso e j)

end BoundedDomination

/-! ### 2. `[1, 2]`-Domination in Claw-Free Graphs (Allan–Laskar / Dejter / Chellali et al.) -/

section ClawFreeBoundedDomination

/-- Every independent dominating set in a claw-free graph (one with no vertex adjacent to three
pairwise nonadjacent vertices) is a `[1, 2]`-dominating set. -/
theorem isBoundedDominatingSet_two_of_isIndepSet_of_no_claw
    {G : _root_.SimpleGraph V} {D : Set V}
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (hind : G.IsIndepSet D) (hdom : G.IsDominatingSet D) :
    IsBoundedDominatingSet G 2 D := by
  classical
  intro v hv
  obtain ⟨u, huD, huv⟩ := (_root_.SimpleGraph.isDominatingSet_iff.mp hdom v).resolve_left hv
  have hsub : (G.neighborSet v ∩ D).ncard ≤ 2 ∧ (G.neighborSet v ∩ D).Finite := by
    by_cases hfin : (G.neighborSet v ∩ D).Finite
    · refine ⟨?_, hfin⟩
      by_contra hgt
      have h3 : 3 ≤ hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; omega
      obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq h3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      have ha : a ∈ G.neighborSet v ∩ D := hfin.mem_toFinset.mp (ht (by simp))
      have hb : b ∈ G.neighborSet v ∩ D := hfin.mem_toFinset.mp (ht (by simp))
      have hc : c ∈ G.neighborSet v ∩ D := hfin.mem_toFinset.mp (ht (by simp))
      rcases hclaw v a b c ha.1 hb.1 hc.1 hab hac hbc with h | h | h
      · exact hind ha.2 hb.2 hab h
      · exact hind ha.2 hc.2 hac h
      · exact hind hb.2 hc.2 hbc h
    · exfalso
      obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin 3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      have ha : a ∈ G.neighborSet v ∩ D := ht (by simp)
      have hb : b ∈ G.neighborSet v ∩ D := ht (by simp)
      have hc : c ∈ G.neighborSet v ∩ D := ht (by simp)
      rcases hclaw v a b c ha.1 hb.1 hc.1 hab hac hbc with h | h | h
      · exact hind ha.2 hb.2 hab h
      · exact hind ha.2 hc.2 hac h
      · exact hind hb.2 hc.2 hbc h
  have hpos : 1 ≤ (G.neighborSet v ∩ D).ncard :=
    Nat.succ_le_iff.mpr ((Set.ncard_pos hsub.2).mpr ⟨u, huv, huD⟩)
  exact ⟨hsub.2, hpos, hsub.1⟩

/-- **Allan–Laskar (1978) / Dejter (2009) / Chellali et al. (2013)**: every finite claw-free graph
has an independent `[1, 2]`-dominating set of minimum dominating cardinality (`D.card ≤ S.card`
for every dominating `Finset` `S`). -/
theorem exists_isIndepSet_isBoundedDominatingSet_two_le_card_of_no_claw [Finite V]
    {G : _root_.SimpleGraph V}
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    ∃ D : Finset V, G.IsIndepSet (D : Set V) ∧ IsBoundedDominatingSet G 2 (D : Set V) ∧
      ∀ S : Finset V, G.IsDominatingSet (S : Set V) → D.card ≤ S.card := by
  classical
  have := Fintype.ofFinite V
  let γ : ℕ := sInf {n : ℕ | ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = n}
  have hγ_ne : {n : ℕ | ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = n}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using G.isDominatingSet_univ, Finset.card_univ⟩
  have hγ_le : ∀ S : Finset V, G.IsDominatingSet (S : Set V) → γ ≤ S.card :=
    fun S hS ↦ Nat.sInf_le ⟨S, hS, rfl⟩
  let internalEdges (S : Finset V) : ℕ :=
    (S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2) |>.card
  let P : ℕ → Prop := fun m ↦
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = γ ∧ internalEdges S = m
  have hne : ∃ m, P m := by
    obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hγ_ne
    exact ⟨internalEdges S, S, hS, hcard, rfl⟩
  let m₀ := Nat.find hne
  obtain ⟨S, hSdom, hScard, hSedges⟩ := Nat.find_spec hne
  have hind : G.IsIndepSet (S : Set V) := by
    intro a ha b hb hab hadj
    have haS : a ∈ S := Finset.mem_coe.mp ha
    have hbS : b ∈ S := Finset.mem_coe.mp hb
    let epn : Finset V :=
      Finset.univ.filter fun x ↦ x ∉ S ∧ G.Adj x a ∧ ∀ s ∈ S, s ≠ a → ¬ G.Adj x s
    have hepn_ne : epn.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdom' : G.IsDominatingSet ((S.erase a : Finset V) : Set V) := by
        rw [_root_.SimpleGraph.isDominatingSet_iff]
        intro v
        by_cases hv : v ∈ S
        · by_cases hva : v = a
          · subst hva
            exact Or.inr ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩), hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hva, hv⟩))
        · rcases _root_.SimpleGraph.isDominatingSet_iff.mp hSdom v with hv' | ⟨s, hs, hvs⟩
          · exact absurd hv' hv
          · by_cases hsa : s = a
            · subst hsa
              have hnotmem : v ∉ epn := by rw [hemp]; exact Finset.notMem_empty v
              simp only [epn, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                not_forall, Classical.not_not] at hnotmem
              obtain ⟨s', hs', hs'a, hvs'⟩ := hnotmem hv hvs
              exact Or.inr ⟨s', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hs'a, hs'⟩), hvs'⟩
            · exact Or.inr ⟨s, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hsa, hs⟩), hvs⟩
      have hle := hγ_le _ hdom'
      have hlt : (S.erase a).card < γ := by
        rw [Finset.card_erase_of_mem haS, hScard]
        have hpos : 0 < γ := by rw [← hScard]; exact Finset.card_pos.mpr ⟨a, haS⟩
        omega
      omega
    obtain ⟨x, hx⟩ := hepn_ne
    simp only [epn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hxS, hxa, hxpriv⟩ := hx
    let S' : Finset V := insert x (S.erase a)
    have hS'card : S'.card = γ := by
      have hxnot : x ∉ S.erase a := fun h ↦ hxS (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem haS]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
      omega
    have hS'dom : G.IsDominatingSet (S' : Set V) := by
      rw [_root_.SimpleGraph.isDominatingSet_iff]
      intro v
      by_cases hv : v ∈ S'
      · exact Or.inl hv
      · have hvx : v ≠ x := fun h ↦ hv (h ▸ Finset.mem_coe.mpr (Finset.mem_insert_self x _))
        by_cases hva : v = a
        · subst hva
          exact Or.inr ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), hxa.symm⟩
        · have hvS : v ∉ S := fun h ↦
            hv (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, h⟩)))
          rcases (_root_.SimpleGraph.isDominatingSet_iff.mp hSdom v).resolve_left hvS with
            ⟨s, hs, hvs⟩
          by_cases hsa : s = a
          · rw [hsa] at hvs
            by_cases hother : ∃ s' ∈ S, s' ≠ a ∧ G.Adj v s'
            · obtain ⟨s', hs', hs'a, hvs'⟩ := hother
              exact Or.inr ⟨s', Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hs'a, hs'⟩)), hvs'⟩
            · push Not at hother
              have hvx_adj : G.Adj v x := by
                have hba : G.Adj a b := hadj
                have hax : G.Adj a x := hxa.symm
                have hav : G.Adj a v := hvs.symm
                have hbv : ¬ G.Adj b v := fun h ↦ hother b hbS hab.symm h.symm
                have hbx : ¬ G.Adj b x := fun h ↦ hxpriv b hbS hab.symm h.symm
                have hvb : v ≠ b := fun h ↦ hvS (h ▸ hbS)
                have hxb : x ≠ b := fun h ↦ hxS (h ▸ hbS)
                rcases hclaw a v x b hav hax hba hvx hvb hxb with h | h | h
                · exact h
                · exact absurd h.symm hbv
                · exact absurd h.symm hbx
              exact Or.inr ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), hvx_adj⟩
          · exact Or.inr ⟨s, Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsa, hs⟩)), hvs⟩
    have hS'lt : internalEdges S' < internalEdges S := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, S', Finset.mem_insert,
          Finset.mem_erase] at hp ⊢
        rcases hp with ⟨⟨hp1 | ⟨_, hp1⟩, hp2 | ⟨_, hp2⟩⟩, hpadj⟩
        · rw [hp1, hp2] at hpadj; exact absurd hpadj (G.loopless.irrefl _)
        · rw [hp1] at hpadj; exact absurd hpadj (hxpriv p.2 hp2 ‹_›)
        · rw [hp2] at hpadj; exact absurd hpadj.symm (hxpriv p.1 hp1 ‹_›)
        · exact ⟨⟨hp1, hp2⟩, hpadj⟩
      · intro heq
        have hab_mem : (a, b) ∈ (S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hbS⟩, hadj⟩
        rw [← heq, Finset.mem_filter, Finset.mem_product] at hab_mem
        rcases Finset.mem_insert.mp hab_mem.1.1 with hax | ha'
        · exact hxS (hax ▸ haS)
        · exact (Finset.mem_erase.mp ha').1 rfl
    have hlt_m0 : internalEdges S' < m₀ := by dsimp [m₀]; rw [← hSedges]; exact hS'lt
    exact Nat.find_min hne hlt_m0 ⟨S', hS'dom, hS'card, rfl⟩
  exact ⟨S, hind, isBoundedDominatingSet_two_of_isIndepSet_of_no_claw hclaw hind hSdom,
    fun T hT ↦ hScard ▸ hγ_le T hT⟩

/-- In every finite claw-free graph `G`, `γ_{[1, 2]}(G) ≤ |S|` for every dominating `Finset` `S`. -/
theorem boundedDominationNumber_two_le_card_of_isDominatingSet_of_no_claw [Finite V]
    {G : _root_.SimpleGraph V}
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    boundedDominationNumber G 2 ≤ S.card := by
  obtain ⟨D, _, hD12, hmin⟩ :=
    exists_isIndepSet_isBoundedDominatingSet_two_le_card_of_no_claw hclaw
  exact (boundedDominationNumber_le_of_isBoundedDominatingSet hD12).trans (hmin S hS)

end ClawFreeBoundedDomination

/-! ### Private Non-Vacuity Witnesses -/

private def p4Graph : _root_.SimpleGraph (Fin 4) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private local instance instDecidableRelP4Graph : DecidableRel p4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

private example :
    IsBoundedDominatingSet p4Graph 2 ({1, 2} : Finset (Fin 4)) ∧
      ¬ IsBoundedDominatingSet p4Graph 1 ({0, 2} : Finset (Fin 4)) := by
  rw [isBoundedDominatingSet_finset_iff, isBoundedDominatingSet_finset_iff]
  refine ⟨fun v hv ↦ ?_, fun h ↦ ?_⟩
  · fin_cases v
    · exact ⟨by decide, by decide⟩
    · exact absurd (by simp) hv
    · exact absurd (by simp) hv
    · exact ⟨by decide, by decide⟩
  · have h1 := (h 1 (by decide)).2
    have hc : (({0, 2} : Finset (Fin 4)).filter (p4Graph.Adj 1)).card = 2 := by decide
    omega

end SimpleGraph

end PaperLib
