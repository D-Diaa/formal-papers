module

public import PaperLib.Combinatorics.SimpleGraph.SeagullPacking.Seagulls
public import PaperLib.Meta.Megatheorem

import Mathlib.Combinatorics.Hall.Finite

/-!
# Blasiak Connectivity, Chudnovsky–Seymour Seagull Packing, and Odd-Order Corollaries

This module proves Blasiak's connectivity theorem and its corollaries under standard Lean axioms,
introduces the Chudnovsky–Seymour seagull-packing `megatheorem`, proves unmarked under standard Lean
axioms
base cases and sharpness counterexamples, and derives the odd-order `@[megatheorem_corollary]`
consequences:

1. **Base cases and hypothesis-sharpness witnesses** (unmarked, standard Lean axioms):
   - `PaperLib.SimpleGraph.hasCliqueMinor_half_of_not_isVertexConnected_one_of_indepNum_le_two`:
     every finite simple graph with $\alpha(G) \le 2$ that is not $1$-vertex-connected contains a
     $K_{\lceil |V|/2 \rceil}$-minor.
   - `PaperLib.SimpleGraph.pathGraph_five_blasiak_sharpness`: connected sharpness witness $P_5$
     showing $\alpha(G) \le 2$ cannot be relaxed to $\alpha(G) \le 3$ in Blasiak's connectivity
     theorem.
   - `PaperLib.SimpleGraph.cycleGraph_five_chudnovsky_seymour_card_sharpness`: sharpness witness
     $C_5$ showing $|V| \ge 3\ell$ cannot be omitted in the Chudnovsky–Seymour seagull packing
     theorem.
   - `PaperLib.SimpleGraph.top_fin_four_sum_chudnovsky_seymour_conn_sharpness`: sharpness witness
     $K_4 \sqcup K_4$ showing $\ell$-vertex-connectivity cannot be omitted in Chudnovsky–Seymour.
   - `PaperLib.SimpleGraph.exists_chudnovsky_seymour_cliqueCapacity_sharpness`: `6`-vertex
     sharpness witness showing the clique-capacity lower bound $\mathrm{cap}_G(C) \ge \ell$ cannot
     be omitted in Chudnovsky–Seymour.
2. **Blasiak's connectivity theorem (`\label{thm:sp_blasiak_connectivity}`)** and corollaries
   (standard Lean axioms):
   - `PaperLib.SimpleGraph.hasCliqueMinor_half_of_not_isVertexConnected_of_indepNum_le_two`
   - `PaperLib.SimpleGraph.isVertexConnected_half_of_indepNum_le_two_of_not_hasCliqueMinor`
   - `isVertexConnected_half_of_indepNum_le_two_of_not_isMinor_completeSplitGraph`
3. **Chudnovsky–Seymour seagull packing theorem (`\label{thm:sp_chudnovsky_seymour_seagull}`)** and
   **odd-order clique-minor / seagull criteria (`\label{cor:sp_chudnovsky_seymour_clique_minor}`)**:
   - `PaperLib.SimpleGraph.hasSeagullPacking_of_indepNum_le_two` (`megatheorem`)
   - `PaperLib.SimpleGraph.hasSeagullPacking_iff_of_indepNum_le_two`
   - `PaperLib.SimpleGraph.hasCliqueMinor_half_of_odd_of_indepNum_le_two_of_le_four_mul_cliqueNum`
   - `PaperLib.SimpleGraph.hasSeagullPacking_of_indepNum_le_two_of_odd_of_cliqueNum_lt`

## Main declarations

- `PaperLib.SimpleGraph.hasCliqueMinor_half_of_not_isVertexConnected_one_of_indepNum_le_two`
- `PaperLib.SimpleGraph.pathGraph_five_blasiak_sharpness`
- `PaperLib.SimpleGraph.cycleGraph_five_chudnovsky_seymour_card_sharpness`
- `PaperLib.SimpleGraph.top_fin_four_sum_chudnovsky_seymour_conn_sharpness`
- `PaperLib.SimpleGraph.exists_chudnovsky_seymour_cliqueCapacity_sharpness`
- `PaperLib.SimpleGraph.hasCliqueMinor_half_of_not_isVertexConnected_of_indepNum_le_two`
- `PaperLib.SimpleGraph.isVertexConnected_half_of_indepNum_le_two_of_not_hasCliqueMinor`
- `PaperLib.SimpleGraph.isVertexConnected_half_of_indepNum_le_two_of_not_isMinor_completeSplitGraph`
- `PaperLib.SimpleGraph.hasSeagullPacking_of_indepNum_le_two` (`megatheorem`)
- `PaperLib.SimpleGraph.hasSeagullPacking_iff_of_indepNum_le_two`
- `PaperLib.SimpleGraph.hasCliqueMinor_half_of_odd_of_indepNum_le_two_of_le_four_mul_cliqueNum`
- `PaperLib.SimpleGraph.hasSeagullPacking_of_indepNum_le_two_of_odd_of_cliqueNum_lt`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness

private lemma hasCliqueMinor_of_isClique_of_le_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : Set V} (hC : G.IsClique C) {k : ℕ} (hk : k ≤ C.ncard) : G.HasCliqueMinor k := by
  classical
  let Cfin : Finset V := (Set.toFinite C).toFinset
  have hCcard : k ≤ Cfin.card := by
    rwa [← Set.ncard_eq_toFinset_card C (Set.toFinite C)]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hCcard : Fintype.card (Fin k) ≤ Fintype.card Cfin)
  let f : Fin k → V := fun i ↦ (e i).1
  have hf : Function.Injective f := fun _ _ h ↦ e.injective (Subtype.ext h)
  rw [hasCliqueMinor_iff]
  exact IsMinor.of_injective_of_adj hf fun i j hij ↦
    hC ((Set.Finite.mem_toFinset _).mp (e i).2) ((Set.Finite.mem_toFinset _).mp (e j).2)
      (hf.ne hij)

private lemma isClique_of_forall_not_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {S : Set V} {z : V} (hz : z ∉ S) (hno : ∀ x ∈ S, ¬ G.Adj x z) :
    G.IsClique S := by
  classical
  intro x hx y hy hxy
  by_contra hnadj
  have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
  have hyz : y ≠ z := fun h ↦ hz (h ▸ hy)
  have hInd : G.IsIndepSet (({x, y, z} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · exact hnadj hadj
    · exact hno _ hx hadj
    · exact hnadj hadj.symm
    · exact hab rfl
    · exact hno _ hy hadj
    · exact hno _ hx hadj.symm
    · exact hno _ hy hadj.symm
    · exact hab rfl
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hle := hInd.card_le_indepNum
  omega

/-- Base case of Blasiak's theorem under standard Lean axioms: every finite simple graph with
$\alpha(G) \le 2$ that is not `1`-vertex-connected contains a $K_{\lceil |V| / 2 \rceil}$-minor. -/
theorem hasCliqueMinor_half_of_not_isVertexConnected_one_of_indepNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) (hconn : ¬ G.IsVertexConnected 1) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  by_cases hemp : IsEmpty V
  · rw [Nat.card_of_isEmpty]
    rw [hasCliqueMinor_iff]
    exact IsMinor.of_injective_of_adj (f := Fin.elim0) (fun i ↦ i.elim0) fun i ↦ i.elim0
  · rw [not_isEmpty_iff] at hemp
    by_cases hsub : Subsingleton V
    · have hcard1 : Nat.card V = 1 := Nat.card_unique
      rw [hcard1, show (1 + 1) / 2 = 1 by decide]
      obtain ⟨v⟩ := hemp
      rw [hasCliqueMinor_iff]
      exact IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v)
        (Function.injective_of_subsingleton _) fun i j hij ↦ absurd (Subsingleton.elim i j) hij
    · rw [not_subsingleton_iff_nontrivial] at hsub
      rw [isVertexConnected_one] at hconn
      have hnconn : ¬ G.Connected := fun hc ↦ hconn ⟨hc, hsub⟩
      rw [connected_iff] at hnconn
      have hnpre : ¬ G.Preconnected := fun hp ↦ hnconn ⟨hp, hemp⟩
      rw [Preconnected] at hnpre
      push Not at hnpre
      obtain ⟨u₀, v₀, hnotreach⟩ := hnpre
      let A : Set V := {x | G.Reachable u₀ x}
      have hv₀A : v₀ ∉ A := hnotreach
      have hu₀A : u₀ ∈ A := Reachable.refl u₀
      have hnoA : ∀ x ∈ A, ¬ G.Adj x v₀ := fun x hx hadj ↦ hv₀A (hx.trans hadj.reachable)
      have hnoAc : ∀ y ∈ Aᶜ, ¬ G.Adj y u₀ := fun y hy hadj ↦ hy hadj.reachable.symm
      have hAc : G.IsClique A := isClique_of_forall_not_adj hα hv₀A hnoA
      have hAcc : G.IsClique Aᶜ := isClique_of_forall_not_adj hα (fun h ↦ h hu₀A) hnoAc
      have hsum : A.ncard + Aᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl A
      rcases (by omega : (Nat.card V + 1) / 2 ≤ A.ncard ∨ (Nat.card V + 1) / 2 ≤ Aᶜ.ncard) with
        hA | hAc'
      · exact hasCliqueMinor_of_isClique_of_le_ncard hAc hA
      · exact hasCliqueMinor_of_isClique_of_le_ncard hAcc hAc'

/-- Connected sharpness witness for Blasiak's connectivity theorem: `pathGraph 5` is not
`3`-vertex-connected, has independence number `3`, and contains no $K_3$-minor. -/
theorem pathGraph_five_blasiak_sharpness :
    ¬ (pathGraph 5).IsVertexConnected (((Nat.card (Fin 5) + 1) / 2 : ℕ) : ℕ∞) ∧
      (pathGraph 5).indepNum = 3 ∧
      ¬ (pathGraph 5).HasCliqueMinor ((Nat.card (Fin 5) + 1) / 2) := by
  have hcard : (Nat.card (Fin 5) + 1) / 2 = 3 := by simp
  rw [hcard]
  refine ⟨?_, ?_, ?_⟩
  · intro hconn
    rw [isVertexConnected_iff] at hconn
    have hpre := hconn.2 (s := ({(1 : Fin 5)} : Set (Fin 5))) (by simp)
    obtain ⟨w⟩ := hpre ⟨0, by simp⟩ ⟨2, by simp⟩
    cases w with
    | @cons _ b _ hadj _ =>
      have h01 : b.1 = 1 := by
        change (pathGraph 5).Adj 0 b.1 at hadj
        rcases b with ⟨b, hb⟩
        fin_cases b <;> simp_all [pathGraph_adj]
      exact b.2 h01
  · obtain ⟨s, hs⟩ := (pathGraph 5).exists_isNIndepSet_indepNum
    have hle : s.card ≤ 3 := by
      have hdec : ∀ t : Finset (Fin 5),
          (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ (pathGraph 5).Adj x y) → t.card ≤ 3 := by decide
      exact hdec s fun x hx y hy hne ↦ hs.isIndepSet hx hy hne
    have hge : 3 ≤ (pathGraph 5).indepNum := by
      have hind : (pathGraph 5).IsIndepSet (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
        intro a ha b hb hne hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact hne rfl | exact absurd hadj (by decide)
      simpa [Finset.card_insert_of_notMem, Finset.card_pair] using hind.card_le_indepNum
    have hcard_eq : s.card = (pathGraph 5).indepNum := hs.card_eq
    omega
  · rw [hasCliqueMinor_iff, ← isAcyclic_iff_not_isMinor_completeGraph_fin3]
    exact isAcyclic_pathGraph 5

/-- Sharpness witness for `|V| ≥ 3ℓ` in Chudnovsky–Seymour: `cycleGraph 5` has $\alpha = 2$, is
`2`-vertex-connected, satisfies $\mathrm{cap}(C) \ge 2$ on all cliques, admits a `2`-antimatching,
and is not isomorphic to $W_5$, yet admits no seagull packing of size `2`. -/
theorem cycleGraph_five_chudnovsky_seymour_card_sharpness :
    (cycleGraph 5).indepNum = 2 ∧
      (cycleGraph 5).IsVertexConnected 2 ∧
      (∀ C : Set (Fin 5), (cycleGraph 5).IsClique C → (2 : ℚ) ≤ cliqueCapacity (cycleGraph 5) C) ∧
      HasAntiMatching (cycleGraph 5) 2 ∧
      ¬ Nonempty (cycleGraph 5 ≃g wheelGraph 5) ∧
      ¬ HasSeagullPacking (cycleGraph 5) 2 := by
  classical
  refine ⟨indepNum_cycleGraph_five, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_natCard]; norm_num, fun {s} hs u v ↦ ?_⟩
    have hsub := Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
    have hfin : ∀ x : Fin 5, ∀ u' v' : ({x}ᶜ : Set (Fin 5)),
        ((cycleGraph 5).induce ({x}ᶜ : Set (Fin 5))).Reachable u' v' := by
      have mkR : ∀ {x a b : Fin 5} (ha : a ∈ ({x}ᶜ : Set (Fin 5)))
          (hb : b ∈ ({x}ᶜ : Set (Fin 5))), (cycleGraph 5).Adj a b →
          ((cycleGraph 5).induce ({x}ᶜ : Set (Fin 5))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        fun _ _ h ↦ Adj.reachable h
      have hx1 : ∀ y : Fin 5, y + 1 ∈ ({y}ᶜ : Set (Fin 5)) := by decide
      have hx2 : ∀ y : Fin 5, y + 2 ∈ ({y}ᶜ : Set (Fin 5)) := by decide
      have hx3 : ∀ y : Fin 5, y + 3 ∈ ({y}ᶜ : Set (Fin 5)) := by decide
      have hx4 : ∀ y : Fin 5, y + 4 ∈ ({y}ᶜ : Set (Fin 5)) := by decide
      have hadj12 : ∀ y : Fin 5, (cycleGraph 5).Adj (y + 1) (y + 2) := by decide
      have hadj23 : ∀ y : Fin 5, (cycleGraph 5).Adj (y + 2) (y + 3) := by decide
      have hadj34 : ∀ y : Fin 5, (cycleGraph 5).Adj (y + 3) (y + 4) := by decide
      have hcases : ∀ y z : Fin 5, z ≠ y →
          z = y + 1 ∨ z = y + 2 ∨ z = y + 3 ∨ z = y + 4 := by decide
      intro x ⟨a, ha⟩ ⟨b, hb⟩
      have step : ∀ z (hz : z ∈ ({x}ᶜ : Set (Fin 5))),
          ((cycleGraph 5).induce ({x}ᶜ : Set (Fin 5))).Reachable ⟨z, hz⟩ ⟨x + 1, hx1 x⟩ := by
        intro z hz
        rcases hcases x z hz with rfl | rfl | rfl | rfl
        · exact .refl _
        · exact (mkR (hx1 x) (hx2 x) (hadj12 x)).symm
        · exact (mkR (hx2 x) (hx3 x) (hadj23 x)).symm.trans (mkR (hx1 x) (hx2 x) (hadj12 x)).symm
        · exact (mkR (hx3 x) (hx4 x) (hadj34 x)).symm.trans
            ((mkR (hx2 x) (hx3 x) (hadj23 x)).symm.trans (mkR (hx1 x) (hx2 x) (hadj12 x)).symm)
      exact (step a ha).trans (step b hb).symm
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · let g0 : (cycleGraph 5) →g ((cycleGraph 5).induce (∅ : Set (Fin 5))ᶜ) :=
        ⟨fun z ↦ ⟨z, Set.notMem_empty z⟩, fun h ↦ h⟩
      exact ((preconnected_cycleGraph (n := 5)) u.1 v.1).map g0
    · have hseq : s = {x} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hx) (Set.singleton_subset_iff.mpr hx)
      let g : ((cycleGraph 5).induce ({x}ᶜ : Set (Fin 5))) →g ((cycleGraph 5).induce sᶜ) :=
        ⟨fun z ↦ ⟨z.1, hseq ▸ z.2⟩, fun h ↦ h⟩
      exact (hfin x ⟨u.1, hseq ▸ u.2⟩ ⟨v.1, hseq ▸ v.2⟩).map g
  · intro C hC
    let Cfin : Finset (Fin 5) := (Set.toFinite C).toFinset
    have hCcoe : (Cfin : Set (Fin 5)) = C := Set.Finite.coe_toFinset _
    have hcl : ∀ t : Finset (Fin 5), (∀ a ∈ t, ∀ b ∈ t, a ≠ b → (cycleGraph 5).Adj a b) →
        4 ≤ (5 - t.card) + (Finset.univ.filter fun v : Fin 5 ↦
          v ∉ t ∧ (∃ c ∈ t, (cycleGraph 5).Adj v c) ∧
            (∃ c ∈ t, ¬ (cycleGraph 5).Adj v c)).card := by decide
    have hbound := hcl Cfin fun a ha b hb hab ↦ hC (hCcoe ▸ ha) (hCcoe ▸ hb) hab
    have htwo := two_mul_cliqueCapacity (cycleGraph 5) C
    have hCcard : C.ncard = Cfin.card := Set.ncard_eq_toFinset_card C (Set.toFinite C)
    have hsum : C.ncard + (Cᶜ : Set (Fin 5)).ncard = 5 := by
      simpa using Set.ncard_add_ncard_compl C
    have hmix_eq : (Finset.univ.filter fun v : Fin 5 ↦
        v ∉ Cfin ∧ (∃ c ∈ Cfin, (cycleGraph 5).Adj v c) ∧
          (∃ c ∈ Cfin, ¬ (cycleGraph 5).Adj v c)).card =
        (cliqueMixedSet (cycleGraph 5) C).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.Finite.mem_toFinset, mem_cliqueMixedSet_iff, Cfin]
    have hbound' : 4 ≤ (Cᶜ : Set (Fin 5)).ncard + (cliqueMixedSet (cycleGraph 5) C).ncard := by
      omega
    have hboundQ : (4 : ℚ) ≤ ((Cᶜ : Set (Fin 5)).ncard : ℚ) +
        ((cliqueMixedSet (cycleGraph 5) C).ncard : ℚ) := by exact_mod_cast hbound'
    linarith
  · rw [hasAntiMatching_iff_exists_pairs]
    let u : Fin 2 → Fin 5 | 0 => 0 | 1 => 1
    let v : Fin 2 → Fin 5 | 0 => 2 | 1 => 3
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [u]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [v]
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide
  · rintro ⟨e⟩
    have hc := Fintype.card_congr e.toEquiv
    simp at hc
  · intro hpack
    have hle := hpack.three_mul_le_natCard
    rw [Nat.card_fin] at hle
    omega

/-- Sharpness witness for `IsVertexConnected ℓ` in Chudnovsky–Seymour: `K₄ ⊔ K₄` has
$\alpha = 2$, $|V| = 8 \ge 6$, $\mathrm{cap}(C) \ge 2$ on all cliques, a `2`-antimatching, and is
not isomorphic to $W_5$, yet is disconnected and admits no seagull packing of size `2`. -/
theorem top_fin_four_sum_chudnovsky_seymour_conn_sharpness :
    let G := (⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))
    G.indepNum = 2 ∧
      3 * 2 ≤ Nat.card (Fin 4 ⊕ Fin 4) ∧
      (∀ C : Set (Fin 4 ⊕ Fin 4), G.IsClique C → (2 : ℚ) ≤ cliqueCapacity G C) ∧
      HasAntiMatching G 2 ∧
      ¬ Nonempty (G ≃g wheelGraph 5) ∧
      ¬ G.IsVertexConnected 2 ∧
      ¬ HasSeagullPacking G 2 := by
  dsimp only
  let G := (⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))
  have hα : G.indepNum = 2 := by
    change ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).indepNum = 2
    rw [indepNum_sum, ← cliqueNum_compl, compl_top, cliqueNum_bot]
  refine ⟨hα, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    have hle4 : C.ncard ≤ 4 := by
      classical
      let Cfin : Finset (Fin 4 ⊕ Fin 4) := (Set.toFinite C).toFinset
      have hCcoe : (Cfin : Set (Fin 4 ⊕ Fin 4)) = C := Set.Finite.coe_toFinset _
      rw [Set.ncard_eq_toFinset_card C (Set.toFinite C)]
      by_cases hL : ∃ i : Fin 4, Sum.inl i ∈ Cfin
      · obtain ⟨i, hi⟩ := hL
        have hsub : Cfin ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
          rcases x with j | j
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · have hne : (Sum.inl i : Fin 4 ⊕ Fin 4) ≠ Sum.inr j := by simp
            exact False.elim (by
              simpa [G] using hC (hCcoe ▸ Finset.mem_coe.mpr hi)
                (hCcoe ▸ Finset.mem_coe.mpr hx) hne)
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      · have hsub : Cfin ⊆ Finset.univ.image Sum.inr := fun x hx ↦ by
          rcases x with j | j
          · exact False.elim (hL ⟨j, hx⟩)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    have hsum : C.ncard + (Cᶜ : Set (Fin 4 ⊕ Fin 4)).ncard = 8 := by
      simpa using Set.ncard_add_ncard_compl C
    have hc4 : (4 : ℚ) ≤ ((Cᶜ : Set (Fin 4 ⊕ Fin 4)).ncard : ℚ) := by
      exact_mod_cast (by omega : 4 ≤ (Cᶜ : Set (Fin 4 ⊕ Fin 4)).ncard)
    linarith [half_ncard_compl_le_cliqueCapacity G C]
  · rw [hasAntiMatching_iff_exists_pairs]
    let u : Fin 2 → Fin 4 ⊕ Fin 4 | 0 => Sum.inl 0 | 1 => Sum.inl 1
    let v : Fin 2 → Fin 4 ⊕ Fin 4 | 0 => Sum.inr 0 | 1 => Sum.inr 1
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [u]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [v]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [u, v]
    · intro i; fin_cases i <;> simp [u, v]
  · rintro ⟨e⟩
    have hc := Fintype.card_congr e.toEquiv
    simp at hc
  · intro hconn
    have hpre := (isVertexConnected_iff.mp hconn).2 (s := ∅) (by simp)
    obtain ⟨w⟩ := hpre ⟨Sum.inl 0, Set.notMem_empty _⟩ ⟨Sum.inr 0, Set.notMem_empty _⟩
    have hadj_sum : ∀ a b : Fin 4 ⊕ Fin 4, G.Adj a b → (a.isLeft ↔ b.isLeft) := fun a b hab ↦ by
      rcases a with i | i <;> rcases b with j | j <;> simp_all [G]
    have hwalk : ∀ {a b : ↥(∅ : Set (Fin 4 ⊕ Fin 4))ᶜ},
        (G.induce (∅ : Set (Fin 4 ⊕ Fin 4))ᶜ).Walk a b → (a.1.isLeft ↔ b.1.isLeft) := by
      intro a b p
      induction p with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hadj_sum _ _ h).trans ih
    have h0 := hwalk w
    simp at h0
  · intro hpack
    have hconn := hpack.isVertexConnected hα.le
    have hpre := (isVertexConnected_iff.mp hconn).2 (s := ∅) (by simp)
    obtain ⟨w⟩ := hpre ⟨Sum.inl 0, Set.notMem_empty _⟩ ⟨Sum.inr 0, Set.notMem_empty _⟩
    have hadj_sum : ∀ a b : Fin 4 ⊕ Fin 4, G.Adj a b → (a.isLeft ↔ b.isLeft) := fun a b hab ↦ by
      rcases a with i | i <;> rcases b with j | j <;> simp_all [G]
    have hwalk : ∀ {a b : ↥(∅ : Set (Fin 4 ⊕ Fin 4))ᶜ},
        (G.induce (∅ : Set (Fin 4 ⊕ Fin 4))ᶜ).Walk a b → (a.1.isLeft ↔ b.1.isLeft) := by
      intro a b p
      induction p with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hadj_sum _ _ h).trans ih
    have h0 := hwalk w
    simp at h0

/-- Sharpness witness for clique capacity in Chudnovsky–Seymour: there exists a `6`-vertex graph
with $\alpha = 2$ that is `2`-vertex-connected, admits a `2`-antimatching, and is not isomorphic
to $W_5$, yet violates the capacity lower bound $\mathrm{cap}_G(C) \ge 2$ and admits no seagull
packing of size `2`. -/
theorem exists_chudnovsky_seymour_cliqueCapacity_sharpness :
    ∃ G : SimpleGraph (Fin 6),
      G.indepNum = 2 ∧
      3 * 2 ≤ Nat.card (Fin 6) ∧
      G.IsVertexConnected 2 ∧
      HasAntiMatching G 2 ∧
      ¬ Nonempty (G ≃g wheelGraph 5) ∧
      ¬ (∀ C : Set (Fin 6), G.IsClique C → (2 : ℚ) ≤ cliqueCapacity G C) ∧
      ¬ HasSeagullPacking G 2 := by
  let rel : Fin 6 → Fin 6 → Bool := fun a b ↦
    a != b &&
      ((a.val < 3 && b.val < 3) ||
        (a.val < 3 && (b.val == 3 || b.val == 4)) ||
        ((a.val == 3 || a.val == 4) && b.val < 3) ||
        (a.val == 5 && (b.val == 3 || b.val == 4)) ||
        ((a.val == 3 || a.val == 4) && b.val == 5))
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun a b ↦ rel a b = true
      symm := ⟨fun a b h ↦ by revert a b h; decide⟩
      loopless := ⟨fun a h ↦ by revert a h; decide⟩ }
  let _ : DecidableRel G.Adj := fun a b ↦ inferInstanceAs (Decidable (rel a b = true))
  refine ⟨G, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hle : s.card ≤ 2 := by
      have hdec : ∀ t : Finset (Fin 6),
          (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ G.Adj x y) → t.card ≤ 2 := by decide
      exact hdec s fun x hx y hy hne ↦ hs.isIndepSet hx hy hne
    have hge : 2 ≤ G.indepNum := by
      have hind : G.IsIndepSet (({3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
        intro a ha b hb hne hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact hne rfl | exact absurd hadj (by decide)
      simpa [Finset.card_pair] using hind.card_le_indepNum
    have hcard_eq : s.card = G.indepNum := hs.card_eq
    omega
  · rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_natCard]; norm_num, fun {s} hs u v ↦ ?_⟩
    have hsub := Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
    have mkR : ∀ {S : Set (Fin 6)} {a b : Fin 6} (ha : a ∈ S) (hb : b ∈ S),
        G.Adj a b → (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
      fun _ _ h ↦ Adj.reachable h
    have h2step : ∀ x a : Fin 6, a ≠ x →
        let base : Fin 6 := if x = 0 then 3 else 0
        base ≠ x ∧
          (a = base ∨ G.Adj a base ∨ ∃ w : Fin 6, w ≠ x ∧ G.Adj a w ∧ G.Adj w base) := by
      decide
    have h2step0 : ∀ z : Fin 6, z = 0 ∨ G.Adj z 0 ∨ ∃ w : Fin 6, G.Adj z w ∧ G.Adj w 0 := by
      decide
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have reach0 : ∀ z (hz : z ∈ (∅ : Set (Fin 6))ᶜ),
          (G.induce (∅ : Set (Fin 6))ᶜ).Reachable ⟨z, hz⟩ ⟨0, Set.notMem_empty 0⟩ := by
        intro z hz
        rcases h2step0 z with rfl | hadj | ⟨w, hzw, hw0⟩
        · exact .refl _
        · exact mkR hz (Set.notMem_empty 0) hadj
        · exact (mkR hz (Set.notMem_empty w) hzw).trans
            (mkR (Set.notMem_empty w) (Set.notMem_empty 0) hw0)
      exact (reach0 u.1 u.2).trans (reach0 v.1 v.2).symm
    · have hseq : s = {x} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hx) (Set.singleton_subset_iff.mpr hx)
      let base : Fin 6 := if x = 0 then 3 else 0
      have hbase_ne : base ≠ x := by
        have h : ∀ y : Fin 6, (if y = 0 then (3 : Fin 6) else 0) ≠ y := by decide
        exact h x
      have hbase_mem : base ∈ sᶜ := by rw [hseq]; exact hbase_ne
      have to_base : ∀ z (hz : z ∈ sᶜ),
          (G.induce sᶜ).Reachable ⟨z, hz⟩ ⟨base, hbase_mem⟩ := by
        intro z hz
        have hzx : z ≠ x := by rw [hseq] at hz; exact hz
        rcases (h2step x z hzx).2 with hzb | hadj | ⟨w, hwx, hzw, hwb⟩
        · simp only [base] at hzb ⊢
          subst hzb
          exact .refl _
        · exact mkR hz hbase_mem hadj
        · have hw_mem : w ∈ sᶜ := by rw [hseq]; exact hwx
          exact (mkR hz hw_mem hzw).trans (mkR hw_mem hbase_mem hwb)
      exact (to_base u.1 u.2).trans (to_base v.1 v.2).symm
  · rw [hasAntiMatching_iff_exists_pairs]
    let u : Fin 2 → Fin 6 | 0 => 3 | 1 => 5
    let v : Fin 2 → Fin 6 | 0 => 4 | 1 => 0
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [u]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [v]
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide
  · rintro ⟨e⟩
    have hdeg : (wheelGraph 5).degree (e 5) = G.degree 5 := e.degree_eq 5
    have hG5 : G.degree 5 = 2 := by decide
    have hW3 : ∀ y : Option (Fin 5), 3 ≤ (wheelGraph 5).degree y := by decide
    have := hW3 (e 5)
    omega
  · intro hall
    let C : Set (Fin 6) := {0, 1, 2}
    have hC : G.IsClique C := by
      intro a ha b hb hne
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    have hcap := hall C hC
    have hmix_empty : cliqueMixedSet G C = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false, mem_cliqueMixedSet_iff]
      rintro ⟨hvC, ⟨c₁, hc₁, hadj₁⟩, ⟨c₂, hc₂, hnadj₂⟩⟩
      fin_cases v
      · exact hvC (by simp [C])
      · exact hvC (by simp [C])
      · exact hvC (by simp [C])
      · rcases hc₂ with rfl | rfl | rfl <;> exact absurd hnadj₂ (by decide)
      · rcases hc₂ with rfl | rfl | rfl <;> exact absurd hnadj₂ (by decide)
      · rcases hc₁ with rfl | rfl | rfl <;> exact absurd hadj₁ (by decide)
    have hcompl_eq : (Cᶜ : Set (Fin 6)) = {3, 4, 5} := by
      ext v; fin_cases v <;> simp [C]
    have hcompl_ncard : (Cᶜ : Set (Fin 6)).ncard = 3 := by
      rw [hcompl_eq, Set.ncard_insert_of_notMem (by decide),
        Set.ncard_pair (by decide : (4 : Fin 6) ≠ 5)]
    have htwo := two_mul_cliqueCapacity G C
    rw [hmix_empty, Set.ncard_empty, hcompl_ncard] at htwo
    norm_num at htwo
    linarith
  · rintro ⟨P, hdisj, hP⟩
    have hkey : ∀ i : Fin 2, ((3 : Fin 6) ∈ P i ∧ (4 : Fin 6) ∈ P i) ∨
        ((5 : Fin 6) ∈ P i ∧ ((3 : Fin 6) ∈ P i ∨ (4 : Fin 6) ∈ P i)) := by
      intro i
      obtain ⟨a, b, c, hac, hab, hbc, hnadj, hPeq⟩ := isSeagull_iff_exists_triple.mp (hP i)
      have hnon : (a = 3 ∧ c = 4) ∨ (a = 4 ∧ c = 3) ∨ a = 5 ∨ c = 5 := by
        fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac |
          exact absurd (by decide : G.Adj _ _) hnadj | simp
      rcases hnon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl
      · exact Or.inl ⟨by simp [hPeq], by simp [hPeq]⟩
      · exact Or.inl ⟨by simp [hPeq], by simp [hPeq]⟩
      · have hb34 : b = 3 ∨ b = 4 := by
          fin_cases b <;> first | exact absurd hab (by decide) | simp
        rcases hb34 with rfl | rfl
        · exact Or.inr ⟨by simp [hPeq], Or.inl (by simp [hPeq])⟩
        · exact Or.inr ⟨by simp [hPeq], Or.inr (by simp [hPeq])⟩
      · have hb34 : b = 3 ∨ b = 4 := by
          fin_cases b <;> first | exact absurd hbc (by decide) | simp
        rcases hb34 with rfl | rfl
        · exact Or.inr ⟨by simp [hPeq], Or.inl (by simp [hPeq])⟩
        · exact Or.inr ⟨by simp [hPeq], Or.inr (by simp [hPeq])⟩
    have hdisj01 : Disjoint (P 0) (P 1) := hdisj (by decide : (0 : Fin 2) ≠ 1)
    rcases hkey 0 with ⟨h03, h04⟩ | ⟨h05, h034⟩
    · rcases hkey 1 with ⟨h13, _⟩ | ⟨_, h13 | h14⟩
      · exact Set.disjoint_left.mp hdisj01 h03 h13
      · exact Set.disjoint_left.mp hdisj01 h03 h13
      · exact Set.disjoint_left.mp hdisj01 h04 h14
    · rcases hkey 1 with ⟨h13, h14⟩ | ⟨h15, _⟩
      · rcases h034 with h03 | h04
        · exact Set.disjoint_left.mp hdisj01 h03 h13
        · exact Set.disjoint_left.mp hdisj01 h04 h14
      · exact Set.disjoint_left.mp hdisj01 h05 h15

end BaseCasesAndSharpness

/-! ### 2. Blasiak's Connectivity Theorem and Corollaries -/

section BlasiakPillar

private lemma adj_of_not_adj_of_not_adj_of_indepNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : ¬ G.Adj x y) (hnyz : ¬ G.Adj y z) : G.Adj x z := by
  classical
  by_contra hnxz
  have hInd : G.IsIndepSet (({x, y, z} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · exact hnxy hadj
    · exact hnxz hadj
    · exact hnxy hadj.symm
    · exact hab rfl
    · exact hnyz hadj
    · exact hnxz hadj.symm
    · exact hnyz hadj.symm
    · exact hab rfl
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hle := hInd.card_le_indepNum
  omega

private lemma hasCliqueMinor_of_cut_clique {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ} {A B S S' : Finset V}
    (hA_cl : G.IsClique (A : Set V)) (hB_cl : G.IsClique (B : Set V))
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hpart : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x ∈ S)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hS'sub : S' ⊆ S) (hcomp : ∀ s ∈ S', ∀ a ∈ A, G.Adj s a)
    (hmin : ∀ S₀ : Finset V, S₀.card < S.card → (G.induce (S₀ : Set V)ᶜ).Preconnected)
    (hS_lt : S.card < m) (hsum_ge : 2 * m - 1 ≤ A.card + B.card + S.card)
    (hAS' : m ≤ A.card + S'.card) :
    G.HasCliqueMinor m := by
  classical
  cases nonempty_fintype V
  by_cases hmA : m ≤ A.card
  · have hAnc : m ≤ (A : Set V).ncard := by rwa [Set.ncard_coe_finset]
    exact hasCliqueMinor_of_isClique_of_le_ncard hA_cl hAnc
  · set t := m - A.card
    have ht_pos : 1 ≤ t := by omega
    have ht_le_S' : t ≤ S'.card := by omega
    have ht_le_B : t ≤ B.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht_le_S'
    have hTS : T ⊆ S := hTsub.trans hS'sub
    let nbrB : ↥T → Finset V := fun s ↦ B.filter (fun b ↦ G.Adj s.1 b)
    have hhall : ∀ Z : Finset ↥T, Z.card ≤ (Z.biUnion nbrB).card := by
      intro Z
      by_contra! hlt
      set N₀ := Z.biUnion nbrB
      set Z_V := Z.image Subtype.val
      have hN₀_sub : N₀ ⊆ B := by
        intro b hb
        obtain ⟨s, _, hbs⟩ := Finset.mem_biUnion.mp hb
        exact (Finset.mem_filter.mp hbs).1
      have hZ_V_sub : Z_V ⊆ S := fun x hx ↦ by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
        exact hTS s.2
      have hZ_V_card : Z_V.card = Z.card :=
        Finset.card_image_of_injective Z Subtype.val_injective
      let S_cut : Finset V := (S \ Z_V) ∪ N₀
      have hScut_lt : S_cut.card < S.card := by
        have h1 : S_cut.card ≤ (S \ Z_V).card + N₀.card := Finset.card_union_le _ _
        have h2 := Finset.card_sdiff_of_subset hZ_V_sub
        have h3 : Z_V.card ≤ S.card := Finset.card_le_card hZ_V_sub
        omega
      have hpre := hmin S_cut hScut_lt
      have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z₀, hz₀⟩ := hZ_ne
      have hz₀_mem : z₀.1 ∈ (S_cut : Set V)ᶜ := by
        simp only [S_cut, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
          Finset.mem_sdiff, not_or, not_and, not_not]
        refine ⟨fun _ ↦ Finset.mem_image_of_mem _ hz₀, fun hN ↦ ?_⟩
        exact Finset.disjoint_left.mp hBS (hN₀_sub hN) (hTS z₀.2)
      have hB_diff_ne : (B \ N₀).Nonempty := by
        rw [← Finset.card_pos]
        have hZ_le_T : Z.card ≤ T.card := by
          simpa only [Finset.card_univ, Fintype.card_coe] using Finset.card_le_univ Z
        have hN₀_lt_B : N₀.card < B.card := by omega
        rw [Finset.card_sdiff_of_subset hN₀_sub]
        omega
      obtain ⟨b₀, hb₀⟩ := hB_diff_ne
      obtain ⟨hb₀B, hb₀N⟩ := Finset.mem_sdiff.mp hb₀
      have hb₀_mem : b₀ ∈ (S_cut : Set V)ᶜ := by
        simp only [S_cut, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
          Finset.mem_sdiff, not_or, not_and]
        exact ⟨fun hbS _ ↦ Finset.disjoint_left.mp hBS hb₀B hbS, hb₀N⟩
      obtain ⟨w⟩ := hpre ⟨z₀.1, hz₀_mem⟩ ⟨b₀, hb₀_mem⟩
      have hstay : ∀ {p q : ↥(S_cut : Set V)ᶜ},
          (G.induce (S_cut : Set V)ᶜ).Walk p q →
          (p.1 ∈ A ∨ p.1 ∈ Z_V) → (q.1 ∈ A ∨ q.1 ∈ Z_V) := by
        intro p q walk hp
        induction walk with
        | nil => exact hp
        | @cons u v r huv _ ih =>
          refine ih ?_
          have hadj : G.Adj u.1 v.1 := huv
          have hv_not : v.1 ∉ S_cut := v.2
          rcases hpart v.1 with hvA | hvB | hvS
          · exact Or.inl hvA
          · exfalso
            have hvN : v.1 ∉ N₀ := fun hN ↦ hv_not (Finset.mem_union_right _ hN)
            rcases hp with huA | huZ
            · exact hno u.1 huA v.1 hvB hadj
            · obtain ⟨z, hz, hzu⟩ := Finset.mem_image.mp huZ
              exact hvN (Finset.mem_biUnion.mpr
                ⟨z, hz, Finset.mem_filter.mpr ⟨hvB, hzu ▸ hadj⟩⟩)
          · right
            by_contra hvZ
            exact hv_not (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS, hvZ⟩))
      rcases hstay w (Or.inr (Finset.mem_image_of_mem _ hz₀)) with hb₀A | hb₀Z
      · exact Finset.disjoint_left.mp hAB hb₀A hb₀B
      · exact Finset.disjoint_left.mp hBS hb₀B (hZ_V_sub hb₀Z)
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' nbrB).mp hhall
    have hg_B : ∀ s : ↥T, g s ∈ B := fun s ↦ (Finset.mem_filter.mp (hg_mem s)).1
    have hg_adj : ∀ s : ↥T, G.Adj s.1 (g s) := fun s ↦ (Finset.mem_filter.mp (hg_mem s)).2
    let B_model : ↥A ⊕ ↥T → Set V
      | .inl a => {a.1}
      | .inr s => {s.1, g s}
    have hmodel : (⊤ : SimpleGraph (↥A ⊕ ↥T)).IsMinorModel G B_model := by
      rw [isMinorModel_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (a | s)
        · exact ⟨a.1, Set.mem_singleton _⟩
        · exact ⟨s.1, Set.mem_insert _ _⟩
      · rintro (a | s)
        · rw [connected_iff]
          exact ⟨Preconnected.of_subsingleton, ⟨⟨a.1, rfl⟩⟩⟩
        · rw [connected_iff]
          have hreach : ∀ x : ↥(B_model (.inr s)),
              (G.induce (B_model (.inr s))).Reachable ⟨s.1, Set.mem_insert _ _⟩ x := fun x ↦ by
            rcases x.2 with hx | hx
            · have hx' : x = ⟨s.1, Set.mem_insert _ _⟩ := Subtype.ext hx
              rw [hx']
            · have hx' : x = ⟨g s, Set.mem_insert_of_mem _ rfl⟩ := Subtype.ext hx
              rw [hx']
              exact Adj.reachable (show (G.induce (B_model (.inr s))).Adj
                ⟨s.1, Set.mem_insert _ _⟩ ⟨g s, Set.mem_insert_of_mem _ rfl⟩ from hg_adj s)
          exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨s.1, Set.mem_insert _ _⟩⟩⟩
      · rintro (a₁ | s₁) (a₂ | s₂) hne
        · rw [Set.disjoint_singleton]
          exact fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
        · rw [Set.disjoint_singleton_left]
          rintro (h1 | h2)
          · exact Finset.disjoint_left.mp hAS a₁.2 (h1 ▸ hTS s₂.2)
          · exact Finset.disjoint_left.mp hAB a₁.2 (h2 ▸ hg_B s₂)
        · rw [Set.disjoint_singleton_right]
          rintro (h1 | h2)
          · exact Finset.disjoint_left.mp hAS a₂.2 (h1 ▸ hTS s₁.2)
          · exact Finset.disjoint_left.mp hAB a₂.2 (h2 ▸ hg_B s₁)
        · have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg Sum.inr h)
          rw [Set.disjoint_left]
          rintro x (rfl | rfl) (hx | hx)
          · exact hsne (Subtype.ext hx)
          · exact Finset.disjoint_left.mp hBS (hx ▸ hg_B s₂) (hTS s₁.2)
          · exact Finset.disjoint_left.mp hBS (hg_B s₁) (hx ▸ hTS s₂.2)
          · exact hsne (hg_inj hx)
      · rintro (a₁ | s₁) (a₂ | s₂) hadj
        · have hane : a₁.1 ≠ a₂.1 := fun h ↦ hadj.ne (congrArg Sum.inl (Subtype.ext h))
          exact ⟨a₁.1, rfl, a₂.1, rfl, hA_cl a₁.2 a₂.2 hane⟩
        · exact ⟨a₁.1, rfl, s₂.1, Set.mem_insert _ _,
            (hcomp s₂.1 (hTsub s₂.2) a₁.1 a₁.2).symm⟩
        · exact ⟨s₁.1, Set.mem_insert _ _, a₂.1, rfl,
            hcomp s₁.1 (hTsub s₁.2) a₂.1 a₂.2⟩
        · have hsne : s₁ ≠ s₂ := fun h ↦ hadj.ne (congrArg Sum.inr h)
          exact ⟨g s₁, Set.mem_insert_of_mem _ rfl, g s₂, Set.mem_insert_of_mem _ rfl,
            hB_cl (hg_B s₁) (hg_B s₂) (hg_inj.ne hsne)⟩
    have hcard_eq : Fintype.card (Fin m) = Fintype.card (↥A ⊕ ↥T) := by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, hTcard, t]
      omega
    let iso : (⊤ : SimpleGraph (Fin m)) ≃g (⊤ : SimpleGraph (↥A ⊕ ↥T)) :=
      ⟨Fintype.equivOfCardEq hcard_eq, by simp⟩
    rw [hasCliqueMinor_iff]
    exact iso.isMinor_congr_left.mpr ((isMinor_iff _ _).mpr ⟨B_model, hmodel⟩)

/-- **Blasiak's Connectivity Theorem** (J. Blasiak, *J. Combin. Theory Ser. B* **97** (2007),
no. 6, 1056–1073, Theorem 1.3): every finite simple graph `G` with $\alpha(G) \le 2$ that is not
$\lceil |V|/2 \rceil$-vertex-connected contains $K_{\lceil |V|/2 \rceil}$ as a minor. -/
theorem hasCliqueMinor_half_of_not_isVertexConnected_of_indepNum_le_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hconn : ¬ G.IsVertexConnected (((Nat.card V + 1) / 2 : ℕ) : ℕ∞)) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  classical
  set n := Nat.card V
  set m := (n + 1) / 2
  by_cases hn2 : n ≤ 2
  · by_cases hn0 : n = 0
    · rw [show m = 0 by omega, hasCliqueMinor_iff]
      exact IsMinor.of_injective_of_adj (f := Fin.elim0) (fun i ↦ i.elim0) fun i ↦ i.elim0
    · have hpos : 0 < Nat.card V := by omega
      obtain ⟨v⟩ := (Nat.card_pos_iff.mp hpos).1
      rw [show m = 1 by omega, hasCliqueMinor_iff]
      exact IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v)
        (Function.injective_of_subsingleton _) fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  · cases nonempty_fintype V
    have hn3 : 3 ≤ n := by omega
    have hm2 : 2 ≤ m := by omega
    have h2m_le : 2 * m - 1 ≤ n := by omega
    have hm1_le : m + 1 ≤ n := by omega
    have hcard_enat : ((m : ℕ∞) + 1) ≤ ENat.card V := by
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast hm1_le
    rw [isVertexConnected_iff] at hconn
    push Not at hconn
    obtain ⟨S₀, hS₀_encard, hS₀_not⟩ := hconn hcard_enat
    let S₀fin : Finset V := (Set.toFinite S₀).toFinset
    have hS₀_eq : (S₀fin : Set V) = S₀ := Set.Finite.coe_toFinset _
    have hS₀_card : S₀fin.card < m := by
      rw [← Set.ncard_coe_finset, hS₀_eq]
      rw [← (Set.toFinite S₀).cast_ncard_eq] at hS₀_encard
      exact_mod_cast hS₀_encard
    have hex : ∃ k : ℕ, ∃ S : Finset V,
        S.card = k ∧ ¬ (G.induce (S : Set V)ᶜ).Preconnected :=
      ⟨S₀fin.card, S₀fin, rfl, hS₀_eq ▸ hS₀_not⟩
    set k := Nat.find hex
    obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hex
    have hk_lt : k < m := (Nat.find_min' hex ⟨S₀fin, rfl, hS₀_eq ▸ hS₀_not⟩).trans_lt hS₀_card
    have hS_lt : S.card < m := hScard ▸ hk_lt
    have hmin : ∀ S' : Finset V, S'.card < S.card → (G.induce (S' : Set V)ᶜ).Preconnected := by
      intro S' hS'
      by_contra hnot'
      exact Nat.lt_irrefl _ ((Nat.find_min' hex ⟨S', rfl, hnot'⟩).trans_lt (hScard ▸ hS'))
    rw [Preconnected] at hSnot
    push Not at hSnot
    obtain ⟨u₀, v₀, hnotreach⟩ := hSnot
    let A : Finset V := Finset.univ.filter fun x ↦
      ∃ hx : x ∈ (S : Set V)ᶜ, (G.induce (S : Set V)ᶜ).Reachable u₀ ⟨x, hx⟩
    let B : Finset V := (Finset.univ \ S) \ A
    have hAS : Disjoint A S := Finset.disjoint_left.mpr fun x hxA hxS ↦ by
      obtain ⟨hx_c, _⟩ := (Finset.mem_filter.mp hxA).2
      exact hx_c hxS
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
      (Finset.mem_sdiff.mp hxB).2 hxA
    have hBS : Disjoint B S := Finset.disjoint_left.mpr fun x hxB hxS ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxB).1).2 hxS
    have hpart : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x ∈ S := fun x ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr (Or.inr hxS)
      · by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩, hxA⟩))
    have hu₀A : u₀.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, Reachable.refl u₀⟩
    have hv₀B : v₀.1 ∈ B := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v₀.2⟩, fun hvA ↦ ?_⟩
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hvA).2
      exact hnotreach hr
    have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨ha_c, hr⟩ := (Finset.mem_filter.mp ha).2
      have hb_c : b ∈ (S : Set V)ᶜ := fun hbS ↦ Finset.disjoint_left.mp hBS hb hbS
      have hreach_b : (G.induce (S : Set V)ᶜ).Reachable u₀ ⟨b, hb_c⟩ :=
        hr.trans (Adj.reachable
          (show (G.induce (S : Set V)ᶜ).Adj ⟨a, ha_c⟩ ⟨b, hb_c⟩ from hadj))
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_c, hreach_b⟩)
    have hA_cl : G.IsClique (A : Set V) :=
      isClique_of_forall_not_adj hα (z := v₀.1)
        (fun hvA ↦ Finset.disjoint_left.mp hAB hvA hv₀B)
        (fun a ha ↦ hno a ha v₀.1 hv₀B)
    have hB_cl : G.IsClique (B : Set V) :=
      isClique_of_forall_not_adj hα (z := u₀.1)
        (fun huB ↦ Finset.disjoint_left.mp hAB hu₀A huB)
        (fun b hb hadj ↦ hno u₀.1 hu₀A b hb hadj.symm)
    have hsum_eq : A.card + B.card + S.card = n := by
      have hunion : A ∪ B ∪ S = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart x with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hAB_S : Disjoint (A ∪ B) S := Finset.disjoint_union_left.mpr ⟨hAS, hBS⟩
      rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hAB_S, hunion,
        Finset.card_univ, ← Nat.card_eq_fintype_card]
    let S_A : Finset V := S.filter (fun s ↦ ∀ a ∈ A, G.Adj s a)
    let S_B : Finset V := S \ S_A
    have hS_A_sub : S_A ⊆ S := Finset.filter_subset _ _
    have hS_B_sub : S_B ⊆ S := Finset.sdiff_subset
    have hS_sum : S_A.card + S_B.card = S.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hS_A_sub
    have hS_B_comp : ∀ s ∈ S_B, ∀ b ∈ B, G.Adj s b := by
      intro s hs b hb
      obtain ⟨hsS, hs_notA⟩ := Finset.mem_sdiff.mp hs
      have hex_a : ∃ a ∈ A, ¬ G.Adj s a := by
        by_contra! hall
        exact hs_notA (Finset.mem_filter.mpr ⟨hsS, hall⟩)
      obtain ⟨a, haA, hnsa⟩ := hex_a
      have hsa : s ≠ a := fun h ↦ Finset.disjoint_left.mp hAS haA (h ▸ hsS)
      have hsb : s ≠ b := fun h ↦ Finset.disjoint_left.mp hBS hb (h ▸ hsS)
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hb)
      exact adj_of_not_adj_of_not_adj_of_indepNum_le_two hα hsa hsb hab hnsa (hno a haA b hb)
    have hsplit : m ≤ A.card + S_A.card ∨ m ≤ B.card + S_B.card := by omega
    rcases hsplit with hA_side | hB_side
    · exact hasCliqueMinor_of_cut_clique hA_cl hB_cl hAB hAS hBS hpart hno
        hS_A_sub (fun s hs ↦ (Finset.mem_filter.mp hs).2) hmin hS_lt (by omega) hA_side
    · exact hasCliqueMinor_of_cut_clique hB_cl hA_cl hAB.symm hBS hAS
        (fun x ↦ by rcases hpart x with h | h | h <;> tauto)
        (fun b hb a ha hadj ↦ hno a ha b hb hadj.symm)
        hS_B_sub hS_B_comp hmin hS_lt (by omega) hB_side

/-- Contrapositive connectivity form of Blasiak's theorem: every finite simple graph with
$\alpha(G) \le 2$ containing no $K_{\lceil |V|/2 \rceil}$-minor is
$\lceil |V|/2 \rceil$-vertex-connected. -/
theorem isVertexConnected_half_of_indepNum_le_two_of_not_hasCliqueMinor
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hnot : ¬ G.HasCliqueMinor ((Nat.card V + 1) / 2)) :
    G.IsVertexConnected (((Nat.card V + 1) / 2 : ℕ) : ℕ∞) :=
  by_contra fun hconn ↦
    hnot (hasCliqueMinor_half_of_not_isVertexConnected_of_indepNum_le_two hα hconn)

/-- Complete-split minor exclusion implies $\lceil |V|/2 \rceil$-vertex-connectivity under
$\alpha(G) \le 2$. -/
theorem isVertexConnected_half_of_indepNum_le_two_of_not_isMinor_completeSplitGraph
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) {ℓ : ℕ}
    (hℓ : ℓ ≤ (Nat.card V + 1) / 2)
    (hnot : ¬ (completeSplitGraph ℓ ((Nat.card V + 1) / 2 - ℓ)).IsMinor G) :
    G.IsVertexConnected (((Nat.card V + 1) / 2 : ℕ) : ℕ∞) :=
  isVertexConnected_half_of_indepNum_le_two_of_not_hasCliqueMinor hα fun hmin ↦
    hnot (hmin.isMinor_completeSplitGraph (by omega))

end BlasiakPillar

/-! ### 3. Chudnovsky–Seymour Seagull Packing Theorem (`megatheorem`) and Odd-Order Corollaries -/

section ChudnovskySeymourPillar

/-- **Chudnovsky–Seymour Seagull Packing Theorem** (M. Chudnovsky and P. Seymour,
*Combinatorica* **32** (2012), no. 3, 251–282, Theorem 1.4): let `G` be a finite simple graph with
$\alpha(G) \le 2$ and let $\ell \ge 0$ be an integer such that if $\ell = 2$ then `G` is not
isomorphic to the five-wheel `wheelGraph 5`. If $|V| \ge 3\ell$, `G` is $\ell$-vertex-connected,
every clique `C` has capacity $\mathrm{cap}_G(C) \ge \ell$, and `G` admits an anti-matching of
size $\ell$, then `G` has a seagull packing of size $\ell$. -/
megatheorem hasSeagullPacking_of_indepNum_le_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {ℓ : ℕ} (hW5 : ℓ = 2 → ¬ Nonempty (G ≃g wheelGraph 5))
    (hcard : 3 * ℓ ≤ Nat.card V) (hconn : G.IsVertexConnected ℓ)
    (hcap : ∀ C : Set V, G.IsClique C → (ℓ : ℚ) ≤ cliqueCapacity G C)
    (hanti : HasAntiMatching G ℓ) :
    HasSeagullPacking G ℓ

/-- Full Chudnovsky–Seymour characterization of seagull packings on nonempty finite graphs with
$\alpha(G) \le 2$ (when $\ell = 2$, assuming `G` is not isomorphic to `wheelGraph 5`). -/
@[megatheorem_corollary]
theorem hasSeagullPacking_iff_of_indepNum_le_two
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {ℓ : ℕ} (hW5 : ℓ = 2 → ¬ Nonempty (G ≃g wheelGraph 5)) :
    HasSeagullPacking G ℓ ↔
      3 * ℓ ≤ Nat.card V ∧ G.IsVertexConnected ℓ ∧
        (∀ C : Set V, G.IsClique C → (ℓ : ℚ) ≤ cliqueCapacity G C) ∧
        HasAntiMatching G ℓ :=
  ⟨fun hpack ↦ hpack.necessity hα,
    fun ⟨hcard, hconn, hcap, hanti⟩ ↦
      hasSeagullPacking_of_indepNum_le_two hα hW5 hcard hconn hcap hanti⟩

private lemma isClique_image_of_isClique_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {K : Set ↥S} (hK : (G.induce S).IsClique K) : G.IsClique (Subtype.val '' K) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact hK ha hb (fun h ↦ hab (congrArg Subtype.val h))

private lemma preconnected_compl_of_anticomplete {V : Type*} {G : SimpleGraph V}
    {K : Set V} (hK : K.Nonempty) (hKc : (Kᶜ : Set V).Nonempty)
    (hno : ∀ v ∈ Kᶜ, ∀ k ∈ K, ¬ G.Adj v k) : ¬ G.Preconnected := by
  intro hpre
  obtain ⟨x, hx⟩ := hK
  obtain ⟨y, hy⟩ := hKc
  obtain ⟨p⟩ := hpre x y
  have aux : ∀ {a b : V} (q : G.Walk a b), a ∈ K → b ∉ K → False := by
    intro a b q ha hb
    induction q with
    | nil => exact hb ha
    | @cons u v w huv q' ih =>
      by_cases hv : v ∈ K
      · exact ih hv hb
      · exact hno v hv u ha huv.symm
  exact aux p hx hy

/-- **Chudnovsky–Seymour Odd-Order Clique-Minor Theorem** (M. Chudnovsky and P. Seymour,
*Combinatorica* **32** (2012), no. 3, 251–282, Theorem 1.5): every finite simple graph `G` of odd
order $n$ with $\alpha(G) \le 2$ and $4\omega(G) \ge n + 3$ contains $K_{\lceil n/2 \rceil}$ as
a minor. -/
@[megatheorem_corollary]
theorem hasCliqueMinor_half_of_odd_of_indepNum_le_two_of_le_four_mul_cliqueNum
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hodd : Odd (Nat.card V)) (hω : Nat.card V + 3 ≤ 4 * G.cliqueNum) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  classical
  set n := Nat.card V
  set m := (n + 1) / 2
  obtain ⟨k, hk⟩ := hodd
  have hm_eq : m = k + 1 := by omega
  have hn_eq : n = 2 * m - 1 := by omega
  have hm_pos : 1 ≤ m := by omega
  by_cases hconn : G.IsVertexConnected m
  · by_cases hmω : m ≤ G.cliqueNum
    · obtain ⟨Cfin, hC⟩ := G.exists_isNClique_cliqueNum
      have hC' : (Cfin : Set V).ncard = G.cliqueNum := by
        rw [Set.ncard_coe_finset, hC.card_eq]
      exact hasCliqueMinor_of_isClique_of_le_ncard hC.isClique (hC' ▸ hmω)
    · obtain ⟨Cfin, hC⟩ := G.exists_isNClique_cliqueNum
      let C : Set V := Cfin
      have hCcard : C.ncard = G.cliqueNum := by
        rw [Set.ncard_coe_finset, hC.card_eq]
      set ℓ := m - G.cliqueNum
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hm_ge : 2 * ℓ + 1 ≤ m := by omega
      have hω_ge : 2 ≤ G.cliqueNum := by omega
      let G' := G.induce Cᶜ
      have hα' : G'.indepNum ≤ 2 := (Embedding.indepNum_le (Embedding.induce Cᶜ)).trans hα
      have hcard' : Nat.card ↥Cᶜ = m + ℓ - 1 := by
        have hsum := Set.ncard_add_ncard_compl C
        rw [hCcard] at hsum
        rw [Nat.card_coe_set_eq]
        omega
      have h3ℓ : 3 * ℓ ≤ Nat.card ↥Cᶜ := by omega
      have hconn' : G'.IsVertexConnected ℓ := by
        have hconn_add : G.IsVertexConnected ((ℓ + G.cliqueNum : ℕ) : ℕ∞) := by
          rw [show ℓ + G.cliqueNum = m by omega]; exact hconn
        exact IsVertexConnected.induce_compl_of_ncard_le hconn_add (hCcard ▸ le_rfl)
      have hanti' : HasAntiMatching G' ℓ := by
        have hω' : G'.cliqueNum ≤ G.cliqueNum := G.cliqueNum_induce_le Cᶜ
        exact HasAntiMatching.of_cliqueNum_add_two_mul_lt hℓ_pos (by omega)
      have hcap' : ∀ K : Set ↥Cᶜ, G'.IsClique K → (ℓ : ℚ) ≤ cliqueCapacity G' K := by
        intro K hK
        let Kfin : Finset ↥Cᶜ := (Set.toFinite K).toFinset
        have hKcoe : (Kfin : Set ↥Cᶜ) = K := Set.Finite.coe_toFinset _
        have hK_le : K.ncard ≤ G.cliqueNum := by
          rw [Set.ncard_eq_toFinset_card K (Set.toFinite K)]
          exact (hKcoe ▸ hK).card_le_cliqueNum.trans (G.cliqueNum_induce_le Cᶜ)
        have hsumK : K.ncard + (Kᶜ : Set ↥Cᶜ).ncard = Nat.card ↥Cᶜ := Set.ncard_add_ncard_compl K
        have htwo := two_mul_cliqueCapacity G' K
        by_cases hKc_ge : 2 * ℓ ≤ (Kᶜ : Set ↥Cᶜ).ncard
        · have hKcQ : ((2 * ℓ : ℕ) : ℚ) ≤ ((Kᶜ : Set ↥Cᶜ).ncard : ℚ) := by
            exact_mod_cast hKc_ge
          have hmixQ : (0 : ℚ) ≤ ((cliqueMixedSet G' K).ncard : ℚ) := Nat.cast_nonneg _
          push_cast at hKcQ
          linarith
        · have hK_eq : K.ncard = G.cliqueNum := by omega
          have hKc_eq : (Kᶜ : Set ↥Cᶜ).ncard = 2 * ℓ - 1 := by omega
          by_cases hmix_pos : 1 ≤ (cliqueMixedSet G' K).ncard
          · have hKcQ : ((2 * ℓ - 1 : ℕ) : ℚ) ≤ ((Kᶜ : Set ↥Cᶜ).ncard : ℚ) := by
              exact_mod_cast hKc_eq.ge
            have hmixQ : (1 : ℚ) ≤ ((cliqueMixedSet G' K).ncard : ℚ) := by
              exact_mod_cast hmix_pos
            have h2ℓ : (2 * ℓ - 1 : ℕ) + 1 = 2 * ℓ := by omega
            have hsum_nat : (Kᶜ : Set ↥Cᶜ).ncard + (cliqueMixedSet G' K).ncard ≥ 2 * ℓ := by omega
            have hsumQ : ((2 * ℓ : ℕ) : ℚ) ≤
                ((Kᶜ : Set ↥Cᶜ).ncard : ℚ) + ((cliqueMixedSet G' K).ncard : ℚ) := by
              exact_mod_cast hsum_nat
            push_cast at hsumQ
            linarith
          · exfalso
            have hmix0 : (cliqueMixedSet G' K).ncard = 0 := by omega
            have hmix_empty : cliqueMixedSet G' K = ∅ :=
              (Set.ncard_eq_zero (Set.toFinite _)).mp hmix0
            have hno_anti : ∀ v ∈ (Kᶜ : Set ↥Cᶜ), ∀ k ∈ K, ¬ G'.Adj v k := by
              intro v hvK
              have hvU : v ∈ cliqueUnmixedSet G' K := by
                have hv_union : v ∈ cliqueMixedSet G' K ∪ cliqueUnmixedSet G' K :=
                  (cliqueMixedSet_union_cliqueUnmixedSet G' K).symm ▸ hvK
                rw [hmix_empty, Set.empty_union] at hv_union
                exact hv_union
              rcases (mem_cliqueUnmixedSet_iff.mp hvU).2 with hcomp | hanti
              · exfalso
                let Kv : Finset V := insert v.1 (Kfin.image Subtype.val)
                have hv_not_K : v.1 ∉ (Kfin.image Subtype.val : Finset V) := by
                  simp only [Finset.mem_image, not_exists, not_and]
                  intro a ha hae
                  exact hvK (hKcoe ▸ (Subtype.ext hae ▸ ha))
                have hKv_cl : G.IsClique (Kv : Set V) := by
                  intro x hx y hy hxy
                  simp only [Kv, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
                    Set.mem_image, Finset.mem_coe] at hx hy
                  rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
                  · exact absurd rfl hxy
                  · exact hcomp b (hKcoe ▸ hb)
                  · exact (hcomp a (hKcoe ▸ ha)).symm
                  · exact isClique_image_of_isClique_induce hK
                      ⟨a, hKcoe ▸ ha, rfl⟩ ⟨b, hKcoe ▸ hb, rfl⟩ hxy
                have hKv_card : Kv.card = G.cliqueNum + 1 := by
                  rw [Finset.card_insert_of_notMem hv_not_K,
                    Finset.card_image_of_injective _ Subtype.val_injective,
                    ← Set.ncard_eq_toFinset_card K (Set.toFinite K), hK_eq]
                have hle_ω := hKv_cl.card_le_cliqueNum
                omega
              · exact hanti
            have hKne : K.Nonempty := (Set.ncard_pos (Set.toFinite K)).mp (by omega)
            have hKcne : (Kᶜ : Set ↥Cᶜ).Nonempty :=
              (Set.ncard_pos (Set.toFinite _)).mp (by omega)
            have hnpre := preconnected_compl_of_anticomplete hKne hKcne hno_anti
            exact hnpre (hconn'.preconnected (by positivity))
      by_cases hW5 : ℓ = 2 ∧ Nonempty (G' ≃g wheelGraph 5)
      · obtain ⟨hℓ2, hiso⟩ := hW5
        have h6 : Nat.card ↥Cᶜ = 6 := by
          have := Nat.card_congr hiso.some.toEquiv
          simpa using this
        have hm5 : m = 5 := by omega
        have hC3 : C.ncard = 3 := by omega
        rw [hm5]
        exact hasCliqueMinor_five_of_isClique_three_of_indepNum_le_two_of_compl_iso_wheelGraph_five
          hα hC.isClique hC3 hiso
      · obtain ⟨P', hdisj', hP'⟩ :=
          hasSeagullPacking_of_indepNum_le_two hα' (fun hℓ2 hiso ↦ hW5 ⟨hℓ2, hiso⟩)
            h3ℓ hconn' hcap' hanti'
        let P : Fin ℓ → Set V := fun i ↦ Subtype.val '' P' i
        have hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)) :=
          fun _ _ hij ↦ Set.disjoint_image_of_injective Subtype.val_injective (hdisj' hij)
        have hP : ∀ i, IsSeagull G (P i) := fun i ↦ isSeagull_induce_iff.mp (hP' i)
        have hCdisj : ∀ i, Disjoint C (P i) := fun i ↦
          Set.disjoint_left.mpr fun _ hxC ⟨y, _, hy⟩ ↦ y.2 (hy ▸ hxC)
        have hm' := hasCliqueMinor_add_of_hasSeagullPacking_of_isClique hα hdisj hP
          hC.isClique hCcard hCdisj
        rwa [show G.cliqueNum + ℓ = m by omega] at hm'
  · exact hasCliqueMinor_half_of_not_isVertexConnected_of_indepNum_le_two hα hconn

/-- **Odd-order seagull existence criterion**: if `G` is an odd-order finite simple graph with
$\alpha(G) \le 2$, $\omega(G) < \lceil |V|/2 \rceil$, and `G` is
$\lceil (|V| - 1)/4 \rceil$-vertex-connected, then for every $\ell \ge 0$ with $4\ell + 1 \le |V|$,
`G` has a seagull packing of size $\ell$. -/
@[megatheorem_corollary]
theorem hasSeagullPacking_of_indepNum_le_two_of_odd_of_cliqueNum_lt
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hω : G.cliqueNum < (Nat.card V + 1) / 2)
    (hconn : G.IsVertexConnected (((Nat.card V + 2) / 4 : ℕ) : ℕ∞))
    (hodd : Odd (Nat.card V)) {ℓ : ℕ} (hℓ : 4 * ℓ + 1 ≤ Nat.card V) :
    HasSeagullPacking G ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · exact hasSeagullPacking_zero G
  · obtain ⟨k, hk⟩ := hodd
    have hW5 : ℓ = 2 → ¬ Nonempty (G ≃g wheelGraph 5) := fun _ ⟨e⟩ ↦ by
      have h6 : Nat.card V = 6 := by
        have := Nat.card_congr e.toEquiv
        simpa using this
      omega
    have hcard : 3 * ℓ ≤ Nat.card V := by omega
    have hℓ_le : (ℓ : ℕ∞) ≤ (((Nat.card V + 2) / 4 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : ℓ ≤ (Nat.card V + 2) / 4)
    have hconn' : G.IsVertexConnected ℓ := hconn.anti hℓ_le
    have hcap : ∀ C : Set V, G.IsClique C → (ℓ : ℚ) ≤ cliqueCapacity G C := by
      intro C hC
      classical
      let Cfin : Finset V := (Set.toFinite C).toFinset
      have hCcoe : (Cfin : Set V) = C := Set.Finite.coe_toFinset _
      have hCle : C.ncard ≤ G.cliqueNum := by
        rw [Set.ncard_eq_toFinset_card C (Set.toFinite C)]
        exact (hCcoe ▸ hC).card_le_cliqueNum
      have hsum := Set.ncard_add_ncard_compl C
      have h2ℓ : 2 * ℓ ≤ (Cᶜ : Set V).ncard := by omega
      have h2ℓQ : ((2 * ℓ : ℕ) : ℚ) ≤ ((Cᶜ : Set V).ncard : ℚ) := by exact_mod_cast h2ℓ
      push_cast at h2ℓQ
      linarith [half_ncard_compl_le_cliqueCapacity G C]
    have hanti : HasAntiMatching G ℓ :=
      HasAntiMatching.of_cliqueNum_add_two_mul_lt hℓ_pos (by omega)
    exact hasSeagullPacking_of_indepNum_le_two hα hW5 hcard hconn' hcap hanti

end ChudnovskySeymourPillar

end PaperLib.SimpleGraph
