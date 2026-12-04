module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.GraphMinor.Contraction
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Mader's Edge-Density Theorem, Linear $K_{3,r}$-Minor Density, and Degeneracy

This module establishes Mader's edge-density theorem (1967, Diestel Theorem 7.2.1) strictly under
standard Lean axioms, proves general handshaking bridges from hereditary induced-subgraph edge
bounds to subgraph degeneracy and proper coloring, transfers these bounds to $K_{a,b}$-minor-free
graphs, and establishes an elementary linear edge-density bound $|E(G)| < (2 r + 1) |V|$ for
$K_{3,r}$-minor-free graphs yielding $(4 r + 1)$-degeneracy and $(4 r + 2)$-colorability.

## Main results

* `PaperLib.SimpleGraph.isMinor_completeGraph_fin2_iff_ne_bot`,
  `PaperLib.SimpleGraph.isMinor_completeGraph_of_pow_mul_natCard_le_ncard_edgeSet`,
  `PaperLib.SimpleGraph.ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_pow_mul_natCard_of_not_isMinor_completeGraph`.
* `PaperLib.SimpleGraph.exists_ncard_neighborSet_le_of_two_mul_ncard_edgeSet_lt`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_of_forall_induce_two_mul_ncard_edgeSet_lt`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_of_minor_edge_bound`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_of_strict_minor_edge_bound`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_of_not_isMinor_completeGraph`,
  `PaperLib.SimpleGraph.degeneracy_le_of_not_isMinor_completeGraph`,
  `PaperLib.SimpleGraph.colorable_of_not_isMinor_completeGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_le_of_not_isMinor_completeGraph`.
* `PaperLib.SimpleGraph.isMinor_completeBipartiteGraph_completeGraph`,
  `PaperLib.SimpleGraph.not_isMinor_completeGraph_of_not_isMinor_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.ncard_edgeSet_lt_of_not_isMinor_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_of_not_isMinor_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_of_not_isMinor_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.colorable_of_not_isMinor_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_le_of_not_isMinor_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.isMinor_completeBipartiteGraph_fin3_of_linear_edgeSet`,
  `PaperLib.SimpleGraph.ncard_edgeSet_lt_of_not_isMinor_completeBipartiteGraph_fin3`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_of_not_isMinor_completeBipartiteGraph_fin3`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_of_not_isMinor_completeBipartiteGraph_fin3`,
  `PaperLib.SimpleGraph.degeneracy_le_of_not_isMinor_completeBipartiteGraph_fin3`,
  `PaperLib.SimpleGraph.colorable_of_not_isMinor_completeBipartiteGraph_fin3`,
  `PaperLib.SimpleGraph.chromaticNumber_le_of_not_isMinor_completeBipartiteGraph_fin3`.

## References

* W. Mader, *Homomorphieeigenschaften und mittlere Kantendichte von Graphen*, Mathematische
  Annalen 174 (1967), 265--268.
* R. Diestel, *Graph Theory*, 5th edition, Graduate Texts in Mathematics 173, Springer, 2017,
  Theorem 7.2.1.

## Tags

graph minor, Mader theorem, edge density, degeneracy, chromatic number, complete bipartite minor
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Mader's Edge-Density Theorem -/

section MaderTheorem

variable {V : Type*}

private lemma ncard_edgeSet_eq_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext f
    induction f with
    | h a b =>
      refine ⟨?_, fun hab ↦ ⟨s(e.symm a, e.symm b), ?_, by simp⟩⟩
      · rintro ⟨f', hf', hfe⟩
        induction f' with
        | h x y =>
          rw [Sym2.map_mk] at hfe
          rw [← hfe, mem_edgeSet]
          exact e.map_rel_iff.mpr (G.mem_edgeSet.mp hf')
      · rw [mem_edgeSet]; exact e.symm.map_rel_iff.mpr (H.mem_edgeSet.mp hab)
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simp_rw [ncard_neighborSet, hedge]
  exact G.sum_degrees_eq_twice_card_edges

private lemma ncard_edgeSet_le_induce_compl_singleton [Finite V] (G : SimpleGraph V) (v : V) :
    G.edgeSet.ncard ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v).ncard := by
  classical
  let S : Set V := ({v}ᶜ : Set V)
  have hcov : G.edgeSet ⊆
      Sym2.map Subtype.val '' (G.induce S).edgeSet ∪ (fun u ↦ s(v, u)) '' G.neighborSet v := by
    intro e he
    induction e with
    | h a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      by_cases ha : a = v
      · subst ha; exact Or.inr ⟨b, hab, rfl⟩
      · by_cases hb : b = v
        · subst hb; exact Or.inr ⟨a, hab.symm, Sym2.eq_swap⟩
        · exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  calc G.edgeSet.ncard
      ≤ (Sym2.map Subtype.val '' (G.induce S).edgeSet ∪
          (fun u ↦ s(v, u)) '' G.neighborSet v).ncard :=
        Set.ncard_le_ncard hcov (Set.toFinite _)
    _ ≤ (Sym2.map Subtype.val '' (G.induce S).edgeSet).ncard +
          ((fun u ↦ s(v, u)) '' G.neighborSet v).ncard := Set.ncard_union_le _ _
    _ ≤ (G.induce S).edgeSet.ncard + (G.neighborSet v).ncard :=
        add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))

private lemma isMinor_completeGraph_succ_of_induce_neighborSet {G : SimpleGraph V} {t : ℕ}
    {v : V} (hmin : IsMinor (completeGraph (Fin t)) (G.induce (G.neighborSet v))) :
    IsMinor (completeGraph (Fin (t + 1))) G := by
  obtain ⟨B, hB⟩ := isMinor_iff _ _ |>.mp hmin
  refine isMinor_iff _ _ |>.mpr ⟨Fin.lastCases {v} (fun i ↦ Subtype.val '' B i),
    isMinorModel_iff _ _ _ |>.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last]; exact Set.singleton_nonempty v
    · rw [Fin.lastCases_castSucc]; exact (hB.nonempty j).image Subtype.val
  · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last, connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
    · rw [Fin.lastCases_castSucc]
      let φ : (G.induce (G.neighborSet v)).induce (B j) ≃g G.induce (Subtype.val '' B j) :=
        { toEquiv := Equiv.Set.image Subtype.val (B j) Subtype.val_injective
          map_rel_iff' := Iff.rfl }
      exact φ.connected_iff.mp (hB.connected j)
  · intro i₁ i₂; refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Set.disjoint_singleton_left]
      rintro ⟨⟨x, hxN⟩, -, hxv⟩; exact G.loopless.irrefl v (hxv ▸ hxN)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) i₂
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Set.disjoint_singleton_right]
        rintro ⟨⟨x, hxN⟩, -, hxv⟩; exact G.loopless.irrefl v (hxv ▸ hxN)
      · simp only [Fin.lastCases_castSucc]
        exact Set.disjoint_image_of_injective Subtype.val_injective
          (hB.disjoint fun h ↦ hne' (congrArg Fin.castSucc h))
  · intro i₁ i₂; refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      obtain ⟨⟨x, hxN⟩, hxB⟩ := hB.nonempty j₂
      exact ⟨v, Set.mem_singleton v, x, ⟨⟨x, hxN⟩, hxB, rfl⟩, hxN⟩
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hadj' ↦ ?_) i₂
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        obtain ⟨⟨x, hxN⟩, hxB⟩ := hB.nonempty j₁
        exact ⟨x, ⟨⟨x, hxN⟩, hxB, rfl⟩, v, Set.mem_singleton v, hxN.symm⟩
      · simp only [Fin.lastCases_castSucc]
        obtain ⟨⟨x, hxN⟩, hxB, ⟨y, hyN⟩, hyB, hxy⟩ :=
          hB.exists_adj fun h ↦ hadj' (congrArg Fin.castSucc h)
        exact ⟨x, ⟨⟨x, hxN⟩, hxB, rfl⟩, y, ⟨⟨y, hyN⟩, hyB, rfl⟩, hxy⟩

/-- Exact characterization of $K_2$-minor containment: a simple graph `G` contains
`completeGraph (Fin 2)` as a minor if and only if `G ≠ ⊥`. -/
theorem isMinor_completeGraph_fin2_iff_ne_bot {G : SimpleGraph V} :
    IsMinor (completeGraph (Fin 2)) G ↔ G ≠ ⊥ := by
  refine ⟨fun h hbot ↦ ?_, fun hne ↦ ?_⟩
  · have hK2 : completeGraph (Fin 2) = ⊥ := h.eq_bot_of_eq_bot hbot
    have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
    rwa [hK2] at hadj
  · obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
      by_contra! hno; exact hne (eq_bot_iff_forall_not_adj.mpr hno)
    let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
    refine IsMinor.of_injective_of_adj (f := f) (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (huv.ne (by simpa [f] using hij))
      · exact False.elim (huv.ne.symm (by simpa [f] using hij))
      · rfl
    · fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · simpa [f] using huv
      · simpa [f] using huv.symm
      · exact False.elim (hij rfl)

private lemma mader_aux.{u} : ∀ (t : ℕ), 1 ≤ t → ∀ (n : ℕ) {W : Type u} [Finite W]
    (H : SimpleGraph W), Nat.card W = n → Nonempty W →
    2 ^ (t - 1) * Nat.card W ≤ H.edgeSet.ncard →
    IsMinor (completeGraph (Fin (t + 1))) H := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      intro _ W _ H _ hne hdens
      rw [isMinor_completeGraph_fin2_iff_ne_bot]
      intro hbot; subst hbot
      have hpos : 0 < Nat.card W := Nat.card_pos
      simp only [Nat.sub_self, pow_zero, one_mul, edgeSet_bot, Set.ncard_empty] at hdens
      omega
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro W _ H hcard hne hdens
        simp only [Nat.add_sub_cancel] at hdens
        have hp2 : 0 < 2 ^ t := Nat.pow_pos (by decide : 0 < 2)
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hsub : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (by omega)
          have hempty : H.edgeSet = ∅ := by
            ext e; induction e with | h a b =>
              simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
              exact fun hab ↦ hab.ne (Subsingleton.elim a b)
          rw [hempty, Set.ncard_empty] at hdens
          have hmul : 0 < 2 ^ t * Nat.card W := Nat.mul_pos hp2 Nat.card_pos
          omega
        by_cases hlow : ∃ v : W, (H.neighborSet v).ncard ≤ 2 ^ t
        · obtain ⟨v, hv⟩ := hlow
          let S : Set W := ({v}ᶜ : Set W)
          have hcardS : Nat.card S + 1 = Nat.card W := by
            rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]; omega
          have hneS : Nonempty S := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card S)).1
          have hcut : H.edgeSet.ncard ≤ (H.induce S).edgeSet.ncard + (H.neighborSet v).ncard :=
            ncard_edgeSet_le_induce_compl_singleton H v
          have hdensS : 2 ^ t * Nat.card S ≤ (H.induce S).edgeSet.ncard := by
            have hmul : 2 ^ t * Nat.card W = 2 ^ t * Nat.card S + 2 ^ t := by
              rw [← hcardS, Nat.mul_add, Nat.mul_one]
            omega
          exact (ihn (Nat.card S) (by omega) (H.induce S) rfl hneS
            (by simpa using hdensS)).trans (isMinor_induce H S)
        · push Not at hlow
          by_cases hcon : ∃ u v : W, H.Adj u v ∧
              (H.neighborSet u ∩ H.neighborSet v).ncard < 2 ^ t
          · obtain ⟨u, v, huv, hcn⟩ := hcon
            let H' := H.contractEdge s(u, v)
            have hcard' : Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card W :=
              huv.natCard_quotient_edgeSetoid_add_one
            have hne' : Nonempty (Quotient (edgeSetoid s(u, v))) := ⟨contractProj s(u, v) u⟩
            have hdrop : H.edgeSet.ncard =
                H'.edgeSet.ncard + 1 + (H.neighborSet u ∩ H.neighborSet v).ncard :=
              huv.ncard_edgeSet_eq_ncard_contractEdge_add
            have hdens' : 2 ^ t * Nat.card (Quotient (edgeSetoid s(u, v))) ≤ H'.edgeSet.ncard := by
              have hmul : 2 ^ t * Nat.card W =
                  2 ^ t * Nat.card (Quotient (edgeSetoid s(u, v))) + 2 ^ t := by
                rw [← hcard', Nat.mul_add, Nat.mul_one]
              omega
            exact (ihn _ (by omega) H' rfl hne'
              (by simpa using hdens')).trans huv.isMinor_contractEdge
          · push Not at hcon
            obtain ⟨v⟩ := hne
            have hdegv : 2 ^ t < (H.neighborSet v).ncard := hlow v
            have hneN : Nonempty (H.neighborSet v) :=
              (Set.nonempty_of_ncard_ne_zero (by omega)).to_subtype
            let HN := H.induce (H.neighborSet v)
            have _ : Fintype (H.neighborSet v) := Fintype.ofFinite _
            have hdegHN : ∀ u : H.neighborSet v, 2 ^ t ≤ (HN.neighborSet u).ncard := by
              intro ⟨u, huN⟩
              have himg : Subtype.val '' HN.neighborSet ⟨u, huN⟩ =
                  H.neighborSet v ∩ H.neighborSet u := by
                ext x
                simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff, Subtype.exists]
                exact ⟨fun ⟨w, hwN, hwu, hwx⟩ ↦ hwx ▸ ⟨hwN, hwu⟩,
                  fun ⟨hxN, hxu⟩ ↦ ⟨x, hxN, hxu, rfl⟩⟩
              rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
              exact hcon v u huN
            have htwo : 2 ^ t * Nat.card (H.neighborSet v) ≤ 2 * HN.edgeSet.ncard := by
              rw [← sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet HN, Nat.card_eq_fintype_card]
              calc 2 ^ t * Fintype.card (H.neighborSet v)
                  = ∑ _u : H.neighborSet v, 2 ^ t := by simp [mul_comm]
                _ ≤ ∑ u : H.neighborSet v, (HN.neighborSet u).ncard :=
                    Finset.sum_le_sum fun u _ ↦ hdegHN u
            have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel ht1, Nat.pow_succ']
            have hdensHN : 2 ^ (t - 1) * Nat.card (H.neighborSet v) ≤ HN.edgeSet.ncard := by
              rw [hpow, Nat.mul_assoc] at htwo; omega
            exact isMinor_completeGraph_succ_of_induce_neighborSet
              (ih ht1 (Nat.card (H.neighborSet v)) HN rfl hneN hdensHN)

/-- **Mader's Theorem (1967)**: every finite simple graph `G` on a nonempty vertex type `V` with
`2 ^ (t - 1) * Nat.card V ≤ G.edgeSet.ncard` (`1 ≤ t`) contains `completeGraph (Fin (t + 1))` as a
minor. -/
theorem isMinor_completeGraph_of_pow_mul_natCard_le_ncard_edgeSet [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hne : Nonempty V)
    (he : 2 ^ (t - 1) * Nat.card V ≤ G.edgeSet.ncard) :
    IsMinor (completeGraph (Fin (t + 1))) G :=
  mader_aux t ht (Nat.card V) G rfl hne he

/-- Strict edge-density bound for nonempty $K_t$-minor-free finite simple graphs (`2 ≤ t`):
`G.edgeSet.ncard < 2 ^ (t - 2) * Nat.card V`. -/
theorem ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph [Finite V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (hminor : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.edgeSet.ncard < 2 ^ (t - 2) * Nat.card V := by
  by_contra hle; push Not at hle
  have hsub : (t - 1) - 1 = t - 2 := by omega
  have hadd : (t - 1) + 1 = t := by omega
  exact hminor (hadd ▸ isMinor_completeGraph_of_pow_mul_natCard_le_ncard_edgeSet
    (by omega) inferInstance (hsub.symm ▸ hle))

/-- Edge-density bound for $K_t$-minor-free finite simple graphs (`2 ≤ t`), without a
nonemptiness assumption: `G.edgeSet.ncard ≤ 2 ^ (t - 2) * Nat.card V`. -/
theorem ncard_edgeSet_le_pow_mul_natCard_of_not_isMinor_completeGraph [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (hminor : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.edgeSet.ncard ≤ 2 ^ (t - 2) * Nat.card V := by
  cases isEmpty_or_nonempty V
  · have hempty : G.edgeSet = ∅ := by
      ext e; induction e with | h a _ => exact (IsEmpty.false a).elim
    simp [hempty]
  · exact (ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph ht hminor).le

end MaderTheorem

/-! ### 2. Edge-Density Bridges to Degeneracy and Coloring -/

section DegeneracyAndColoring

variable {V : Type*}

/-- Handshaking minimum-degree principle: if a finite simple graph `G` satisfies
`2 * G.edgeSet.ncard < (d + 1) * Nat.card V`, then some vertex `v : V` has at most `d`
neighbors. -/
theorem exists_ncard_neighborSet_le_of_two_mul_ncard_edgeSet_lt [Finite V]
    {G : SimpleGraph V} {d : ℕ} (h : 2 * G.edgeSet.ncard < (d + 1) * Nat.card V) :
    ∃ v : V, (G.neighborSet v).ncard ≤ d := by
  have _ : Fintype V := Fintype.ofFinite V
  by_contra! hall
  have hsum : (d + 1) * Nat.card V ≤ 2 * G.edgeSet.ncard := by
    rw [← sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet G, Nat.card_eq_fintype_card]
    calc (d + 1) * Fintype.card V
        = ∑ _v : V, (d + 1) := by simp [mul_comm]
      _ ≤ ∑ v : V, (G.neighborSet v).ncard := Finset.sum_le_sum fun v _ ↦ hall v
  omega

/-- General hereditary average-degree criterion for `SimpleGraph.IsSubgraphDegenerate`: if every
nonempty finite induced subgraph `G.induce S` satisfies
`2 * (G.induce S).edgeSet.ncard < (d + 1) * S.ncard`, then `G` is `d`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_forall_induce_two_mul_ncard_edgeSet_lt {G : SimpleGraph V} {d : ℕ}
    (h : ∀ S : Set V, S.Finite → S.Nonempty →
      2 * (G.induce S).edgeSet.ncard < (d + 1) * S.ncard) :
    G.IsSubgraphDegenerate d := by
  rw [isSubgraphDegenerate_iff]
  intro S hSfin hSne
  have _ : Finite S := hSfin
  obtain ⟨v, hv⟩ := exists_ncard_neighborSet_le_of_two_mul_ncard_edgeSet_lt
    (by rw [Nat.card_coe_set_eq]; exact h S hSfin hSne :
      2 * (G.induce S).edgeSet.ncard < (d + 1) * Nat.card S)
  have himg : Subtype.val '' (G.induce S).neighborSet v = {w ∈ S | G.Adj v.1 w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  refine ⟨v.1, v.2, ?_⟩
  rwa [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- If every nonempty finite induced subgraph `G.induce S` satisfies
`(G.induce S).edgeSet.ncard ≤ c * S.ncard`, then `G` is `(2 * c)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_minor_edge_bound {G : SimpleGraph V} {c : ℕ}
    (h : ∀ S : Set V, S.Finite → S.Nonempty → (G.induce S).edgeSet.ncard ≤ c * S.ncard) :
    G.IsSubgraphDegenerate (2 * c) := by
  refine isSubgraphDegenerate_of_forall_induce_two_mul_ncard_edgeSet_lt fun S hSfin hSne ↦ ?_
  have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).mpr hSne
  have hle := h S hSfin hSne
  have hmul : (2 * c + 1) * S.ncard = 2 * (c * S.ncard) + S.ncard := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- If every nonempty finite induced subgraph `G.induce S` satisfies the strict edge bound
`(G.induce S).edgeSet.ncard < c * S.ncard`, then `G` is `(2 * c - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_strict_minor_edge_bound {G : SimpleGraph V} {c : ℕ}
    (h : ∀ S : Set V, S.Finite → S.Nonempty → (G.induce S).edgeSet.ncard < c * S.ncard) :
    G.IsSubgraphDegenerate (2 * c - 1) := by
  refine isSubgraphDegenerate_of_forall_induce_two_mul_ncard_edgeSet_lt fun S hSfin hSne ↦ ?_
  have hlt := h S hSfin hSne
  cases c with
  | zero => simp at hlt
  | succ k =>
    have hmul : (2 * (k + 1) - 1 + 1) * S.ncard = 2 * ((k + 1) * S.ncard) := by
      rw [show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega, Nat.mul_assoc]
    omega

/-- Every $K_t$-minor-free simple graph (`2 ≤ t`) on an arbitrary vertex type is
`(2 ^ (t - 1) - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_not_isMinor_completeGraph {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hminor : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.IsSubgraphDegenerate (2 ^ (t - 1) - 1) := by
  have hpow : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by
    rw [← show t - 2 + 1 = t - 1 by omega, Nat.pow_succ']
  rw [← hpow]
  refine isSubgraphDegenerate_of_strict_minor_edge_bound fun S hSfin hSne ↦ ?_
  have _ : Finite S := hSfin
  have _ : Nonempty S := hSne.to_subtype
  have hminorS : ¬ IsMinor (completeGraph (Fin t)) (G.induce S) :=
    fun h ↦ hminor (h.trans (isMinor_induce G S))
  simpa [Nat.card_coe_set_eq] using
    ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph ht hminorS

/-- Every $K_t$-minor-free simple graph (`2 ≤ t`) has degeneracy at most `2 ^ (t - 1) - 1`. -/
theorem degeneracy_le_of_not_isMinor_completeGraph {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hminor : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.degeneracy ≤ 2 ^ (t - 1) - 1 :=
  (isSubgraphDegenerate_of_not_isMinor_completeGraph ht hminor).degeneracy_le

/-- Every finite $K_t$-minor-free simple graph (`2 ≤ t`) is `2 ^ (t - 1)`-colorable. -/
theorem colorable_of_not_isMinor_completeGraph [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hminor : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.Colorable (2 ^ (t - 1)) := by
  have hcol := (isSubgraphDegenerate_of_not_isMinor_completeGraph ht hminor).colorable_of_finite
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at hcol

/-- Every finite $K_t$-minor-free simple graph (`2 ≤ t`) has chromatic number at most
`2 ^ (t - 1)`. -/
theorem chromaticNumber_le_of_not_isMinor_completeGraph [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hminor : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.chromaticNumber ≤ (2 ^ (t - 1) : ℕ) :=
  (colorable_of_not_isMinor_completeGraph ht hminor).chromaticNumber_le

end DegeneracyAndColoring

/-! ### 3. Complete Bipartite Minor Exclusion -/

section CompleteBipartiteExclusion

variable {V : Type*}

/-- Every complete bipartite graph $K_{a,b}$ embeds as a spanning subgraph (hence a minor) into
the complete graph $K_{a+b}$. -/
theorem isMinor_completeBipartiteGraph_completeGraph (a b : ℕ) :
    IsMinor (completeBipartiteGraph (Fin a) (Fin b)) (completeGraph (Fin (a + b))) := by
  let f : Fin a ⊕ Fin b → Fin (a + b) := Sum.elim (Fin.castAdd b) (Fin.natAdd a)
  have hf : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (Fin.ext (by simpa [f] using congrArg Fin.val h))
    · have hv := congrArg Fin.val h; simp [f] at hv; omega
    · have hv := congrArg Fin.val h; simp [f] at hv; omega
    · exact congrArg Sum.inr (Fin.ext (by have hv := congrArg Fin.val h; simp [f] at hv; omega))
  exact IsMinor.of_injective_of_adj hf fun _ _ hadj ↦ hf.ne hadj.ne

/-- Excluding $K_{a,b}$ as a minor implies excluding $K_{a+b}$ as a minor. -/
theorem not_isMinor_completeGraph_of_not_isMinor_completeBipartiteGraph {G : SimpleGraph V}
    {a b : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin a) (Fin b)) G) :
    ¬ IsMinor (completeGraph (Fin (a + b))) G :=
  fun hK ↦ h ((isMinor_completeBipartiteGraph_completeGraph a b).trans hK)

/-- Strict edge-density bound for nonempty finite $K_{a,b}$-minor-free graphs (`2 ≤ a + b`). -/
theorem ncard_edgeSet_lt_of_not_isMinor_completeBipartiteGraph [Finite V] [Nonempty V]
    {G : SimpleGraph V} {a b : ℕ} (hab : 2 ≤ a + b)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin a) (Fin b)) G) :
    G.edgeSet.ncard < 2 ^ (a + b - 2) * Nat.card V :=
  ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph hab
    (not_isMinor_completeGraph_of_not_isMinor_completeBipartiteGraph h)

/-- Edge-density bound for finite $K_{a,b}$-minor-free graphs (`2 ≤ a + b`). -/
theorem ncard_edgeSet_le_of_not_isMinor_completeBipartiteGraph [Finite V]
    {G : SimpleGraph V} {a b : ℕ} (hab : 2 ≤ a + b)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin a) (Fin b)) G) :
    G.edgeSet.ncard ≤ 2 ^ (a + b - 2) * Nat.card V :=
  ncard_edgeSet_le_pow_mul_natCard_of_not_isMinor_completeGraph hab
    (not_isMinor_completeGraph_of_not_isMinor_completeBipartiteGraph h)

/-- Every $K_{a,b}$-minor-free simple graph (`2 ≤ a + b`) is
`(2 ^ (a + b - 1) - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_not_isMinor_completeBipartiteGraph {G : SimpleGraph V}
    {a b : ℕ} (hab : 2 ≤ a + b)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin a) (Fin b)) G) :
    G.IsSubgraphDegenerate (2 ^ (a + b - 1) - 1) :=
  isSubgraphDegenerate_of_not_isMinor_completeGraph hab
    (not_isMinor_completeGraph_of_not_isMinor_completeBipartiteGraph h)

/-- Every finite $K_{a,b}$-minor-free simple graph (`2 ≤ a + b`) is
`2 ^ (a + b - 1)`-colorable. -/
theorem colorable_of_not_isMinor_completeBipartiteGraph [Finite V] {G : SimpleGraph V}
    {a b : ℕ} (hab : 2 ≤ a + b)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin a) (Fin b)) G) :
    G.Colorable (2 ^ (a + b - 1)) :=
  colorable_of_not_isMinor_completeGraph hab
    (not_isMinor_completeGraph_of_not_isMinor_completeBipartiteGraph h)

/-- Every finite $K_{a,b}$-minor-free simple graph (`2 ≤ a + b`) has chromatic number at most
`2 ^ (a + b - 1)`. -/
theorem chromaticNumber_le_of_not_isMinor_completeBipartiteGraph [Finite V] {G : SimpleGraph V}
    {a b : ℕ} (hab : 2 ≤ a + b)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin a) (Fin b)) G) :
    G.chromaticNumber ≤ (2 ^ (a + b - 1) : ℕ) :=
  (colorable_of_not_isMinor_completeBipartiteGraph hab h).chromaticNumber_le

private lemma exists_spanning_subgraph_ncard_edgeSet {W : Type*} [Finite W]
    (H : SimpleGraph W) {m : ℕ} (hm : m ≤ H.edgeSet.ncard) :
    ∃ H₀ : SimpleGraph W, H₀ ≤ H ∧ H₀.edgeSet.ncard = m := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have hcard : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hm)
  let H₀ : SimpleGraph W :=
    { Adj := fun u v ↦ s(u, v) ∈ E
      symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩
      loopless := ⟨fun u h ↦ H.loopless.irrefl u (H.mem_edgeFinset.mp (hEsub h))⟩ }
  have hH₀_edges : H₀.edgeSet = (E : Set (Sym2 W)) := by
    ext e
    induction e with
    | h u v => exact Iff.rfl
  exact ⟨H₀, fun _ _ h ↦ H.mem_edgeFinset.mp (hEsub h), by
    rw [hH₀_edges, Set.ncard_coe_finset, hEcard]⟩

private lemma exists_pair_commonNeighbors_ge_of_cherry_sum {N : Type*} [Fintype N] [DecidableEq N]
    (F : SimpleGraph N) [DecidableRel F.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hm_lo : 2 * r + 2 ≤ Fintype.card N) (hm_hi : Fintype.card N ≤ 4 * r + 2)
    (hdegF : ∀ x : N, 2 * r + 1 ≤ F.degree x) :
    ∃ u w : N, u ≠ w ∧ r ≤ #(F.neighborFinset u ∩ F.neighborFinset w) := by
  set m := Fintype.card N
  have hdouble :
      ∑ x : N, F.degree x * (F.degree x - 1) =
        ∑ u : N, ∑ w ∈ Finset.univ.erase u, #(F.neighborFinset u ∩ F.neighborFinset w) := by
    have hlhs : ∀ x : N,
        F.degree x * (F.degree x - 1) =
          ∑ u : N, ∑ w ∈ Finset.univ.erase u, if F.Adj x u ∧ F.Adj x w then 1 else 0 := by
      intro x
      have h1 :
          ∑ u : N, ∑ w ∈ Finset.univ.erase u, (if F.Adj x u ∧ F.Adj x w then 1 else 0) =
            ∑ u ∈ F.neighborFinset x, ∑ _w ∈ (F.neighborFinset x).erase u, (1 : ℕ) := by
        calc ∑ u : N, ∑ w ∈ Finset.univ.erase u, (if F.Adj x u ∧ F.Adj x w then 1 else 0)
            = ∑ u : N, if u ∈ F.neighborFinset x then
                ∑ w ∈ Finset.univ.erase u, (if w ∈ F.neighborFinset x then 1 else 0) else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : F.Adj x u
              · simp [hu, mem_neighborFinset]
              · simp [hu, mem_neighborFinset]
          _ = ∑ u ∈ F.neighborFinset x,
                ∑ w ∈ Finset.univ.erase u, (if w ∈ F.neighborFinset x then 1 else 0) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ u ∈ F.neighborFinset x, ∑ _w ∈ (F.neighborFinset x).erase u, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.sum_filter]
              congr 1
              ext w
              simp [and_comm]
      rw [h1]
      have h2 :
          ∑ u ∈ F.neighborFinset x, ∑ _w ∈ (F.neighborFinset x).erase u, (1 : ℕ) =
            ∑ _u ∈ F.neighborFinset x, (F.degree x - 1) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu,
          card_neighborFinset_eq_degree]
      rw [h2, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
    have hrhs : ∀ u : N, ∀ w ∈ Finset.univ.erase u,
        #(F.neighborFinset u ∩ F.neighborFinset w) =
          ∑ x : N, if F.Adj x u ∧ F.Adj x w then 1 else 0 := by
      intro u w _
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp [mem_neighborFinset, adj_comm]
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w hw ↦ (hrhs u w hw).symm
  have hlhs_lb : m * ((2 * r + 1) * (2 * r)) ≤ ∑ x : N, F.degree x * (F.degree x - 1) := by
    calc m * ((2 * r + 1) * (2 * r))
        = ∑ _x : N, (2 * r + 1) * (2 * r) := by simp [m]
      _ ≤ ∑ x : N, F.degree x * (F.degree x - 1) :=
          Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul (hdegF x) (by have := hdegF x; omega)
  by_contra! hall
  have hle : ∑ u : N, ∑ w ∈ Finset.univ.erase u, #(F.neighborFinset u ∩ F.neighborFinset w) ≤
      m * ((m - 1) * (r - 1)) := by
    calc ∑ u : N, ∑ w ∈ Finset.univ.erase u, #(F.neighborFinset u ∩ F.neighborFinset w)
        ≤ ∑ u : N, ∑ _w ∈ Finset.univ.erase u, (r - 1) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w hw ↦ ?_
          have hlt := hall u w (Finset.mem_erase.mp hw).1.symm
          omega
      _ = ∑ _u : N, (m - 1) * (r - 1) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ]
      _ = m * ((m - 1) * (r - 1)) := by simp [m]
  have hcancel : (2 * r + 1) * (2 * r) ≤ (m - 1) * (r - 1) :=
    Nat.le_of_mul_le_mul_left (hlhs_lb.trans (hdouble.trans_le hle)) (by omega : 0 < m)
  have hcontra : (2 * r + 1) * (2 * r) ≤ (4 * r + 1) * (r - 1) :=
    hcancel.trans (Nat.mul_le_mul_right (r - 1) (by omega))
  rcases r with _ | r'
  · omega
  · simp only [Nat.add_sub_cancel] at hcontra
    have hident :
        (2 * (r' + 1) + 1) * (2 * (r' + 1)) = (4 * (r' + 1) + 1) * r' + (5 * r' + 6) := by
      ring
    omega

private lemma k3r_linear_aux.{u} (r : ℕ) (hr : 1 ≤ r) :
    ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → Nonempty W → (2 * r + 1) * Nat.card W ≤ H.edgeSet.ncard →
      IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro W _ H hcard hne hdens
    classical
    have _ : Fintype W := Fintype.ofFinite W
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hsub : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hempty : H.edgeSet = ∅ := by
        ext e; induction e with | h a b =>
          simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
          exact fun hab ↦ hab.ne (Subsingleton.elim a b)
      rw [hempty, Set.ncard_empty] at hdens
      have hpos : 0 < (2 * r + 1) * Nat.card W := Nat.mul_pos (by omega) Nat.card_pos
      omega
    obtain ⟨H₀, hH₀_le, hH₀_edges⟩ := exists_spanning_subgraph_ncard_edgeSet H hdens
    have hH₀_minor : IsMinor H₀ H :=
      IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ hH₀_le h
    by_cases hlow : ∃ v : W, (H₀.neighborSet v).ncard ≤ 2 * r + 1
    · obtain ⟨v, hv⟩ := hlow
      let S : Set W := ({v}ᶜ : Set W)
      have hcardS : Nat.card S + 1 = Nat.card W := by
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]; omega
      have hneS : Nonempty S := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card S)).1
      have hcut : H₀.edgeSet.ncard ≤ (H₀.induce S).edgeSet.ncard + (H₀.neighborSet v).ncard :=
        ncard_edgeSet_le_induce_compl_singleton H₀ v
      have hdensS : (2 * r + 1) * Nat.card S ≤ (H₀.induce S).edgeSet.ncard := by
        have hmul : (2 * r + 1) * Nat.card W = (2 * r + 1) * Nat.card S + (2 * r + 1) := by
          rw [← hcardS, Nat.mul_add, Nat.mul_one]
        omega
      exact ((ihn (Nat.card S) (by omega) (H₀.induce S) rfl hneS hdensS).trans
        (isMinor_induce H₀ S)).trans hH₀_minor
    · push Not at hlow
      by_cases hcon : ∃ u v : W, H₀.Adj u v ∧
          (H₀.neighborSet u ∩ H₀.neighborSet v).ncard < 2 * r + 1
      · obtain ⟨u, v, huv, hcn⟩ := hcon
        let H' := H₀.contractEdge s(u, v)
        have hcard' : Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card W :=
          huv.natCard_quotient_edgeSetoid_add_one
        have hne' : Nonempty (Quotient (edgeSetoid s(u, v))) := ⟨contractProj s(u, v) u⟩
        have hdrop : H₀.edgeSet.ncard =
            H'.edgeSet.ncard + 1 + (H₀.neighborSet u ∩ H₀.neighborSet v).ncard :=
          huv.ncard_edgeSet_eq_ncard_contractEdge_add
        have hdens' : (2 * r + 1) * Nat.card (Quotient (edgeSetoid s(u, v))) ≤ H'.edgeSet.ncard :=
          by
          have hmul : (2 * r + 1) * Nat.card W =
              (2 * r + 1) * Nat.card (Quotient (edgeSetoid s(u, v))) + (2 * r + 1) := by
            rw [← hcard', Nat.mul_add, Nat.mul_one]
          omega
        exact ((ihn _ (by omega) H' rfl hne' hdens').trans huv.isMinor_contractEdge).trans hH₀_minor
      · push Not at hcon
        have hv₀_ex : ∃ v₀ : W, (H₀.neighborSet v₀).ncard ≤ 4 * r + 2 := by
          by_contra! hall
          have hsum := sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet H₀
          have hge : (4 * r + 3) * Nat.card W ≤ ∑ v : W, (H₀.neighborSet v).ncard := by
            rw [Nat.card_eq_fintype_card]
            calc (4 * r + 3) * Fintype.card W
                = ∑ _v : W, (4 * r + 3) := by simp [mul_comm]
              _ ≤ ∑ v : W, (H₀.neighborSet v).ncard := Finset.sum_le_sum fun v _ ↦ hall v
          have hmul : 2 * ((2 * r + 1) * Nat.card W) = (4 * r + 2) * Nat.card W := by ring
          have hmul' : (4 * r + 3) * Nat.card W = (4 * r + 2) * Nat.card W + Nat.card W := by ring
          have hpos : 0 < Nat.card W := Nat.card_pos
          omega
        obtain ⟨v₀, hv₀_hi⟩ := hv₀_ex
        let N := H₀.neighborSet v₀
        let F : SimpleGraph N := H₀.induce N
        have _ : Fintype N := Fintype.ofFinite N
        have hcardN : Fintype.card N = (H₀.neighborSet v₀).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        have hdegF : ∀ u : N, 2 * r + 1 ≤ F.degree u := by
          intro u
          have himg : Subtype.val '' F.neighborSet u = H₀.neighborSet v₀ ∩ H₀.neighborSet u.1 := by
            ext x
            simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff, Subtype.exists]
            exact ⟨fun ⟨w, hwN, hwu, hwx⟩ ↦ hwx ▸ ⟨hwN, hwu⟩,
              fun ⟨hxN, hxu⟩ ↦ ⟨x, hxN, hxu, rfl⟩⟩
          rw [← ncard_neighborSet, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
          exact hcon v₀ u.1 u.2
        obtain ⟨u, w, huw, hcard_inter⟩ := exists_pair_commonNeighbors_ge_of_cherry_sum F hr
          (by have := hlow v₀; omega) (by omega) hdegF
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_inter
        let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
        let f : Fin 3 ⊕ Fin r → W
          | Sum.inl 0 => v₀
          | Sum.inl 1 => u.1
          | Sum.inl 2 => w.1
          | Sum.inr j => (eS j).1.1
        have hS_adj_u : ∀ j : Fin r, H₀.Adj u.1 (eS j).1.1 := fun j ↦
          (F.mem_neighborFinset u (eS j).1).mp (Finset.mem_inter.mp (hSsub (eS j).2)).1
        have hS_adj_w : ∀ j : Fin r, H₀.Adj w.1 (eS j).1.1 := fun j ↦
          (F.mem_neighborFinset w (eS j).1).mp (Finset.mem_inter.mp (hSsub (eS j).2)).2
        have hS_adj_v₀ : ∀ j : Fin r, H₀.Adj v₀ (eS j).1.1 := fun j ↦ (eS j).1.2
        have hfinj : Function.Injective f := by
          rintro (i₁ | j₁) (i₂ | j₂) heq
          · fin_cases i₁ <;> fin_cases i₂
            · rfl
            · exact (u.2.ne heq).elim
            · exact (w.2.ne heq).elim
            · exact (u.2.ne' heq).elim
            · rfl
            · exact (huw (Subtype.ext heq)).elim
            · exact (w.2.ne' heq).elim
            · exact (huw (Subtype.ext heq.symm)).elim
            · rfl
          · fin_cases i₁
            · exact ((hS_adj_v₀ j₂).ne heq).elim
            · exact ((hS_adj_u j₂).ne heq).elim
            · exact ((hS_adj_w j₂).ne heq).elim
          · fin_cases i₂
            · exact ((hS_adj_v₀ j₁).ne' heq).elim
            · exact ((hS_adj_u j₁).ne' heq).elim
            · exact ((hS_adj_w j₁).ne' heq).elim
          · exact congrArg Sum.inr (eS.injective (Subtype.ext (Subtype.ext heq)))
        have hfadj : ∀ ⦃a b : Fin 3 ⊕ Fin r⦄,
            (completeBipartiteGraph (Fin 3) (Fin r)).Adj a b → H₀.Adj (f a) (f b) := by
          rintro (i | j) (i' | j') hab
          · simp at hab
          · fin_cases i
            · exact hS_adj_v₀ j'
            · exact hS_adj_u j'
            · exact hS_adj_w j'
          · fin_cases i'
            · exact (hS_adj_v₀ j).symm
            · exact (hS_adj_u j).symm
            · exact (hS_adj_w j).symm
          · simp at hab
        exact (IsMinor.of_injective_of_adj hfinj hfadj).trans hH₀_minor

/-- **Linear $K_{3,r}$-Minor Edge-Density Theorem**: every nonempty finite simple graph `G` on `V`
satisfying `(2 * r + 1) * Nat.card V ≤ G.edgeSet.ncard` contains `completeBipartiteGraph (Fin 3)
(Fin r)` as a minor. -/
theorem isMinor_completeBipartiteGraph_fin3_of_linear_edgeSet [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hne : Nonempty V) (he : (2 * r + 1) * Nat.card V ≤ G.edgeSet.ncard) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · classical
    have _ : Fintype V := Fintype.ofFinite V
    have hcard3 : 3 ≤ Fintype.card V := by
      by_contra hlt
      have hsum : 2 * G.edgeSet.ncard ≤ Fintype.card V * (Fintype.card V - 1) := by
        rw [← sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet]
        calc ∑ v : V, (G.neighborSet v).ncard
            ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum fun v _ ↦ by
              rw [ncard_neighborSet]
              exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
          _ = Fintype.card V * (Fintype.card V - 1) := by simp
      rw [Nat.card_eq_fintype_card] at he
      have h0 : Fintype.card V = 1 ∨ Fintype.card V = 2 := by
        have := Fintype.card_pos (α := V); omega
      rcases h0 with h | h <;> rw [h] at hsum he <;> omega
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    refine IsMinor.of_injective_of_adj
      (f := Sum.elim (fun i : Fin 3 ↦ e (Fin.castLE hcard3 i)) Fin.elim0) ?_ ?_
    · rintro (i₁ | j₁) (i₂ | j₂) h
      · exact congrArg Sum.inl (Fin.castLE_injective hcard3 (e.injective h))
      · exact j₂.elim0
      · exact j₁.elim0
      · exact j₁.elim0
    · rintro (i | j) (i' | j') hab
      · simp at hab
      · exact j'.elim0
      · exact j.elim0
      · exact j.elim0
  · exact k3r_linear_aux r hr (Nat.card V) G rfl hne he

/-- Strict linear edge-density bound for nonempty finite $K_{3,r}$-minor-free graphs:
`G.edgeSet.ncard < (2 * r + 1) * Nat.card V`. -/
theorem ncard_edgeSet_lt_of_not_isMinor_completeBipartiteGraph_fin3 [Finite V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ}
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    G.edgeSet.ncard < (2 * r + 1) * Nat.card V := by
  by_contra hle; push Not at hle
  exact h (isMinor_completeBipartiteGraph_fin3_of_linear_edgeSet inferInstance hle)

/-- Linear edge-density bound for finite $K_{3,r}$-minor-free graphs (including empty vertex types):
`G.edgeSet.ncard ≤ (2 * r + 1) * Nat.card V`. -/
theorem ncard_edgeSet_le_of_not_isMinor_completeBipartiteGraph_fin3 [Finite V]
    {G : SimpleGraph V} {r : ℕ}
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    G.edgeSet.ncard ≤ (2 * r + 1) * Nat.card V := by
  cases isEmpty_or_nonempty V
  · have hempty : G.edgeSet = ∅ := by
      ext e; induction e with | h a _ => exact (IsEmpty.false a).elim
    simp [hempty]
  · exact (ncard_edgeSet_lt_of_not_isMinor_completeBipartiteGraph_fin3 h).le

/-- Every $K_{3,r}$-minor-free simple graph on an arbitrary vertex type is
`(4 * r + 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_not_isMinor_completeBipartiteGraph_fin3 {G : SimpleGraph V}
    {r : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    G.IsSubgraphDegenerate (4 * r + 1) := by
  rw [show 4 * r + 1 = 2 * (2 * r + 1) - 1 by omega]
  refine isSubgraphDegenerate_of_strict_minor_edge_bound fun S hSfin hSne ↦ ?_
  have _ : Finite S := hSfin
  have _ : Nonempty S := hSne.to_subtype
  have hminorS : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) (G.induce S) :=
    fun hm ↦ h (hm.trans (isMinor_induce G S))
  simpa [Nat.card_coe_set_eq] using
    ncard_edgeSet_lt_of_not_isMinor_completeBipartiteGraph_fin3 hminorS

/-- Every $K_{3,r}$-minor-free simple graph has degeneracy at most `4 * r + 1`. -/
theorem degeneracy_le_of_not_isMinor_completeBipartiteGraph_fin3 {G : SimpleGraph V}
    {r : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    G.degeneracy ≤ 4 * r + 1 :=
  (isSubgraphDegenerate_of_not_isMinor_completeBipartiteGraph_fin3 h).degeneracy_le

/-- Every finite $K_{3,r}$-minor-free simple graph is `(4 * r + 2)`-colorable. -/
theorem colorable_of_not_isMinor_completeBipartiteGraph_fin3 [Finite V] {G : SimpleGraph V}
    {r : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    G.Colorable (4 * r + 2) :=
  (isSubgraphDegenerate_of_not_isMinor_completeBipartiteGraph_fin3 h).colorable_of_finite

/-- Every finite $K_{3,r}$-minor-free simple graph has chromatic number at most `4 * r + 2`. -/
theorem chromaticNumber_le_of_not_isMinor_completeBipartiteGraph_fin3 [Finite V]
    {G : SimpleGraph V} {r : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    G.chromaticNumber ≤ (4 * r + 2 : ℕ) :=
  (colorable_of_not_isMinor_completeBipartiteGraph_fin3 h).chromaticNumber_le

end CompleteBipartiteExclusion

/-! ### 4. Non-Degenerate and Sharpness Witnesses -/

section Witnesses

private lemma isMinor_pathGraph_hasse_int (n : ℕ) : IsMinor (pathGraph n) (hasse ℤ) :=
  IsMinor.of_injective_of_adj (f := fun i : Fin n ↦ (i.val : ℤ))
    (fun _ _ hij ↦ Fin.ext (Int.ofNat.inj hij)) fun _ _ hadj ↦ by
      rcases pathGraph_adj.mp hadj with h1 | h1
      · exact adj_hasse_int_iff.mpr (Or.inl (by omega))
      · exact adj_hasse_int_iff.mpr (Or.inr (by omega))

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

/-- $K_2$-minor-free witness on `⊥ : SimpleGraph (Fin 4)`: excludes `completeGraph (Fin 2)` and
satisfies the strict Mader edge-density bound `0 < 2 ^ (2 - 2) * 4`. -/
private theorem maderDensity_witness_bot :
    ¬ IsMinor (completeGraph (Fin 2)) (⊥ : SimpleGraph (Fin 4)) ∧
      (⊥ : SimpleGraph (Fin 4)).edgeSet.ncard = 0 ∧
      (⊥ : SimpleGraph (Fin 4)).edgeSet.ncard < 2 ^ (2 - 2) * Nat.card (Fin 4) := by
  have hnot : ¬ IsMinor (completeGraph (Fin 2)) (⊥ : SimpleGraph (Fin 4)) :=
    isMinor_completeGraph_fin2_iff_ne_bot.not.mpr (not_not.mpr rfl)
  exact ⟨hnot, by simp,
    ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph (by decide) hnot⟩

/-- Non-degenerate $K_3$-minor-free witness on `pathGraph 4`: non-empty and non-complete,
excludes $K_3$, has `3` edges satisfying `3 < 2 ^ (3 - 2) * 4`, is `3`-subgraph-degenerate, and
is `4`-colorable. -/
private theorem maderDensity_witness_pathGraph_four :
    pathGraph 4 ≠ ⊥ ∧ pathGraph 4 ≠ ⊤ ∧
      ¬ IsMinor (completeGraph (Fin 3)) (pathGraph 4) ∧
      (pathGraph 4).edgeSet.ncard = 3 ∧
      (pathGraph 4).edgeSet.ncard < 2 ^ (3 - 2) * Nat.card (Fin 4) ∧
      (pathGraph 4).IsSubgraphDegenerate 3 ∧
      (pathGraph 4).Colorable 4 := by
  have hne_bot : pathGraph 4 ≠ ⊥ := fun h ↦ by
    have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    rwa [h] at hadj
  have hne_top : pathGraph 4 ≠ ⊤ := fun h ↦ by
    have hnot : ¬ (pathGraph 4).Adj 0 2 := by simp [pathGraph_adj]
    rw [h] at hnot; exact hnot (by decide)
  have hnot3 : ¬ IsMinor (completeGraph (Fin 3)) (pathGraph 4) :=
    fun h ↦ not_isMinor_completeGraph_fin3_hasse_int (h.trans (isMinor_pathGraph_hasse_int 4))
  have hedge : (pathGraph 4).edgeSet.ncard = 3 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  exact ⟨hne_bot, hne_top, hnot3, hedge,
    ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph (by decide) hnot3,
    isSubgraphDegenerate_of_not_isMinor_completeGraph (by decide) hnot3,
    colorable_of_not_isMinor_completeGraph (by decide) hnot3⟩

/-- Non-degenerate witness on `cycleGraph 4`: contains $K_3$ as a minor, excludes $K_4$ as a
minor, and has `4` edges satisfying `4 < 2 ^ (4 - 2) * 4`. -/
private theorem maderDensity_witness_cycleGraph_four :
    cycleGraph 4 ≠ ⊥ ∧ cycleGraph 4 ≠ ⊤ ∧
      IsMinor (completeGraph (Fin 3)) (cycleGraph 4) ∧
      ¬ IsMinor (completeGraph (Fin 4)) (cycleGraph 4) ∧
      (cycleGraph 4).edgeSet.ncard = 4 ∧
      (cycleGraph 4).edgeSet.ncard < 2 ^ (4 - 2) * Nat.card (Fin 4) := by
  have hne_bot : cycleGraph 4 ≠ ⊥ := fun h ↦ by
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rwa [h] at hadj
  have hne_top : cycleGraph 4 ≠ ⊤ := fun h ↦ by
    have hnot : ¬ (cycleGraph 4).Adj 0 2 := by decide
    rw [h] at hnot; exact hnot (by decide)
  have hedge_c4 : (cycleGraph 4).edgeSet.ncard = 4 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  have hedge_k4 : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  have hnot4 : ¬ IsMinor (completeGraph (Fin 4)) (cycleGraph 4) := fun h ↦ by
    have hle := h.ncard_edgeSet_le; omega
  exact ⟨hne_bot, hne_top, isStepMinor_completeGraph_fin3_cycleGraph_four.isMinor, hnot4,
    hedge_c4, ncard_edgeSet_lt_pow_mul_natCard_of_not_isMinor_completeGraph (by decide) hnot4⟩

/-- Positive clique-minor and bipartite-minor witness on `completeGraph (Fin 4)`: has `6` edges
and contains both $K_4$ and $K_{2,2}$ as minors. -/
private theorem maderDensity_witness_completeGraph_fin_four :
    (completeGraph (Fin 4)).edgeSet.ncard = 6 ∧
      IsMinor (completeGraph (Fin 4)) (completeGraph (Fin 4)) ∧
      IsMinor (completeBipartiteGraph (Fin 2) (Fin 2)) (completeGraph (Fin 4)) := by
  have hedge : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  exact ⟨hedge, IsMinor.refl _, isMinor_completeBipartiteGraph_completeGraph 2 2⟩

/-- Threshold-attaining witness on `completeGraph (Fin 5)`: attains exact equality
`2 ^ (2 - 1) * Nat.card (Fin 5) = (completeGraph (Fin 5)).edgeSet.ncard = 10` in Mader's theorem
at `t = 2`, yielding a $K_3$-minor and a $K_{2,3}$-minor. -/
private theorem maderDensity_witness_completeGraph_fin_five :
    (completeGraph (Fin 5)).edgeSet.ncard = 10 ∧
      2 ^ (2 - 1) * Nat.card (Fin 5) = (completeGraph (Fin 5)).edgeSet.ncard ∧
      IsMinor (completeGraph (Fin 3)) (completeGraph (Fin 5)) ∧
      IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) (completeGraph (Fin 5)) := by
  have hedge : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  have heq : 2 ^ (2 - 1) * Nat.card (Fin 5) = (completeGraph (Fin 5)).edgeSet.ncard := by
    rw [hedge, Nat.card_fin]
    rfl
  exact ⟨hedge, heq,
    isMinor_completeGraph_of_pow_mul_natCard_le_ncard_edgeSet (t := 2) (by decide) inferInstance
      heq.le,
    isMinor_completeBipartiteGraph_completeGraph 2 3⟩

/-- Sharpness of the nonemptiness hypothesis in Mader's theorem: on any empty vertex type `V`,
the edge-density inequality `2 ^ (t - 1) * Nat.card V ≤ G.edgeSet.ncard` holds trivially while
`completeGraph (Fin (t + 1))` is never a minor of `G`. -/
private theorem maderDensity_sharpness_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) (t : ℕ) :
    2 ^ (t - 1) * Nat.card V ≤ G.edgeSet.ncard ∧ ¬ IsMinor (completeGraph (Fin (t + 1))) G := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have _ : Nonempty (Fin (t + 1)) := ⟨0⟩
  exact IsEmpty.false h.nonempty.some

end Witnesses

end PaperLib.SimpleGraph
