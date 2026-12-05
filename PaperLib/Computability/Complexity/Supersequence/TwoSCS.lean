module

public import PaperLib.Computability.Complexity.Supersequence.Defs
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Timkovskii's Bidirectional Edge-Pair Reduction and $\mathrm{NP}$-Hardness of 2-SCS and SCS

Formalizes Timkovskii's (1989) polynomial-time Karp reduction from `IndependentSetInstance`
(`Computability.independentSetLanguage`) to proper $2$-$\mathrm{SCS}$
(`PaperLib.Computability.twoSCSNoUnivLanguage`), proving that every reduced instance satisfies both
`TwoSCSInstance.IsDistinctPairs` and `TwoSCSInstance.NoUniversalChar` (`IsProper`), establishing
exact soundness and completeness (`PaperLib.Computability.independentSetToTwoSCS_mem_iff`),
constructing a polynomial-time multi-stack Turing machine
(`PaperLib.Computability.computableInPolyTime_independentSetToTwoSCS`)
from `ArrayMachine` combinators, and deriving unconditional $\mathrm{NP}$-hardness for
`PaperLib.Computability.twoSCSNoUnivLanguage`, `PaperLib.Computability.twoSCSLanguage`, and
`PaperLib.Computability.scsLanguage` by composing with `threeSATToIndependentSet`.

## Main definitions

- `PaperLib.Computability.nonIsolCount`: number of non-isolated vertices of a finite simple graph.
- `PaperLib.Computability.gadgetPairs`: four auxiliary character pairs preventing universal symbols.
- `PaperLib.Computability.independentSetToTwoSCS`: Timkovskii's bidirectional edge-pair reduction
  from `IndependentSetInstance` to `TwoSCSInstance`.

## Main results

- `PaperLib.Computability.isProper_independentSetToTwoSCS`,
  `PaperLib.Computability.independentSetToTwoSCS_mem_iff`: properness and exact correctness of
  Timkovskii's reduction.
- `PaperLib.Computability.computableInPolyTime_independentSetToTwoSCS`,
  `PaperLib.Computability.polyTimeManyOneReducible_independentSet_twoSCSNoUniv`,
  `PaperLib.Computability.polyTimeManyOneReducible_threeSAT_twoSCSNoUniv`,
  `PaperLib.Computability.twoSCSNoUnivLanguage_isNPHard`,
  `PaperLib.Computability.polyTimeManyOneReducible_threeSAT_twoSCS`,
  `PaperLib.Computability.twoSCSLanguage_isNPHard`,
  `PaperLib.Computability.polyTimeManyOneReducible_threeSAT_scs`,
  `PaperLib.Computability.scsLanguage_isNPHard`: polynomial-time computability, Karp reductions,
  and unconditional $\mathrm{NP}$-hardness of proper 2-SCS, 2-SCS, and SCS.
- `PaperLib.Computability.independentSetToTwoSCS_yesWitness_mem`,
  `PaperLib.Computability.independentSetToTwoSCS_noWitness_not_mem`: concrete witness transfers.

## References

* V. G. Timkovskii, *Complexity of common subsequence and supersequence problems and related
  problems*, Cybernetics 25 (1989/1990), 565–580, `doi:10.1007/bf01075212`.
* D. Maier, *The complexity of some problems on subsequences and supersequences*, Journal of the
  Association for Computing Machinery 25 (1978), 322–336, `doi:10.1145/322063.322075`.
* K.-J. Räihä and E. Ukkonen, *The shortest common supersequence problem over binary alphabet is
  NP-complete*, Theoretical Computer Science 16 (1981), 187–198,
  `doi:10.1016/0304-3975(81)90075-x`.
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman and Company, 1979, ISBN `0-7167-1045-5`.
-/

public section

open Computability

namespace PaperLib.Computability

/-! ### Section 1: Timkovskii's Reduction `independentSetToTwoSCS` and Properness -/

/-- Number of non-isolated vertices of a finite simple graph `G` on `Fin n`. -/
noncomputable def nonIsolCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  let _ := Classical.decRel G.Adj
  ((List.finRange n).filter fun u ↦ (List.finRange n).any fun v ↦ decide (G.Adj u v)).length

lemma nonIsolCount_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    nonIsolCount G =
      (let _ := Classical.decRel G.Adj
       ((List.finRange n).filter fun u ↦
         (List.finRange n).any fun v ↦ decide (G.Adj u v)).length) := by rfl

/-- Auxiliary four gadget pairs on `{n, n + 1, n + 2, n + 3}` ensuring no character is
universal in the reduced `2-SCS` instance. -/
def gadgetPairs (n : ℕ) : List (Fin (n + 4) × Fin (n + 4)) :=
  [(⟨n, by omega⟩, ⟨n + 1, by omega⟩), (⟨n + 1, by omega⟩, ⟨n, by omega⟩),
   (⟨n + 2, by omega⟩, ⟨n + 3, by omega⟩), (⟨n + 3, by omega⟩, ⟨n + 2, by omega⟩)]

@[simp, grind =]
lemma length_gadgetPairs (n : ℕ) : (gadgetPairs n).length = 4 := by rfl

/-- Timkovskii's bidirectional edge-pair reduction from `IndependentSetInstance` to
`TwoSCSInstance`. When `I.1.1 < I.2`, outputs a fixed proper no-instance; otherwise creates `n + 4`
characters, emits both ordered pairs `(u, v)` for every adjacent pair `{u, v}`, appends two
disjoint 2-cycles on `{n, n + 1}` and `{n + 2, n + 3}` to eliminate universal characters, and
sets the bound to `(nonIsolCount G + 4) + ((n - t) + 2)`. -/
noncomputable def independentSetToTwoSCS : IndependentSetInstance → TwoSCSInstance
  | (⟨n, G⟩, t) =>
    if n < t then ⟨4, [(0, 1), (1, 0), (2, 3), (3, 2)], 0⟩
    else
      let _ := Classical.decRel G.Adj
      { numChars := n + 4
        pairs :=
          ((List.finRange n).flatMap fun u ↦
            (List.finRange n).filterMap fun v ↦
              if G.Adj u v then some (⟨u.1, by omega⟩, ⟨v.1, by omega⟩) else none) ++
          gadgetPairs n
        bound := (nonIsolCount G + 4) + ((n - t) + 2) }

lemma independentSetToTwoSCS_def (I : IndependentSetInstance) :
    independentSetToTwoSCS I =
      (if I.1.1 < I.2 then ⟨4, [(0, 1), (1, 0), (2, 3), (3, 2)], 0⟩
      else
        let _ := Classical.decRel I.1.2.Adj
        { numChars := I.1.1 + 4
          pairs :=
            ((List.finRange I.1.1).flatMap fun u ↦
              (List.finRange I.1.1).filterMap fun v ↦
                if I.1.2.Adj u v then some (⟨u.1, by omega⟩, ⟨v.1, by omega⟩) else none) ++
            gadgetPairs I.1.1
          bound := (nonIsolCount I.1.2 + 4) + ((I.1.1 - I.2) + 2) }) := by
  rcases I with ⟨⟨n, G⟩, t⟩; rfl

@[simp, grind =]
lemma numChars_independentSetToTwoSCS (I : IndependentSetInstance) :
    (independentSetToTwoSCS I).numChars = if I.1.1 < I.2 then 4 else I.1.1 + 4 := by
  rw [independentSetToTwoSCS_def]; split_ifs <;> rfl

@[simp, grind =]
lemma bound_independentSetToTwoSCS (I : IndependentSetInstance) :
    (independentSetToTwoSCS I).bound =
      if I.1.1 < I.2 then 0 else (nonIsolCount I.1.2 + 4) + ((I.1.1 - I.2) + 2) := by
  rw [independentSetToTwoSCS_def]; split_ifs <;> rfl

private lemma independentSetToTwoSCS_of_lt {I : IndependentSetInstance} (h : I.1.1 < I.2) :
    independentSetToTwoSCS I = ⟨4, [(0, 1), (1, 0), (2, 3), (3, 2)], 0⟩ := by
  rw [independentSetToTwoSCS_def, ite_eq_left h]

private lemma independentSetToTwoSCS_of_le {n : ℕ} (G : SimpleGraph (Fin n)) {t : ℕ}
    (hle : t ≤ n) :
    independentSetToTwoSCS (⟨n, G⟩, t) =
      (let _ := Classical.decRel G.Adj
       { numChars := n + 4
         pairs :=
           ((List.finRange n).flatMap fun u ↦
             (List.finRange n).filterMap fun v ↦
               if G.Adj u v then some (⟨u.1, by omega⟩, ⟨v.1, by omega⟩) else none) ++
           gadgetPairs n
         bound := (nonIsolCount G + 4) + ((n - t) + 2) }) := by
  rw [independentSetToTwoSCS_def]
  dsimp only
  rw [ite_eq_right (by omega)]

/-- Every output `independentSetToTwoSCS I` satisfies `TwoSCSInstance.IsProper` (both
`IsDistinctPairs` and `NoUniversalChar`). -/
theorem isProper_independentSetToTwoSCS (I : IndependentSetInstance) :
    (independentSetToTwoSCS I).IsProper := by
  rcases I with ⟨⟨n, G⟩, t⟩
  by_cases hlt : n < t
  · rw [independentSetToTwoSCS_of_lt hlt, TwoSCSInstance.isProper_iff,
      TwoSCSInstance.isDistinctPairs_iff, TwoSCSInstance.noUniversalChar_iff]
    refine ⟨by decide, fun a ↦ ?_⟩
    fin_cases a
    · exact ⟨(2, 3), by simp, by decide⟩
    · exact ⟨(2, 3), by simp, by decide⟩
    · exact ⟨(0, 1), by simp, by decide⟩
    · exact ⟨(0, 1), by simp, by decide⟩
  · have hle : t ≤ n := by omega
    rw [independentSetToTwoSCS_of_le G hle, TwoSCSInstance.isProper_iff,
      TwoSCSInstance.isDistinctPairs_iff, TwoSCSInstance.noUniversalChar_iff]
    dsimp only
    constructor
    · intro p hp
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
        true_and] at hp
      rcases hp with ⟨u, v, hv⟩ | hp
      · split_ifs at hv with huv
        · obtain rfl := Option.some.inj hv
          intro heq
          exact G.ne_of_adj huv (Fin.ext (congrArg (Fin.val (n := n + 4)) heq))
      · simp only [gadgetPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff]
    · intro a
      by_cases ha : a.1 < n + 2
      · refine ⟨(⟨n + 2, by omega⟩, ⟨n + 3, by omega⟩), ?_, ?_, ?_⟩
        · apply List.mem_append_right
          simp [gadgetPairs]
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      · refine ⟨(⟨n, by omega⟩, ⟨n + 1, by omega⟩), ?_, ?_, ?_⟩
        · apply List.mem_append_right
          simp [gadgetPairs]
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega

/-! ### Section 2: Combinatorial Soundness and Completeness Helpers -/

private lemma length_filter_finRange_eq_card {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ p u = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  congr 1; ext u; simp

private lemma pair_sublist_append {α : Type*} {a b : α} {l₁ l₂ : List α}
    (ha : a ∈ l₁) (hb : b ∈ l₂) : [a, b].Sublist (l₁ ++ l₂) :=
  (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)

private lemma three_le_length_of_sublist_pair_symm {α : Type*} {a b : α} (hne : a ≠ b)
    {S : List α} (hab : [a, b].Sublist S) (hba : [b, a].Sublist S) : 3 ≤ S.length := by
  by_contra hlt
  have hle : S.length ≤ 2 := by omega
  rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · exact absurd hab.length_le (by simp)
  · exact absurd hab.length_le (by simp)
  · have h1 : [a, b] = [x, y] := hab.eq_of_length_le (by simp)
    have h2 : [b, a] = [x, y] := hba.eq_of_length_le (by simp)
    have heq := h1.trans h2.symm
    exact hne (List.cons.inj heq).1
  · simp at hle

private lemma length_filter_disjoint3 {α : Type*} (p q r : α → Bool)
    (hpq : ∀ x, !(p x && q x)) (hpr : ∀ x, !(p x && r x)) (hqr : ∀ x, !(q x && r x))
    (L : List α) :
    (L.filter p).length + (L.filter q).length + (L.filter r).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have h1 := hpq x; have h2 := hpr x; have h3 := hqr x
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
      simp only [List.filter_cons, hp, hq, hr, ↓reduceIte, Bool.false_eq_true, List.length_cons,
        Bool.true_and, Bool.not_true] at h1 h2 h3 ⊢ <;> omega

private lemma length_eq_sum_count_of_mem {α : Type*} [DecidableEq α] (F : Finset α)
    {L : List α} (hL : ∀ x ∈ L, x ∈ F) :
    L.length = ∑ x ∈ F, L.count x := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have ha : a ∈ F := hL a (List.mem_cons_self ..)
    have hxs : ∀ x ∈ xs, x ∈ F := fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, ih hxs]
    have hsum : ∑ x ∈ F, (a :: xs).count x =
        ∑ x ∈ F, (xs.count x + if x = a then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [List.count_cons]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa, Ne.symm hxa]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' F a, ite_eq_left ha]

private noncomputable def reducedPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Fin (n + 4) × Fin (n + 4)) :=
  let _ := Classical.decRel G.Adj
  ((List.finRange n).flatMap fun u ↦
    (List.finRange n).filterMap fun v ↦
      if G.Adj u v then some (⟨u.1, by omega⟩, ⟨v.1, by omega⟩) else none) ++ gadgetPairs n

private lemma mem_reducedPairs_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (huv : G.Adj u v) :
    (⟨u.1, by omega⟩, ⟨v.1, by omega⟩) ∈ reducedPairs G := by
  apply List.mem_append_left
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  exact ⟨u, v, by simp [huv]⟩

private lemma gadget_mem_reducedPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    (⟨n, by omega⟩, ⟨n + 1, by omega⟩) ∈ reducedPairs G ∧
    (⟨n + 1, by omega⟩, ⟨n, by omega⟩) ∈ reducedPairs G ∧
    (⟨n + 2, by omega⟩, ⟨n + 3, by omega⟩) ∈ reducedPairs G ∧
    (⟨n + 3, by omega⟩, ⟨n + 2, by omega⟩) ∈ reducedPairs G := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply List.mem_append_right <;> simp [gadgetPairs]

private lemma independentSetToTwoSCS_mp_le {n : ℕ} (G : SimpleGraph (Fin n)) {t : ℕ}
    (hle : t ≤ n) (hmem : independentSetToTwoSCS (⟨n, G⟩, t) ∈ twoSCSNoUnivLanguage) :
    (⟨n, G⟩, t) ∈ independentSetLanguage := by
  classical
  rw [independentSetToTwoSCS_of_le G hle, mem_twoSCSNoUnivLanguage_iff, mem_scsLanguage_iff,
    TwoSCSInstance.toSCSInstance_def, PaperLib.List.hasCommonSupersequenceLen_iff] at hmem
  dsimp only at hmem
  obtain ⟨_, S, hSlen, hS⟩ := hmem
  let Vact : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun u ↦ ∃ v, G.Adj u v
  let lift : Fin n → Fin (n + 4) := fun u ↦ ⟨u.1, by omega⟩
  have hlift_inj : Function.Injective lift :=
    fun a b h ↦ Fin.ext (congrArg (Fin.val (n := n + 4)) h)
  let g0 : Fin (n + 4) := ⟨n, by omega⟩
  let g1 : Fin (n + 4) := ⟨n + 1, by omega⟩
  let g2 : Fin (n + 4) := ⟨n + 2, by omega⟩
  let g3 : Fin (n + 4) := ⟨n + 3, by omega⟩
  let pAct : Fin (n + 4) → Bool := fun c ↦ if h : c.1 < n then decide (⟨c.1, h⟩ ∈ Vact) else false
  let p01 : Fin (n + 4) → Bool := fun c ↦ decide (c = g0 ∨ c = g1)
  let p23 : Fin (n + 4) → Bool := fun c ↦ decide (c = g2 ∨ c = g3)
  have hpAct01 : ∀ c, !(pAct c && p01 c) := fun c ↦ by
    by_cases hc : c.1 < n <;> simp [pAct, p01, g0, g1, Fin.ext_iff, hc]; omega
  have hpAct23 : ∀ c, !(pAct c && p23 c) := fun c ↦ by
    by_cases hc : c.1 < n <;> simp [pAct, p23, g2, g3, Fin.ext_iff, hc]; omega
  have hp0123 : ∀ c, !(p01 c && p23 c) := fun c ↦ by
    simp [p01, p23, g0, g1, g2, g3, Fin.ext_iff]; omega
  let Sact := S.filter pAct
  let S01 := S.filter p01
  let S23 := S.filter p23
  have hpart_len := length_filter_disjoint3 pAct p01 p23 hpAct01 hpAct23 hp0123 S
  have hgad := gadget_mem_reducedPairs G
  have hS_red : ∀ s ∈ (reducedPairs G).map (fun p ↦ [p.1, p.2]), s.Sublist S :=
    PaperLib.List.isCommonSupersequence_iff.mp hS
  have hS01_1 : [g0, g1].Sublist S01 := by
    have hsub := hS_red [g0, g1] (List.mem_map.mpr ⟨(g0, g1), hgad.1, rfl⟩)
    simpa [S01, p01] using hsub.filter p01
  have hS01_2 : [g1, g0].Sublist S01 := by
    have hsub := hS_red [g1, g0] (List.mem_map.mpr ⟨(g1, g0), hgad.2.1, rfl⟩)
    simpa [S01, p01] using hsub.filter p01
  have hS23_1 : [g2, g3].Sublist S23 := by
    have hsub := hS_red [g2, g3] (List.mem_map.mpr ⟨(g2, g3), hgad.2.2.1, rfl⟩)
    simpa [S23, p23] using hsub.filter p23
  have hS23_2 : [g3, g2].Sublist S23 := by
    have hsub := hS_red [g3, g2] (List.mem_map.mpr ⟨(g3, g2), hgad.2.2.2, rfl⟩)
    simpa [S23, p23] using hsub.filter p23
  have hlen01 : 3 ≤ S01.length :=
    three_le_length_of_sublist_pair_symm (by simp [g0, g1, Fin.ext_iff]) hS01_1 hS01_2
  have hlen23 : 3 ≤ S23.length :=
    three_le_length_of_sublist_pair_symm (by simp [g2, g3, Fin.ext_iff]) hS23_1 hS23_2
  have hVact_card : Vact.card = nonIsolCount G := by
    rw [nonIsolCount_def, length_filter_finRange_eq_card]
    congr 1; ext u
    simp [Vact, List.any_eq_true, decide_eq_true_eq]
  have hSact_len : Sact.length ≤ Vact.card + (n - t) := by
    dsimp only [Sact]
    dsimp only [S01] at hlen01
    dsimp only [S23] at hlen23
    omega
  have hSact_mem : ∀ c ∈ Sact, c ∈ Vact.image lift := by
    intro c hc
    have hpc := (List.mem_filter.mp hc).2
    by_cases hcn : c.1 < n
    · simp only [pAct, hcn, ↓reduceDIte, decide_eq_true_eq] at hpc
      exact Finset.mem_image.mpr ⟨⟨c.1, hcn⟩, hpc, Fin.ext rfl⟩
    · simp [pAct, hcn] at hpc
  have hSact_sum : Sact.length = ∑ u ∈ Vact, Sact.count (lift u) := by
    rw [length_eq_sum_count_of_mem (Vact.image lift) hSact_mem,
      Finset.sum_image (fun a _ b _ hab ↦ hlift_inj hab)]
  have hge1 : ∀ u ∈ Vact, 1 ≤ Sact.count (lift u) := by
    intro u hu
    obtain ⟨v, huv⟩ := (Finset.mem_filter.mp hu).2
    have hmem_p : (lift u, lift v) ∈ reducedPairs G := mem_reducedPairs_of_adj huv
    have hsub : [lift u, lift v].Sublist S :=
      hS_red [lift u, lift v] (List.mem_map.mpr ⟨(lift u, lift v), hmem_p, rfl⟩)
    have hpu : pAct (lift u) = true := by simp [pAct, lift, u.2, hu]
    have hpv : pAct (lift v) = true := by
      have hv_act : v ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huv.symm⟩
      simp [pAct, lift, v.2, hv_act]
    have hsub_act : [lift u, lift v].Sublist Sact := by
      simpa [Sact, hpu, hpv] using hsub.filter pAct
    exact (List.count_pos_iff.mpr (by simp)).trans_le (hsub_act.count_le (lift u))
  let Iact : Finset (Fin n) := Vact.filter fun u ↦ Sact.count (lift u) = 1
  let C : Finset (Fin n) := Vact.filter fun u ↦ 2 ≤ Sact.count (lift u)
  have hVpart : Vact = Iact ∪ C := by
    ext u; simp only [Iact, C, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hcnt := hge1 u hu
    by_cases h1 : Sact.count (lift u) = 1
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨hu, by omega⟩
  have hVdisj : Disjoint Iact C := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    omega
  have hVcard_split : Vact.card = Iact.card + C.card := by
    rw [hVpart, Finset.card_union_of_disjoint hVdisj]
  have hsum_ge : Vact.card + C.card ≤ Sact.length := by
    have hsum_eq : Sact.length =
        (∑ u ∈ Iact, Sact.count (lift u)) + ∑ u ∈ C, Sact.count (lift u) := by
      rw [hSact_sum, hVpart, Finset.sum_union hVdisj]
    have h1 : Iact.card ≤ ∑ u ∈ Iact, Sact.count (lift u) := by
      calc Iact.card = ∑ _u ∈ Iact, 1 := by simp
        _ ≤ ∑ u ∈ Iact, Sact.count (lift u) :=
          Finset.sum_le_sum fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    have h2 : 2 * C.card ≤ ∑ u ∈ C, Sact.count (lift u) := by
      calc 2 * C.card = ∑ _u ∈ C, 2 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ C, Sact.count (lift u) :=
          Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
    omega
  have hC_le : C.card ≤ n - t := by omega
  let Visol : Finset (Fin n) := Finset.univ \ Vact
  let I0 : Finset (Fin n) := Iact ∪ Visol
  have hI0_indep : G.IsIndepSet (I0 : Set (Fin n)) := by
    intro u hu v hv hne huv
    have hu_act : u ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩
    have hv_act : v ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huv.symm⟩
    have hu_I : u ∈ Iact := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h | h
      · exact h
      · exact absurd hu_act (Finset.mem_sdiff.mp h).2
    have hv_I : v ∈ Iact := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h | h
      · exact h
      · exact absurd hv_act (Finset.mem_sdiff.mp h).2
    have hcu : Sact.count (lift u) = 1 := (Finset.mem_filter.mp hu_I).2
    have hcv : Sact.count (lift v) = 1 := (Finset.mem_filter.mp hv_I).2
    let puv : Fin (n + 4) → Bool := fun c ↦ decide (c = lift u ∨ c = lift v)
    let T := Sact.filter puv
    have hpu : pAct (lift u) = true := by simp [pAct, lift, u.2, hu_act]
    have hpv : pAct (lift v) = true := by simp [pAct, lift, v.2, hv_act]
    have hsub1 : [lift u, lift v].Sublist Sact := by
      have hsub := hS_red [lift u, lift v] (List.mem_map.mpr
        ⟨(lift u, lift v), mem_reducedPairs_of_adj huv, rfl⟩)
      simpa [Sact, hpu, hpv] using hsub.filter pAct
    have hsub2 : [lift v, lift u].Sublist Sact := by
      have hsub := hS_red [lift v, lift u] (List.mem_map.mpr
        ⟨(lift v, lift u), mem_reducedPairs_of_adj huv.symm, rfl⟩)
      simpa [Sact, hpu, hpv] using hsub.filter pAct
    have hT1 : [lift u, lift v].Sublist T := by
      simpa [T, puv] using hsub1.filter puv
    have hT2 : [lift v, lift u].Sublist T := by
      simpa [T, puv] using hsub2.filter puv
    have hT3 : 3 ≤ T.length :=
      three_le_length_of_sublist_pair_symm (fun h ↦ hne (hlift_inj h)) hT1 hT2
    have hTmem : ∀ c ∈ T, c ∈ ({lift u, lift v} : Finset (Fin (n + 4))) := by
      intro c hc
      simp only [T, List.mem_filter, puv, decide_eq_true_eq] at hc
      simp [hc.2]
    have hTlen : T.length = T.count (lift u) + T.count (lift v) := by
      rw [length_eq_sum_count_of_mem {lift u, lift v} hTmem,
        Finset.sum_pair (fun h ↦ hne (hlift_inj h))]
    have hTu : T.count (lift u) ≤ Sact.count (lift u) := (List.filter_sublist).count_le (lift u)
    have hTv : T.count (lift v) ≤ Sact.count (lift v) := (List.filter_sublist).count_le (lift v)
    omega
  have hI0_card : t ≤ I0.card := by
    have hdisj_iv : Disjoint Iact Visol := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_filter.mp hu1).1
    have hVisol_card : Visol.card = n - Vact.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hV_le : Vact.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [Finset.card_union_of_disjoint hdisj_iv, hVisol_card]
    omega
  exact (mem_independentSetLanguage_iff_exists_isIndepSet_le (⟨n, G⟩, t)).mpr
    ⟨I0, hI0_indep, hI0_card⟩

private lemma independentSetToTwoSCS_mpr_le {n : ℕ} (G : SimpleGraph (Fin n)) {t : ℕ}
    (hmem : (⟨n, G⟩, t) ∈ independentSetLanguage) :
    independentSetToTwoSCS (⟨n, G⟩, t) ∈ twoSCSNoUnivLanguage := by
  classical
  obtain ⟨s, hs⟩ := mem_independentSetLanguage_iff.mp hmem
  have hle : t ≤ n := by
    have := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
    simpa [hs.card_eq] using this
  have hprop := isProper_independentSetToTwoSCS (⟨n, G⟩, t)
  rw [independentSetToTwoSCS_of_le G hle] at hprop
  rw [independentSetToTwoSCS_of_le G hle, mem_twoSCSNoUnivLanguage_iff, mem_scsLanguage_iff,
    TwoSCSInstance.toSCSInstance_def, PaperLib.List.hasCommonSupersequenceLen_iff]
  dsimp only
  refine ⟨hprop, ?_⟩
  let Vact : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun u ↦ ∃ v, G.Adj u v
  let C : Finset (Fin n) := Vact \ s
  let Iact : Finset (Fin n) := Vact ∩ s
  let lift : Fin n → Fin (n + 4) := fun u ↦ ⟨u.1, by omega⟩
  let LC : List (Fin (n + 4)) := ((List.finRange n).filter fun u ↦ decide (u ∈ C)).map lift
  let LI : List (Fin (n + 4)) := ((List.finRange n).filter fun u ↦ decide (u ∈ Iact)).map lift
  let g0 : Fin (n + 4) := ⟨n, by omega⟩
  let g1 : Fin (n + 4) := ⟨n + 1, by omega⟩
  let g2 : Fin (n + 4) := ⟨n + 2, by omega⟩
  let g3 : Fin (n + 4) := ⟨n + 3, by omega⟩
  let S : List (Fin (n + 4)) := LC ++ LI ++ LC ++ [g0, g1, g0, g2, g3, g2]
  have hLC_len : LC.length = C.card := by
    simp only [LC, List.length_map, length_filter_finRange_eq_card, decide_eq_true_eq]
    congr 1; ext u; simp
  have hLI_len : LI.length = Iact.card := by
    simp only [LI, List.length_map, length_filter_finRange_eq_card, decide_eq_true_eq]
    congr 1; ext u; simp
  have hVact_card : Vact.card = nonIsolCount G := by
    rw [nonIsolCount_def, length_filter_finRange_eq_card]
    congr 1; ext u; simp [Vact, List.any_eq_true, decide_eq_true_eq]
  have hCI : C.card + Iact.card = Vact.card := Finset.card_sdiff_add_card_inter Vact s
  have hCs_le : C.card + s.card ≤ n := by
    have hdisj : Disjoint C s := disjoint_sdiff_self_left
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hC_le : C.card ≤ n - t := by have := hs.card_eq; omega
  refine ⟨S, ?_, PaperLib.List.isCommonSupersequence_iff.mpr fun str hstr ↦ ?_⟩
  · dsimp only [S]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rcases List.mem_map.mp hstr with ⟨p, hp, rfl⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
      true_and] at hp
    rcases hp with ⟨u, v, hv⟩ | hp
    · split_ifs at hv with huv
      · obtain rfl := Option.some.inj hv
        have hu_act : u ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩
        have hv_act : v ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huv.symm⟩
        have hmem_LC : ∀ w, w ∈ C → lift w ∈ LC := fun w hw ↦
          List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, by simp [hw]⟩, rfl⟩
        have hmem_LI : ∀ w, w ∈ Iact → lift w ∈ LI := fun w hw ↦
          List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, by simp [hw]⟩, rfl⟩
        have hS1 : (LC ++ LI ++ LC).Sublist S := List.sublist_append_left _ _
        by_cases hus : u ∈ s <;> by_cases hvs : v ∈ s
        · exact (hs.isIndepSet hus hvs (G.ne_of_adj huv) huv).elim
        · have huI : lift u ∈ LI := hmem_LI u (Finset.mem_inter.mpr ⟨hu_act, hus⟩)
          have hvC : lift v ∈ LC := hmem_LC v (Finset.mem_sdiff.mpr ⟨hv_act, hvs⟩)
          have hsub : [lift u, lift v].Sublist (LI ++ LC) := pair_sublist_append huI hvC
          exact (hsub.trans (List.sublist_append_right LC _)).trans
            (by simpa [List.append_assoc] using hS1)
        · have huC : lift u ∈ LC := hmem_LC u (Finset.mem_sdiff.mpr ⟨hu_act, hus⟩)
          have hvI : lift v ∈ LI := hmem_LI v (Finset.mem_inter.mpr ⟨hv_act, hvs⟩)
          have hsub : [lift u, lift v].Sublist (LC ++ LI) := pair_sublist_append huC hvI
          exact (hsub.trans (List.sublist_append_left _ LC)).trans hS1
        · have huC : lift u ∈ LC := hmem_LC u (Finset.mem_sdiff.mpr ⟨hu_act, hus⟩)
          have hvC : lift v ∈ LC := hmem_LC v (Finset.mem_sdiff.mpr ⟨hv_act, hvs⟩)
          have hsub : [lift u, lift v].Sublist ((LC ++ LI) ++ LC) :=
            pair_sublist_append (List.mem_append_left LI huC) hvC
          exact hsub.trans hS1
    · have hS2 : [g0, g1, g0, g2, g3, g2].Sublist S := List.sublist_append_right _ _
      simp only [gadgetPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (List.Sublist.cons_cons g0 (List.Sublist.cons_cons g1 (List.nil_sublist _))).trans hS2
      · exact (List.Sublist.cons g0 (List.Sublist.cons_cons g1
          (List.Sublist.cons_cons g0 (List.nil_sublist _)))).trans hS2
      · exact (List.Sublist.cons g0 (List.Sublist.cons g1 (List.Sublist.cons g0
          (List.Sublist.cons_cons g2 (List.Sublist.cons_cons g3 (List.nil_sublist _)))))).trans hS2
      · exact (List.Sublist.cons g0 (List.Sublist.cons g1 (List.Sublist.cons g0
          (List.Sublist.cons g2 (List.Sublist.cons_cons g3
            (List.Sublist.cons_cons g2 (List.nil_sublist _))))))).trans hS2

/-- Exact soundness and completeness of Timkovskii's reduction:
`independentSetToTwoSCS I ∈ twoSCSNoUnivLanguage` iff `I ∈ independentSetLanguage`. -/
theorem independentSetToTwoSCS_mem_iff (I : IndependentSetInstance) :
    independentSetToTwoSCS I ∈ twoSCSNoUnivLanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, G⟩, t⟩
  by_cases hlt : n < t
  · constructor
    · intro hmem
      rw [independentSetToTwoSCS_of_lt hlt, mem_twoSCSNoUnivLanguage_iff,
        mem_scsLanguage_iff, TwoSCSInstance.toSCSInstance_def,
        PaperLib.List.hasCommonSupersequenceLen_iff] at hmem
      dsimp only at hmem
      obtain ⟨_, S, hlen, hS⟩ := hmem
      have hlen0 : S.length = 0 := Nat.eq_zero_of_le_zero hlen
      have hsub := PaperLib.List.isCommonSupersequence_iff.mp hS [0, 1] (by simp)
      have h2 := hsub.length_le
      simp only [List.length_cons, List.length_nil] at h2
      omega
    · intro hmem
      obtain ⟨s, hs⟩ := mem_independentSetLanguage_iff.mp hmem
      have hcard : t ≤ n := by
        simpa [hs.card_eq] using (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
      omega
  · have hle : t ≤ n := by omega
    exact ⟨independentSetToTwoSCS_mp_le G hle, independentSetToTwoSCS_mpr_le G⟩

/-! ### Section 3: Polynomial-Time Computability and $\mathrm{NP}$-Hardness Transfers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma flatMap_filterMap_eq {α β γ : Type*} (L : List α) (g : α → Option β)
    (f : β → List γ) :
    (L.filterMap g).flatMap f =
      L.flatMap (fun x ↦ match g x with | some y => f y | none => []) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : g x <;> simp [hx, ih]

private lemma nonIsolCount_eq_range_count (G : SimpleGraph.FinGraph) :
    nonIsolCount G.2 =
      ((List.range G.1).filter fun u ↦
        (List.range G.1).any fun v ↦
          (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false).length := by
  rw [nonIsolCount_def]
  dsimp only
  have hfin : (List.finRange G.1).map Fin.val = List.range G.1 :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun u _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [List.any_map]
  congr 1
  funext v
  dsimp only [Function.comp_apply]
  let _ := Classical.decRel G.2.Adj
  exact (encodeFinGraph_getD_entry G u v).symm

/-- `independentSetToTwoSCS` is computable in polynomial time from `encodeIndependentSet` to
`encodeTwoSCS`. -/
theorem computableInPolyTime_independentSetToTwoSCS :
    ComputableInPolyTime encodeIndependentSet encodeTwoSCS independentSetToTwoSCS := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn := computableInPolyTime_numVertices_independentSet
  have ht := computableInPolyTime_target_independentSet
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp hbits0
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp hbits
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hadj2 := pgetD hbits2 (padd (pmul hu2 hn2) hv2)
  have hany : ComputableInPolyTime enc1 encodeBool
      (fun p : IndependentSetInstance × ℕ ↦
        (List.range p.1.1.1).any fun v ↦
          (SimpleGraph.encodeFinGraph p.1.1).getD (p.2 * p.1.1.1 + v) false) :=
    (pfst.comp hn).exists_lt hadj2
  have hnonIsol : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ nonIsolCount I.1.2) :=
    (hn.count_lt hany).of_eq fun I ↦ (nonIsolCount_eq_range_count I.1).symm
  have hbound := padd (padd hnonIsol (pconst 4)) (padd (psub hn ht) (pconst 2))
  have hpairUV : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦
        if (SimpleGraph.encodeFinGraph q.1.1.1).getD (q.1.2 * q.1.1.1.1 + q.2) false then
          encodeUnaryNat q.1.2 ++ encodeUnaryNat q.2
        else []) :=
    ComputableInPolyTime.ite hadj2
      (papp (hu2.comp computableInPolyTime_encodeUnaryNat)
        (hv2.comp computableInPolyTime_encodeUnaryNat))
      (pconst (eb := (id : List Bool → List Bool)) [])
  have hedges := hn.build_flatMap_bool ((pfst.comp hn).build_flatMap_bool hpairUV)
  have en := hn.comp computableInPolyTime_encodeUnaryNat
  have en1 := (padd hn (pconst 1)).comp computableInPolyTime_encodeUnaryNat
  have en2 := (padd hn (pconst 2)).comp computableInPolyTime_encodeUnaryNat
  have en3 := (padd hn (pconst 3)).comp computableInPolyTime_encodeUnaryNat
  have hgadget := papp (papp (papp en en1) (papp en1 en)) (papp (papp en2 en3) (papp en3 en2))
  have hmain := papp
    (papp ((padd hn (pconst 4)).comp computableInPolyTime_encodeUnaryNat)
      (hbound.comp computableInPolyTime_encodeUnaryNat))
    (papp hedges hgadget)
  have hlt_cond := plt hn ht
  let noInst : TwoSCSInstance := ⟨4, [(0, 1), (1, 0), (2, 3), (3, 2)], 0⟩
  have hfull := ComputableInPolyTime.ite hlt_cond
    (pconst (eb := (id : List Bool → List Bool)) (encodeTwoSCS noInst)) hmain
  refine hfull.of_encode_eq fun ⟨⟨n, G⟩, t⟩ ↦ ?_
  by_cases hlt : n < t
  · rw [independentSetToTwoSCS_of_lt hlt]
    simp [hlt, noInst]
  · have hle : t ≤ n := by omega
    rw [independentSetToTwoSCS_of_le G hle, encodeTwoSCS_def]
    dsimp only [Function.comp_apply]
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.flatMap_append, List.flatMap_assoc, List.append_assoc]
    congr 2
    congr 1
    · refine flatMap_finRange_eq_range n _ _ fun u ↦ ?_
      rw [flatMap_filterMap_eq]
      refine flatMap_finRange_eq_range n _ _ fun v ↦ ?_
      have hbit := encodeFinGraph_getD_entry ⟨n, G⟩ u v
      dsimp only at hbit
      rw [hbit]
      let _ := Classical.decRel G.Adj
      by_cases huv : G.Adj u v
      · simp [huv]
      · simp [huv]
    · simp only [gadgetPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`twoSCSNoUnivLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_twoSCSNoUniv :
    PolyTimeManyOneReducible encodeIndependentSet encodeTwoSCS
      independentSetLanguage twoSCSNoUnivLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToTwoSCS, computableInPolyTime_independentSetToTwoSCS,
      fun I ↦ (independentSetToTwoSCS_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `twoSCSNoUnivLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_twoSCSNoUniv :
    PolyTimeManyOneReducible encodeThreeSAT encodeTwoSCS
      threeSATLanguage twoSCSNoUnivLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_twoSCSNoUniv

/-- `twoSCSNoUnivLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeTwoSCS`. -/
theorem twoSCSNoUnivLanguage_isNPHard :
    IsNPHard encodeTwoSCS twoSCSNoUnivLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_twoSCSNoUniv

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `twoSCSLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_twoSCS :
    PolyTimeManyOneReducible encodeThreeSAT encodeTwoSCS
      threeSATLanguage twoSCSLanguage := by
  refine polyTimeManyOneReducible_threeSAT_independentSet.trans ?_
  refine polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToTwoSCS, computableInPolyTime_independentSetToTwoSCS, fun I ↦ ?_⟩
  rw [← independentSetToTwoSCS_mem_iff I, mem_twoSCSNoUnivLanguage_iff, mem_twoSCSLanguage_iff]
  have hp := isProper_independentSetToTwoSCS I
  exact ⟨fun h ↦ ⟨(TwoSCSInstance.isProper_iff.mp hp).1, h.2⟩, fun h ↦ ⟨hp, h.2⟩⟩

/-- `twoSCSLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeTwoSCS`. -/
theorem twoSCSLanguage_isNPHard :
    IsNPHard encodeTwoSCS twoSCSLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_twoSCS

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `scsLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_scs :
    PolyTimeManyOneReducible encodeThreeSAT encodeSCS
      threeSATLanguage scsLanguage := by
  refine polyTimeManyOneReducible_threeSAT_independentSet.trans ?_
  refine polyTimeManyOneReducible_iff.mpr
    ⟨TwoSCSInstance.toSCSInstance ∘ independentSetToTwoSCS,
      computableInPolyTime_independentSetToTwoSCS.comp computableInPolyTime_toSCSInstance,
      fun I ↦ ?_⟩
  rw [← independentSetToTwoSCS_mem_iff I, mem_twoSCSNoUnivLanguage_iff]
  have hp := isProper_independentSetToTwoSCS I
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩

/-- `scsLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSCS`. -/
theorem scsLanguage_isNPHard :
    IsNPHard encodeSCS scsLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_scs

/-! ### Section 4: Concrete Witness Transfers -/

/-- Concrete yes-instance transfer: `independentSetToTwoSCS yesWitnessIndependentSet` belongs to
`twoSCSNoUnivLanguage`. -/
theorem independentSetToTwoSCS_yesWitness_mem :
    independentSetToTwoSCS yesWitnessIndependentSet ∈ twoSCSNoUnivLanguage :=
  (independentSetToTwoSCS_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete no-instance transfer: `independentSetToTwoSCS noWitnessIndependentSet` does not
belong to `twoSCSNoUnivLanguage`. -/
theorem independentSetToTwoSCS_noWitness_not_mem :
    independentSetToTwoSCS noWitnessIndependentSet ∉ twoSCSNoUnivLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem ((independentSetToTwoSCS_mem_iff noWitnessIndependentSet).mp h)

end PaperLib.Computability
