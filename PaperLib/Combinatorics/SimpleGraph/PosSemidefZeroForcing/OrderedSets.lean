module

public import PaperLib.Combinatorics.SimpleGraph.PosSemidefZeroForcing.PosSemidefForcing
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Ordered Vertex Sequences, Complement Duality, and the Minimum Degree Bound

Reusable Layer-3 foundations (under standard Lean axioms) for ordered vertex sequences
(`PaperLib.SimpleGraph.IsOrderedVertexSeq`), the ordered vertex number `OS(G)`
(`PaperLib.SimpleGraph.orderedVertexNumber`), the complement bijection with positive semidefinite
zero forcing sets proving `Z_+(G) + OS(G) = |V(G)|` and `OS(G) ≤ mr_+^𝕜(G)`, and the minimum
degree lower bound `δ(G) ≤ Z_+(G)`.

## Main declarations

- **Ordered vertex sequences and `OS(G)`**:
  - `PaperLib.SimpleGraph.orderedVertexPrefix`, `PaperLib.SimpleGraph.orderedVertexPrefix_def`,
    `PaperLib.SimpleGraph.mem_orderedVertexPrefix`,
    `PaperLib.SimpleGraph.mem_orderedVertexPrefix_self`,
    `PaperLib.SimpleGraph.IsOrderedVertexSeq`, `PaperLib.SimpleGraph.isOrderedVertexSeq_def`,
    `PaperLib.SimpleGraph.isOrderedVertexSeq_nil`,
    `PaperLib.SimpleGraph.IsOrderedVertexSeq.of_append_singleton`,
    `PaperLib.SimpleGraph.orderedVertexNumber`, `PaperLib.SimpleGraph.orderedVertexNumber_def`,
    `PaperLib.SimpleGraph.IsOrderedVertexSeq.length_le_orderedVertexNumber`,
    `PaperLib.SimpleGraph.exists_isOrderedVertexSeq_length_eq`.
- **Complement duality and minimum rank bound**:
  - `PaperLib.SimpleGraph.IsOrderedVertexSeq.isPosSemidefZeroForcingSet_compl`,
    `PaperLib.SimpleGraph.IsPosSemidefZeroForcingSet.exists_isOrderedVertexSeq_compl`,
    `PaperLib.SimpleGraph.posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_natCard`,
    `PaperLib.SimpleGraph.posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_card`,
    `PaperLib.SimpleGraph.orderedVertexNumber_le_posSemidefMinRank`.
- **Head-degree bound, minimum degree bound, and evaluation on `K₂`**:
  - `PaperLib.SimpleGraph.IsOrderedVertexSeq.ncard_neighborSet_head_add_length_le_natCard`,
    `PaperLib.SimpleGraph.IsOrderedVertexSeq.degree_head_add_length_le_card`,
    `PaperLib.SimpleGraph.orderedVertexNumber_add_minDegree_le_card`,
    `PaperLib.SimpleGraph.minDegree_le_posSemidefZeroForcingNumber`,
    `PaperLib.SimpleGraph.orderedVertexNumber_top_two`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, 2007. DOI: `10.1007/978-1-84628-970-5`.
- F. Barioli, S. Fallat, and L. Hogben, *Computation of minimal rank and path cover number for
  certain graphs*, Linear Algebra and its Applications (2004).
  DOI: `10.1016/j.laa.2004.06.019`.
- J. Ekstrand, C. Erickson, H. T. Hall, D. Hay, L. Hogben, R. Johnson, N. Kingsley, S. Osborne,
  T. Peters, J. Roat, A. Ross, D. D. Row, N. Warnberg, and M. Young, *Positive semidefinite zero
  forcing*, Linear Algebra and its Applications (2013).
  DOI: `10.1016/j.laa.2013.05.020`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.Matrix
open scoped ComplexOrder

universe u

section OrderedSets

variable {V W : Type*}

/-- Prefix set `{v_0, …, v_k}` of the first `k + 1` vertices of a list `S : List V`. -/
@[expose] def orderedVertexPrefix (S : List V) (k : ℕ) : Set V :=
  {x : V | x ∈ S.take (k + 1)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.orderedVertexPrefix`. -/
lemma orderedVertexPrefix_def (S : List V) (k : ℕ) :
    orderedVertexPrefix S k = {x : V | x ∈ S.take (k + 1)} := rfl

/-- Membership criterion for `PaperLib.SimpleGraph.orderedVertexPrefix`. -/
@[simp, grind =]
lemma mem_orderedVertexPrefix (S : List V) (k : ℕ) (x : V) :
    x ∈ orderedVertexPrefix S k ↔ x ∈ S.take (k + 1) := Iff.rfl

/-- The `i`-th vertex `S[i]` belongs to `orderedVertexPrefix S i`. -/
lemma mem_orderedVertexPrefix_self (S : List V) (i : Fin S.length) :
    S[i] ∈ orderedVertexPrefix S i.1 :=
  List.mem_take_iff_getElem.mpr ⟨i.1, lt_min (Nat.lt_succ_self i.1) i.2, rfl⟩

/-- A list `S : List V` is an **ordered vertex sequence** (or **OS-sequence**) in `G` if `S` is
duplicate-free and for each `i : Fin S.length`, there exists `w ∉ orderedVertexPrefix S i` adjacent
to `S[i]` and to no other vertex in the connected component of `S[i]` inside
`G.induce (orderedVertexPrefix S i)`. -/
@[expose] def IsOrderedVertexSeq (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length,
    ∃ w ∉ orderedVertexPrefix S i.1, G.Adj w S[i] ∧
      ∀ (z : V) (hz : z ∈ orderedVertexPrefix S i.1),
        (G.induce (orderedVertexPrefix S i.1)).Reachable
          ⟨S[i], mem_orderedVertexPrefix_self S i⟩ ⟨z, hz⟩ →
          G.Adj w z → z = S[i]

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsOrderedVertexSeq`. -/
lemma isOrderedVertexSeq_def (G : SimpleGraph V) (S : List V) :
    IsOrderedVertexSeq G S =
      (S.Nodup ∧ ∀ i : Fin S.length,
        ∃ w ∉ orderedVertexPrefix S i.1, G.Adj w S[i] ∧
          ∀ (z : V) (hz : z ∈ orderedVertexPrefix S i.1),
            (G.induce (orderedVertexPrefix S i.1)).Reachable
              ⟨S[i], mem_orderedVertexPrefix_self S i⟩ ⟨z, hz⟩ →
              G.Adj w z → z = S[i]) := rfl

/-- The empty list is an ordered vertex sequence in every graph. -/
@[simp]
lemma isOrderedVertexSeq_nil (G : SimpleGraph V) : IsOrderedVertexSeq G [] :=
  ⟨List.nodup_nil, fun i ↦ Fin.elim0 i⟩

private lemma induce_reachable_of_eq {G : SimpleGraph V} {A B : Set V} (hAB : A = B)
    {x y : V} {hxA : x ∈ A} {hyA : y ∈ A}
    (hr : (G.induce A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩) :
    (G.induce B).Reachable ⟨x, hAB ▸ hxA⟩ ⟨y, hAB ▸ hyA⟩ := by
  subst hAB; exact hr

private lemma orderedVertexStep_iff_posSemidefForces {G : SimpleGraph V} {S : List V}
    (i : Fin S.length) (w : V) :
    (w ∉ orderedVertexPrefix S i.1 ∧ G.Adj w S[i] ∧
      ∀ (z : V) (hz : z ∈ orderedVertexPrefix S i.1),
        (G.induce (orderedVertexPrefix S i.1)).Reachable
          ⟨S[i], mem_orderedVertexPrefix_self S i⟩ ⟨z, hz⟩ →
          G.Adj w z → z = S[i]) ↔
      PosSemidefForces G (orderedVertexPrefix S i.1)ᶜ w S[i] := by
  have hcc : ((orderedVertexPrefix S i.1)ᶜ)ᶜ = orderedVertexPrefix S i.1 := compl_compl _
  have hself : S[i] ∉ (orderedVertexPrefix S i.1)ᶜ :=
    not_not.mpr (mem_orderedVertexPrefix_self S i)
  constructor
  · rintro ⟨hw, hadj, huniq⟩
    refine ⟨hw, hself, hadj, fun z hz hr hadj_wz ↦ ?_⟩
    exact huniq z (not_not.mp hz) (induce_reachable_of_eq hcc hr) hadj_wz
  · rintro ⟨hw, _, hadj, huniq⟩
    refine ⟨hw, hadj, fun z hz hr hadj_wz ↦ ?_⟩
    exact huniq z (not_not.mpr hz) (induce_reachable_of_eq hcc.symm hr) hadj_wz

/-- Prefix closure: if `S ++ [v]` is an ordered vertex sequence in `G`, so is `S`. -/
theorem IsOrderedVertexSeq.of_append_singleton {G : SimpleGraph V} {S : List V} {v : V}
    (h : IsOrderedVertexSeq G (S ++ [v])) : IsOrderedVertexSeq G S := by
  refine ⟨(List.nodup_append.mp h.1).1, fun i ↦ ?_⟩
  have hi' : i.1 < (S ++ [v]).length := by simp [Nat.lt_succ_of_lt i.2]
  have htake : orderedVertexPrefix (S ++ [v]) i.1 = orderedVertexPrefix S i.1 := by
    simp [orderedVertexPrefix, List.take_append_of_le_length (Nat.succ_le_of_lt i.2)]
  have hget : (S ++ [v])[i.1]'hi' = S[i] := List.getElem_append_left i.2
  obtain ⟨w, hw⟩ := h.2 ⟨i.1, hi'⟩
  have hpf := (orderedVertexStep_iff_posSemidefForces ⟨i.1, hi'⟩ w).mp hw
  simp only [Fin.getElem_fin] at hpf
  rw [htake, hget] at hpf
  exact ⟨w, (orderedVertexStep_iff_posSemidefForces i w).mpr hpf⟩

/-- **Ordered-set to positive-semidefinite forcing**: for every ordered vertex sequence `S` in `G`,
the complement `{x : V | x ∉ S}` is a positive semidefinite zero forcing set of `G`. -/
theorem IsOrderedVertexSeq.isPosSemidefZeroForcingSet_compl {G : SimpleGraph V} {S : List V}
    (h : IsOrderedVertexSeq G S) :
    IsPosSemidefZeroForcingSet G {x : V | x ∉ S} := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton init v ih =>
      have hinit : IsOrderedVertexSeq G init := h.of_append_singleton
      have hzf_init : IsPosSemidefZeroForcingSet G {x : V | x ∉ init} := ih hinit
      let last : Fin (init ++ [v]).length := ⟨init.length, by simp⟩
      obtain ⟨w, hw⟩ := h.2 last
      have hpf : PosSemidefForces G (orderedVertexPrefix (init ++ [v]) last.1)ᶜ w
          ((init ++ [v])[last]) :=
        (orderedVertexStep_iff_posSemidefForces last w).mp hw
      have hpre : (orderedVertexPrefix (init ++ [v]) last.1)ᶜ = {x : V | x ∉ init ++ [v]} := by
        have ht : (init ++ [v]).take (init.length + 1) = init ++ [v] :=
          List.take_of_length_le (by simp)
        ext x; simp [orderedVertexPrefix, last, ht]
      have hlast_val : (init ++ [v])[last] = v := by simp [last]
      rw [hpre, hlast_val] at hpf
      have hv_step : v ∈ posSemidefForcingStep G {x : V | x ∉ init ++ [v]} := Or.inr ⟨w, hpf⟩
      have hsub :
          {x : V | x ∉ init} ⊆ posSemidefForcingClosure G {x : V | x ∉ init ++ [v]} := by
        intro x hx
        by_cases hxv : x = v
        · subst hxv; exact posSemidefForcingStep_subset_closure G _ hv_step
        · refine subset_posSemidefForcingClosure G _ ?_
          simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, not_or] at hx ⊢
          exact ⟨hx, hxv⟩
      have hcl := posSemidefForcingClosure_mono (G := G) hsub
      rw [posSemidefForcingClosure_idem G,
        show posSemidefForcingClosure G {x : V | x ∉ init} = Set.univ from hzf_init] at hcl
      exact Set.eq_univ_of_subset hcl rfl

/-- **Positive-semidefinite forcing to ordered-set**: for every positive semidefinite zero forcing
set `X` in a finite graph `G`, there exists an ordered vertex sequence `S` whose underlying vertex
set is `Xᶜ` (with `S.length = (Xᶜ).ncard`). -/
theorem IsPosSemidefZeroForcingSet.exists_isOrderedVertexSeq_compl [Finite V] {G : SimpleGraph V}
    {X : Set V} (hX : IsPosSemidefZeroForcingSet G X) :
    ∃ S : List V, IsOrderedVertexSeq G S ∧ {x : V | x ∈ S} = Xᶜ ∧ S.length = (Xᶜ).ncard := by
  classical
  obtain ⟨L, hL, hnod, hdisj, huniv, _⟩ :=
    exists_isPosSemidefForcingSeq_of_isPosSemidefZeroForcingSet hX
  set T : List V := L.map Prod.snd
  set S : List V := T.reverse
  have hS_nod : S.Nodup := List.nodup_reverse.mpr hnod
  have hS_set : {x : V | x ∈ S} = Xᶜ := by
    ext x
    simp only [S, List.mem_reverse, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · exact fun hxT hxX ↦ Set.disjoint_left.mp hdisj hxX hxT
    · intro hxX
      have hx_all : x ∈ X ∪ {v | v ∈ T} := huniv.symm ▸ trivial
      exact hx_all.resolve_left hxX
  have hlen_S : S.length = L.length := by simp [S, T]
  have hseq : IsOrderedVertexSeq G S := by
    refine ⟨hS_nod, fun i ↦ ?_⟩
    have hiL : i.1 < L.length := hlen_S ▸ i.2
    set j : ℕ := L.length - 1 - i.1
    have hj : j < L.length := by omega
    have hSi : S[i] = L[j].2 := by simp [S, T, List.getElem_reverse, j]
    have hpre_compl : (orderedVertexPrefix S i.1)ᶜ = forcingPrefix X L j := by
      ext x
      simp only [orderedVertexPrefix, Set.mem_compl_iff, Set.mem_ofPred_eq, forcingPrefix_def,
        Set.mem_union]
      constructor
      · intro hnot_take
        by_cases hxX : x ∈ X
        · exact Or.inl hxX
        · refine Or.inr ?_
          have hxS : x ∈ S := by
            have hx_mem : x ∈ {y : V | y ∈ S} := hS_set.symm ▸ hxX
            exact hx_mem
          obtain ⟨r, hr_len, hr_eq⟩ := List.mem_iff_getElem.mp hxS
          have hr_ge : i.1 + 1 ≤ r := by
            by_contra hlt; push Not at hlt
            exact hnot_take (List.mem_take_iff_getElem.mpr ⟨r, lt_min hlt hr_len, hr_eq⟩)
          set m : ℕ := L.length - 1 - r
          have hm_lt_j : m < j := by omega
          have hm_lt_L : m < L.length := by omega
          have hLm : L[m].2 = x := by
            have hSr : S[r] = L[m].2 := by simp [S, T, List.getElem_reverse, m]
            exact hSr.symm.trans hr_eq
          exact List.mem_map.mpr ⟨L[m], List.mem_take_iff_getElem.mpr
            ⟨m, lt_min hm_lt_j hm_lt_L, rfl⟩, hLm⟩
      · rintro (hxX | htake_j) htake_S
        · have hxS : x ∈ S := List.mem_of_mem_take htake_S
          have hx_compl : x ∈ Xᶜ := hS_set ▸ hxS
          exact hx_compl hxX
        · obtain ⟨p, hp_t, hp_snd⟩ := List.mem_map.mp htake_j
          obtain ⟨m, hm_min, hp_eq⟩ := List.mem_take_iff_getElem.mp hp_t
          have hm_lt_j : m < j := (lt_min_iff.mp hm_min).1
          obtain ⟨r, hr_min, hSr_eq⟩ := List.mem_take_iff_getElem.mp htake_S
          have hr_le : r ≤ i.1 := Nat.lt_succ_iff.mp (lt_min_iff.mp hr_min).1
          have hr_len : r < S.length := (lt_min_iff.mp hr_min).2
          set m' : ℕ := L.length - 1 - r
          have hm'_lt : m' < L.length := by omega
          have hSr_val : S[r] = L[m'].2 := by simp [S, T, List.getElem_reverse, m']
          have heq_T : T[m]'(by simp [T]; omega) = T[m']'(by simp [T]; omega) := by
            simp [T, hp_eq, hp_snd, ← hSr_eq, hSr_val]
          have hinj := List.nodup_iff_injective_getElem.mp hnod
          have hmm' : m = m' := Fin.val_eq_of_eq <| hinj
            (a₁ := ⟨m, by simp [T]; omega⟩) (a₂ := ⟨m', by simp [T]; omega⟩) heq_T
          omega
    have hstep_j : PosSemidefForces G (forcingPrefix X L j) L[j].1 L[j].2 := by
      simpa using hL ⟨j, hj⟩
    rw [← hpre_compl, ← hSi] at hstep_j
    exact ⟨L[j].1, (orderedVertexStep_iff_posSemidefForces i L[j].1).mpr hstep_j⟩
  have hcard : S.length = (Xᶜ).ncard := by
    rw [← hS_set]
    have hfin : ({x : V | x ∈ S} : Set V) = (S.toFinset : Set V) := by ext; simp
    rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hS_nod]
  exact ⟨S, hseq, hS_set, hcard⟩

/-- The **ordered vertex number** `OS(G)` of a graph `G`: the maximum length of an ordered vertex
sequence in `G`. -/
noncomputable def orderedVertexNumber (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ S : List V, IsOrderedVertexSeq G S ∧ S.length = m}

/-- Definitional unfolding of `PaperLib.SimpleGraph.orderedVertexNumber`. -/
lemma orderedVertexNumber_def (G : SimpleGraph V) :
    orderedVertexNumber G =
      sSup {m : ℕ | ∃ S : List V, IsOrderedVertexSeq G S ∧ S.length = m} := by rfl

private lemma bddAbove_orderedVertexSeq_lengths [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ S : List V, IsOrderedVertexSeq G S ∧ S.length = m} := by
  have := Fintype.ofFinite V
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  rw [Nat.card_eq_fintype_card]
  exact hS.1.length_le_card

/-- Every ordered vertex sequence in a finite graph has length at most `orderedVertexNumber G`. -/
theorem IsOrderedVertexSeq.length_le_orderedVertexNumber [Finite V] {G : SimpleGraph V}
    {S : List V} (hS : IsOrderedVertexSeq G S) :
    S.length ≤ orderedVertexNumber G :=
  le_csSup (bddAbove_orderedVertexSeq_lengths G) ⟨S, hS, rfl⟩

/-- Attainment of `PaperLib.SimpleGraph.orderedVertexNumber` on finite graphs. -/
theorem exists_isOrderedVertexSeq_length_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : List V, IsOrderedVertexSeq G S ∧ S.length = orderedVertexNumber G :=
  Nat.sSup_mem (s := {m : ℕ | ∃ S : List V, IsOrderedVertexSeq G S ∧ S.length = m})
    ⟨0, [], isOrderedVertexSeq_nil G, rfl⟩ (bddAbove_orderedVertexSeq_lengths G)

/-- **Exact `Z_+` / `OS` complement duality (`Nat.card` form)**:
`posSemidefZeroForcingNumber G + orderedVertexNumber G = Nat.card V`. -/
theorem posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_natCard [Finite V]
    (G : SimpleGraph V) :
    posSemidefZeroForcingNumber G + orderedVertexNumber G = Nat.card V := by
  classical
  obtain ⟨X, hX, hX_card⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G
  obtain ⟨S₁, hS₁, _, hS₁_len⟩ := hX.exists_isOrderedVertexSeq_compl
  have h1 : Nat.card V ≤ posSemidefZeroForcingNumber G + orderedVertexNumber G := by
    have hle := hS₁.length_le_orderedVertexNumber
    have hsum : X.ncard + (Xᶜ).ncard = Nat.card V := Set.ncard_add_ncard_compl X
    omega
  obtain ⟨S₂, hS₂, hS₂_len⟩ := exists_isOrderedVertexSeq_length_eq G
  have hzf₂ := hS₂.isPosSemidefZeroForcingSet_compl
  have hle₂ := posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hzf₂
  have hS₂_card : ({x : V | x ∈ S₂} : Set V).ncard = S₂.length := by
    have hfin : ({x : V | x ∈ S₂} : Set V) = (S₂.toFinset : Set V) := by ext; simp
    rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hS₂.1]
  have hsum₂ :
      ({x : V | x ∈ S₂} : Set V).ncard + ({x : V | x ∉ S₂} : Set V).ncard = Nat.card V :=
    Set.ncard_add_ncard_compl {x : V | x ∈ S₂}
  omega

/-- **Exact `Z_+` / `OS` complement duality (`Fintype.card` form)**:
`posSemidefZeroForcingNumber G + orderedVertexNumber G = Fintype.card V`. -/
theorem posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_card [Fintype V]
    (G : SimpleGraph V) :
    posSemidefZeroForcingNumber G + orderedVertexNumber G = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using
    posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_natCard G

/-- **Ordered-vertex lower bound on positive semidefinite minimum rank**:
`orderedVertexNumber G ≤ posSemidefMinRank G 𝕜` over any `RCLike` scalar field `𝕜`. -/
theorem orderedVertexNumber_le_posSemidefMinRank [Fintype V] (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] :
    orderedVertexNumber G ≤ posSemidefMinRank G 𝕜 := by
  have h1 := posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_card G
  have h2 := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G 𝕜
  have h3 := posSemidefMaxNullity_le_posSemidefZeroForcingNumber G 𝕜
  omega

end OrderedSets

/-! ### 2. Minimum Degree Lower Bound (`δ(G) ≤ Z_+(G)`) -/

section MinDegreeBound

variable {V : Type u}

private lemma ncard_neighborSet_induce_eq_of_subset {G : SimpleGraph V} {U : Set V}
    {v : V} (hv : v ∈ U) (hsub : G.neighborSet v ⊆ U) :
    ((G.induce U).neighborSet ⟨v, hv⟩).ncard = (G.neighborSet v).ncard := by
  have himg : Subtype.val '' ((G.induce U).neighborSet ⟨v, hv⟩) = G.neighborSet v := by
    ext x
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists]
    exact ⟨fun ⟨a, _, hadj, heq⟩ ↦ heq ▸ hadj, fun hadj ↦ ⟨x, hsub hadj, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma filter_take_subset_take {l : List V} (p : V → Bool) (hnod : l.Nodup)
    {a idx : ℕ} (hidx : idx < l.length) (ha : a < (l.filter p).length)
    (heq_end : (l.filter p)[a] = l[idx]) (r : ℕ) (hr : r ≤ a) :
    (l.filter p)[r]'(Nat.lt_of_le_of_lt hr ha) ∈ l.take (idx + 1) := by
  induction l generalizing a idx r with
  | nil => simp at hidx
  | cons hd tl ih =>
      obtain ⟨hd_not_tl, hnod_tl⟩ := List.nodup_cons.mp hnod
      by_cases hphd : p hd = true
      · simp only [List.filter_cons_of_pos hphd] at ha heq_end ⊢
        cases r with
        | zero => simp [List.take]
        | succ r' =>
            cases a with
            | zero => omega
            | succ a' =>
                cases idx with
                | zero =>
                    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at heq_end
                    exact False.elim (hd_not_tl
                      (heq_end ▸ List.mem_of_mem_filter (List.getElem_mem _)))
                | succ idx' =>
                    simp only [List.getElem_cons_succ] at heq_end ⊢
                    rw [List.take_succ_cons, List.mem_cons]
                    exact Or.inr (ih hnod_tl (Nat.lt_of_succ_lt_succ hidx)
                      (Nat.lt_of_succ_lt_succ ha) heq_end r' (by omega))
      · simp only [List.filter_cons_of_neg hphd] at ha heq_end ⊢
        cases idx with
        | zero =>
            have heq0 : (tl.filter p)[a]'ha = hd := by simpa using heq_end
            exact False.elim (hd_not_tl (heq0 ▸ List.mem_of_mem_filter (List.getElem_mem _)))
        | succ idx' =>
            have heq_s : (tl.filter p)[a]'ha = tl[idx']'(Nat.lt_of_succ_lt_succ hidx) := by
              simpa using heq_end
            rw [List.take_succ_cons, List.mem_cons]
            exact Or.inr (ih hnod_tl (Nat.lt_of_succ_lt_succ hidx) ha heq_s r hr)

private lemma isOrderedVertexSeq_filter_component {G : SimpleGraph V} {v₁ : V} {rest : List V}
    (hS : IsOrderedVertexSeq G (v₁ :: rest)) :
    let S := v₁ :: rest
    let Sset : Set V := {x : V | x ∈ S}
    let C₁ : Set V := {x : V | ∃ hx : x ∈ Sset,
      (G.induce Sset).Reachable ⟨v₁, List.mem_cons_self⟩ ⟨x, hx⟩}
    let U : Set V := C₁ ∪ Ssetᶜ
    ∃ (rest' : List U) (hv₁U : v₁ ∈ U),
      IsOrderedVertexSeq (G.induce U) (⟨v₁, hv₁U⟩ :: rest') ∧
        (⟨v₁, hv₁U⟩ :: rest').length = C₁.ncard := by
  classical
  intro S Sset C₁ U
  have hv₁C : v₁ ∈ C₁ := ⟨List.mem_cons_self, Reachable.refl _⟩
  have hv₁U : v₁ ∈ U := Or.inl hv₁C
  let p : V → Bool := fun x ↦ decide (x ∈ C₁)
  let S_filt : List V := rest.filter p
  have hf_eq : S.filter p = v₁ :: S_filt := by simp [S, S_filt, p, hv₁C]
  have hnod_f : (v₁ :: S_filt).Nodup := hf_eq ▸ hS.1.filter p
  have hmem_f : ∀ x, x ∈ v₁ :: S_filt ↔ x ∈ C₁ := by
    intro x
    rw [← hf_eq, List.mem_filter]
    exact ⟨fun ⟨_, hpx⟩ ↦ of_decide_eq_true hpx, fun hxC ↦ ⟨hxC.1, decide_eq_true hxC⟩⟩
  let rest' : List U := S_filt.attach.map fun ⟨x, hx⟩ ↦
    ⟨x, Or.inl ((hmem_f x).mp (List.mem_cons_of_mem v₁ hx))⟩
  let S_U : List U := ⟨v₁, hv₁U⟩ :: rest'
  have hmap_val : S_U.map Subtype.val = v₁ :: S_filt := by simp [S_U, rest', List.map_map]
  have hlen_SU : S_U.length = (S.filter p).length := by
    have h1 := congrArg List.length hmap_val
    rw [List.length_map, ← hf_eq] at h1
    exact h1
  have hnod_U : S_U.Nodup := List.Nodup.of_map Subtype.val (hmap_val ▸ hnod_f)
  refine ⟨rest', hv₁U, ⟨hnod_U, fun i' ↦ ?_⟩, ?_⟩
  · change ∃ w ∉ orderedVertexPrefix S_U i'.1, _
    set x₀ : V := (S_U[i']).1
    have hx₀_f : x₀ ∈ v₁ :: S_filt := by
      rw [← hmap_val]
      exact List.mem_map.mpr ⟨S_U[i'], List.getElem_mem i'.2, rfl⟩
    have hx₀C : x₀ ∈ C₁ := (hmem_f x₀).mp hx₀_f
    obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hx₀C.1
    obtain ⟨w, hw_not, hadj_w, huniq_w⟩ := hS.2 ⟨idx, hidx_len⟩
    simp only [Fin.getElem_fin] at hadj_w huniq_w
    have hwU : w ∈ U := by
      by_cases hwS : w ∈ Sset
      · have hadj_ind : (G.induce Sset).Adj ⟨x₀, hx₀C.1⟩ ⟨w, hwS⟩ := by
          change G.Adj x₀ w; rw [← hidx_eq]; exact hadj_w.symm
        exact Or.inl ⟨hwS, hx₀C.2.trans (Adj.reachable hadj_ind)⟩
      · exact Or.inr hwS
    have hi'_fp : i'.1 < (S.filter p).length := hlen_SU ▸ i'.2
    have hget_fp : ∀ (r : ℕ) (hr : r < S_U.length),
        (S.filter p)[r]'(hlen_SU ▸ hr) = (S_U[r]'hr).1 := by
      intro r hr
      have hm : (S_U.map Subtype.val)[r]'(by rw [List.length_map]; exact hr) = (S_U[r]'hr).1 :=
        List.getElem_map Subtype.val
      have hcongr : S.filter p = S_U.map Subtype.val := hf_eq.trans hmap_val.symm
      simpa only [hcongr] using hm
    have hsub_pref : ∀ u : U, u ∈ orderedVertexPrefix S_U i'.1 →
        u.1 ∈ orderedVertexPrefix S idx := by
      intro u hu
      obtain ⟨r, hr_min, hr_eq⟩ := List.mem_take_iff_getElem.mp hu
      have hr_le : r ≤ i'.1 := Nat.lt_succ_iff.mp (lt_min_iff.mp hr_min).1
      have hr_su : r < S_U.length := (lt_min_iff.mp hr_min).2
      have hmem_take := filter_take_subset_take p hS.1 hidx_len hi'_fp
        ((hget_fp i'.1 i'.2).trans hidx_eq.symm) r hr_le
      rwa [hget_fp r hr_su, hr_eq] at hmem_take
    have hadj_U : (G.induce U).Adj ⟨w, hwU⟩ (S_U[i']) := by
      change G.Adj w x₀; rwa [← hidx_eq]
    refine ⟨⟨w, hwU⟩, fun hw_in ↦ hw_not (hsub_pref _ hw_in), hadj_U, fun z hz hr hadj_wz ↦ ?_⟩
    let emb : (G.induce U).induce (orderedVertexPrefix S_U i'.1) →g
        G.induce (orderedVertexPrefix S idx) :=
      { toFun := fun a ↦ ⟨a.1.1, hsub_pref a.1 a.2⟩
        map_rel' := fun h ↦ h }
    obtain ⟨q⟩ := hr
    have hr_S : (G.induce (orderedVertexPrefix S idx)).Reachable
        ⟨S[idx], mem_orderedVertexPrefix_self S ⟨idx, hidx_len⟩⟩
        ⟨z.1, hsub_pref z hz⟩ := by
      have hstart : (⟨S[idx], mem_orderedVertexPrefix_self S ⟨idx, hidx_len⟩⟩ :
          orderedVertexPrefix S idx) =
          emb ⟨S_U[i'], mem_orderedVertexPrefix_self S_U i'⟩ := Subtype.ext hidx_eq
      rw [hstart]
      exact ⟨q.map emb⟩
    exact Subtype.ext ((huniq_w z.1 (hsub_pref z hz) hr_S hadj_wz).trans hidx_eq)
  · change S_U.length = C₁.ncard
    have hfin : C₁ = ((v₁ :: S_filt).toFinset : Set V) := by
      ext x; rw [Finset.mem_coe, List.mem_toFinset]; exact (hmem_f x).symm
    have hlen_eq : S_U.length = (v₁ :: S_filt).length := by
      simpa using congrArg List.length hmap_val
    rw [hlen_eq, hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod_f]

private lemma isOrderedVertexSeq_dropLast_delete_witness {G : SimpleGraph V} {v₁ v₂ : V}
    {tail : List V} (hS : IsOrderedVertexSeq G (v₁ :: v₂ :: tail))
    (hconn : ∀ y ∈ (v₁ :: v₂ :: tail),
      ∃ hy : y ∈ ({x : V | x ∈ v₁ :: v₂ :: tail} : Set V),
        (G.induce {x : V | x ∈ v₁ :: v₂ :: tail}).Reachable ⟨v₁, List.mem_cons_self⟩ ⟨y, hy⟩) :
    ∃ w_m : V, w_m ∉ v₁ :: v₂ :: tail ∧ ¬ G.Adj w_m v₁ ∧
      ∃ (rest_U : List ({w_m}ᶜ : Set V)) (hv₁U : v₁ ∈ ({w_m}ᶜ : Set V)),
        IsOrderedVertexSeq (G.induce ({w_m}ᶜ : Set V)) (⟨v₁, hv₁U⟩ :: rest_U) ∧
          (⟨v₁, hv₁U⟩ :: rest_U).length = (v₁ :: v₂ :: tail).length - 1 := by
  set S : List V := v₁ :: v₂ :: tail
  set Sset : Set V := {x : V | x ∈ S}
  let last : Fin S.length := ⟨S.length - 1, by simp [S]⟩
  have hpref_last : orderedVertexPrefix S last.1 = Sset := by
    have ht : S.take (last.1 + 1) = S := List.take_of_length_le (by simp [last, S])
    ext x; simp [orderedVertexPrefix, ht, Sset]
  obtain ⟨w_m, hw_not, _, huniq_wm⟩ := hS.2 last
  have hw_not_S : w_m ∉ Sset := hpref_last ▸ hw_not
  have hv₁_ne_last : v₁ ≠ S[last] := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hS.1
    have h0 : (0 : ℕ) = last.1 := Fin.val_eq_of_eq <|
      hinj (a₁ := ⟨0, by simp [S]⟩) (a₂ := last) (by simpa [S] using heq)
    simp [last, S] at h0
  have hnot_adj_v₁ : ¬ G.Adj w_m v₁ := by
    intro hadj_v1
    have hr_last := (hconn _ (List.getElem_mem last.2)).2
    have hr_pref := induce_reachable_of_eq hpref_last.symm hr_last.symm
    exact hv₁_ne_last (huniq_wm v₁ (hpref_last.symm ▸ List.mem_cons_self) hr_pref hadj_v1)
  set U : Set V := ({w_m}ᶜ : Set V)
  have hv₁U : v₁ ∈ U := fun h ↦ hw_not_S (Set.mem_singleton_iff.mp h ▸ List.mem_cons_self)
  let init : List V := v₁ :: (v₂ :: tail).dropLast
  let v_last : V := S[last]
  have hS_split : S = init ++ [v_last] := by
    have hne : S ≠ [] := by simp [S]
    have hd := (List.dropLast_append_getLast hne).symm
    have hdl : S.dropLast = init := by simp [S, init]
    have hgl : S.getLast hne = v_last := by simp [List.getLast_eq_getElem, last, v_last]
    rwa [hdl, hgl] at hd
  have hinit_os : IsOrderedVertexSeq G init := (hS_split ▸ hS).of_append_singleton
  have hinit_mem_U : ∀ x ∈ init, x ∈ U := by
    intro x hx hxw
    rw [Set.mem_singleton_iff] at hxw
    subst hxw
    refine hw_not_S ?_
    change x ∈ S; rw [hS_split]; exact List.mem_append_left _ hx
  let rest_U : List U := ((v₂ :: tail).dropLast).attach.map fun ⟨x, hx⟩ ↦
    ⟨x, hinit_mem_U x (List.mem_cons_of_mem v₁ hx)⟩
  let S_U : List U := ⟨v₁, hv₁U⟩ :: rest_U
  have hmap_U : S_U.map Subtype.val = init := by simp [S_U, rest_U, init, List.map_map]
  have hlen_SU_init : S_U.length = init.length := by
    simpa using congrArg List.length hmap_U
  have hlen_init_last : init.length = last.1 := by
    have hl := congrArg List.length hS_split
    simp [last, S] at hl ⊢; omega
  refine ⟨w_m, hw_not_S, hnot_adj_v₁, rest_U, hv₁U, ?_, ?_⟩
  · refine ⟨List.Nodup.of_map Subtype.val (hmap_U ▸ hinit_os.1), fun i ↦ ?_⟩
    change ∃ w ∉ orderedVertexPrefix S_U i.1, _
    have hi_init : i.1 < init.length := hlen_SU_init ▸ i.2
    obtain ⟨w_i, hwi_not, hadj_wi, huniq_wi⟩ := hinit_os.2 ⟨i.1, hi_init⟩
    have hSi_eq : (S_U[i]).1 = init[i.1] := by
      have hm : (S_U.map Subtype.val)[i.1]'(by rw [List.length_map]; exact i.2) = (S_U[i]).1 :=
        List.getElem_map Subtype.val
      simpa [hmap_U] using hm.symm
    have hwi_ne_wm : w_i ≠ w_m := by
      intro heq_w
      subst heq_w
      have hiS : init[i.1] ∈ Sset := by
        change init[i.1] ∈ S
        rw [hS_split]
        exact List.mem_append_left _ (List.getElem_mem hi_init)
      have hr_last := (hconn _ (List.getElem_mem last.2)).2.symm.trans (hconn _ hiS).2
      have heq_v := huniq_wm (init[i.1]) (hpref_last.symm ▸ hiS)
        (induce_reachable_of_eq hpref_last.symm hr_last) hadj_wi
      have hi_S : i.1 < S.length := by omega
      have hget_S : S[i.1]'hi_S = init[i.1] := by
        have h? : S[i.1]? = init[i.1]? := by rw [hS_split, List.getElem?_append_left hi_init]
        rw [List.getElem?_eq_getElem hi_S, List.getElem?_eq_getElem hi_init] at h?
        exact Option.some.inj h?
      have hinj := List.nodup_iff_injective_getElem.mp hS.1
      have hi_eq_last : i.1 = last.1 := Fin.val_eq_of_eq <|
        hinj (a₁ := ⟨i.1, hi_S⟩) (a₂ := last) (hget_S.trans heq_v)
      omega
    have hpref_U : ∀ u : U, u ∈ orderedVertexPrefix S_U i.1 ↔
        u.1 ∈ orderedVertexPrefix init i.1 := by
      intro u
      simp only [orderedVertexPrefix, Set.mem_ofPred_eq]
      rw [← hmap_U, ← List.map_take]
      exact ⟨fun hu ↦ List.mem_map_of_mem hu,
        fun hu ↦ by
          obtain ⟨a, ha, heq⟩ := List.mem_map.mp hu
          exact (Subtype.ext heq) ▸ ha⟩
    have hadj_SU : (G.induce U).Adj ⟨w_i, hwi_ne_wm⟩ (S_U[i]) := by
      change G.Adj w_i (S_U[i]).1
      rw [hSi_eq]; exact hadj_wi
    refine ⟨⟨w_i, hwi_ne_wm⟩, fun hin ↦ hwi_not ((hpref_U _).mp hin), hadj_SU,
      fun z hz hr hadj_wz ↦ ?_⟩
    let emb : (G.induce U).induce (orderedVertexPrefix S_U i.1) →g
        G.induce (orderedVertexPrefix init i.1) :=
      { toFun := fun a ↦ ⟨a.1.1, (hpref_U a.1).mp a.2⟩
        map_rel' := fun h ↦ h }
    obtain ⟨q⟩ := hr
    have hr_init : (G.induce (orderedVertexPrefix init i.1)).Reachable
        ⟨init[i.1], mem_orderedVertexPrefix_self init ⟨i.1, hi_init⟩⟩
        ⟨z.1, (hpref_U z).mp hz⟩ := by
      have hstart : (⟨init[i.1], mem_orderedVertexPrefix_self init ⟨i.1, hi_init⟩⟩ :
          orderedVertexPrefix init i.1) =
          emb ⟨S_U[i], mem_orderedVertexPrefix_self S_U i⟩ := Subtype.ext hSi_eq.symm
      rw [hstart]
      exact ⟨q.map emb⟩
    exact Subtype.ext ((huniq_wi z.1 ((hpref_U z).mp hz) hr_init hadj_wz).trans hSi_eq.symm)
  · change S_U.length = S.length - 1
    rw [hlen_SU_init, hlen_init_last]

/-- **Head-degree bound for ordered vertex sequences**: for every nonempty ordered vertex sequence
`v₁ :: rest` in a finite graph `G`,
`(G.neighborSet v₁).ncard + (v₁ :: rest).length ≤ Nat.card V`. -/
theorem IsOrderedVertexSeq.ncard_neighborSet_head_add_length_le_natCard {G : SimpleGraph V}
    {v₁ : V} {rest : List V} [Finite V] (hS : IsOrderedVertexSeq G (v₁ :: rest)) :
    (G.neighborSet v₁).ncard + (v₁ :: rest).length ≤ Nat.card V := by
  suffices hall : ∀ (m : ℕ) (W : Type u) [Finite W] (H : SimpleGraph W) (u₁ : W) (tl : List W),
      IsOrderedVertexSeq H (u₁ :: tl) → (u₁ :: tl).length = m →
      (H.neighborSet u₁).ncard + (u₁ :: tl).length ≤ Nat.card W from
    hall (v₁ :: rest).length V G v₁ rest hS rfl
  intro m
  refine Nat.strong_induction_on m fun m ih ↦ ?_
  intro W _ H u₁ tl hH hm_def
  cases tl with
  | nil =>
      simp only [List.length_singleton] at hm_def ⊢
      have hsub : H.neighborSet u₁ ⊆ ({u₁}ᶜ : Set W) :=
        fun x hx hxu ↦ H.loopless.irrefl u₁ (hxu ▸ hx)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hsum := Set.ncard_add_ncard_compl ({u₁} : Set W)
      rw [Set.ncard_singleton] at hsum
      omega
  | cons u₂ tail =>
      classical
      let S : List W := u₁ :: u₂ :: tail
      let Sset : Set W := {x : W | x ∈ S}
      have hS_card : Sset.ncard = m := by
        have hf : Sset = (S.toFinset : Set W) := by ext; simp [Sset]
        rw [hf, Set.ncard_coe_finset, List.toFinset_card_of_nodup hH.1, ← hm_def]
      let C₁ : Set W := {x : W | ∃ hx : x ∈ Sset,
        (H.induce Sset).Reachable ⟨u₁, List.mem_cons_self⟩ ⟨x, hx⟩}
      have hC₁_sub : C₁ ⊆ Sset := fun _ hx ↦ hx.1
      by_cases hproper : ∃ y ∈ Sset, y ∉ C₁
      · obtain ⟨y₀, hy₀S, hy₀C⟩ := hproper
        let U : Set W := C₁ ∪ Ssetᶜ
        have hU_compl : Uᶜ = Sset \ C₁ := by ext x; simp [U, and_comm]
        have hpos_diff : 1 ≤ (Sset \ C₁).ncard :=
          Nat.succ_le_of_lt (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨y₀, hy₀S, hy₀C⟩)
        have hpart_S : (Sset \ C₁).ncard + C₁.ncard = Sset.ncard :=
          Set.ncard_sdiff_add_ncard_of_subset hC₁_sub (Set.toFinite _)
        have hpart_W : Nat.card U + (Sset \ C₁).ncard = Nat.card W := by
          change U.ncard + (Sset \ C₁).ncard = Nat.card W
          rw [← hU_compl]
          exact Set.ncard_add_ncard_compl U
        obtain ⟨rest', hu₁U, hS_U, hlen_U⟩ := isOrderedVertexSeq_filter_component hH
        have hlen_U' : (⟨u₁, hu₁U⟩ :: rest').length = C₁.ncard := hlen_U
        have hlt_m : (⟨u₁, hu₁U⟩ :: rest').length < m := by omega
        have hnei_U : H.neighborSet u₁ ⊆ U := fun z hadj ↦
          if hzS : z ∈ Sset then Or.inl ⟨hzS, Adj.reachable hadj⟩ else Or.inr hzS
        have hdeg_eq := ncard_neighborSet_induce_eq_of_subset hu₁U hnei_U
        have hrec : ((H.induce U).neighborSet ⟨u₁, hu₁U⟩).ncard +
            (⟨u₁, hu₁U⟩ :: rest').length ≤ Nat.card U := ih _ hlt_m _ _ _ _ hS_U rfl
        rw [hdeg_eq, hlen_U'] at hrec
        omega
      · push Not at hproper
        obtain ⟨w_m, _, hnot_adj_u₁, rest_U, hu₁U, hS_U, hlen_SU⟩ :=
          isOrderedVertexSeq_dropLast_delete_witness hH hproper
        have hnei_U : H.neighborSet u₁ ⊆ ({w_m}ᶜ : Set W) :=
          fun z hadj hzw ↦ hnot_adj_u₁ (Set.mem_singleton_iff.mp hzw ▸ hadj.symm)
        have hdeg_eq := ncard_neighborSet_induce_eq_of_subset hu₁U hnei_U
        have hcard_U : Nat.card ({w_m}ᶜ : Set W) + 1 = Nat.card W := by
          change ({w_m}ᶜ : Set W).ncard + 1 = Nat.card W
          rw [← Set.ncard_singleton w_m, add_comm]
          exact Set.ncard_add_ncard_compl ({w_m} : Set W)
        have hm_ge2 : 2 ≤ m := by rw [← hm_def]; simp
        have hlt_m : (⟨u₁, hu₁U⟩ :: rest_U).length < m := by omega
        have hrec := ih _ hlt_m _ _ _ _ hS_U rfl
        rw [hdeg_eq, hlen_SU, hm_def] at hrec
        omega

/-- `Fintype` degree version of the head-degree bound: `G.degree v₁ + (v₁ :: rest).length ≤
Fintype.card V`. -/
theorem IsOrderedVertexSeq.degree_head_add_length_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₁ : V} {rest : List V} (hS : IsOrderedVertexSeq G (v₁ :: rest)) :
    G.degree v₁ + (v₁ :: rest).length ≤ Fintype.card V := by
  have h := hS.ncard_neighborSet_head_add_length_le_natCard
  have hdeg : (G.neighborSet v₁).ncard = G.degree v₁ := by
    have hc : (G.neighborFinset v₁ : Set V).ncard = (G.neighborFinset v₁).card :=
      Set.ncard_coe_finset _
    rwa [G.coe_neighborFinset v₁, card_neighborFinset_eq_degree] at hc
  rwa [hdeg, Nat.card_eq_fintype_card] at h

/-- For every finite simple graph `G`, `orderedVertexNumber G + G.minDegree ≤ Fintype.card V`. -/
theorem orderedVertexNumber_add_minDegree_le_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    orderedVertexNumber G + G.minDegree ≤ Fintype.card V := by
  obtain ⟨S, hS, hlen⟩ := exists_isOrderedVertexSeq_length_eq G
  cases isEmpty_or_nonempty V with
  | inl hE =>
      cases S with
      | nil => rw [← hlen]; simp [Fintype.card_eq_zero]
      | cons v _ => exact False.elim (IsEmpty.false v)
  | inr hNE =>
      cases S with
      | nil =>
          simp only [List.length_nil] at hlen
          have hlt := G.minDegree_lt_card
          omega
      | cons v₁ rest =>
          have hdeg := hS.degree_head_add_length_le_card
          have hmin := G.minDegree_le_degree v₁
          omega

/-- **Minimum degree lower bound on positive semidefinite zero forcing**:
`G.minDegree ≤ posSemidefZeroForcingNumber G`. -/
theorem minDegree_le_posSemidefZeroForcingNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.minDegree ≤ posSemidefZeroForcingNumber G := by
  have h1 := posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_card G
  have h2 := orderedVertexNumber_add_minDegree_le_card G
  omega

end MinDegreeBound

/-- Concrete nontrivial evaluation on `K₂ = (⊤ : SimpleGraph (Fin 2))`: `OS(K₂) = 1` and
`δ(K₂) ≤ Z_+(K₂) = 1`. -/
theorem orderedVertexNumber_top_two :
    orderedVertexNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).minDegree ≤
        posSemidefZeroForcingNumber (⊤ : SimpleGraph (Fin 2)) := by
  have hz := posSemidefZeroForcing_top_two.1
  have hsum := posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_card
    (⊤ : SimpleGraph (Fin 2))
  simp only [Fintype.card_fin] at hsum
  exact ⟨by omega, minDegree_le_posSemidefZeroForcingNumber (⊤ : SimpleGraph (Fin 2))⟩

end PaperLib.SimpleGraph
