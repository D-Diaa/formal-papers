module

public import PaperLib.Combinatorics.Regularity.RegularPairPath
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.Regularity.BipartiteDegreeRegularity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Embedding in Regular-Pair Connected Matchings

This module implements the blow-up cycle-embedding step for multicolor cycle Ramsey numbers: given
a connected matching `((a i, b i))_{i < t}` of `(3 / 2 * ε')`-uniform pairs of density at least
`1 / c` linked by bounded-length walks `W i` in a reduced graph `R_H`, every feasible cycle length
`L` having the same parity as `t + ∑ i, (W i).length` embeds as `cycleGraph L ⊑ H`.

## Main declarations

* `SimpleGraph.exists_cycleGraph_of_connectedMatching_regularPair`: embeds `cycleGraph L` into `H`
  for every `L` satisfying `L % 2 = (t + ∑ i, (W i).length) % 2`,
  `3 * t + ∑ i, (W i).length ≤ L`, and
  `L ≤ t + ∑ i, (W i).length + 2 * t * ⌊(1 - 15 * c * ε') * (s - 6 * K ^ 2)⌋`, whenever
  `s ≥ max (m₀ + 6 * K ^ 2 + 1) (24 * c * K ^ 2)`.
-/

open Finset

namespace SimpleGraph

public section

private lemma isUniform_two_mul_of_subset {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hε : ε ≤ 1 / 2)
    {A B A₁ B₁ : Finset V} (hunif : G.IsUniform ε A B)
    (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B)
    (hA₁_card : (#A : ℝ) / 2 ≤ (#A₁ : ℝ)) (hB₁_card : (#B : ℝ) / 2 ≤ (#B₁ : ℝ)) :
    G.IsUniform (2 * ε) A₁ B₁ := by
  classical
  by_contra hnot
  obtain ⟨A', hA', B', hB', hA'c, hB'c, hdiff⟩ := not_isUniform_iff.1 hnot
  have hε₀ : 0 < ε := hunif.pos
  have hA'e : (#A : ℝ) * ε ≤ (#A' : ℝ) := by nlinarith
  have hB'e : (#B : ℝ) * ε ≤ (#B' : ℝ) := by nlinarith
  have hA₁e : (#A : ℝ) * ε ≤ (#A₁ : ℝ) := by
    have hA0 : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hB₁e : (#B : ℝ) * ε ≤ (#B₁ : ℝ) := by
    have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h1 : |((G.edgeDensity A' B' : ℚ) : ℝ) - (G.edgeDensity A B : ℝ)| < ε :=
    hunif (hA'.trans hA₁) (hB'.trans hB₁) hA'e hB'e
  have h2 : |((G.edgeDensity A₁ B₁ : ℚ) : ℝ) - (G.edgeDensity A B : ℝ)| < ε :=
    hunif hA₁ hB₁ hA₁e hB₁e
  push_cast at hdiff
  have htri : |((G.edgeDensity A' B' : ℚ) : ℝ) - (G.edgeDensity A₁ B₁ : ℝ)| ≤
      |((G.edgeDensity A' B' : ℚ) : ℝ) - (G.edgeDensity A B : ℝ)| +
      |((G.edgeDensity A₁ B₁ : ℚ) : ℝ) - (G.edgeDensity A B : ℝ)| := by
    calc |((G.edgeDensity A' B' : ℚ) : ℝ) - (G.edgeDensity A₁ B₁ : ℝ)|
        = |(((G.edgeDensity A' B' : ℚ) : ℝ) - (G.edgeDensity A B : ℝ)) -
            (((G.edgeDensity A₁ B₁ : ℚ) : ℝ) - (G.edgeDensity A B : ℝ))| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

private lemma card_bad_neighbors_of_isUniform_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε d₀ : ℝ} (hε₁ : ε ≤ 1)
    {U V' : Finset V} (hunif : G.IsUniform ε U V') (hd : d₀ ≤ (G.edgeDensity U V' : ℝ)) :
    (#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) < (d₀ - ε) * (#V' : ℝ)) : ℝ) ≤
      ε * (#U : ℝ) := by
  have hsub : U.filter (fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) < (d₀ - ε) * (#V' : ℝ)) ⊆
      U.filter (fun u ↦
        (#(G.neighborFinset u ∩ V') : ℝ) < ((G.edgeDensity U V' : ℝ) - ε) * (#V' : ℝ)) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, lt_of_lt_of_le hu.2 ?_⟩
    gcongr
  have hcard_le :
      (#(U.filter fun u ↦ (#(G.neighborFinset u ∩ V') : ℝ) < (d₀ - ε) * (#V' : ℝ)) : ℝ) ≤
      (#(U.filter fun u ↦
        (#(G.neighborFinset u ∩ V') : ℝ) < ((G.edgeDensity U V' : ℝ) - ε) * (#V' : ℝ)) : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  exact hcard_le.trans
    (hunif.card_bad_neighbors_le (V' := V') Subset.rfl
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hε₁))

private lemma degree_slice_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {c K s : ℕ} (hc : 2 ≤ c) (hsK : 24 * c * K ^ 2 ≤ s)
    {ε' : ℝ} (hε'₁ : ε' ≤ 1 / (100 * (c : ℝ) ^ 2))
    {B B' allQ : Finset V} (hB'_sub : B' ⊆ B) (hB_ge : s ≤ B.card)
    (hallQ_card : allQ.card ≤ 3 * K ^ 2) {x : V}
    (hx_deg : (1 / (c : ℝ) - 3 / 2 * ε') * (B.card : ℝ) ≤
      ((H.neighborFinset x ∩ B).card : ℝ))
    (hinc : H.neighborFinset x ∩ B ⊆ allQ ∪ (H.neighborFinset x ∩ B')) :
    (1 / (c : ℝ)) * (B'.card : ℝ) / 5 ≤ ((H.neighborFinset x ∩ B').card : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h100 : ε' * (100 * (c : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'₁
  have hsub_r : ((H.neighborFinset x ∩ B).card : ℝ) ≤
      (allQ.card : ℝ) + ((H.neighborFinset x ∩ B').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
  have hallQ_r : (allQ.card : ℝ) ≤ 3 * (K : ℝ) ^ 2 := by exact_mod_cast hallQ_card
  have hB_ge_r : 24 * (c : ℝ) * (K : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    exact_mod_cast hsK.trans hB_ge
  have hB'_le : (B'.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hB'_sub)
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have h1c : 3 * (K : ℝ) ^ 2 * (c : ℝ) ≤ (B.card : ℝ) / 8 := by linarith
  have h2c : 3 / 2 * ε' * (c : ℝ) ≤ 1 / 20 := by nlinarith
  have hx_mul : (1 / (c : ℝ) - 3 / 2 * ε') * (B.card : ℝ) * (c : ℝ) ≤
      ((allQ.card : ℝ) + ((H.neighborFinset x ∩ B').card : ℝ)) * (c : ℝ) :=
    mul_le_mul_of_nonneg_right (hx_deg.trans hsub_r) hc_pos.le
  have hlhs_eq : (1 / (c : ℝ) - 3 / 2 * ε') * (B.card : ℝ) * (c : ℝ) =
      (B.card : ℝ) - (3 / 2 * ε' * (c : ℝ)) * (B.card : ℝ) := by
    field_simp [hc_pos.ne']
  have hallQ_mul : (allQ.card : ℝ) * (c : ℝ) ≤ (B.card : ℝ) / 8 := by
    calc (allQ.card : ℝ) * (c : ℝ) ≤ 3 * (K : ℝ) ^ 2 * (c : ℝ) :=
          mul_le_mul_of_nonneg_right hallQ_r hc_pos.le
      _ ≤ (B.card : ℝ) / 8 := h1c
  have hrhs_bound : (B.card : ℝ) - (1 / 20) * (B.card : ℝ) ≤
      (B.card : ℝ) / 8 + ((H.neighborFinset x ∩ B').card : ℝ) * (c : ℝ) := by
    nlinarith
  have hdiv_c : (B'.card : ℝ) / 5 ≤ ((H.neighborFinset x ∩ B').card : ℝ) * (c : ℝ) := by linarith
  have hgoal : (B'.card : ℝ) / 5 / (c : ℝ) ≤ ((H.neighborFinset x ∩ B').card : ℝ) :=
    (div_le_iff₀ hc_pos).2 hdiv_c
  linarith [show (1 / (c : ℝ)) * (B'.card : ℝ) / 5 = (B'.card : ℝ) / 5 / (c : ℝ) from by ring]

private def nextCluster {K : ℕ} {R : SimpleGraph (Fin K)} {x y : Fin K}
    (w : R.Walk x y) (finalTarget : Fin K) : Fin K :=
  match w with
  | .nil => finalTarget
  | @SimpleGraph.Walk.cons _ _ _ z _ _ _ => z

private lemma adj_nextCluster {K : ℕ} {R : SimpleGraph (Fin K)} {x y : Fin K}
    (w : R.Walk x y) (finalTarget : Fin K) (hfinal : R.Adj y finalTarget) :
    R.Adj x (nextCluster w finalTarget) := by
  cases w with
  | nil => exact hfinal
  | cons h _ => exact h

private lemma mem_support_eq_start_or_mem_tail {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hw : w ∈ p.support) : w = u ∨ w ∈ p.support.tail := by
  cases p with
  | nil => simpa using hw
  | cons _ q => exact List.mem_cons.1 hw

private lemma start_notMem_support_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q => exact ((Walk.cons_isPath_iff h q).1 hp).2

private lemma tail_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.tail.IsPath := by
  cases p with
  | nil => exact Walk.IsPath.nil
  | cons h q =>
    erw [Walk.tail_cons, Walk.isPath_copy]
    exact hp.of_cons

private lemma exists_good_walk_lift {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {c K s : ℕ} (hc : 2 ≤ c) (hK : 1 ≤ K) {ε' : ℝ} (hε'₀ : 0 < ε')
    (hε'₁ : ε' ≤ 1 / (100 * (c : ℝ) ^ 2)) (hsK : 24 * c * K ^ 2 ≤ s)
    {parts : Fin K → Finset V} (hparts_card : ∀ i, s ≤ #(parts i) ∧ #(parts i) ≤ s + 1)
    {R_H : SimpleGraph (Fin K)}
    (hR_unif : ∀ i j, R_H.Adj i j →
      H.IsUniform (3 / 2 * ε') (parts i) (parts j) ∧
      1 / (c : ℝ) ≤ (H.edgeDensity (parts i) (parts j) : ℝ))
    (finalTarget : Fin K) {x y : Fin K} (w : R_H.Walk x y) (hfinal : R_H.Adj y finalTarget)
    (bad : Finset V) (start : V) (hstart_bad : start ∈ bad) (hstart_mem : start ∈ parts x)
    (hstart_deg : (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (nextCluster w finalTarget)) : ℝ) ≤
      (#(H.neighborFinset start ∩ parts (nextCluster w finalTarget)) : ℝ))
    (hbudget : bad.card + w.length ≤ 3 * K ^ 2) :
    ∃ (endV : V) (Q : H.Walk start endV),
      endV ∈ parts y ∧
      (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts finalTarget) : ℝ) ≤
        (#(H.neighborFinset endV ∩ parts finalTarget) : ℝ) ∧
      Q.IsPath ∧ Q.length = w.length ∧ ∀ v ∈ Q.support.tail, v ∉ bad := by
  induction w generalizing bad start with
  | nil =>
    exact ⟨start, Walk.nil, hstart_mem, hstart_deg, Walk.IsPath.nil, rfl,
      fun _ hv ↦ by simp at hv⟩
  | @cons x z y hxz w' ih =>
    let nxt := nextCluster w' finalTarget
    have hadj_zn : R_H.Adj z nxt := adj_nextCluster w' finalTarget hfinal
    obtain ⟨hunif_zn, hdens_zn⟩ := hR_unif z nxt hadj_zn
    have hε'_half : 3 / 2 * ε' ≤ 1 := by
      have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have h100 : ε' * (100 * (c : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'₁
      nlinarith
    let S_nbr : Finset V := H.neighborFinset start ∩ parts z
    let S_badDeg : Finset V := (parts z).filter fun p ↦
      (#(H.neighborFinset p ∩ parts nxt) : ℝ) < (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts nxt) : ℝ)
    have hbadDeg_le : (S_badDeg.card : ℝ) ≤ 3 / 2 * ε' * (#(parts z) : ℝ) :=
      card_bad_neighbors_of_isUniform_le hε'_half hunif_zn hdens_zn
    have hnot_sub : ¬ S_nbr ⊆ bad ∪ S_badDeg := by
      intro hsub
      have hcard_le : (S_nbr.card : ℝ) ≤ (bad.card : ℝ) + (S_badDeg.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le bad S_badDeg)
      have hbad_r : (bad.card : ℝ) ≤ 3 * (K : ℝ) ^ 2 := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) hbudget
      have hsnbr_ge : (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts z) : ℝ) ≤ (S_nbr.card : ℝ) :=
        hstart_deg
      have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hs_r : 24 * (c : ℝ) * (K : ℝ) ^ 2 ≤ (#(parts z) : ℝ) := by
        exact_mod_cast hsK.trans (hparts_card z).1
      have h100 : ε' * (100 * (c : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'₁
      have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
      have hmul_c : (1 - 3 * ε' * (c : ℝ)) * (#(parts z) : ℝ) ≤ 3 * (c : ℝ) * (K : ℝ) ^ 2 := by
        have hdiff : (1 / (c : ℝ) - 3 * ε') * (#(parts z) : ℝ) ≤ 3 * (K : ℝ) ^ 2 := by linarith
        have hstep : (1 / (c : ℝ) - 3 * ε') * (#(parts z) : ℝ) * (c : ℝ) ≤
            3 * (K : ℝ) ^ 2 * (c : ℝ) :=
          mul_le_mul_of_nonneg_right hdiff hc_pos.le
        have heq1 : (1 / (c : ℝ) - 3 * ε') * (#(parts z) : ℝ) * (c : ℝ) =
            (1 - 3 * ε' * (c : ℝ)) * (#(parts z) : ℝ) := by
          field_simp [hc_pos.ne']
        linarith
      have heps_c : 3 * ε' * (c : ℝ) ≤ 1 / 2 := by nlinarith
      have hhalf_z : 1 / 2 * (#(parts z) : ℝ) ≤ (1 - 3 * ε' * (c : ℝ)) * (#(parts z) : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (#(parts z) : ℝ) from Nat.cast_nonneg _]
      nlinarith
    obtain ⟨mid, hmid_nbr, hmid_not⟩ := Finset.not_subset.1 hnot_sub
    have hmid_mem : mid ∈ parts z := (Finset.mem_inter.1 hmid_nbr).2
    have hmid_adj : H.Adj start mid :=
      (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hmid_nbr).1
    have hmid_notBad : mid ∉ bad := fun h ↦ hmid_not (Finset.mem_union_left _ h)
    have hmid_deg : (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts nxt) : ℝ) ≤
        (#(H.neighborFinset mid ∩ parts nxt) : ℝ) := by
      by_contra! hlt
      exact hmid_not (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmid_mem, hlt⟩))
    let bad' : Finset V := insert mid bad
    have hbudget' : bad'.card + w'.length ≤ 3 * K ^ 2 := by
      have hcard_ins : bad'.card = bad.card + 1 := Finset.card_insert_of_notMem hmid_notBad
      have hlen_c : (Walk.cons hxz w').length = w'.length + 1 := Walk.length_cons hxz w'
      omega
    obtain ⟨endV, Q', hend_mem, hend_deg, hQ'_path, hQ'_len, hQ'_tail⟩ :=
      ih hfinal bad' mid (Finset.mem_insert_self mid bad) hmid_mem hmid_deg hbudget'
    have hQ'_notBad : ∀ v ∈ Q'.support, v ∉ bad := by
      intro v hv
      rcases mem_support_eq_start_or_mem_tail hv with rfl | hvt
      · exact hmid_notBad
      · exact fun hvb ↦ hQ'_tail v hvt (Finset.mem_insert_of_mem hvb)
    have hstart_notMem_Q' : start ∉ Q'.support := fun hs ↦ hQ'_notBad start hs hstart_bad
    refine ⟨endV, Walk.cons hmid_adj Q', hend_mem, hend_deg,
      (Walk.cons_isPath_iff hmid_adj Q').2 ⟨hQ'_path, hstart_notMem_Q'⟩,
      by simp [hQ'_len], hQ'_notBad⟩

private lemma exists_disjoint_lifted_walks {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {c K s t : ℕ} (hc : 2 ≤ c) (ht : 1 ≤ t) (htK : t ≤ K) {ε' : ℝ} (hε'₀ : 0 < ε')
    (hε'₁ : ε' ≤ 1 / (100 * (c : ℝ) ^ 2)) (hsK : 24 * c * K ^ 2 ≤ s)
    {parts : Fin K → Finset V} (hparts_card : ∀ i, s ≤ #(parts i) ∧ #(parts i) ≤ s + 1)
    {R_H : SimpleGraph (Fin K)}
    (hR_unif : ∀ i j, R_H.Adj i j →
      H.IsUniform (3 / 2 * ε') (parts i) (parts j) ∧
      1 / (c : ℝ) ≤ (H.edgeDensity (parts i) (parts j) : ℝ))
    {a b : Fin t → Fin K} (hadj : ∀ i, R_H.Adj (a i) (b i))
    (W : ∀ i : Fin t, R_H.Walk (b i) (a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩))
    (hW : ∀ i, 1 ≤ (W i).length ∧ (W i).length < 3 * K) :
    ∃ (u v : Fin t → V)
      (Q : ∀ i : Fin t, H.Walk (u i) (v ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩)),
      (∀ i, u i ∈ parts (b i) ∧ v i ∈ parts (a i)) ∧
      (∀ i, (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (a i)) : ℝ) ≤
        (#(H.neighborFinset (u i) ∩ parts (a i)) : ℝ)) ∧
      (∀ i, (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (b i)) : ℝ) ≤
        (#(H.neighborFinset (v i) ∩ parts (b i)) : ℝ)) ∧
      (∀ i, (Q i).IsPath ∧ (Q i).length = (W i).length) ∧
      (∀ i j, i ≠ j → (Q i).support.Disjoint (Q j).support) ∧
      (Finset.univ.biUnion fun i ↦ (Q i).support.toFinset).card ≤ 3 * K ^ 2 := by
  have hK : 1 ≤ K := ht.trans htK
  have hrec : ∀ m : ℕ, m ≤ t →
      ∃ (bad : Finset V) (u vNext : Fin m → V)
        (Q : ∀ j : Fin m, H.Walk (u j) (vNext j)),
        bad.card ≤ 3 * K * m ∧
        (∀ j : Fin m, (Q j).support.toFinset ⊆ bad) ∧
        (∀ (j : Fin m) (hj : j.1 < t),
          let idx : Fin t := ⟨j.1, hj⟩
          let nxt : Fin t := ⟨(idx.1 + 1) % t, Nat.mod_lt _ ht⟩
          u j ∈ parts (b idx) ∧ vNext j ∈ parts (a nxt) ∧
          (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (a idx)) : ℝ) ≤
            (#(H.neighborFinset (u j) ∩ parts (a idx)) : ℝ) ∧
          (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (b nxt)) : ℝ) ≤
            (#(H.neighborFinset (vNext j) ∩ parts (b nxt)) : ℝ) ∧
          (Q j).IsPath ∧ (Q j).length = (W idx).length) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (Q j₁).support.Disjoint (Q j₂).support) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j,
        by simp, fun j ↦ j.elim0, fun j _ ↦ j.elim0, fun j₁ ↦ j₁.elim0⟩
    | succ m ih =>
      intro hm1
      have hm : m ≤ t := Nat.le_of_succ_le hm1
      obtain ⟨bad, u, vNext, Q, hbad_card, hQ_sub, hQ_prop, hQ_disj⟩ := ih hm
      let idx : Fin t := ⟨m, hm1⟩
      let nxt : Fin t := ⟨(m + 1) % t, Nat.mod_lt _ ht⟩
      let nxtW : Fin K := nextCluster (W idx) (b nxt)
      have hadj_b_nxtW : R_H.Adj (b idx) nxtW :=
        adj_nextCluster (W idx) (b nxt) (hadj nxt)
      have hadj_ba : R_H.Adj (b idx) (a idx) := (hadj idx).symm
      obtain ⟨hunif_ba, hdens_ba⟩ := hR_unif (b idx) (a idx) hadj_ba
      obtain ⟨hunif_bn, hdens_bn⟩ := hR_unif (b idx) nxtW hadj_b_nxtW
      have hε'_half : 3 / 2 * ε' ≤ 1 := by
        have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        have h100 : ε' * (100 * (c : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'₁
        nlinarith
      let S_bad1 : Finset V := (parts (b idx)).filter fun p ↦
        (#(H.neighborFinset p ∩ parts (a idx)) : ℝ) <
          (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (a idx)) : ℝ)
      let S_bad2 : Finset V := (parts (b idx)).filter fun p ↦
        (#(H.neighborFinset p ∩ parts nxtW) : ℝ) <
          (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts nxtW) : ℝ)
      have hbad1_le : (S_bad1.card : ℝ) ≤ 3 / 2 * ε' * (#(parts (b idx)) : ℝ) :=
        card_bad_neighbors_of_isUniform_le hε'_half hunif_ba hdens_ba
      have hbad2_le : (S_bad2.card : ℝ) ≤ 3 / 2 * ε' * (#(parts (b idx)) : ℝ) :=
        card_bad_neighbors_of_isUniform_le hε'_half hunif_bn hdens_bn
      have hbad_le_3K2 : bad.card ≤ 3 * K ^ 2 := by
        calc bad.card ≤ 3 * K * m := hbad_card
          _ ≤ 3 * K * K := Nat.mul_le_mul_left _ (hm.trans htK)
          _ = 3 * K ^ 2 := by ring
      have hnot_sub_u : ¬ parts (b idx) ⊆ bad ∪ (S_bad1 ∪ S_bad2) := by
        intro hsub
        have hcard_le : (#(parts (b idx)) : ℝ) ≤
            (bad.card : ℝ) + (S_bad1.card : ℝ) + (S_bad2.card : ℝ) := by
          have hnat : #(parts (b idx)) ≤ bad.card + (S_bad1.card + S_bad2.card) :=
            (Finset.card_le_card hsub).trans
              ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_left (Finset.card_union_le _ _) _))
          have hr : (#(parts (b idx)) : ℝ) ≤
              (bad.card : ℝ) + ((S_bad1.card : ℝ) + (S_bad2.card : ℝ)) := by
            exact_mod_cast hnat
          linarith
        have hbad_r : (bad.card : ℝ) ≤ 3 * (K : ℝ) ^ 2 := by exact_mod_cast hbad_le_3K2
        have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hs_r : 24 * (c : ℝ) * (K : ℝ) ^ 2 ≤ (#(parts (b idx)) : ℝ) := by
          exact_mod_cast hsK.trans (hparts_card (b idx)).1
        have h100 : ε' * (100 * (c : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'₁
        have h3eps : 3 * ε' ≤ 1 / 2 := by nlinarith
        have hhalf : 1 / 2 * (#(parts (b idx)) : ℝ) ≤
            (1 - 3 * ε') * (#(parts (b idx)) : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (#(parts (b idx)) : ℝ) from Nat.cast_nonneg _]
        nlinarith
      obtain ⟨u_new, hu_mem, hu_not⟩ := Finset.not_subset.1 hnot_sub_u
      have hu_notBad : u_new ∉ bad := fun h ↦ hu_not (Finset.mem_union_left _ h)
      have hu_deg1 : (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (a idx)) : ℝ) ≤
          (#(H.neighborFinset u_new ∩ parts (a idx)) : ℝ) := by
        by_contra! hlt
        exact hu_not (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu_mem, hlt⟩)))
      have hu_deg2 : (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts nxtW) : ℝ) ≤
          (#(H.neighborFinset u_new ∩ parts nxtW) : ℝ) := by
        by_contra! hlt
        exact hu_not (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu_mem, hlt⟩)))
      let bad_step : Finset V := insert u_new bad
      have hbudget_step : bad_step.card + (W idx).length ≤ 3 * K ^ 2 := by
        have hWlt : (W idx).length < 3 * K := (hW idx).2
        have hbm : bad_step.card + (W idx).length ≤ 3 * K * m + 3 * K := by
          rw [Finset.card_insert_of_notMem hu_notBad]
          omega
        calc bad_step.card + (W idx).length ≤ 3 * K * (m + 1) := by linarith
          _ ≤ 3 * K * t := Nat.mul_le_mul_left _ hm1
          _ ≤ 3 * K * K := Nat.mul_le_mul_left _ htK
          _ = 3 * K ^ 2 := by ring
      obtain ⟨v_new, Q_new, hv_mem, hv_deg, hQnew_path, hQnew_len, hQnew_tail⟩ :=
        exists_good_walk_lift hc hK hε'₀ hε'₁ hsK hparts_card hR_unif (b nxt) (W idx)
          (hadj nxt) bad_step u_new (Finset.mem_insert_self u_new bad) hu_mem hu_deg2
          hbudget_step
      have hQnew_disj_bad : ∀ w ∈ Q_new.support, w ∉ bad := by
        intro w hw
        rcases mem_support_eq_start_or_mem_tail hw with rfl | hwt
        · exact hu_notBad
        · exact fun hwb ↦ hQnew_tail w hwt (Finset.mem_insert_of_mem hwb)
      let bad' : Finset V := bad ∪ Q_new.support.toFinset
      have hbad'_card : bad'.card ≤ 3 * K * (m + 1) := by
        have hlen_supp : Q_new.support.toFinset.card ≤ 3 * K := by
          have h1 := List.toFinset_card_le Q_new.support
          have h2 : Q_new.support.length = Q_new.length + 1 := Walk.length_support Q_new
          have h3 : Q_new.length < 3 * K := hQnew_len ▸ (hW idx).2
          omega
        calc bad'.card ≤ bad.card + Q_new.support.toFinset.card := Finset.card_union_le _ _
          _ ≤ 3 * K * m + 3 * K := Nat.add_le_add hbad_card hlen_supp
          _ = 3 * K * (m + 1) := by ring
      let u' : Fin (m + 1) → V := fun j ↦ if h : j.1 < m then u ⟨j.1, h⟩ else u_new
      let vNext' : Fin (m + 1) → V := fun j ↦ if h : j.1 < m then vNext ⟨j.1, h⟩ else v_new
      let Q' : ∀ j : Fin (m + 1), H.Walk (u' j) (vNext' j) := fun j ↦
        if h : j.1 < m then
          let hu_eq : u ⟨j.1, h⟩ = u' j := by dsimp [u']; rw [dite_eq_left h]
          let hv_eq : vNext ⟨j.1, h⟩ = vNext' j := by dsimp [vNext']; rw [dite_eq_left h]
          (Q ⟨j.1, h⟩).copy hu_eq hv_eq
        else
          let hu_eq : u_new = u' j := by dsimp [u']; rw [dite_eq_right h]
          let hv_eq : v_new = vNext' j := by dsimp [vNext']; rw [dite_eq_right h]
          Q_new.copy hu_eq hv_eq
      have hQ'_sub : ∀ j : Fin (m + 1), (Q' j).support.toFinset ⊆ bad' := by
        intro j
        by_cases hj : j.1 < m
        · dsimp [Q']
          rw [dite_eq_left hj, Walk.support_copy]
          exact (hQ_sub ⟨j.1, hj⟩).trans Finset.subset_union_left
        · dsimp [Q']
          rw [dite_eq_right hj, Walk.support_copy]
          exact Finset.subset_union_right
      have hQ'_prop : ∀ (j : Fin (m + 1)) (hj : j.1 < t),
          let idx' : Fin t := ⟨j.1, hj⟩
          let nxt' : Fin t := ⟨(idx'.1 + 1) % t, Nat.mod_lt _ ht⟩
          u' j ∈ parts (b idx') ∧ vNext' j ∈ parts (a nxt') ∧
          (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (a idx')) : ℝ) ≤
            (#(H.neighborFinset (u' j) ∩ parts (a idx')) : ℝ) ∧
          (1 / (c : ℝ) - 3 / 2 * ε') * (#(parts (b nxt')) : ℝ) ≤
            (#(H.neighborFinset (vNext' j) ∩ parts (b nxt')) : ℝ) ∧
          (Q' j).IsPath ∧ (Q' j).length = (W idx').length := by
        intro j hj
        by_cases hjm : j.1 < m
        · have hsub := hQ_prop ⟨j.1, hjm⟩ hj
          dsimp only at hsub ⊢
          have hu_eq : u' j = u ⟨j.1, hjm⟩ := by dsimp [u']; rw [dite_eq_left hjm]
          have hv_eq : vNext' j = vNext ⟨j.1, hjm⟩ := by dsimp [vNext']; rw [dite_eq_left hjm]
          have hnu : H.neighborFinset (u' j) = H.neighborFinset (u ⟨j.1, hjm⟩) := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, hu_eq]
          have hnv : H.neighborFinset (vNext' j) = H.neighborFinset (vNext ⟨j.1, hjm⟩) := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, hv_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hu_eq]; exact hsub.1
          · rw [hv_eq]; exact hsub.2.1
          · rw [hnu]; exact hsub.2.2.1
          · rw [hnv]; exact hsub.2.2.2.1
          · dsimp [Q']; rw [dite_eq_left hjm, Walk.isPath_copy]; exact hsub.2.2.2.2.1
          · dsimp [Q']; rw [dite_eq_left hjm, Walk.length_copy]; exact hsub.2.2.2.2.2
        · have hjeq : j.1 = m := by omega
          have hidx_eq : (⟨j.1, hj⟩ : Fin t) = idx := Fin.ext hjeq
          have hnxt_eq : (⟨(j.1 + 1) % t, Nat.mod_lt _ ht⟩ : Fin t) = nxt :=
            Fin.ext (by simp [nxt, hjeq])
          have hu_eq : u' j = u_new := by dsimp [u']; rw [dite_eq_right hjm]
          have hv_eq : vNext' j = v_new := by dsimp [vNext']; rw [dite_eq_right hjm]
          have hnu : H.neighborFinset (u' j) = H.neighborFinset u_new := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, hu_eq]
          have hnv : H.neighborFinset (vNext' j) = H.neighborFinset v_new := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, hv_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hu_eq, hidx_eq]; exact hu_mem
          · rw [hv_eq, hnxt_eq]; exact hv_mem
          · rw [hnu, hidx_eq]; exact hu_deg1
          · rw [hnv, hnxt_eq]; exact hv_deg
          · dsimp [Q']; rw [dite_eq_right hjm, Walk.isPath_copy]; exact hQnew_path
          · dsimp [Q']; rw [dite_eq_right hjm, Walk.length_copy]
            exact hQnew_len.trans (congrArg (fun k ↦ (W k).length) hidx_eq.symm)
      have hQ'_disj : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
          (Q' j₁).support.Disjoint (Q' j₂).support := by
        intro j₁ j₂ hne
        by_cases h1 : j₁.1 < m <;> by_cases h2 : j₂.1 < m
        · dsimp [Q']
          rw [dite_eq_left h1, dite_eq_left h2, Walk.support_copy, Walk.support_copy]
          exact hQ_disj ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ fun heq ↦
            hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
        · dsimp [Q']
          rw [dite_eq_left h1, dite_eq_right h2, Walk.support_copy, Walk.support_copy]
          intro w hw1 hw2
          exact hQnew_disj_bad w hw2 (hQ_sub ⟨j₁.1, h1⟩ (List.mem_toFinset.2 hw1))
        · dsimp [Q']
          rw [dite_eq_right h1, dite_eq_left h2, Walk.support_copy, Walk.support_copy]
          intro w hw1 hw2
          exact hQnew_disj_bad w hw1 (hQ_sub ⟨j₂.1, h2⟩ (List.mem_toFinset.2 hw2))
        · exfalso; exact hne (Fin.ext (by omega))
      exact ⟨bad', u', vNext', Q', hbad'_card, hQ'_sub, hQ'_prop, hQ'_disj⟩
  obtain ⟨bad, u, vNext, Q₀, hbad_card, hQ_sub, hQ_prop, hQ_disj⟩ := hrec t le_rfl
  let prev : Fin t → Fin t := fun i ↦ ⟨(i.1 + t - 1) % t, Nat.mod_lt _ ht⟩
  have hnext_prev : ∀ i : Fin t,
      (⟨((prev i).1 + 1) % t, Nat.mod_lt _ ht⟩ : Fin t) = i := by
    intro i
    ext
    dsimp [prev]
    rw [Nat.mod_add_mod]
    have hi : i.1 < t := i.2
    have h1 : i.1 + t - 1 + 1 = i.1 + t := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hprev_next : ∀ i : Fin t,
      prev ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩ = i := by
    intro i
    ext
    dsimp [prev]
    have hi : i.1 < t := i.2
    have h1 : ((i.1 + 1) % t + t - 1) % t = i.1 := by
      rcases lt_or_ge (i.1 + 1) t with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        have h2 : i.1 + 1 + t - 1 = i.1 + t := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have heq : i.1 + 1 = t := by omega
        rw [heq, Nat.mod_self]
        have h2 : 0 + t - 1 = t - 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
        omega
    exact h1
  let v : Fin t → V := fun i ↦ vNext (prev i)
  let Q : ∀ i : Fin t, H.Walk (u i) (v ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩) := fun i ↦
    (Q₀ i).copy rfl (congrArg vNext (hprev_next i).symm)
  refine ⟨u, v, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := (hQ_prop i i.2).1
    have hp := (hQ_prop (prev i) (prev i).2).2.1
    dsimp only at hp
    rw [hnext_prev i] at hp
    exact ⟨hi, hp⟩
  · intro i
    exact (hQ_prop i i.2).2.2.1
  · intro i
    have hp := (hQ_prop (prev i) (prev i).2).2.2.2.1
    dsimp only at hp
    rw [hnext_prev i] at hp
    exact hp
  · intro i
    have hi := (hQ_prop i i.2).2.2.2.2
    dsimp [Q]
    rw [Walk.isPath_copy, Walk.length_copy]
    exact hi
  · intro i j hij
    dsimp [Q]
    rw [Walk.support_copy, Walk.support_copy]
    exact hQ_disj i j hij
  · have hall_sub : (Finset.univ.biUnion fun i ↦ (Q i).support.toFinset) ⊆ bad := by
      rw [Finset.biUnion_subset_iff_forall_subset]
      intro i _
      dsimp [Q]
      rw [Walk.support_copy]
      exact hQ_sub i
    calc (Finset.univ.biUnion fun i ↦ (Q i).support.toFinset).card
        ≤ bad.card := Finset.card_le_card hall_sub
      _ ≤ 3 * K * t := hbad_card
      _ ≤ 3 * K * K := Nat.mul_le_mul_left _ htK
      _ = 3 * K ^ 2 := by ring

/-- **Connected-matching cycle embedding in regular pairs.** For every `c ≥ 2`, there exists a
threshold `m₀ : ℕ` such that whenever `parts : Fin K → Finset V` are pairwise disjoint clusters of
size `s ≤ #(parts i) ≤ s + 1` (`s ≥ max (m₀ + 6 * K ^ 2 + 1) (24 * c * K ^ 2)`), `R_H` on `Fin K`
realizes every edge as a `(3 / 2 * ε')`-uniform pair in `H` of density at least `1 / c`
(`0 < ε' ≤ 1 / (100 * c ^ 2)`), and `R_H` contains a connected matching `(a, b)` on `t ≤ K` edges
linked by walks `W i` of length `1 ≤ (W i).length < 3 * K`, every cycle length `L` with
`L % 2 = (t + ∑ i, (W i).length) % 2`, `3 * t + ∑ i, (W i).length ≤ L`, and
`L ≤ t + ∑ i, (W i).length + 2 * t * ⌊(1 - 15 * c * ε') * (s - 6 * K ^ 2)⌋` satisfies
`cycleGraph L ⊑ H`. -/
theorem exists_cycleGraph_of_connectedMatching_regularPair {c : ℕ} (hc : 2 ≤ c) :
    ∃ m₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
      {K s t L : ℕ} {ε' : ℝ} {parts : Fin K → Finset V} {R_H : SimpleGraph (Fin K)}
      {a b : Fin t → Fin K} (ht : 1 ≤ t),
      0 < ε' → ε' ≤ 1 / (100 * (c : ℝ) ^ 2) →
      t ≤ K →
      m₀ + 6 * K ^ 2 + 1 ≤ s →
      24 * c * K ^ 2 ≤ s →
      (∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j)) →
      (∀ i : Fin K, s ≤ #(parts i) ∧ #(parts i) ≤ s + 1) →
      Function.Injective a → Function.Injective b → (∀ i j : Fin t, a i ≠ b j) →
      (∀ i j : Fin K, R_H.Adj i j →
        H.IsUniform (3 / 2 * ε') (parts i) (parts j) ∧
        1 / (c : ℝ) ≤ (H.edgeDensity (parts i) (parts j) : ℝ)) →
      (∀ i : Fin t, R_H.Adj (a i) (b i)) →
      ∀ W : ∀ i : Fin t, R_H.Walk (b i) (a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩),
      (∀ i : Fin t, 1 ≤ (W i).length ∧ (W i).length < 3 * K) →
      L % 2 = (t + ∑ i : Fin t, (W i).length) % 2 →
      3 * t + ∑ i : Fin t, (W i).length ≤ L →
      L ≤ t + ∑ i : Fin t, (W i).length +
        2 * t * Nat.floor ((1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ)) →
      cycleGraph L ⊑ H := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hβ₀ : (0 : ℝ) < 1 / (c : ℝ) := by positivity
  have hβ₁ : 1 / (c : ℝ) < 1 := by
    rw [div_lt_one hc_pos]
    exact_mod_cast (by omega : 1 < c)
  obtain ⟨m₀, hm₀⟩ := IsUniform.exists_walk_isPath_length_two_mul_add_one_of_le hβ₀ hβ₁
  refine ⟨m₀, ?_⟩
  intro V _ _ H _ K s t L ε' parts R_H a b ht hε'₀ hε'₁ htK hm₀s hsK hparts_disj hparts_card
    ha_inj hb_inj hab_disj hR_unif hadj W hW hL_par hL_lo hL_hi
  obtain ⟨u, v, Q, huv_mem, hu_deg, hv_deg, hQ_prop, hQ_disj, hallQ_card⟩ :=
    exists_disjoint_lifted_walks hc ht htK hε'₀ hε'₁ hsK hparts_card hR_unif hadj W hW
  let allQ : Finset V := Finset.univ.biUnion fun i : Fin t ↦ (Q i).support.toFinset
  have hallQ_sub_le : allQ.card ≤ 3 * K ^ 2 := hallQ_card
  let V₁ : Fin t → Finset V := fun i ↦ insert (v i) (parts (a i) \ allQ)
  let V₂ : Fin t → Finset V := fun i ↦ insert (u i) (parts (b i) \ allQ)
  have hV₁_sub : ∀ i, V₁ i ⊆ parts (a i) := by
    intro i x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact (huv_mem i).2
    · exact (Finset.mem_sdiff.1 hx').1
  have hV₂_sub : ∀ i, V₂ i ⊆ parts (b i) := by
    intro i x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact (huv_mem i).1
    · exact (Finset.mem_sdiff.1 hx').1
  have hV_disj_pair : ∀ i j : Fin t, i ≠ j → Disjoint (V₁ i ∪ V₂ i) (V₁ j ∪ V₂ j) := by
    intro i j hij
    have hdisj_ab : ∀ x y : Fin t, Disjoint (parts (a x)) (parts (b y)) :=
      fun x y ↦ hparts_disj _ _ (hab_disj x y)
    have hdisj_aa : Disjoint (parts (a i)) (parts (a j)) :=
      hparts_disj _ _ (ha_inj.ne hij)
    have hdisj_bb : Disjoint (parts (b i)) (parts (b j)) :=
      hparts_disj _ _ (hb_inj.ne hij)
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · exact hdisj_aa.mono (hV₁_sub i) (hV₁_sub j)
    · exact (hdisj_ab i j).mono (hV₁_sub i) (hV₂_sub j)
    · exact (hdisj_ab j i).symm.mono (hV₂_sub i) (hV₁_sub j)
    · exact hdisj_bb.mono (hV₂_sub i) (hV₂_sub j)
  have hV_inter_allQ : ∀ i w, w ∈ V₁ i ∪ V₂ i → w ∈ allQ → w = v i ∨ w = u i := by
    intro i w hw hwall
    rcases Finset.mem_union.1 hw with hw1 | hw2
    · rcases Finset.mem_insert.1 hw1 with rfl | hsd
      · exact Or.inl rfl
      · exact absurd hwall (Finset.mem_sdiff.1 hsd).2
    · rcases Finset.mem_insert.1 hw2 with rfl | hsd
      · exact Or.inr rfl
      · exact absurd hwall (Finset.mem_sdiff.1 hsd).2
  let m : ℕ := s - 6 * K ^ 2
  have hm_gt : m₀ < m := by omega
  have hV₁_card_ge : ∀ i, m ≤ #(V₁ i) := by
    intro i
    have h1 : #(parts (a i)) ≤ #(parts (a i) \ allQ) + #allQ :=
      Finset.card_le_card_sdiff_add_card
    have h2 : #(parts (a i) \ allQ) ≤ #(V₁ i) :=
      Finset.card_le_card (Finset.subset_insert _ _)
    have h3 := (hparts_card (a i)).1
    omega
  have hV₂_card_ge : ∀ i, m ≤ #(V₂ i) := by
    intro i
    have h1 : #(parts (b i)) ≤ #(parts (b i) \ allQ) + #allQ :=
      Finset.card_le_card_sdiff_add_card
    have h2 : #(parts (b i) \ allQ) ≤ #(V₂ i) :=
      Finset.card_le_card (Finset.subset_insert _ _)
    have h3 := (hparts_card (b i)).1
    omega
  have hV₁_half : ∀ i, (#(parts (a i)) : ℝ) / 2 ≤ (#(V₁ i) : ℝ) := by
    intro i
    have h1 : m ≤ #(V₁ i) := hV₁_card_ge i
    have h2 : #(parts (a i)) ≤ s + 1 := (hparts_card (a i)).2
    have hs48 : 48 * K ^ 2 ≤ s := by
      have := Nat.mul_le_mul_right (K ^ 2) (Nat.mul_le_mul_left 24 hc)
      omega
    have hK1 : 1 ≤ K := ht.trans htK
    have hnat : #(parts (a i)) ≤ 2 * #(V₁ i) := by omega
    have hr : (#(parts (a i)) : ℝ) ≤ 2 * (#(V₁ i) : ℝ) := by exact_mod_cast hnat
    linarith
  have hV₂_half : ∀ i, (#(parts (b i)) : ℝ) / 2 ≤ (#(V₂ i) : ℝ) := by
    intro i
    have h1 : m ≤ #(V₂ i) := hV₂_card_ge i
    have h2 : #(parts (b i)) ≤ s + 1 := (hparts_card (b i)).2
    have hs48 : 48 * K ^ 2 ≤ s := by
      have := Nat.mul_le_mul_right (K ^ 2) (Nat.mul_le_mul_left 24 hc)
      omega
    have hK1 : 1 ≤ K := ht.trans htK
    have hnat : #(parts (b i)) ≤ 2 * #(V₂ i) := by omega
    have hr : (#(parts (b i)) : ℝ) ≤ 2 * (#(V₂ i) : ℝ) := by exact_mod_cast hnat
    linarith
  let S₀ : ℕ := t + ∑ i : Fin t, (W i).length
  let q : ℕ := (L - S₀) / 2
  have hS₀_le : S₀ + 2 * t ≤ L := by dsimp [S₀]; omega
  have hL_diff_even : (L - S₀) % 2 = 0 := by omega
  have h2q : 2 * q = L - S₀ := by dsimp [q]; omega
  have hq_ge : t ≤ q := by omega
  let M : ℕ := Nat.floor ((1 - 15 * (c : ℝ) * ε') * (m : ℝ))
  have hq_le : q ≤ t * M := by
    have hhi : L ≤ S₀ + 2 * (t * M) := by
      simpa [S₀, M, m, Nat.mul_assoc] using hL_hi
    omega
  let l : Fin t → ℕ := fun i ↦ q / t + if i.1 < q % t then 1 else 0
  have hl_sum : ∑ i : Fin t, l i = q := by
    have hsum1 : ∑ i : Fin t, (q / t) = t * (q / t) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum2 : ∑ i : Fin t, (if i.1 < q % t then 1 else 0) = q % t := by
      have hmod_lt : q % t < t := Nat.mod_lt q ht
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.univ.filter fun i : Fin t ↦ i.1 < q % t) =
          (Finset.range (q % t)).attach.image fun k ↦
            ⟨k.1, (Finset.mem_range.1 k.2).trans hmod_lt⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [hfilt, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h))]
      rw [Finset.card_attach, Finset.card_range]
    dsimp [l]
    rw [Finset.sum_add_distrib, hsum1, hsum2, Nat.div_add_mod]
  have hl_bounds : ∀ i : Fin t, 1 ≤ l i ∧ l i ≤ M := by
    intro i
    dsimp [l]
    have hdiv_ge : 1 ≤ q / t := Nat.div_pos hq_ge ht
    have hdiv_le : q / t + (if i.1 < q % t then 1 else 0) ≤ M := by
      split_ifs with hrem
      · have hmod_pos : 0 < q % t := by omega
        have hlt_mul : q < t * M := by
          by_contra hge
          have heq : q = t * M := by omega
          rw [heq, Nat.mul_mod_right] at hmod_pos
          omega
        have hlt_div : q / t < M := by
          rwa [Nat.div_lt_iff_lt_mul ht, mul_comm]
        omega
      · have hle_div : q / t ≤ M := by
          rw [Nat.div_le_iff_le_mul_add_pred ht]
          exact hq_le.trans (Nat.le_add_right _ _)
        omega
    exact ⟨by omega, hdiv_le⟩
  have hP_exists : ∀ i : Fin t, ∃ p : H.Walk (v i) (u i),
      p.IsPath ∧ p.length = 2 * l i + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ i ∪ V₂ i := by
    intro i
    obtain ⟨hunif_ab, hdens_ab⟩ := hR_unif (a i) (b i) (hadj i)
    have hdisj_V : Disjoint (V₁ i) (V₂ i) :=
      (hparts_disj _ _ (hab_disj i i)).mono (hV₁_sub i) (hV₂_sub i)
    have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have h100 : ε' * (100 * (c : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'₁
    have hε'_half : 3 / 2 * ε' ≤ 1 / 2 := by nlinarith
    have hunif_V : H.IsUniform (3 * ε') (V₁ i) (V₂ i) := by
      have h2 := isUniform_two_mul_of_subset hε'_half hunif_ab (hV₁_sub i) (hV₂_sub i)
        (hV₁_half i) (hV₂_half i)
      have heq : 2 * (3 / 2 * ε') = 3 * ε' := by ring
      rwa [heq] at h2
    have h3eps_pos : 0 < 3 * ε' := by positivity
    have h3eps_lt : 3 * ε' < (1 / (c : ℝ)) / 4 := by
      have : 12 * ε' * (c : ℝ) < 1 := by nlinarith
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ hc_pos]
      nlinarith
    have hdens_V : (1 / (c : ℝ)) / 4 ≤ (H.edgeDensity (V₁ i) (V₂ i) : ℝ) := by
      have hA_e : (#(parts (a i)) : ℝ) * (3 / 2 * ε') ≤ (#(V₁ i) : ℝ) := by
        have := hV₁_half i
        nlinarith [show (0 : ℝ) ≤ (#(parts (a i)) : ℝ) from Nat.cast_nonneg _]
      have hB_e : (#(parts (b i)) : ℝ) * (3 / 2 * ε') ≤ (#(V₂ i) : ℝ) := by
        have := hV₂_half i
        nlinarith [show (0 : ℝ) ≤ (#(parts (b i)) : ℝ) from Nat.cast_nonneg _]
      have hdiff := hunif_ab (hV₁_sub i) (hV₂_sub i) hA_e hB_e
      have hsub := sub_lt_iff_lt_add.1 (abs_sub_lt_iff.1 hdiff).2
      have hslack : (1 / (c : ℝ)) / 4 ≤ 1 / (c : ℝ) - 3 / 2 * ε' := by
        have hle : 3 / 2 * ε' * (4 * (c : ℝ)) ≤ 3 := by nlinarith
        have hstep : 3 / 2 * ε' ≤ 3 / (4 * (c : ℝ)) :=
          (le_div_iff₀ (by positivity)).2 hle
        linarith [show (1 / (c : ℝ)) / 4 + 3 / (4 * (c : ℝ)) = 1 / (c : ℝ) from by
          field_simp [hc_pos.ne']; ring]
      linarith
    have hdeg_v : (1 / (c : ℝ)) * (#(V₂ i) : ℝ) / 5 ≤ (#(H.neighborFinset (v i) ∩ V₂ i) : ℝ) := by
      refine degree_slice_lower_bound hc hsK hε'₁ (hV₂_sub i) (hparts_card (b i)).1
        hallQ_sub_le (hv_deg i) ?_
      intro x hx
      rcases Finset.mem_inter.1 hx with ⟨hxn, hxb⟩
      by_cases hxQ : x ∈ allQ
      · exact Finset.mem_union_left _ hxQ
      · exact Finset.mem_union_right _
          (Finset.mem_inter.2 ⟨hxn, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hxb, hxQ⟩)⟩)
    have hdeg_u : (1 / (c : ℝ)) * (#(V₁ i) : ℝ) / 5 ≤ (#(H.neighborFinset (u i) ∩ V₁ i) : ℝ) := by
      refine degree_slice_lower_bound hc hsK hε'₁ (hV₁_sub i) (hparts_card (a i)).1
        hallQ_sub_le (hu_deg i) ?_
      intro x hx
      rcases Finset.mem_inter.1 hx with ⟨hxn, hxa⟩
      by_cases hxQ : x ∈ allQ
      · exact Finset.mem_union_left _ hxQ
      · exact Finset.mem_union_right _
          (Finset.mem_inter.2 ⟨hxn, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hxa, hxQ⟩)⟩)
    have hl_real : (l i : ℝ) ≤ (m : ℝ) - 5 * (3 * ε') * (m : ℝ) / (1 / (c : ℝ)) := by
      have hfloor_nonneg : 0 ≤ (1 - 15 * (c : ℝ) * ε') * (m : ℝ) := by
        have : 15 * (c : ℝ) * ε' ≤ 1 := by nlinarith
        have : 0 ≤ 1 - 15 * (c : ℝ) * ε' := by linarith
        positivity
      have hle_floor : (l i : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hl_bounds i).2
      have hfloor_le : (M : ℝ) ≤ (1 - 15 * (c : ℝ) * ε') * (m : ℝ) :=
        Nat.floor_le hfloor_nonneg
      have heq : (1 - 15 * (c : ℝ) * ε') * (m : ℝ) =
          (m : ℝ) - 5 * (3 * ε') * (m : ℝ) / (1 / (c : ℝ)) := by
        field_simp [hc_pos.ne']
        ring
      linarith
    exact hm₀ hm_gt hdisj_V (hV₁_card_ge i) (hV₂_card_ge i) h3eps_pos h3eps_lt hunif_V hdens_V
      (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) hdeg_v hdeg_u
      (hl_bounds i).1 hl_real
  let P : ∀ i : Fin t, H.Walk (v i) (u i) := fun i ↦ Classical.choose (hP_exists i)
  have hP_path : ∀ i, (P i).IsPath := fun i ↦ (Classical.choose_spec (hP_exists i)).1
  have hP_len : ∀ i, (P i).length = 2 * l i + 1 := fun i ↦ (Classical.choose_spec (hP_exists i)).2.1
  have hP_supp : ∀ i w, w ∈ (P i).support → w ∈ V₁ i ∪ V₂ i :=
    fun i w hw ↦ (Classical.choose_spec (hP_exists i)).2.2 w hw
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      ∃ (endV : V) (q_w : H.Walk (u ⟨0, ht⟩) endV),
        endV = v ⟨k % t, Nat.mod_lt _ ht⟩ ∧
        q_w.IsPath ∧
        q_w.length = (∑ j : Fin t, if j.1 < k then (Q j).length else 0) +
          (∑ j : Fin t, if 1 ≤ j.1 ∧ j.1 < k then (P j).length else 0) ∧
        (∀ w ∈ q_w.support, (∃ j : Fin t, j.1 < k ∧ w ∈ (Q j).support) ∨
          (∃ j : Fin t, 1 ≤ j.1 ∧ j.1 < k ∧ w ∈ (P j).support)) ∧
        (∀ w ∈ q_w.support.tail, (w ∈ (Q ⟨0, ht⟩).support.tail) ∨
          (∃ j : Fin t, 1 ≤ j.1 ∧ j.1 < k ∧ w ∈ (Q j).support.tail) ∨
          (∃ j : Fin t, 1 ≤ j.1 ∧ j.1 < k ∧ w ∈ (P j).support.tail)) := by
    intro k hk1 hkt
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hkeq1 | hkgt1
      · have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨v ⟨1 % t, Nat.mod_lt _ ht⟩, Q ⟨0, ht⟩, rfl, (hQ_prop ⟨0, ht⟩).1, ?_, ?_, ?_⟩
        · have hQsum : (∑ j : Fin t, if j.1 < 1 then (Q j).length else 0) =
              (Q ⟨0, ht⟩).length := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, ht⟩ : Fin t))]
            have hzero : ∑ j ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t),
                (if j.1 < 1 then (Q j).length else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hne : j ≠ ⟨0, ht⟩ := (Finset.mem_erase.1 hj).1
              have hjpos : ¬ j.1 < 1 := fun hlt ↦ hne (Fin.ext (Nat.lt_one_iff.1 hlt))
              rw [ite_eq_right hjpos]
            rw [hzero, add_zero, ite_eq_left Nat.one_pos]
          have hPsum : (∑ j : Fin t, if 1 ≤ j.1 ∧ j.1 < 1 then (P j).length else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
          rw [hQsum, hPsum, add_zero]
        · intro w hw
          exact Or.inl ⟨⟨0, ht⟩, Nat.one_pos, hw⟩
        · intro w hw
          exact Or.inl hw
      · have hk1' : 1 ≤ k := by omega
        have hkt' : k ≤ t := Nat.le_of_succ_le hkt
        obtain ⟨endV, qk, hend_eq, hqk_path, hqk_len, hqk_supp, hqk_tail⟩ := ih hk1' hkt'
        let idx : Fin t := ⟨k, hkt⟩
        have hk_mod : (⟨k % t, Nat.mod_lt _ ht⟩ : Fin t) = idx :=
          Fin.ext (Nat.mod_eq_of_lt hkt)
        have hend_idx : endV = v idx := hend_eq.trans (congrArg v hk_mod)
        let qk' : H.Walk (u ⟨0, ht⟩) (v idx) := qk.copy rfl hend_idx
        have hqk'_path : qk'.IsPath := (Walk.isPath_copy _ _ _).2 hqk_path
        have hqk'_supp : qk'.support = qk.support := Walk.support_copy _ _ _
        have hdisj_qk_P : qk'.support.Disjoint (P idx).support.tail := by
          intro w hw1 hw2
          rw [hqk'_supp] at hw1
          have hw_P : w ∈ (P idx).support := List.mem_of_mem_tail hw2
          have hw_V : w ∈ V₁ idx ∪ V₂ idx := hP_supp idx w hw_P
          have hw_ne_v : w ≠ v idx := by
            intro heq; rw [heq] at hw2
            exact start_notMem_support_tail (hP_path idx) hw2
          rcases hqk_supp w hw1 with ⟨j, hjk, hwQ⟩ | ⟨j, hj1, hjk, hwP⟩
          · have hwall : w ∈ allQ :=
              Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, List.mem_toFinset.2 hwQ⟩
            rcases hV_inter_allQ idx w hw_V hwall with heq | heq
            · exact hw_ne_v heq
            · have hj_ne : j ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
              have hu_supp : u idx ∈ (Q idx).support := Walk.start_mem_support (Q idx)
              exact hQ_disj j idx hj_ne hwQ (heq ▸ hu_supp)
          · have hj_ne : j ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
            have hw_Vj : w ∈ V₁ j ∪ V₂ j := hP_supp j w hwP
            exact Finset.disjoint_left.1 (hV_disj_pair j idx hj_ne) hw_Vj hw_V
        have hqkP_path : (qk'.append (P idx)).IsPath :=
          (Walk.isPath_append qk' (P idx)).2 ⟨hqk'_path, tail_isPath (hP_path idx), hdisj_qk_P⟩
        have hdisj_qkP_Q : (qk'.append (P idx)).support.Disjoint (Q idx).support.tail := by
          intro w hw1 hw2
          have hw1' : w ∈ qk'.support ∨ w ∈ (P idx).support := by
            rw [Walk.support_append] at hw1
            rcases List.mem_append.1 hw1 with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_of_mem_tail h)
          have hwQ_idx : w ∈ (Q idx).support := List.mem_of_mem_tail hw2
          have hwall : w ∈ allQ :=
            Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ _, List.mem_toFinset.2 hwQ_idx⟩
          have hw_ne_u : w ≠ u idx := by
            intro heq; rw [heq] at hw2
            exact start_notMem_support_tail (hQ_prop idx).1 hw2
          have check_P : ∀ j : Fin t, 1 ≤ j.1 → j.1 ≤ k → w ∈ (P j).support → False := by
            intro j hj1 hjk hwP
            have hw_V : w ∈ V₁ j ∪ V₂ j := hP_supp j w hwP
            rcases hV_inter_allQ j w hw_V hwall with heq | heq
            · let pj : Fin t := ⟨(j.1 + t - 1) % t, Nat.mod_lt _ ht⟩
              have hpj_val : pj.1 = j.1 - 1 := by
                dsimp [pj]
                rw [show j.1 + t - 1 = (j.1 - 1) + t by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              have hpj_nxt : (⟨(pj.1 + 1) % t, Nat.mod_lt _ ht⟩ : Fin t) = j := by
                ext
                dsimp
                rw [hpj_val, Nat.mod_eq_of_lt (by omega)]
                omega
              have hpj_ne : pj ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
              have hv_eq : v ⟨(pj.1 + 1) % t, Nat.mod_lt _ ht⟩ = v j := congrArg v hpj_nxt
              have hw_supp : w ∈ (Q pj).support :=
                (heq.trans hv_eq.symm) ▸ Walk.end_mem_support (Q pj)
              exact hQ_disj pj idx hpj_ne hw_supp hwQ_idx
            · have hu_supp : u j ∈ (Q j).support := Walk.start_mem_support (Q j)
              by_cases hj_eq : j = idx
              · subst hj_eq; exact hw_ne_u heq
              · exact hQ_disj j idx hj_eq (heq ▸ hu_supp) hwQ_idx
          rcases hw1' with hqk1 | hP1
          · rw [hqk'_supp] at hqk1
            rcases hqk_supp w hqk1 with ⟨j, hjk, hwQ⟩ | ⟨j, hj1, hjk, hwP⟩
            · have hj_ne : j ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
              exact hQ_disj j idx hj_ne hwQ hwQ_idx
            · exact check_P j hj1 (Nat.le_of_lt hjk) hwP
          · exact check_P idx (by dsimp [idx]; omega) (by dsimp [idx]; omega) hP1
        let q_next := (qk'.append (P idx)).append (Q idx)
        have hq_next_path : q_next.IsPath :=
          (Walk.isPath_append (qk'.append (P idx)) (Q idx)).2
            ⟨hqkP_path, tail_isPath (hQ_prop idx).1, hdisj_qkP_Q⟩
        refine ⟨v ⟨(k + 1) % t, Nat.mod_lt _ ht⟩, q_next, rfl, hq_next_path, ?_, ?_, ?_⟩
        · have hlen_eq : q_next.length = qk.length + (P idx).length + (Q idx).length := by
            dsimp [q_next, qk']
            rw [Walk.length_append, Walk.length_append, Walk.length_copy]
          have hQstep : (∑ j : Fin t, if j.1 < k + 1 then (Q j).length else 0) =
              (∑ j : Fin t, if j.1 < k then (Q j).length else 0) + (Q idx).length := by
            have hsplit : ∀ j : Fin t,
                (if j.1 < k + 1 then (Q j).length else 0) =
                  (if j.1 < k then (Q j).length else 0) +
                    (if j = idx then (Q j).length else 0) := by
              intro j
              by_cases hjlt : j.1 < k
              · have hne : j ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
                rw [ite_eq_left (by omega), ite_eq_left hjlt, ite_eq_right hne, add_zero]
              · by_cases hjeq : j = idx
                · subst hjeq
                  dsimp [idx]
                  rw [ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.lt_irrefl k),
                    ite_eq_left rfl, zero_add]
                · have hval : j.1 ≠ k := fun h ↦ hjeq (Fin.ext h)
                  rw [ite_eq_right (by omega), ite_eq_right hjlt, ite_eq_right hjeq, add_zero]
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ idx (fun j ↦ (Q j).length),
              ite_eq_left (Finset.mem_univ _)]
          have hPstep : (∑ j : Fin t, if 1 ≤ j.1 ∧ j.1 < k + 1 then (P j).length else 0) =
              (∑ j : Fin t, if 1 ≤ j.1 ∧ j.1 < k then (P j).length else 0) + (P idx).length := by
            have hsplit : ∀ j : Fin t,
                (if 1 ≤ j.1 ∧ j.1 < k + 1 then (P j).length else 0) =
                  (if 1 ≤ j.1 ∧ j.1 < k then (P j).length else 0) +
                    (if j = idx then (P j).length else 0) := by
              intro j
              by_cases hjlt : j.1 < k
              · have hne : j ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
                by_cases hj1 : 1 ≤ j.1
                · rw [ite_eq_left ⟨hj1, by omega⟩, ite_eq_left ⟨hj1, hjlt⟩,
                    ite_eq_right hne, add_zero]
                · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right hne, add_zero]
              · by_cases hjeq : j = idx
                · subst hjeq
                  dsimp [idx]
                  rw [ite_eq_left ⟨hk1', Nat.lt_succ_self k⟩, ite_eq_right (by omega),
                    ite_eq_left rfl, zero_add]
                · have hval : j.1 ≠ k := fun h ↦ hjeq (Fin.ext h)
                  rw [ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right hjeq, add_zero]
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ idx (fun j ↦ (P j).length),
              ite_eq_left (Finset.mem_univ _)]
          rw [hlen_eq, hqk_len, hQstep, hPstep]
          ring
        · intro w hw
          dsimp [q_next] at hw
          rw [Walk.support_append] at hw
          rcases List.mem_append.1 hw with hw1 | hwQ
          · rw [Walk.support_append] at hw1
            rcases List.mem_append.1 hw1 with hqk1 | hwP
            · rw [hqk'_supp] at hqk1
              rcases hqk_supp w hqk1 with ⟨j, hjk, hwQ⟩ | ⟨j, hj1, hjk, hwP⟩
              · exact Or.inl ⟨j, by omega, hwQ⟩
              · exact Or.inr ⟨j, hj1, by omega, hwP⟩
            · exact Or.inr ⟨idx, hk1', by dsimp [idx]; omega, List.mem_of_mem_tail hwP⟩
          · exact Or.inl ⟨idx, by dsimp [idx]; omega, List.mem_of_mem_tail hwQ⟩
        · intro w hw
          dsimp [q_next] at hw
          rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil _)] at hw
          rcases List.mem_append.1 hw with hw1 | hwQ
          · rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil _)] at hw1
            rcases List.mem_append.1 hw1 with hqk1 | hwP
            · have htail_eq : qk'.support.tail = qk.support.tail := by
                rw [hqk'_supp]
              rw [htail_eq] at hqk1
              rcases hqk_tail w hqk1 with h0 | ⟨j, hj1, hjk, hwQ⟩ | ⟨j, hj1, hjk, hwP⟩
              · exact Or.inl h0
              · exact Or.inr (Or.inl ⟨j, hj1, by omega, hwQ⟩)
              · exact Or.inr (Or.inr ⟨j, hj1, by omega, hwP⟩)
            · exact Or.inr (Or.inr ⟨idx, hk1', by dsimp [idx]; omega, hwP⟩)
          · exact Or.inr (Or.inl ⟨idx, hk1', by dsimp [idx]; omega, hwQ⟩)
  obtain ⟨endV, qt, hend_eq, hqt_path, hqt_len, -, hqt_tail⟩ := hchain t ht le_rfl
  have hmod_zero : (⟨t % t, Nat.mod_lt _ ht⟩ : Fin t) = ⟨0, ht⟩ := Fin.ext (Nat.mod_self t)
  have hend_zero : endV = v ⟨0, ht⟩ := hend_eq.trans (congrArg v hmod_zero)
  let qt' : H.Walk (u ⟨0, ht⟩) (v ⟨0, ht⟩) := qt.copy rfl hend_zero
  have hqt'_path : qt'.IsPath := (Walk.isPath_copy _ _ _).2 hqt_path
  have hdisj_P0_qt : (P ⟨0, ht⟩).support.tail.Disjoint qt'.support.tail := by
    intro w hwP hwq
    rw [Walk.support_copy] at hwq
    have hw_V0 : w ∈ V₁ ⟨0, ht⟩ ∪ V₂ ⟨0, ht⟩ :=
      hP_supp ⟨0, ht⟩ w (List.mem_of_mem_tail hwP)
    have hw_ne_v0 : w ≠ v ⟨0, ht⟩ := by
      intro heq; rw [heq] at hwP
      exact start_notMem_support_tail (hP_path ⟨0, ht⟩) hwP
    rcases hqt_tail w hwq with hwQ0 | ⟨j, hj1, _, hwQj⟩ | ⟨j, hj1, _, hwPj⟩
    · have hwall : w ∈ allQ :=
        Finset.mem_biUnion.2
          ⟨⟨0, ht⟩, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_of_mem_tail hwQ0)⟩
      rcases hV_inter_allQ ⟨0, ht⟩ w hw_V0 hwall with heq | heq
      · exact hw_ne_v0 heq
      · rw [heq] at hwQ0
        exact start_notMem_support_tail (hQ_prop ⟨0, ht⟩).1 hwQ0
    · have hwall : w ∈ allQ :=
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_of_mem_tail hwQj)⟩
      rcases hV_inter_allQ ⟨0, ht⟩ w hw_V0 hwall with heq | heq
      · exact hw_ne_v0 heq
      · have hj_ne : j ≠ ⟨0, ht⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hu_supp : u ⟨0, ht⟩ ∈ (Q ⟨0, ht⟩).support := Walk.start_mem_support (Q ⟨0, ht⟩)
        exact hQ_disj j ⟨0, ht⟩ hj_ne (List.mem_of_mem_tail hwQj) (heq ▸ hu_supp)
    · have hj_ne : j ≠ ⟨0, ht⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hw_Vj : w ∈ V₁ j ∪ V₂ j := hP_supp j w (List.mem_of_mem_tail hwPj)
      exact Finset.disjoint_left.1 (hV_disj_pair ⟨0, ht⟩ j hj_ne.symm) hw_V0 hw_Vj
  have hP0_len_gt : 1 < (P ⟨0, ht⟩).length := by
    rw [hP_len]
    have := (hl_bounds ⟨0, ht⟩).1
    omega
  have hcyc : ((P ⟨0, ht⟩).append qt').IsCycle :=
    Walk.IsPath.isCycle_append (hP_path ⟨0, ht⟩) hqt'_path hdisj_P0_qt (Or.inl hP0_len_gt)
  have hcyc_len : ((P ⟨0, ht⟩).append qt').length = L := by
    rw [Walk.length_append]
    dsimp [qt']
    rw [Walk.length_copy, hqt_len]
    have hQall : (∑ j : Fin t, if j.1 < t then (Q j).length else 0) =
        ∑ j : Fin t, (Q j).length :=
      Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.2
    have hPtail : (∑ j : Fin t, if 1 ≤ j.1 ∧ j.1 < t then (P j).length else 0) =
        ∑ j ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (P j).length := by
      have hsplit : (∑ j : Fin t, if 1 ≤ j.1 ∧ j.1 < t then (P j).length else 0) =
          (if 1 ≤ (⟨0, ht⟩ : Fin t).1 ∧ (⟨0, ht⟩ : Fin t).1 < t then (P ⟨0, ht⟩).length else 0) +
            ∑ j ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t),
              (if 1 ≤ j.1 ∧ j.1 < t then (P j).length else 0) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
      rw [hsplit, ite_eq_right (by simp), zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ ⟨0, ht⟩ := (Finset.mem_erase.1 hj).1
      have hj1 : 1 ≤ j.1 := by
        by_contra! hlt
        exact hne (Fin.ext (Nat.lt_one_iff.1 hlt))
      exact ite_eq_left ⟨hj1, j.2⟩
    rw [hQall, hPtail]
    have hPsum : (P ⟨0, ht⟩).length +
        ∑ j ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (P j).length = ∑ j : Fin t, (P j).length :=
      Finset.add_sum_erase Finset.univ (fun j ↦ (P j).length) (Finset.mem_univ _)
    have hP_eval : ∑ j : Fin t, (P j).length = t + 2 * q := by
      calc ∑ j : Fin t, (P j).length
          = ∑ j : Fin t, (2 * l j + 1) := Finset.sum_congr rfl fun j _ ↦ hP_len j
        _ = (∑ j : Fin t, 2 * l j) + ∑ _j : Fin t, 1 := Finset.sum_add_distrib
        _ = 2 * (∑ j : Fin t, l j) + t := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
        _ = t + 2 * q := by rw [hl_sum]; ring
    have hQ_eval : ∑ j : Fin t, (Q j).length = ∑ j : Fin t, (W j).length :=
      Finset.sum_congr rfl fun j _ ↦ (hQ_prop j).2
    calc (P ⟨0, ht⟩).length + (∑ j : Fin t, (Q j).length +
          ∑ j ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (P j).length)
        = (P ⟨0, ht⟩).length + ∑ j ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (P j).length +
            ∑ j : Fin t, (Q j).length := by ring
      _ = ∑ j : Fin t, (P j).length + ∑ j : Fin t, (Q j).length := by rw [hPsum]
      _ = (t + 2 * q) + ∑ j : Fin t, (W j).length := by rw [hP_eval, hQ_eval]
      _ = S₀ + 2 * q := by dsimp [S₀]; ring
      _ = L := by rw [h2q]; omega
  have h2ltL : 2 < L := by omega
  exact (SimpleGraph.cycleGraph_isContained_iff h2ltL).2
    ⟨v ⟨0, ht⟩, (P ⟨0, ht⟩).append qt', hcyc, hcyc_len⟩

end

end SimpleGraph
