module

public import PaperLib.Computability.ProofComplexity.CountPrinciple
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import PaperLib.Computability.ProofComplexity.CountPrincipleGadget
import PaperLib.Computability.ProofComplexity.Count2Ideal
import PaperLib.Computability.ProofComplexity.SOSTradeoff
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential Sum-of-Squares Lower Bound for `Count₂`

This module combines the dual Atserias–Hakoniemi size-degree trade-off
(`sos_pcr_size_degree_tradeoff`) with the Fourier gadget pullback of the Tseitin parity-system
pseudo-expectation (`exists_count2_gadget_embedding`, `local_sos_ideal_of_vanishes_on_parity`)
to prove an unconditional exponential Sum-of-Squares refutation size lower bound for `count2CNF n`
(odd `n`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.count2CNF_sos_size_lower_bound_proved`: unconditional exponential
  Sum-of-Squares refutation size lower bound for `count2CNF n` over `ℝ`.

## References

* D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*, Theoretical Computer Science 259(1–2), 2001, pp. 613–622,
  doi:10.1016/S0304-3975(00)00157-2.
* G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*, FOCS 2008,
  pp. 593–602, doi:10.1109/FOCS.2008.74.
* A. Atserias and T. Hakoniemi, *Size-degree trade-offs for sums-of-squares and Positivstellensatz
  proofs*, CCC 2019, LIPIcs 137, pp. 24:1–24:20, doi:10.4230/LIPIcs.CCC.2019.24.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Finset

section Count2SOS

/-! ### Elementary degree, support, and multilinearization helpers -/

private theorem totalDegree_X_le_one_sos {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_C_mul_le_sos {V R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial V R) : (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

private theorem totalDegree_finsetSum_le_sos {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (totalDegree_add _ _).trans
      (max_le (h a (mem_insert_self a t)) (ih fun i hi => h i (mem_insert_of_mem hi)))

private theorem totalDegree_finsetProd_le_sos {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_pow_le_sos {V R : Type*} [CommRing R]
    (p : MvPolynomial V R) (k : ℕ) : (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private theorem totalDegree_aeval_le_mul_sos {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R) {k : ℕ} (hf : ∀ v, (f v).totalDegree ≤ k)
    (p : MvPolynomial V R) : (aeval f p).totalDegree ≤ k * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le_sos _ _ _ fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_C_mul_le_sos _ _).trans ?_
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd_le_sos _ _).trans ?_
  have h1 : ∑ v ∈ m.support, (f v ^ m v).totalDegree ≤ ∑ v ∈ m.support, k * m v :=
    sum_le_sum fun v _ => (totalDegree_pow_le_sos (f v) (m v)).trans
      ((Nat.mul_le_mul_left (m v) (hf v)).trans_eq (Nat.mul_comm _ _))
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left k (le_totalDegree hm)

private theorem size_card_restrict_le_sos {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R)
    (hf : ∀ v, f v = 0 ∨ f v = 1 ∨ ∃ w : W, f v = X w)
    (p : MvPolynomial V R) : (aeval f p).support.card ≤ p.support.card := by
  classical
  have hmon_card : ∀ (m : V →₀ ℕ) (c : R), (aeval f (monomial m c)).support.card ≤ 1 := by
    intro m c
    rw [aeval_monomial, algebraMap_eq]
    have hprod : ∀ (s : Finset V), ∃ (t : W →₀ ℕ) (a : R),
        (∏ v ∈ s, f v ^ m v) = monomial t a := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, 1, by simp⟩
      | @insert v t hvt ih =>
        obtain ⟨mt, at_, hmt⟩ := ih
        rw [Finset.prod_insert hvt, hmt]
        rcases hf v with h0 | h1 | ⟨w, hw⟩
        · by_cases hmv : m v = 0
          · exact ⟨mt, at_, by simp [hmv]⟩
          · exact ⟨0, 0, by rw [h0, zero_pow hmv, zero_mul]; simp⟩
        · exact ⟨mt, at_, by rw [h1, one_pow, one_mul]⟩
        · refine ⟨Finsupp.single w (m v) + mt, at_, ?_⟩
          rw [hw, X, monomial_pow, one_pow, monomial_mul_monomial, one_mul, Finsupp.smul_single]
          simp
    obtain ⟨t, a, ht⟩ := hprod m.support
    change (C c * ∏ v ∈ m.support, f v ^ m v).support.card ≤ 1
    rw [ht, C_mul_monomial]
    exact (Finset.card_le_card support_monomial_subset).trans (by simp)
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.card_le_card support_sum).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ m ∈ p.support, (aeval f (monomial m (p.coeff m))).support.card
      ≤ ∑ _ ∈ p.support, 1 := sum_le_sum fun m _ => hmon_card m (p.coeff m)
    _ = p.support.card := by simp

/-! ### Gadget Fourier pullback and exponential SoS size lower bound for `Count₂(n)` -/

private theorem nat_bernoulli_pow_sos (m k : ℕ) :
    m ^ k + k * m ^ (k - 1) ≤ (m + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
          ≤ (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := by
            have h1 : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) =
                m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
              rw [pow_succ, pow_succ]; ring
            omega
        _ ≤ (m + 1) * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left (m + 1) ih
        _ = (m + 1) ^ (k + 2) := by rw [pow_succ]; ring

private theorem two_mul_pow_le_succ_pow_sos {m : ℕ} (hm : 1 ≤ m) :
    2 * m ^ m ≤ (m + 1) ^ m := by
  have h := nat_bernoulli_pow_sos m m
  have hpow : m * m ^ (m - 1) = m ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  omega

private theorem toPCRPolys_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (φ : CNF V) {f : MvPolynomial (Literal V) ℝ} (hf : f ∈ φ.toPCRPolys ℝ) : f ≠ 0 := by
  rcases List.mem_append.1 hf with h1 | h2
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h1
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Literal V => (1 : ℝ))) h0
    rw [Clause.toPCRPoly_eq_prod, map_prod, map_zero] at hev
    simp at hev
  · rcases List.mem_append.1 h2 with h2a | h2b
    · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h2a
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun _ : Literal V => (0 : ℝ))) h0
      simp [PCR.complementAxiom] at hev
    · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 h2b
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun _ : Literal V => (2 : ℝ))) h0
      simp [boolAxiom] at hev
      norm_num at hev

/-- **Exponential Sum-of-Squares size lower bound for `Count₂(n)`** (proved unconditionally under
standard Lean axioms): there exist absolute constants `c > 0` and `N₀ : ℕ` such that for every odd
`n ≥ N₀` and every Sum-of-Squares refutation of `count2CNF n` over `ℝ` of monomial size `s`,
`2 ^ (c * n) ≤ s`. -/
theorem count2CNF_sos_size_lower_bound_proved :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → Odd n → ∀ s : ℕ,
      SOSRefutableInSize ((count2CNF n).toPCRPolys ℝ) s →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (s : ℝ) := by
  classical
  refine ⟨(1 : ℝ) / 100000000000000000000000000000, by positivity,
    1000000000000000000000000000000, ?_⟩
  intro n hn hodd s href
  by_contra hlt
  push Not at hlt
  obtain ⟨d_orig, r_ref, hsz_orig⟩ := href
  obtain ⟨V, E, ends, charge, activeEdges, fixedOneEdges, vertexOwner, edgePoly,
      hconn, hminCut, hdeg_bounds, hcard_active, hdisj_af, hfixed_spec, hactive_spec,
      _, _, htd_edge, hvars_edge, heval_match⟩ :=
    exists_count2_gadget_embedding ℝ (by omega : 1000000 ≤ n) hodd
  let W := { e : Edge n // e ∈ activeEdges }
  have hW_card : Fintype.card W ≤ 2 * n := by
    rw [Fintype.card_coe]; exact hcard_active
  -- Restriction `ρ_H : Literal (Edge n) → MvPolynomial (Literal W) ℝ`:
  let rLit : Literal (Edge n) → MvPolynomial (Literal W) ℝ := fun l =>
    if he : l.1 ∈ activeEdges then X (⟨l.1, he⟩, l.2)
    else if l.1 ∈ fixedOneEdges then (if l.2 then 1 else 0)
    else (if l.2 then 0 else 1)
  have hrLit_kind : ∀ l, rLit l = 0 ∨ rLit l = 1 ∨ ∃ l' : Literal W, rLit l = X l' := by
    intro l; dsimp only [rLit]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hrLit_deg : ∀ l, (rLit l).totalDegree ≤ 1 := fun l => by
    rcases hrLit_kind l with h0 | h1 | ⟨l', hl'⟩
    · simp [h0]
    · simp [h1]
    · rw [hl']; exact totalDegree_X_le_one_sos l'
  let ρ_H := aeval (R := ℝ) rLit
  let F_orig := (count2CNF n).toPCRPolys ℝ
  let F_H := F_orig.map ρ_H
  have hlen_H : F_H.length = F_orig.length := List.length_map _
  have hax_H : PCR.axioms W ℝ ⊆ F_H := by
    intro p hp
    rcases List.mem_append.1 hp with hp1 | hp2
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hp1
      have hmem : PCR.complementAxiom (R := ℝ) w.1 ∈ F_orig :=
        CNF.axioms_subset_toPCRPolys _ (PCR.complementAxiom_mem_axioms w.1)
      refine List.mem_map.2 ⟨PCR.complementAxiom w.1, hmem, ?_⟩
      simp [ρ_H, PCR.complementAxiom, rLit, w.2]
    · obtain ⟨⟨w, b⟩, rfl⟩ := Algebraic.mem_boolAxioms.1 hp2
      have hmem : (boolAxiom (w.1, b) : MvPolynomial (Literal (Edge n)) ℝ) ∈ F_orig :=
        CNF.axioms_subset_toPCRPolys _ (PCR.boolAxiom_mem_axioms (w.1, b))
      refine List.mem_map.2 ⟨boolAxiom (w.1, b), hmem, ?_⟩
      simp [ρ_H, boolAxiom, rLit, w.2]
  have hdeg_H : ∀ f ∈ F_H, f.totalDegree ≤ 3 := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    rcases List.mem_append.1 hp with hp_cl | hp_ax
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp_cl
      rw [count2CNF_eq_append, List.mem_append] at hc
      rcases hc with hcov | hdisj
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hcov
        rw [Clause.toPCRPoly_eq_prod, map_prod]
        cases hown : vertexOwner u with
        | none =>
          obtain ⟨e₀, he₀F, he₀inc⟩ := (hfixed_spec u hown).1
          have he₀notA : e₀ ∉ activeEdges :=
            Finset.disjoint_right.1 hdisj_af he₀F
          have hl_mem : (e₀, true) ∈ (count2CoverClause u).toFinset := by
            simp [count2CoverClause_eq_map, mem_incidentEdges_iff, he₀inc]
          have hzero : ∏ l ∈ (count2CoverClause u).toFinset, ρ_H (X l.negate) = 0 := by
            refine Finset.prod_eq_zero hl_mem ?_
            simp [ρ_H, rLit, Std.Sat.Literal.negate, he₀notA, he₀F]
          rw [hzero]; simp
        | some v =>
          have hnoF := (hactive_spec u v hown).1
          have hcard3 := (hactive_spec u v hown).2
          refine (totalDegree_finsetProd_le_sos _ _).trans ?_
          have hterm : ∀ l ∈ (count2CoverClause u).toFinset,
              (ρ_H (X l.negate)).totalDegree ≤ if l.1 ∈ activeEdges then 1 else 0 := by
            intro l hl
            have hinc : l.1.incident u = true ∧ l.2 = true := by
              simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map,
                mem_incidentEdges_iff] at hl
              obtain ⟨e, he, rfl⟩ := hl; exact ⟨he, rfl⟩
            have hnotF : l.1 ∉ fixedOneEdges := fun hF => by
              have := hnoF l.1 hF; rw [hinc.1] at this; cases this
            by_cases hA : l.1 ∈ activeEdges
            · simp only [hA, ↓reduceIte, ρ_H, aeval_X]; exact hrLit_deg _
            · simp only [hA, ↓reduceIte, ρ_H, aeval_X, rLit, Std.Sat.Literal.negate, hinc.2,
                hnotF, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, totalDegree_one, le_rfl]
          calc ∑ l ∈ (count2CoverClause u).toFinset, (ρ_H (X l.negate)).totalDegree
              ≤ ∑ l ∈ (count2CoverClause u).toFinset, if l.1 ∈ activeEdges then 1 else 0 :=
                sum_le_sum hterm
            _ = #((count2CoverClause u).toFinset.filter fun l => l.1 ∈ activeEdges) := by
                rw [Finset.card_filter]
            _ ≤ #(activeEdges.filter fun e => e.incident u = true) := by
                refine Finset.card_le_card_of_injOn Prod.fst (fun l hl => ?_)
                  (fun l1 hl1 l2 hl2 heq => ?_)
                · have hl' := mem_filter.1 hl
                  simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map,
                    mem_incidentEdges_iff] at hl'
                  obtain ⟨⟨e, he, rfl⟩, hA⟩ := hl'
                  exact mem_filter.2 ⟨hA, he⟩
                · have h1' := (mem_filter.1 hl1).1
                  have h2' := (mem_filter.1 hl2).1
                  simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map] at h1' h2'
                  obtain ⟨e1, _, rfl⟩ := h1'
                  obtain ⟨e2, _, rfl⟩ := h2'
                  exact Prod.ext heq rfl
            _ ≤ 3 := hcard3
      · simp only [List.mem_flatMap, List.mem_finRange, true_and,
          mem_count2DisjointClauses_iff] at hdisj
        obtain ⟨u, e₁, _, e₂, _, _, rfl⟩ := hdisj
        have h1' : (ρ_H (Clause.toPCRPoly [(e₁, false), (e₂, false)] ℝ)).totalDegree ≤
            (Clause.toPCRPoly [(e₁, false), (e₂, false)] ℝ).totalDegree := by
          dsimp only [ρ_H]
          exact (totalDegree_aeval_le_mul_sos rLit hrLit_deg _).trans (by rw [one_mul])
        have h2' : (Clause.toPCRPoly [(e₁, false), (e₂, false)] ℝ).totalDegree ≤ 2 := by
          refine (Clause.totalDegree_toPCRPoly_le _).trans ?_
          change ([(e₁, false), (e₂, false)] : Clause (Edge n)).toFinset.card ≤ 2
          exact (List.toFinset_card_le _).trans (by simp)
        omega
    · rcases List.mem_append.1 hp_ax with hp1 | hp2
      · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hp1
        have h1' : (ρ_H (PCR.complementAxiom e)).totalDegree ≤
            (PCR.complementAxiom (R := ℝ) e).totalDegree := by
          dsimp only [ρ_H]
          exact (totalDegree_aeval_le_mul_sos rLit hrLit_deg _).trans (by rw [one_mul])
        exact h1'.trans ((PCR.totalDegree_complementAxiom_le e).trans (by omega))
      · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 hp2
        have h1' : (ρ_H (boolAxiom l)).totalDegree ≤ (boolAxiom (R := ℝ) l).totalDegree := by
          dsimp only [ρ_H]
          exact (totalDegree_aeval_le_mul_sos rLit hrLit_deg _).trans (by rw [one_mul])
        exact h1'.trans ((totalDegree_boolAxiom_le l).trans (by omega))
  -- Restrict the SoS refutation identity via `ρ_H`:
  let g_H : Fin F_H.length → MvPolynomial (Literal W) ℝ :=
    fun i => ρ_H (r_ref.mult (i.cast hlen_H))
  let sq_H : List (ℝ × MvPolynomial (Literal W) ℝ) :=
    r_ref.squares.map fun p => (p.1, ρ_H p.2)
  have heq_H : ∑ i : Fin F_H.length, g_H i * F_H.get i +
      (sq_H.map fun p => C p.1 * p.2 ^ 2).sum = -1 := by
    have h1 := congrArg ρ_H r_ref.eq
    rw [map_add, map_sum, map_list_sum, List.map_map, map_neg, map_one] at h1
    rw [← h1]
    congr 1
    · rw [← Equiv.sum_comp (finCongr hlen_H)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g_H, map_mul]
      congr 1
      simp [F_H, F_orig, List.get_eq_getElem]
    · simp only [sq_H, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, map_mul, map_pow, ρ_H, aeval_C, algebraMap_eq]
  have hsz_H : (∑ i : Fin F_H.length, (g_H i).support.card) +
      (sq_H.map fun p => p.2.support.card).sum ≤ s := by
    have hg_le : ∑ i : Fin F_H.length, (g_H i).support.card ≤
        ∑ i : Fin F_orig.length, (F_orig.get i).support.card * (r_ref.mult i).support.card := by
      rw [← Equiv.sum_comp (finCongr hlen_H)]
      refine sum_le_sum fun i _ => ?_
      have hne : F_orig.get (i.cast hlen_H) ≠ 0 :=
        toPCRPolys_ne_zero (count2CNF n) (List.get_mem F_orig _)
      have hpos : 1 ≤ (F_orig.get (i.cast hlen_H)).support.card :=
        Finset.one_le_card.2 (support_nonempty.2 hne)
      have hcard := size_card_restrict_le_sos rLit hrLit_kind (r_ref.mult (i.cast hlen_H))
      calc (g_H i).support.card ≤ (r_ref.mult (i.cast hlen_H)).support.card := hcard
        _ = 1 * (r_ref.mult (i.cast hlen_H)).support.card := (one_mul _).symm
        _ ≤ (F_orig.get (i.cast hlen_H)).support.card * (r_ref.mult (i.cast hlen_H)).support.card :=
            Nat.mul_le_mul_right _ hpos
    have hsq_le : (sq_H.map fun p => p.2.support.card).sum ≤
        (r_ref.squares.map fun p => p.2.support.card).sum := by
      have hgen : ∀ L : List (ℝ × MvPolynomial (Literal (Edge n)) ℝ),
          ((L.map fun p => (p.1, ρ_H p.2)).map fun p => p.2.support.card).sum ≤
            (L.map fun p => p.2.support.card).sum := fun L => by
        induction L with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          exact Nat.add_le_add (size_card_restrict_le_sos rLit hrLit_kind p.2) ih
      exact hgen r_ref.squares
    rw [sosRefutationSize_eq_sum] at hsz_orig
    dsimp only [F_orig] at hg_le
    omega
  -- Construct degree-`D₀` pseudo-expectation for `F_H` via Fourier gadget pullback from `G₃`:
  have hcut_pos : 10 ≤ Multigraph.minBalancedCut ends := by
    have h1 := hminCut
    have hnR : (1000000000000000000000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (10 : ℝ) ≤ (Multigraph.minBalancedCut ends : ℝ) := by linarith
    exact_mod_cast h2
  let D_G := Multigraph.minBalancedCut ends - 1
  have hDG_lt : D_G < Multigraph.minBalancedCut ends := by omega
  let E_G : SOS.PseudoExpectation ((ParitySystem.tseitin ends charge).toPolys ℝ) D_G :=
    ParitySystem.pseudoExpectation (R := ℝ)
      (ParitySystem.not_derives_tseitin_empty_true hconn hDG_lt)
  let enc : Fin E → MvPolynomial (Fin E) ℝ := fun e' => C (2⁻¹ : ℝ) * (1 - X e')
  have henc_deg : ∀ e', (enc e').totalDegree ≤ 1 := fun e' =>
    (totalDegree_C_mul_le_sos _ _).trans
      ((totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one_sos e')))
  have henc_vars : ∀ e' m, m ∈ (enc e').support → ∀ x ∈ m.support, x = e' := by
    intro e' m hm x hx
    dsimp only [enc] at hm
    rw [C_mul'] at hm
    have hm' := support_smul hm
    rw [sub_eq_add_neg] at hm'
    rcases mem_union.1 (support_add hm') with h1 | h2
    · have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset
        (by rwa [show (1 : MvPolynomial (Fin E) ℝ) = monomial 0 1 from rfl] at h1))
      subst hm0; simp at hx
    · rw [support_neg] at h2
      have hm_eq : m = Finsupp.single e' 1 := mem_singleton.1 (support_monomial_subset h2)
      subst hm_eq
      by_contra hne
      have := Finsupp.mem_support_iff.1 hx
      simp [Ne.symm hne] at this
  have henc_eval : ∀ (x : Fin E → Bool) (e' : Fin E),
      MvPolynomial.eval (fun y => (-1 : ℝ) ^ (x y).toNat) (enc e') = if x e' then 1 else 0 := by
    intro x e'
    simp only [enc, map_mul, eval_C, map_sub, map_one, eval_X]
    cases x e' <;> norm_num
  let subLit : Literal W → MvPolynomial (Fin E) ℝ := fun l =>
    if l.2 then edgePoly enc l.1.1 else 1 - edgePoly enc l.1.1
  have hsubLit_deg : ∀ l : Literal W, (subLit l).totalDegree ≤ 2 := fun l => by
    dsimp only [subLit]
    split_ifs
    · exact htd_edge enc henc_deg l.1.1
    · exact (totalDegree_sub _ _).trans
        (max_le (by simp) (htd_edge enc henc_deg l.1.1))
  let Ψ := aeval (R := ℝ) subLit
  let D₀ := (D_G - 6) / 2
  have hvars_one_sub : ∀ (v : Fin V) (P : MvPolynomial (Fin E) ℝ),
      (∀ m ∈ P.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      ∀ m ∈ (1 - P).support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v := by
    intro v P hP m hm x hx
    rw [sub_eq_add_neg] at hm
    rcases mem_union.1 (support_add hm) with h1' | h2'
    · have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset
        (by rwa [show (1 : MvPolynomial (Fin E) ℝ) = monomial 0 1 from rfl] at h1'))
      subst hm0; simp at hx
    · rw [support_neg] at h2'
      exact hP m h2' x hx
  have hvars_mul : ∀ (v : Fin V) (P₁ P₂ : MvPolynomial (Fin E) ℝ),
      (∀ m ∈ P₁.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      (∀ m ∈ P₂.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      ∀ m ∈ (P₁ * P₂).support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v := by
    intro v P₁ P₂ h1' h2' m hm x hx
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 (support_mul P₁ P₂ hm)
    rw [← hab] at hx
    rcases mem_union.1 (Finsupp.support_add hx) with hxa | hxb
    · exact h1' a ha x hxa
    · exact h2' b hb x hxb
  have hlocal_to_list : ∀ (v : Fin V) (Q : MvPolynomial (Fin E) ℝ),
      Q.totalDegree ≤ 6 →
      (∀ m ∈ Q.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      (∀ x : Fin E → Bool, parityOn (Multigraph.incidence ends v) x = charge v →
        MvPolynomial.eval (fun y => (-1 : ℝ) ^ (x y).toNat) Q = 0) →
      ∃ L : List (MvPolynomial (Fin E) ℝ × MvPolynomial (Fin E) ℝ),
        (∀ p ∈ L, p.2 ∈ (ParitySystem.tseitin ends charge).toPolys ℝ ∧
          (p.1 * p.2).totalDegree ≤ 6) ∧
        Q = (L.map fun p => p.1 * p.2).sum := by
    intro v Q hQdeg hQvars hQvan
    obtain ⟨L, hL, hQeq⟩ := local_sos_ideal_of_vanishes_on_parity
      (Multigraph.incidence ends v) (charge v) (hdeg_bounds v).1 (hdeg_bounds v).2
      Q hQdeg hQvars hQvan
    refine ⟨L, fun p hp => ?_, hQeq⟩
    obtain ⟨hmem, hdeg6⟩ := hL p hp
    refine ⟨?_, hdeg6⟩
    rcases hmem with hpar | ⟨e', _, hx2⟩
    · rw [hpar]
      exact ParitySystem.parityPoly_mem_toPolys (ParitySystem.incidence_mem_tseitin v)
    · rw [hx2]
      exact ParitySystem.X_sq_sub_one_mem_toPolys _ e'
  have hF_H_local : ∀ f ∈ F_H,
      ∃ L : List (MvPolynomial (Fin E) ℝ × MvPolynomial (Fin E) ℝ),
        (∀ p ∈ L, p.2 ∈ (ParitySystem.tseitin ends charge).toPolys ℝ ∧
          (p.1 * p.2).totalDegree ≤ 6) ∧
        Ψ f = (L.map fun p => p.1 * p.2).sum := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    rcases List.mem_append.1 hp with hp_cl | hp_ax
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp_cl
      rw [count2CNF_eq_append, List.mem_append] at hc
      rcases hc with hcov | hdisj
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hcov
        rw [Clause.toPCRPoly_eq_prod, map_prod, map_prod]
        cases hown : vertexOwner u with
        | none =>
          obtain ⟨e₀, he₀F, he₀inc⟩ := (hfixed_spec u hown).1
          have he₀notA : e₀ ∉ activeEdges :=
            Finset.disjoint_right.1 hdisj_af he₀F
          have hl_mem : (e₀, true) ∈ (count2CoverClause u).toFinset := by
            simp [count2CoverClause_eq_map, mem_incidentEdges_iff, he₀inc]
          have hzero : ∏ l ∈ (count2CoverClause u).toFinset, Ψ (ρ_H (X l.negate)) = 0 := by
            refine Finset.prod_eq_zero hl_mem ?_
            simp [ρ_H, rLit, Std.Sat.Literal.negate, he₀notA, he₀F]
          exact ⟨[], by simp, by simpa only [List.map_nil, List.sum_nil] using hzero⟩
        | some v =>
          have hnoF := (hactive_spec u v hown).1
          have hcard3 := (hactive_spec u v hown).2
          have hfac : ∀ l ∈ (count2CoverClause u).toFinset,
              Ψ (ρ_H (X l.negate)) =
                if l.1 ∈ activeEdges then 1 - edgePoly enc l.1 else 1 := by
            intro l hl
            have hinc : l.1.incident u = true ∧ l.2 = true := by
              simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map,
                mem_incidentEdges_iff] at hl
              obtain ⟨e, he, rfl⟩ := hl; exact ⟨he, rfl⟩
            have hnotF : l.1 ∉ fixedOneEdges := fun hF => by
              have := hnoF l.1 hF; rw [hinc.1] at this; cases this
            by_cases hA : l.1 ∈ activeEdges
            · simp [hA, ρ_H, rLit, Std.Sat.Literal.negate, hinc.2, Ψ, subLit]
            · simp [hA, ρ_H, rLit, Std.Sat.Literal.negate, hinc.2, hnotF, Ψ]
          refine hlocal_to_list v _ ?_ ?_ ?_
          · refine (totalDegree_finsetProd_le_sos _ _).trans ?_
            have htd : ∀ l ∈ (count2CoverClause u).toFinset,
                (Ψ (ρ_H (X l.negate))).totalDegree ≤ if l.1 ∈ activeEdges then 2 else 0 := by
              intro l hl; rw [hfac l hl]
              split_ifs
              · exact (totalDegree_sub _ _).trans
                  (max_le (by simp) (htd_edge enc henc_deg l.1))
              · simp
            calc ∑ l ∈ (count2CoverClause u).toFinset, (Ψ (ρ_H (X l.negate))).totalDegree
                ≤ ∑ l ∈ (count2CoverClause u).toFinset, if l.1 ∈ activeEdges then 2 else 0 :=
                  sum_le_sum htd
              _ = 2 * #((count2CoverClause u).toFinset.filter fun l => l.1 ∈ activeEdges) := by
                  simp [Finset.sum_ite, Nat.mul_comm]
              _ ≤ 2 * #(activeEdges.filter fun e => e.incident u = true) := by
                  refine Nat.mul_le_mul_left 2 ?_
                  refine Finset.card_le_card_of_injOn Prod.fst (fun l hl => ?_)
                    (fun l1 hl1 l2 hl2 heq => ?_)
                  · have hl' := mem_filter.1 hl
                    simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map,
                      mem_incidentEdges_iff] at hl'
                    obtain ⟨⟨e, he, rfl⟩, hA⟩ := hl'
                    exact mem_filter.2 ⟨hA, he⟩
                  · have h1' := (mem_filter.1 hl1).1
                    have h2' := (mem_filter.1 hl2).1
                    simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map] at h1' h2'
                    obtain ⟨e1, _, rfl⟩ := h1'
                    obtain ⟨e2, _, rfl⟩ := h2'
                    exact Prod.ext heq rfl
              _ ≤ 6 := by omega
          · have hprod_vars : ∀ (S : Finset (Literal (Edge n))),
                (∀ l ∈ S, l ∈ (count2CoverClause u).toFinset) →
                ∀ m ∈ (∏ l ∈ S, Ψ (ρ_H (X l.negate))).support,
                  ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v := by
              intro S
              induction S using Finset.induction_on with
              | empty =>
                intro _ m hm x hx
                simp only [Finset.prod_empty] at hm
                have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset
                  (by rwa [show (1 : MvPolynomial (Fin E) ℝ) = monomial 0 1 from rfl] at hm))
                subst hm0; simp at hx
              | @insert l t hlt ih =>
                intro hS
                rw [Finset.prod_insert hlt]
                have hl_mem := hS l (mem_insert_self l t)
                refine hvars_mul v _ _ ?_ (ih fun a ha => hS a (mem_insert_of_mem ha))
                rw [hfac l hl_mem]
                split_ifs with hA
                · have hinc : l.1.incident u = true := by
                    simp only [List.mem_toFinset, count2CoverClause_eq_map, List.mem_map,
                      mem_incidentEdges_iff] at hl_mem
                    obtain ⟨e, he, rfl⟩ := hl_mem; exact he
                  exact hvars_one_sub v _ (hvars_edge enc henc_vars u v hown l.1 hA hinc)
                · intro m hm x hx
                  have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset
                    (by rwa [show (1 : MvPolynomial (Fin E) ℝ) = monomial 0 1 from rfl] at hm))
                  subst hm0; simp at hx
            exact hprod_vars _ (fun _ h => h)
          · intro x hx
            obtain ⟨e₀, he₀A, he₀inc, he₀1, _⟩ :=
              heval_match enc (fun y => (-1 : ℝ) ^ (x y).toNat) x (henc_eval x)
                u v hown hx
            rw [map_prod]
            have hl₀ : (e₀, true) ∈ (count2CoverClause u).toFinset := by
              simp [count2CoverClause_eq_map, mem_incidentEdges_iff, he₀inc]
            refine Finset.prod_eq_zero hl₀ ?_
            rw [hfac (e₀, true) hl₀]
            simp [he₀A, he₀1]
      · simp only [List.mem_flatMap, List.mem_finRange, true_and,
          mem_count2DisjointClauses_iff] at hdisj
        obtain ⟨u, e₁, hinc1, e₂, hinc2, hne12, rfl⟩ := hdisj
        have hpoly : Clause.toPCRPoly [(e₁, false), (e₂, false)] ℝ =
            X (e₁, true) * X (e₂, true) := by
          have hnot : (e₁, false) ∉ [(e₂, false)] := by simp [hne12]
          rw [Clause.toPCRPoly_cons_of_not_mem hnot,
            Clause.toPCRPoly_cons_of_not_mem (by simp), Clause.toPCRPoly_nil, mul_one]
          rfl
        rw [hpoly, map_mul, map_mul]
        cases hown : vertexOwner u with
        | none =>
          have hnoA := (hfixed_spec u hown).2.1
          have huniqF := (hfixed_spec u hown).2.2
          have h1notA : e₁ ∉ activeEdges := fun h => by
            have := hnoA e₁ h; rw [hinc1] at this; cases this
          have h2notA : e₂ ∉ activeEdges := fun h => by
            have := hnoA e₂ h; rw [hinc2] at this; cases this
          by_cases h1F : e₁ ∈ fixedOneEdges
          · have h2notF : e₂ ∉ fixedOneEdges := fun h2F =>
              hne12 (huniqF e₁ h1F e₂ h2F hinc1 hinc2)
            exact ⟨[], by simp, by simp [ρ_H, rLit, h2notA, h2notF]⟩
          · exact ⟨[], by simp, by simp [ρ_H, rLit, h1notA, h1F]⟩
        | some v =>
          have hnoF := (hactive_spec u v hown).1
          have h1notF : e₁ ∉ fixedOneEdges := fun h => by
            have := hnoF e₁ h; rw [hinc1] at this; cases this
          have h2notF : e₂ ∉ fixedOneEdges := fun h => by
            have := hnoF e₂ h; rw [hinc2] at this; cases this
          by_cases h1A : e₁ ∈ activeEdges
          · by_cases h2A : e₂ ∈ activeEdges
            · have heq : Ψ (ρ_H (X (e₁, true))) * Ψ (ρ_H (X (e₂, true))) =
                  edgePoly enc e₁ * edgePoly enc e₂ := by
                simp [ρ_H, rLit, h1A, h2A, Ψ, subLit]
              rw [heq]
              refine hlocal_to_list v _ ?_ ?_ ?_
              · exact (totalDegree_mul _ _).trans
                  ((Nat.add_le_add (htd_edge enc henc_deg e₁)
                    (htd_edge enc henc_deg e₂)).trans (by omega))
              · exact hvars_mul v _ _ (hvars_edge enc henc_vars u v hown e₁ h1A hinc1)
                  (hvars_edge enc henc_vars u v hown e₂ h2A hinc2)
              · intro x hx
                obtain ⟨e₀, _, _, _, hzero_other⟩ :=
                  heval_match enc (fun y => (-1 : ℝ) ^ (x y).toNat) x (henc_eval x)
                    u v hown hx
                rw [map_mul]
                by_cases h10 : e₁ = e₀
                · have h2ne : e₂ ≠ e₀ := fun h20 => hne12 (h10.trans h20.symm)
                  rw [hzero_other e₂ h2A hinc2 h2ne, mul_zero]
                · rw [hzero_other e₁ h1A hinc1 h10, zero_mul]
            · exact ⟨[], by simp, by simp [ρ_H, rLit, h2A, h2notF]⟩
          · exact ⟨[], by simp, by simp [ρ_H, rLit, h1A, h1notF]⟩
    · rcases List.mem_append.1 hp_ax with hp_comp | hp_bool
      · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hp_comp
        by_cases hA : e ∈ activeEdges
        · have hz : Ψ (ρ_H (PCR.complementAxiom e)) = 0 := by
            simp only [PCR.complementAxiom, map_sub, map_add, map_one, ρ_H, aeval_X, rLit,
              hA, ↓reduceDIte, Ψ, subLit, ↓reduceIte, Bool.false_eq_true]
            ring
          exact ⟨[], by simp, by simpa only [List.map_nil, List.sum_nil] using hz⟩
        · by_cases hF : e ∈ fixedOneEdges
          · exact ⟨[], by simp, by simp [PCR.complementAxiom, ρ_H, rLit, hA, hF]⟩
          · exact ⟨[], by simp, by simp [PCR.complementAxiom, ρ_H, rLit, hA, hF]⟩
      · obtain ⟨⟨e, b⟩, rfl⟩ := Algebraic.mem_boolAxioms.1 hp_bool
        by_cases hA : e ∈ activeEdges
        · let u := e.fst
          have hinc : e.incident u = true := by simp [u, Edge.incident_eq_true_iff]
          have hown_some : ∃ v, vertexOwner u = some v := by
            cases hown : vertexOwner u with
            | none =>
              have := (hfixed_spec u hown).2.1 e hA
              rw [hinc] at this; cases this
            | some v => exact ⟨v, rfl⟩
          obtain ⟨v, hown⟩ := hown_some
          have heq : Ψ (ρ_H (boolAxiom (e, b))) =
              edgePoly enc e * edgePoly enc e - edgePoly enc e := by
            cases b
            · simp only [boolAxiom, map_sub, map_pow, ρ_H, aeval_X, rLit, hA, ↓reduceDIte, Ψ,
                subLit, Bool.false_eq_true, ↓reduceIte]
              ring
            · simp only [boolAxiom, map_sub, map_pow, ρ_H, aeval_X, rLit, hA, ↓reduceDIte, Ψ,
                subLit, ↓reduceIte]
              ring
          rw [heq]
          refine hlocal_to_list v _ ?_ ?_ ?_
          · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
            · exact (totalDegree_mul _ _).trans
                ((Nat.add_le_add (htd_edge enc henc_deg e)
                  (htd_edge enc henc_deg e)).trans (by omega))
            · exact (htd_edge enc henc_deg e).trans (by omega)
          · intro m hm x hx
            rw [sub_eq_add_neg] at hm
            rcases mem_union.1 (support_add hm) with h1' | h2'
            · exact hvars_mul v _ _ (hvars_edge enc henc_vars u v hown e hA hinc)
                (hvars_edge enc henc_vars u v hown e hA hinc) m h1' x hx
            · rw [support_neg] at h2'
              exact hvars_edge enc henc_vars u v hown e hA hinc m h2' x hx
          · intro x hx
            obtain ⟨e₀, _, _, he₀1, hzero_other⟩ :=
              heval_match enc (fun y => (-1 : ℝ) ^ (x y).toNat) x (henc_eval x)
                u v hown hx
            rw [map_sub, map_mul]
            by_cases he0 : e = e₀
            · subst he0; rw [he₀1]; ring
            · rw [hzero_other e hA hinc he0]; ring
        · by_cases hF : e ∈ fixedOneEdges
          · refine ⟨[], by simp, ?_⟩
            cases b <;> simp [boolAxiom, ρ_H, rLit, hA, hF]
          · refine ⟨[], by simp, ?_⟩
            cases b <;> simp [boolAxiom, ρ_H, rLit, hA, hF]
  let E₀ : SOS.PseudoExpectation F_H D₀ :=
    { toLinearMap := E_G.toLinearMap.comp Ψ.toLinearMap
      map_one := by change E_G.toLinearMap (Ψ 1) = 1; rw [map_one, E_G.map_one]
      map_sq_nonneg := fun s hs => by
        change 0 ≤ E_G.toLinearMap (Ψ (s ^ 2))
        rw [map_pow]
        refine E_G.map_sq_nonneg (Ψ s) ?_
        have h1 : (Ψ s).totalDegree ≤ 2 * s.totalDegree :=
          totalDegree_aeval_le_mul_sos subLit hsubLit_deg s
        omega
      map_mul_eq_zero := fun f hf q hqf => by
        change E_G.toLinearMap (Ψ (q * f)) = 0
        by_cases hq0 : q = 0
        · simp [hq0]
        · by_cases hf0 : f = 0
          · simp [hf0]
          · have hqdeg : q.totalDegree ≤ D₀ := by
              have := totalDegree_mul_of_isDomain hq0 hf0; omega
            have hΨq_deg : (Ψ q).totalDegree ≤ 2 * D₀ :=
              (totalDegree_aeval_le_mul_sos subLit hsubLit_deg q).trans
                (Nat.mul_le_mul_left 2 hqdeg)
            obtain ⟨L, hL, hfeq⟩ := hF_H_local f hf
            rw [map_mul, hfeq]
            -- Use `List.sum` linearity:
            have hmul_list : ∀ Ls : List (MvPolynomial (Fin E) ℝ),
                Ψ q * Ls.sum = (Ls.map (Ψ q * ·)).sum := fun Ls => by
              induction Ls with
              | nil => simp
              | cons a tl ih => rw [List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]
            rw [hmul_list, map_list_sum, List.map_map]
            refine List.sum_eq_zero fun y hy => ?_
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hz
            simp only [Function.comp_apply]
            obtain ⟨hbT, hdeg6⟩ := hL (a, b) hab
            rw [← mul_assoc]
            by_cases ha0 : a = 0
            · simp [ha0]
            · by_cases hb0 : b = 0
              · simp [hb0]
              · have hab_deg : a.totalDegree + b.totalDegree ≤ 6 := by
                  rwa [← totalDegree_mul_of_isDomain ha0 hb0]
                refine E_G.map_mul_eq_zero b hbT (Ψ q * a) ?_
                have h1 := totalDegree_mul (Ψ q * a) b
                have h2 := totalDegree_mul (Ψ q) a
                omega }
  -- Numeric parameters contradicting `E₀`:
  let d : ℕ := n / 100000000000000
  let r : ℕ := n / 100000000000000
  let Kc : ℕ := 500000000000000
  let q : ℕ := r / Kc
  have hd0 : 0 < d := by omega
  have hdB : d ≤ 4 * n := by omega
  have h4n_le : 4 * n ≤ d * Kc := by omega
  have hstep : (4 * n - d) * (Kc + 1) ≤ 4 * n * Kc := by
    have h1 : (4 * n - d) * (Kc + 1) + d * (Kc + 1) = 4 * n * (Kc + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdB]
    have h2' : 4 * n * (Kc + 1) = 4 * n * Kc + 4 * n := by ring
    have h3' : d * (Kc + 1) = d * Kc + d := by ring
    omega
  have hpow_ber : 2 ^ q * Kc ^ (Kc * q) ≤ (Kc + 1) ^ (Kc * q) := by
    have hb := two_mul_pow_le_succ_pow_sos (m := Kc) (by omega)
    have hp := Nat.pow_le_pow_left hb q
    rw [mul_pow, ← pow_mul, ← pow_mul] at hp
    exact hp
  have hKqr : Kc * q ≤ r := Nat.mul_div_le r Kc
  have hpow_trade : 2 ^ q * (4 * n - d) ^ r ≤ (4 * n) ^ r := by
    have hKcpos : 0 < Kc ^ (Kc * q) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    refine Nat.le_of_mul_le_mul_right ?_ hKcpos
    calc 2 ^ q * (4 * n - d) ^ r * Kc ^ (Kc * q)
        = (4 * n - d) ^ r * (2 ^ q * Kc ^ (Kc * q)) := by ring
      _ ≤ (4 * n - d) ^ r * (Kc + 1) ^ (Kc * q) := Nat.mul_le_mul_left _ hpow_ber
      _ = (4 * n - d) ^ (r - Kc * q) * ((4 * n - d) * (Kc + 1)) ^ (Kc * q) := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hKqr]
      _ ≤ (4 * n - d) ^ (r - Kc * q) * (4 * n * Kc) ^ (Kc * q) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep _)
      _ = (4 * n - d) ^ (r - Kc * q) * (4 * n) ^ (Kc * q) * Kc ^ (Kc * q) := by
          rw [mul_pow]; ring
      _ ≤ (4 * n) ^ (r - Kc * q) * (4 * n) ^ (Kc * q) * Kc ^ (Kc * q) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (4 * n) ^ r * Kc ^ (Kc * q) := by
          rw [← pow_add, Nat.sub_add_cancel hKqr]
  have hcn_le_q : (1 : ℝ) / 100000000000000000000000000000 * (n : ℝ) ≤ (q : ℝ) := by
    have hdiv : n / 50000000000000000000000000000 = q := by
      dsimp only [q, r, Kc]
      rw [Nat.div_div_eq_div_mul]
    have hnat : n ≤ 100000000000000000000000000000 * q := by
      rw [← hdiv]; omega
    have hnatR : (n : ℝ) ≤ 100000000000000000000000000000 * (q : ℝ) := by exact_mod_cast hnat
    linarith
  have hs_lt_2q : s < 2 ^ q := by
    have h2r : (2 : ℝ) ^ ((1 : ℝ) / 100000000000000000000000000000 * (n : ℝ)) ≤
        (2 : ℝ) ^ (q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcn_le_q
    have h2q_eq : (2 : ℝ) ^ (q : ℝ) = ((2 ^ q : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hsR : (s : ℝ) < ((2 ^ q : ℕ) : ℝ) := by linarith
    exact_mod_cast hsR
  have hsize : (4 * n - d) ^ r * s < (4 * n) ^ r := by
    have hpos : 0 < (4 * n - d) ^ r := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have h1 : (4 * n - d) ^ r * s < (4 * n - d) ^ r * 2 ^ q :=
      Nat.mul_lt_mul_of_pos_left hs_lt_2q hpos
    calc (4 * n - d) ^ r * s < (4 * n - d) ^ r * 2 ^ q := h1
      _ = 2 ^ q * (4 * n - d) ^ r := by ring
      _ ≤ (4 * n) ^ r := hpow_trade
  have hD_ok : 4 * r + 2 * d + 6 ≤ D₀ := by
    have hmincut := hminCut
    have hnR : (1000000000000000000000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcut_nat : n / 600000000000 ≤ Multigraph.minBalancedCut ends := by
      have h1 : (n / 600000000000 : ℕ) * 600000000000 ≤ n := Nat.div_mul_le_self n 600000000000
      have h1R : ((n / 600000000000 : ℕ) : ℝ) * 600000000000 ≤ (n : ℝ) := by exact_mod_cast h1
      have h2R : ((n / 600000000000 : ℕ) : ℝ) ≤ (Multigraph.minBalancedCut ends : ℝ) := by
        linarith
      exact_mod_cast h2R
    dsimp only [D₀, D_G, r, d]
    omega
  exact sos_pcr_size_degree_tradeoff hdeg_H hax_H (B := 2 * n) hW_card hd0 (by omega) hD_ok
    (by simpa [show 2 * (2 * n) = 4 * n by omega] using hsize)
    E₀ g_H sq_H
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact r_ref.weight_nonneg q hq)
    heq_H hsz_H

end Count2SOS

end PaperLib.ProofComplexity
