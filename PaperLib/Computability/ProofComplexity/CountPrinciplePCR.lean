module

public import PaperLib.Computability.ProofComplexity.CountPrinciple
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
import PaperLib.Computability.ProofComplexity.CountPrincipleGadget
import PaperLib.Computability.ProofComplexity.Count2Ideal
import PaperLib.Computability.ProofComplexity.PCRTradeoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential Polynomial Calculus Resolution Lower Bound for `Count₂`

This module combines the Impagliazzo–Pudlák–Sgall size-degree trade-off (`pcr_size_degree_tradeoff`)
and substitution closure (`pc_refutableInDegree_of_aeval`) with the local expander gadget
embedding (`exists_count2_gadget_embedding`) and local parity ideal membership
(`local_pc_ideal_of_vanishes_on_parity`) to prove an unconditional exponential `PCR_K` refutation
size lower bound for `count2CNF n` (odd `n`, `(2 : K) ≠ 0`) strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.count2CNF_pcr_size_lower_bound_proved`: unconditional exponential
  `PCR_K` refutation size lower bound for `count2CNF n` over every field `K` with `(2 : K) ≠ 0`.

## References

* S. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*, Journal of Symbolic Logic 66(1), 2001, pp. 1–25,
  doi:10.2307/2694910.
* R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm*, Computational Complexity 8(2), 1999, pp. 127–144,
  doi:10.1007/s000370050024.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Finset

section Count2PCR

open PaperLib.Computability.ProofComplexity (pcr_size_degree_tradeoff pc_refutableInDegree_of_aeval)

private theorem totalDegree_X_le_one_pcr {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_C_mul_le_pcr {V R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial V R) : (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

private theorem totalDegree_finsetSum_le_pcr {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (totalDegree_add _ _).trans
      (max_le (h a (mem_insert_self a t)) (ih fun i hi => h i (mem_insert_of_mem hi)))

private theorem totalDegree_finsetProd_le_pcr {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_pow_le_pcr {V R : Type*} [CommRing R]
    (p : MvPolynomial V R) (k : ℕ) : (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private theorem totalDegree_aeval_le_mul_pcr {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R) {k : ℕ} (hf : ∀ v, (f v).totalDegree ≤ k)
    (p : MvPolynomial V R) : (aeval f p).totalDegree ≤ k * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le_pcr _ _ _ fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_C_mul_le_pcr _ _).trans ?_
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd_le_pcr _ _).trans ?_
  have h1 : ∑ v ∈ m.support, (f v ^ m v).totalDegree ≤ ∑ v ∈ m.support, k * m v :=
    sum_le_sum fun v _ => (totalDegree_pow_le_pcr (f v) (m v)).trans
      ((Nat.mul_le_mul_left (m v) (hf v)).trans_eq (Nat.mul_comm _ _))
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left k (le_totalDegree hm)

private theorem nat_bernoulli_pow (m k : ℕ) :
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

private theorem two_mul_pow_le_succ_pow {m : ℕ} (hm : 1 ≤ m) :
    2 * m ^ m ≤ (m + 1) ^ m := by
  have h := nat_bernoulli_pow m m
  have hpow : m * m ^ (m - 1) = m ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  omega

private theorem size_card_restrict_le {V W R : Type*} [CommRing R]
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

private theorem aeval_isProof_of_zero_one_var {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R)
    (hf : ∀ v, f v = 0 ∨ f v = 1 ∨ ∃ w : W, f v = X w)
    {F ls : List (MvPolynomial V R)} (h : PC.IsProof F ls) :
    PC.IsProof (F.map (aeval f)) (ls.map (aeval f)) := by
  induction h with
  | nil => exact PC.IsProof.nil
  | mem _ hp ih => exact ih.mem (List.mem_map.2 ⟨_, hp, rfl⟩)
  | linear a b _ hp hq ih =>
    simpa [map_add, map_mul, aeval_C, algebraMap_eq] using
      ih.linear a b (List.mem_map.2 ⟨_, hp, rfl⟩) (List.mem_map.2 ⟨_, hq, rfl⟩)
  | @mulVar ls' p v _ hp ih =>
    rw [List.map_cons, map_mul, aeval_X]
    have hmem : aeval f p ∈ ls'.map (aeval f) := List.mem_map.2 ⟨p, hp, rfl⟩
    rcases hf v with h0 | h1 | ⟨w, hw⟩
    · rw [h0]; simpa using ih.linear 0 0 hmem hmem
    · rw [h1]; simpa using ih.linear 1 0 hmem hmem
    · rw [hw]; exact ih.mulVar w hmem

universe u

private theorem pc_tseitin_of_gadget {n V E : ℕ} {K : Type u} [Field K]
    (ends : Fin E → Sym2 (Fin V)) (charge : Fin V → Bool)
    (activeEdges fixedOneEdges : Finset (Edge n)) (vertexOwner : Fin n → Option (Fin V))
    (edgePoly : (Fin E → MvPolynomial (Fin E) K) → Edge n → MvPolynomial (Fin E) K)
    (hdeg_bounds : ∀ v : Fin V,
      1 ≤ #(Multigraph.incidence ends v) ∧ #(Multigraph.incidence ends v) ≤ 3)
    (hcard_active : #activeEdges ≤ 2 * n)
    (hdisj_af : Disjoint activeEdges fixedOneEdges)
    (hfixed_spec : ∀ u : Fin n, vertexOwner u = none →
      (∃ e ∈ fixedOneEdges, e.incident u = true) ∧
      (∀ e ∈ activeEdges, e.incident u = false) ∧
      (∀ e₁ ∈ fixedOneEdges, ∀ e₂ ∈ fixedOneEdges,
        e₁.incident u = true → e₂.incident u = true → e₁ = e₂))
    (hactive_spec : ∀ u : Fin n, ∀ v : Fin V, vertexOwner u = some v →
      (∀ e ∈ fixedOneEdges, e.incident u = false) ∧
      #((activeEdges.filter fun e => e.incident u = true)) ≤ 3)
    (htd_edge : ∀ (enc : Fin E → MvPolynomial (Fin E) K),
      (∀ e', (enc e').totalDegree ≤ 1) → ∀ e, (edgePoly enc e).totalDegree ≤ 2)
    (hvars_edge : ∀ (enc : Fin E → MvPolynomial (Fin E) K),
      (∀ e' m, m ∈ (enc e').support → ∀ x ∈ m.support, x = e') →
      ∀ u v, vertexOwner u = some v → ∀ e ∈ activeEdges, e.incident u = true →
        ∀ m ∈ (edgePoly enc e).support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v)
    (heval_match : ∀ (enc : Fin E → MvPolynomial (Fin E) K) (pt : Fin E → K) (x : Fin E → Bool),
      (∀ e', MvPolynomial.eval pt (enc e') = if x e' then 1 else 0) →
      ∀ u v, vertexOwner u = some v →
        parityOn (Multigraph.incidence ends v) x = charge v →
        ∃ e₀ ∈ activeEdges, e₀.incident u = true ∧
          MvPolynomial.eval pt (edgePoly enc e₀) = 1 ∧
          ∀ e ∈ activeEdges, e.incident u = true → e ≠ e₀ →
            MvPolynomial.eval pt (edgePoly enc e) = 0)
    {d r s : ℕ} (hd0 : 0 < d) (hdB : d ≤ 4 * n)
    (hsize : (4 * n - d) ^ r * s < (4 * n) ^ r)
    (href : PC.RefutableInSize ((count2CNF n).toPCRPolys K) s) :
    PC.RefutableInDegree
      ((CNF.tseitinFormula ends charge).toBoolPolys K ++ boolAxioms (Fin E) K)
      (max (2 * (max (d + 1) 3 + r) + 2) 6) := by
  classical
  let W := { e : Edge n // e ∈ activeEdges }
  have hW_card : Fintype.card W ≤ 2 * n := by
    rw [Fintype.card_coe]; exact hcard_active
  let rLit : Literal (Edge n) → MvPolynomial (Literal W) K := fun l =>
    if he : l.1 ∈ activeEdges then X (⟨l.1, he⟩, l.2)
    else if l.1 ∈ fixedOneEdges then (if l.2 then 1 else 0)
    else (if l.2 then 0 else 1)
  have hrLit_kind : ∀ l, rLit l = 0 ∨ rLit l = 1 ∨ ∃ l' : Literal W, rLit l = X l' := by
    intro l
    dsimp only [rLit]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hrLit_deg : ∀ l, (rLit l).totalDegree ≤ 1 := by
    intro l
    rcases hrLit_kind l with h0 | h1 | ⟨l', hl'⟩
    · simp [h0]
    · simp [h1]
    · rw [hl']; exact totalDegree_X_le_one_pcr l'
  let ρ_H := aeval (R := K) rLit
  let F_H := ((count2CNF n).toPCRPolys K).map ρ_H
  obtain ⟨ls, hls, h1, hsz⟩ := href
  have hls_H : PC.IsProof F_H (ls.map ρ_H) := aeval_isProof_of_zero_one_var rLit hrLit_kind hls
  have h1_H : (1 : MvPolynomial (Literal W) K) ∈ ls.map ρ_H :=
    List.mem_map.2 ⟨1, h1, map_one _⟩
  have hsz_H : PC.size (ls.map ρ_H) ≤ s := by
    have hle : ∀ L : List (MvPolynomial (Literal (Edge n)) K),
        PC.size (L.map ρ_H) ≤ PC.size L := fun L => by
      induction L with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, PC.size_cons]
        exact Nat.add_le_add (size_card_restrict_le rLit hrLit_kind p) ih
    exact (hle ls).trans hsz
  have hax_H : PCR.axioms W K ⊆ F_H := by
    intro p hp
    rcases List.mem_append.1 hp with hp1 | hp2
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hp1
      have hmem : PCR.complementAxiom (R := K) w.1 ∈ (count2CNF n).toPCRPolys K :=
        CNF.axioms_subset_toPCRPolys _ (PCR.complementAxiom_mem_axioms w.1)
      refine List.mem_map.2 ⟨PCR.complementAxiom w.1, hmem, ?_⟩
      simp [ρ_H, PCR.complementAxiom, rLit, w.2]
    · obtain ⟨⟨w, b⟩, rfl⟩ := Algebraic.mem_boolAxioms.1 hp2
      have hmem : (boolAxiom (w.1, b) : MvPolynomial (Literal (Edge n)) K) ∈
          (count2CNF n).toPCRPolys K :=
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
          refine (totalDegree_finsetProd_le_pcr _ _).trans ?_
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
        have h1' : (ρ_H (Clause.toPCRPoly [(e₁, false), (e₂, false)] K)).totalDegree ≤
            (Clause.toPCRPoly [(e₁, false), (e₂, false)] K).totalDegree := by
          dsimp only [ρ_H]
          exact (totalDegree_aeval_le_mul_pcr rLit hrLit_deg _).trans (by rw [one_mul])
        have h2' : (Clause.toPCRPoly [(e₁, false), (e₂, false)] K).totalDegree ≤ 2 := by
          refine (Clause.totalDegree_toPCRPoly_le _).trans ?_
          change ([(e₁, false), (e₂, false)] : Clause (Edge n)).toFinset.card ≤ 2
          exact (List.toFinset_card_le _).trans (by simp)
        omega
    · rcases List.mem_append.1 hp_ax with hp1 | hp2
      · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hp1
        have h1' : (ρ_H (PCR.complementAxiom e)).totalDegree ≤
            (PCR.complementAxiom (R := K) e).totalDegree := by
          dsimp only [ρ_H]
          exact (totalDegree_aeval_le_mul_pcr rLit hrLit_deg _).trans (by rw [one_mul])
        exact h1'.trans ((PCR.totalDegree_complementAxiom_le e).trans (by omega))
      · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 hp2
        have h1' : (ρ_H (boolAxiom l)).totalDegree ≤ (boolAxiom (R := K) l).totalDegree := by
          dsimp only [ρ_H]
          exact (totalDegree_aeval_le_mul_pcr rLit hrLit_deg _).trans (by rw [one_mul])
        exact h1'.trans ((totalDegree_boolAxiom_le l).trans (by omega))
  have href_deg : PC.RefutableInDegree F_H (max (d + 1) 3 + r) :=
    pcr_size_degree_tradeoff hdeg_H hax_H (B := 2 * n) hW_card hd0 (by omega)
      (by simpa [show 2 * (2 * n) = 4 * n by omega] using hsize)
      ⟨ls.map ρ_H, hls_H, h1_H, hsz_H⟩
  let enc : Fin E → MvPolynomial (Fin E) K := fun e' => X e'
  have henc_deg : ∀ e', (enc e').totalDegree ≤ 1 := fun e' => totalDegree_X_le_one_pcr e'
  have henc_vars : ∀ e' m, m ∈ (enc e').support → ∀ x ∈ m.support, x = e' := by
    intro e' m hm x hx
    have hm_eq : m = Finsupp.single e' 1 := mem_singleton.1 (support_monomial_subset hm)
    subst hm_eq
    by_contra hne
    have := Finsupp.mem_support_iff.1 hx
    simp [Ne.symm hne] at this
  have henc_eval : ∀ (x : Fin E → Bool) (e' : Fin E),
      MvPolynomial.eval (Cslib.BitString.bitPoint x) (enc e') = if x e' then 1 else 0 := by
    intro x e'
    simp [enc, Cslib.BitString.bitPoint, Cslib.BitString.bitVal]
  let subLit : Literal W → MvPolynomial (Fin E) K := fun l =>
    if l.2 then edgePoly enc l.1.1 else 1 - edgePoly enc l.1.1
  have hsubLit_deg : ∀ l : Literal W, (subLit l).totalDegree ≤ 2 := by
    intro l
    dsimp only [subLit]
    split_ifs
    · exact htd_edge enc henc_deg l.1.1
    · exact (totalDegree_sub _ _).trans
        (max_le (by simp) (htd_edge enc henc_deg l.1.1))
  let Ψ := aeval (R := K) subLit
  let T_sys := (CNF.tseitinFormula ends charge).toBoolPolys K ++ boolAxioms (Fin E) K
  let D_out := max (2 * (max (d + 1) 3 + r) + 2) 6
  have hlocal_to_list : ∀ (v : Fin V) (P : MvPolynomial (Fin E) K),
      P.totalDegree ≤ 6 →
      (∀ m ∈ P.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      (∀ x : Fin E → Bool, parityOn (Multigraph.incidence ends v) x = charge v →
        MvPolynomial.eval (Cslib.BitString.bitPoint x) P = 0) →
      ∃ L : List (MvPolynomial (Fin E) K × MvPolynomial (Fin E) K),
        (∀ q ∈ L, q.2 ∈ T_sys ∧ (q.1 * q.2).totalDegree ≤ D_out) ∧
        P = (L.map fun q => q.1 * q.2).sum := by
    intro v P hPdeg hPvars hPvan
    obtain ⟨L, hL, hPeq⟩ := local_pc_ideal_of_vanishes_on_parity
      (Multigraph.incidence ends v) (charge v) (hdeg_bounds v).2 P hPdeg hPvars hPvan
    refine ⟨L, fun q hq => ?_, hPeq⟩
    obtain ⟨hb_mem, hdeg6⟩ := hL q hq
    refine ⟨?_, hdeg6.trans (le_max_right _ _)⟩
    rcases List.mem_append.1 hb_mem with hb1 | hb2
    · obtain ⟨cl, hcl, hcleq⟩ := List.mem_map.1 hb1
      rw [← hcleq]
      exact List.mem_append_left _ (List.mem_map.2
        ⟨cl, CNF.mem_tseitinFormula.2 ⟨v, hcl⟩, rfl⟩)
    · exact List.mem_append_right _ hb2
  have hvars_one_sub : ∀ (v : Fin V) (P : MvPolynomial (Fin E) K),
      (∀ m ∈ P.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      ∀ m ∈ (1 - P).support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v := by
    intro v P hP m hm x hx
    rw [sub_eq_add_neg] at hm
    rcases mem_union.1 (support_add hm) with h1' | h2'
    · have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset h1')
      subst hm0; simp at hx
    · rw [support_neg] at h2'
      exact hP m h2' x hx
  have hvars_mul : ∀ (v : Fin V) (P₁ P₂ : MvPolynomial (Fin E) K),
      (∀ m ∈ P₁.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      (∀ m ∈ P₂.support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) →
      ∀ m ∈ (P₁ * P₂).support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v := by
    intro v P₁ P₂ h1' h2' m hm x hx
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 (support_mul P₁ P₂ hm)
    rw [← hab] at hx
    rcases mem_union.1 (Finsupp.support_add hx) with hxa | hxb
    · exact h1' a ha x hxa
    · exact h2' b hb x hxb
  refine pc_refutableInDegree_of_aeval subLit hsubLit_deg href_deg (D := D_out) (by omega) ?_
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
        · refine (totalDegree_finsetProd_le_pcr _ _).trans ?_
          have htd : ∀ l ∈ (count2CoverClause u).toFinset,
              (Ψ (ρ_H (X l.negate))).totalDegree ≤ if l.1 ∈ activeEdges then 2 else 0 := by
            intro l hl
            rw [hfac l hl]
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
              have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset hm)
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
                have hm0 : m = 0 := mem_singleton.1 (support_monomial_subset hm)
                subst hm0; simp at hx
          exact hprod_vars _ (fun _ h => h)
        · intro x hx
          obtain ⟨e₀, he₀A, he₀inc, he₀1, _⟩ :=
            heval_match enc (Cslib.BitString.bitPoint x) x (henc_eval x) u v hown hx
          rw [map_prod]
          have hl₀ : (e₀, true) ∈ (count2CoverClause u).toFinset := by
            simp [count2CoverClause_eq_map, mem_incidentEdges_iff, he₀inc]
          refine Finset.prod_eq_zero hl₀ ?_
          rw [hfac (e₀, true) hl₀]
          simp [he₀A, he₀1]
    · simp only [List.mem_flatMap, List.mem_finRange, true_and,
        mem_count2DisjointClauses_iff] at hdisj
      obtain ⟨u, e₁, hinc1, e₂, hinc2, hne12, rfl⟩ := hdisj
      have hpoly : Clause.toPCRPoly [(e₁, false), (e₂, false)] K =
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
            rw [show aeval subLit (ρ_H (X (e₁, true))) * aeval subLit (ρ_H (X (e₂, true))) =
              edgePoly enc e₁ * edgePoly enc e₂ from heq]
            refine hlocal_to_list v _ ?_ ?_ ?_
            · exact (totalDegree_mul _ _).trans
                ((Nat.add_le_add (htd_edge enc henc_deg e₁)
                  (htd_edge enc henc_deg e₂)).trans (by omega))
            · exact hvars_mul v _ _ (hvars_edge enc henc_vars u v hown e₁ h1A hinc1)
                (hvars_edge enc henc_vars u v hown e₂ h2A hinc2)
            · intro x hx
              obtain ⟨e₀, _, _, _, hzero_other⟩ :=
                heval_match enc (Cslib.BitString.bitPoint x) x (henc_eval x) u v hown hx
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
      · have hz : aeval subLit (ρ_H (PCR.complementAxiom e)) = 0 := by
          simp only [PCR.complementAxiom, map_sub, map_add, map_one, ρ_H, aeval_X, rLit,
            hA, ↓reduceDIte, subLit, ↓reduceIte, Bool.false_eq_true]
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
        have heq : aeval subLit (ρ_H (boolAxiom (e, b))) =
            edgePoly enc e * edgePoly enc e - edgePoly enc e := by
          cases b
          · simp only [boolAxiom, map_sub, map_pow, ρ_H, aeval_X, rLit, hA, ↓reduceDIte,
              subLit, Bool.false_eq_true, ↓reduceIte]
            ring
          · simp only [boolAxiom, map_sub, map_pow, ρ_H, aeval_X, rLit, hA, ↓reduceDIte,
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
            heval_match enc (Cslib.BitString.bitPoint x) x (henc_eval x) u v hown hx
          rw [map_sub, map_mul]
          by_cases he0 : e = e₀
          · subst he0; rw [he₀1]; ring
          · rw [hzero_other e hA hinc he0]; ring
      · by_cases hF : e ∈ fixedOneEdges
        · refine ⟨[], by simp, ?_⟩
          cases b <;> simp [boolAxiom, ρ_H, rLit, hA, hF]
        · refine ⟨[], by simp, ?_⟩
          cases b <;> simp [boolAxiom, ρ_H, rLit, hA, hF]

/-- **Exponential PCR size lower bound for `Count₂(n)` in characteristic `≠ 2`** (proved
unconditionally under standard Lean axioms): there exist absolute constants `c > 0` and `N₀ : ℕ`
such that for every field `K` with `(2 : K) ≠ 0`, every odd `n ≥ N₀`, and every `PCR_K` refutation
of `count2CNF n` of size `s`, `2 ^ (c * n) ≤ s`. -/
theorem count2CNF_pcr_size_lower_bound_proved :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
      ∀ (n : ℕ), N₀ ≤ n → Odd n → ∀ s : ℕ,
        PC.RefutableInSize ((count2CNF n).toPCRPolys K) s →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (s : ℝ) := by
  refine ⟨(1 : ℝ) / 1000000000000000000000000000, by positivity,
    10000000000000000000000000000, ?_⟩
  intro K _ h2 n hn hodd s href
  by_contra hlt
  push Not at hlt
  obtain ⟨V, E, ends, charge, activeEdges, fixedOneEdges, vertexOwner, edgePoly,
      hconn, hminCut, hdeg_bounds, hcard_active, hdisj_af, hfixed_spec, hactive_spec,
      _, _, htd_edge, hvars_edge, heval_match⟩ :=
    exists_count2_gadget_embedding K (by omega : 1000000 ≤ n) hodd
  let d : ℕ := n / 10000000000000
  let r : ℕ := n / 10000000000000
  let Kc : ℕ := 50000000000000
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
    have hb := two_mul_pow_le_succ_pow (m := Kc) (by omega)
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
  have hcn_le_q : (1 : ℝ) / 1000000000000000000000000000 * (n : ℝ) ≤ (q : ℝ) := by
    have hdiv : n / 500000000000000000000000000 = q := by
      dsimp only [q, r, Kc]
      rw [Nat.div_div_eq_div_mul]
    have hnat : n ≤ 1000000000000000000000000000 * q := by
      rw [← hdiv]; omega
    have hnatR : (n : ℝ) ≤ 1000000000000000000000000000 * (q : ℝ) := by exact_mod_cast hnat
    linarith
  have hs_lt_2q : s < 2 ^ q := by
    have h2r : (2 : ℝ) ^ ((1 : ℝ) / 1000000000000000000000000000 * (n : ℝ)) ≤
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
  have href_T := pc_tseitin_of_gadget ends charge activeEdges fixedOneEdges vertexOwner edgePoly
    hdeg_bounds hcard_active hdisj_af hfixed_spec hactive_spec htd_edge hvars_edge heval_match
    hd0 hdB hsize href
  have hcut := Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hconn href_T
  have hcutR : (Multigraph.minBalancedCut ends : ℝ) ≤
      (2 * max (2 * (max (d + 1) 3 + r) + 2) 6 : ℕ) := by exact_mod_cast hcut
  have hupper : (2 * max (2 * (max (d + 1) 3 + r) + 2) 6 : ℕ) ≤ 8 * d + 8 := by omega
  have hupperR : ((2 * max (2 * (max (d + 1) 3 + r) + 2) 6 : ℕ) : ℝ) ≤ 8 * (d : ℝ) + 8 := by
    exact_mod_cast hupper
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) / 10000000000000 := by
    have hnat : 10000000000000 * d ≤ n := Nat.mul_div_le n 10000000000000
    have hnatR : 10000000000000 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hmincut := hminCut
  have hnR : (10000000000000000000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end Count2PCR

end PaperLib.ProofComplexity
