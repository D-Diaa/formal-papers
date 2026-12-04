/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.Uniform.MatchingColoring
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Hypergraph Matching Equivalence and Greedy Transversal Bounds

This module relates matchings and transversals of an `r`-uniform hypergraph
`H : Combinatorics.UniformHypergraph V r` to matchings and vertex covers of its underlying
general hypergraph `H.toHypergraph`, and proves the Johnson–Lovász–Stein harmonic and logarithmic
greedy transversal bounds against the fractional transversal number `τ*(H)`, strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.UniformHypergraph.toHypergraph_isVertexCover_iff`,
  `PaperLib.UniformHypergraph.toHypergraph_vertexCoverNum`: vertex covers of `H.toHypergraph`
  coincide with transversals of `H`, and on finite vertex sets
  `H.toHypergraph.vertexCoverNum = (H.transversalNumber : ℕ∞)`.
- `PaperLib.UniformHypergraph.toHypergraph_isMatching_iff`,
  `PaperLib.UniformHypergraph.toHypergraph_matchingNum`: matchings of `H.toHypergraph` correspond
  to matchings of `H`, and on finite vertex sets
  `H.toHypergraph.matchingNum = (H.matchingNumber : ℕ∞)`.
- `PaperLib.UniformHypergraph.transversalNumber_le_harmonic_mul_fractionalTransversalNumber`:
  if every vertex of `H` (`1 ≤ r`) has degree at most `Δ`, then `τ(H) ≤ H_Δ · τ*(H)`.
- `PaperLib.UniformHypergraph.transversalNumber_le_one_add_log_mul_fractionalTransversalNumber`:
  if every vertex of `H` (`1 ≤ r`) has degree at most `Δ`, then
  `τ(H) ≤ (1 + ln Δ) · τ*(H)`.

## References

- David S. Johnson (1974), *Approximation algorithms for combinatorial problems*, Journal of
  Computer and System Sciences 9, pp. 256–278, `doi:10.1016/S0022-0000(74)80044-9`.
- László Lovász (1975), *On the ratio of optimal integral and fractional covers*, Discrete
  Mathematics 13, pp. 383–390, `doi:10.1016/0012-365X(75)90058-8`.
- Sherman K. Stein (1974), *Two combinatorial covering theorems*, Journal of Combinatorial Theory,
  Series A 16, pp. 391–397, `doi:10.1016/0097-3165(74)90062-4`.
- Zoltán Füredi (1988), *Matchings and covers in hypergraphs*, Graphs and Combinatorics 4,
  pp. 115–206, `doi:10.1007/BF01864160`.
-/

public section

open Finset
open scoped BigOperators
open Combinatorics.UniformHypergraph

namespace PaperLib.UniformHypergraph

variable {r : ℕ} {V : Type*}

/-! ### Correspondence with General-Hypergraph Vertex Covers and Matchings -/

/-- Vertex covers of `H.toHypergraph` coincide with transversals of `H`. -/
theorem toHypergraph_isVertexCover_iff (H : Combinatorics.UniformHypergraph V r) (T : Set V) :
    H.toHypergraph.IsVertexCover T ↔ H.IsTransversal T := by
  rw [Hypergraph.isVertexCover_iff, isTransversal_iff]
  constructor
  · intro h e he
    obtain ⟨v, hve, hvT⟩ := h (e : Set V) ((coe_mem_toHypergraph_edgeSet H).mpr he)
    exact ⟨v, Finset.mem_coe.mp hve, hvT⟩
  · intro h s hs
    simp only [Combinatorics.UniformHypergraph.toHypergraph_def, Set.mem_image] at hs
    rcases hs with ⟨e, he, rfl⟩
    obtain ⟨v, hve, hvT⟩ := h he
    exact ⟨v, Finset.mem_coe.mpr hve, hvT⟩

/-- On a finite vertex type, `H.toHypergraph.vertexCoverNum` equals `(H.transversalNumber : ℕ∞)`. -/
theorem toHypergraph_vertexCoverNum [Finite V]
    (H : Combinatorics.UniformHypergraph V r) (hr : 1 ≤ r) :
    H.toHypergraph.vertexCoverNum = (H.transversalNumber : ℕ∞) := by
  cases nonempty_fintype V
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hTcard⟩ := exists_isTransversal_card_eq_transversalNumber H hr
    have hvc : H.toHypergraph.IsVertexCover (T : Set V) :=
      (toHypergraph_isVertexCover_iff H (T : Set V)).mpr hT
    calc H.toHypergraph.vertexCoverNum
        ≤ ((T : Set V)).encard := hvc.vertexCoverNum_le_encard
      _ = (T.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard T
      _ = (H.transversalNumber : ℕ∞) := by rw [hTcard]
  · rw [Hypergraph.vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    have htr : H.IsTransversal ((T.toFinset : Set V)) := by
      simpa only [Set.coe_toFinset] using (toHypergraph_isVertexCover_iff H T).mp hT
    calc (H.transversalNumber : ℕ∞)
        ≤ (T.toFinset.card : ℕ∞) := Nat.cast_le.mpr htr.transversalNumber_le
      _ = ((T.toFinset : Set V)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
      _ = T.encard := by rw [Set.coe_toFinset]

/-- Matchings of `H.toHypergraph` correspond to matchings of `H` via coercion `Finset V → Set V`. -/
theorem toHypergraph_isMatching_iff (H : Combinatorics.UniformHypergraph V r)
    (M : Set (Finset V)) :
    H.toHypergraph.IsMatching ((fun e : Finset V ↦ (e : Set V)) '' M) ↔ H.IsMatching M := by
  rw [Hypergraph.isMatching_iff, isMatching_iff]
  constructor
  · rintro ⟨hsub, hdisj⟩
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · exact (coe_mem_toHypergraph_edgeSet H).mp (hsub ⟨e, he, rfl⟩)
    · have hne' : (e₁ : Set V) ≠ (e₂ : Set V) := fun h ↦ hne (Finset.coe_injective h)
      exact Finset.disjoint_coe.mp (hdisj ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ hne')
  · rintro ⟨hsub, hdisj⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (coe_mem_toHypergraph_edgeSet H).mpr (hsub he)
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      have hne' : e₁ ≠ e₂ := fun h ↦ hne (congrArg (fun e : Finset V ↦ (e : Set V)) h)
      exact Finset.disjoint_coe.mpr (hdisj he₁ he₂ hne')

/-- On a finite vertex type, `H.toHypergraph.matchingNum` equals `(H.matchingNumber : ℕ∞)`. -/
theorem toHypergraph_matchingNum [Finite V] (H : Combinatorics.UniformHypergraph V r) :
    H.toHypergraph.matchingNum = (H.matchingNumber : ℕ∞) := by
  cases nonempty_fintype V
  classical
  refine le_antisymm ?_ ?_
  · rw [Hypergraph.matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    let Mf : Finset (Finset V) :=
      Finset.univ.filter fun e : Finset V ↦ (e : Set V) ∈ M
    have hMf_isMatching : H.IsMatching (Mf : Set (Finset V)) := by
      rw [isMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · simp only [Finset.mem_coe, Mf, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact (coe_mem_toHypergraph_edgeSet H).mp (hM.1 he)
      · simp only [Finset.mem_coe, Mf, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have hne' : (e₁ : Set V) ≠ (e₂ : Set V) := fun h ↦ hne (Finset.coe_injective h)
        exact Finset.disjoint_coe.mp (hM.2 he₁ he₂ hne')
    have hM_sub : M ⊆ (fun e : Finset V ↦ (e : Set V)) '' (Mf : Set (Finset V)) := by
      intro s hs
      have hmem := hM.1 hs
      simp only [Combinatorics.UniformHypergraph.toHypergraph_def, Set.mem_image] at hmem
      rcases hmem with ⟨e, _, rfl⟩
      refine ⟨e, ?_, rfl⟩
      simp only [Finset.mem_coe, Mf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs
    calc M.encard
        ≤ ((fun e : Finset V ↦ (e : Set V)) '' (Mf : Set (Finset V))).encard :=
          Set.encard_mono hM_sub
      _ = ((Mf : Set (Finset V))).encard :=
          Set.InjOn.encard_image fun _ _ _ _ h ↦ Finset.coe_injective h
      _ = (Mf.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard Mf
      _ ≤ (H.matchingNumber : ℕ∞) := Nat.cast_le.mpr hMf_isMatching.card_le_matchingNumber
  · obtain ⟨M, hM, hMcard⟩ := exists_isMatching_card_eq_matchingNumber H
    have hM' :
        H.toHypergraph.IsMatching ((fun e : Finset V ↦ (e : Set V)) '' (M : Set (Finset V))) :=
      (toHypergraph_isMatching_iff H (M : Set (Finset V))).mpr hM
    calc (H.matchingNumber : ℕ∞)
        = (M.card : ℕ∞) := by rw [hMcard]
      _ = ((M : Set (Finset V))).encard := (Set.encard_coe_eq_coe_finsetCard M).symm
      _ = ((fun e : Finset V ↦ (e : Set V)) '' (M : Set (Finset V))).encard :=
          (Set.InjOn.encard_image fun _ _ _ _ h ↦ Finset.coe_injective h).symm
      _ ≤ H.toHypergraph.matchingNum := hM'.encard_le_matchingNum

/-! ### Harmonic and Logarithmic Greedy Transversal Bounds -/

private lemma harmonic_le_harmonic {a b : ℕ} (hab : a ≤ b) :
    harmonic a ≤ harmonic b := by
  simp only [harmonic]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ by positivity

private lemma harmonic_sub_ge_div {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ (harmonic b : ℝ) - (harmonic a : ℝ) := by
  have hdiff_rat : harmonic b - harmonic a =
      ∑ i ∈ Finset.Ico a b, ((i + 1 : ℚ))⁻¹ := by
    simp only [harmonic]
    have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono hab
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun x _ ↦ by push_cast; rfl
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdiff : (harmonic b : ℝ) - (harmonic a : ℝ) =
      ∑ i ∈ Finset.Ico a b, ((i + 1 : ℝ))⁻¹ := by
    have hcast : ((harmonic b - harmonic a : ℚ) : ℝ) =
        ((∑ i ∈ Finset.Ico a b, ((i + 1 : ℚ))⁻¹ : ℚ) : ℝ) := congrArg Rat.cast hdiff_rat
    push_cast at hcast
    exact hcast
  rw [hdiff, div_eq_mul_inv]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  calc ((b - a : ℕ) : ℝ) * (b : ℝ)⁻¹
      = ∑ _i ∈ Finset.Ico a b, (b : ℝ)⁻¹ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Ico a b, ((i + 1 : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_mem := Finset.mem_Ico.mp hi
          have hi_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
          have hi_le : (i + 1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hi_mem.2
          exact (inv_le_inv₀ hb_pos hi_pos).mpr hi_le

private lemma greedy_cover_potential_induction [Fintype V] [DecidableEq V]
    {y : V → ℝ} (hy0 : ∀ v : V, 0 ≤ y v) :
    ∀ (m : ℕ) (E : Finset (Finset V)),
      E.card = m →
      (∀ e ∈ E, e.Nonempty) →
      (∀ e ∈ E, 1 ≤ ∑ v ∈ e, y v) →
      ∃ T : Finset V,
        (∀ e ∈ E, (T ∩ e).Nonempty) ∧
        (T.card : ℝ) ≤ ∑ v : V, (harmonic ((E.filter (v ∈ ·)).card) : ℝ) * y v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro E hm hne hy1
      by_cases hE : E = ∅
      · refine ⟨∅, ?_, ?_⟩
        · simp only [hE, notMem_empty, IsEmpty.forall_iff, implies_true]
        · simp only [Finset.card_empty, CharP.cast_eq_zero]
          refine Finset.sum_nonneg fun v _ ↦ ?_
          have hh : (0 : ℝ) ≤ (harmonic ((E.filter (v ∈ ·)).card) : ℝ) := by
            simp only [harmonic]
            positivity
          exact mul_nonneg hh (hy0 v)
      · have hE_nonempty : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
        obtain ⟨e₀, he₀⟩ := hE_nonempty
        obtain ⟨u₀, hu₀⟩ := hne e₀ he₀
        have : Nonempty V := ⟨u₀⟩
        let deg : V → ℕ := fun v ↦ (E.filter (v ∈ ·)).card
        obtain ⟨vMax, _, hd_eq⟩ :=
          Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty deg
        let d : ℕ := Finset.univ.sup deg
        have hd_vMax : deg vMax = d := hd_eq.symm
        have hd_ge : ∀ v : V, deg v ≤ d := fun v ↦ Finset.le_sup (Finset.mem_univ v)
        have hd_pos : 0 < d := by
          have hu₀_pos : 0 < deg u₀ :=
            Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hu₀⟩⟩
          exact lt_of_lt_of_le hu₀_pos (hd_ge u₀)
        let E' : Finset (Finset V) := E.filter (vMax ∉ ·)
        have hcard_split : E'.card + d = E.card := by
          have h := Finset.card_filter_add_card_filter_not (fun e : Finset V ↦ vMax ∈ e) (s := E)
          dsimp only [E', deg] at hd_vMax ⊢
          omega
        have hE'_lt : E'.card < m := by omega
        obtain ⟨T', hT'_cov, hT'_bound⟩ := ih E'.card hE'_lt E' rfl
          (fun e he ↦ hne e (Finset.mem_filter.mp he).1)
          (fun e he ↦ hy1 e (Finset.mem_filter.mp he).1)
        refine ⟨insert vMax T', ?_, ?_⟩
        · intro e he
          by_cases hv : vMax ∈ e
          · exact ⟨vMax, Finset.mem_inter.mpr ⟨Finset.mem_insert_self vMax T', hv⟩⟩
          · obtain ⟨u, hu⟩ := hT'_cov e (Finset.mem_filter.mpr ⟨he, hv⟩)
            rcases Finset.mem_inter.mp hu with ⟨huT', hue⟩
            exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem huT', hue⟩⟩
        · -- Step 1: Bound per-vertex harmonic potential drop after deleting edges on `vMax`.
          let deg' : V → ℕ := fun v ↦ (E'.filter (v ∈ ·)).card
          let co : V → ℕ := fun v ↦ (E.filter fun e ↦ vMax ∈ e ∧ v ∈ e).card
          have hdeg_split : ∀ v : V, deg' v + co v = deg v := by
            intro v
            have h := Finset.card_filter_add_card_filter_not
              (fun e : Finset V ↦ vMax ∈ e) (s := E.filter (v ∈ ·))
            have h1 : E'.filter (v ∈ ·) = (E.filter (v ∈ ·)).filter (vMax ∉ ·) := by
              ext e; simp only [E', Finset.mem_filter]; tauto
            have h2 : (E.filter fun e ↦ vMax ∈ e ∧ v ∈ e) =
                (E.filter (v ∈ ·)).filter (vMax ∈ ·) := by
              ext e; simp only [Finset.mem_filter]; tauto
            dsimp only [deg', co, deg]
            rw [h1, h2]
            omega
          have hstep_v : ∀ v : V,
              ((co v : ℝ) / (d : ℝ)) * y v ≤
                ((harmonic (deg v) : ℝ) - (harmonic (deg' v) : ℝ)) * y v := by
            intro v
            refine mul_le_mul_of_nonneg_right ?_ (hy0 v)
            by_cases hco : co v = 0
            · have hEq : deg' v = deg v := by have := hdeg_split v; omega
              simp only [hco, CharP.cast_eq_zero, zero_div, hEq, sub_self, le_refl]
            · have hco_pos : 0 < co v := Nat.pos_of_ne_zero hco
              have hdeg_pos : 0 < deg v := by have := hdeg_split v; omega
              have hdeg_le_d : deg v ≤ d := hd_ge v
              have hsub_eq : deg v - deg' v = co v := by have := hdeg_split v; omega
              have hharm := harmonic_sub_ge_div (a := deg' v) (b := deg v) (by omega) hdeg_pos
              rw [hsub_eq] at hharm
              have hdeg_pos_r : (0 : ℝ) < (deg v : ℝ) := Nat.cast_pos.mpr hdeg_pos
              have hdiv_le : ((co v : ℝ) / (d : ℝ)) ≤ ((co v : ℝ) / (deg v : ℝ)) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdeg_pos_r
                  (Nat.cast_le.mpr hdeg_le_d)
              exact hdiv_le.trans hharm
          -- Step 2: Double-count weighted codegrees with `vMax` to absorb the cost `+1`.
          have hsum_co :
              ∑ v : V, ((co v : ℝ) / (d : ℝ)) * y v =
                (1 / (d : ℝ)) * ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v := by
            have hdc : ∑ v : V, (co v : ℝ) * y v =
                ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v := by
              calc ∑ v : V, (co v : ℝ) * y v
                  = ∑ v : V, ∑ e ∈ E.filter (vMax ∈ ·), if v ∈ e then y v else 0 := by
                      refine Finset.sum_congr rfl fun v _ ↦ ?_
                      have hfilt : (E.filter fun e ↦ vMax ∈ e ∧ v ∈ e) =
                          (E.filter (vMax ∈ ·)).filter (v ∈ ·) := by
                        ext e; simp only [Finset.mem_filter]; tauto
                      have hcard :
                          (((E.filter (vMax ∈ ·)).filter (v ∈ ·)).card : ℝ) =
                            ∑ e ∈ E.filter (vMax ∈ ·), if v ∈ e then (1 : ℝ) else 0 := by
                        rw [Finset.sum_boole]
                      dsimp only [co]
                      rw [hfilt, hcard, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun e _ ↦ ?_
                      split_ifs <;> ring
                _ = ∑ e ∈ E.filter (vMax ∈ ·), ∑ v : V, if v ∈ e then y v else 0 :=
                      Finset.sum_comm
                _ = ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v := by
                      refine Finset.sum_congr rfl fun e _ ↦ ?_
                      simp only [Finset.sum_ite_mem, Finset.univ_inter]
            calc ∑ v : V, ((co v : ℝ) / (d : ℝ)) * y v
                = ∑ v : V, (1 / (d : ℝ)) * ((co v : ℝ) * y v) := by
                    refine Finset.sum_congr rfl fun v _ ↦ by ring
              _ = (1 / (d : ℝ)) * ∑ v : V, (co v : ℝ) * y v := by rw [← Finset.mul_sum]
              _ = (1 / (d : ℝ)) * ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v := by rw [hdc]
          have hge_one : (1 : ℝ) ≤
              (1 / (d : ℝ)) * ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v := by
            have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
            have hsum_ge : (d : ℝ) ≤ ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v := by
              calc (d : ℝ)
                  = ∑ _e ∈ E.filter (vMax ∈ ·), (1 : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                      exact_mod_cast hd_vMax.symm
                _ ≤ ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v :=
                      Finset.sum_le_sum fun e he ↦ hy1 e (Finset.mem_filter.mp he).1
            calc (1 : ℝ) = (1 / (d : ℝ)) * (d : ℝ) := (one_div_mul_cancel hd_pos_r.ne').symm
              _ ≤ (1 / (d : ℝ)) * ∑ e ∈ E.filter (vMax ∈ ·), ∑ v ∈ e, y v :=
                    mul_le_mul_of_nonneg_left hsum_ge (by positivity)
          have hpot_step :
              (1 : ℝ) + ∑ v : V, (harmonic (deg' v) : ℝ) * y v ≤
                ∑ v : V, (harmonic (deg v) : ℝ) * y v := by
            have hdiff_sum :
                (∑ v : V, (harmonic (deg v) : ℝ) * y v) -
                  (∑ v : V, (harmonic (deg' v) : ℝ) * y v) =
                ∑ v : V, ((harmonic (deg v) : ℝ) - (harmonic (deg' v) : ℝ)) * y v := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
            have hle_diff := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hstep_v v
            rw [hsum_co] at hle_diff
            linarith
          have hcard_ins : ((insert vMax T').card : ℝ) ≤ (T'.card : ℝ) + 1 := by
            exact_mod_cast Finset.card_insert_le vMax T'
          linarith

/-- **Harmonic Greedy Transversal Bound** (Johnson 1974 / Lovász 1975 / Stein 1974):
if every vertex of an `r`-uniform hypergraph `H` (`1 ≤ r`) on a finite vertex set `V` has degree
at most `Δ`, then `τ(H) ≤ H_Δ · τ*(H)`. -/
theorem transversalNumber_le_harmonic_mul_fractionalTransversalNumber [Fintype V] [DecidableEq V]
    (H : Combinatorics.UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r)
    {Δ : ℕ} (hΔ : ∀ v : V, H.vertexDegree v ≤ Δ) :
    (H.transversalNumber : ℝ) ≤ (harmonic Δ : ℝ) * H.fractionalTransversalNumber := by
  obtain ⟨_, y, _, hy, _, hsum_y, _⟩ :=
    exists_optimal_fractionalMatching_and_fractionalTransversal H hr
  rw [Combinatorics.UniformHypergraph.isFractionalTransversal_iff] at hy
  obtain ⟨T, hT_cov, hT_bound⟩ := greedy_cover_potential_induction hy.1 H.edgeFinset.card
    H.edgeFinset rfl
    (fun e he ↦ Finset.card_pos.mp (by rw [H.edge_card ((mem_edgeFinset_iff H).mp he)]; omega))
    (fun e he ↦ hy.2 ((mem_edgeFinset_iff H).mp he))
  have hT_isTrans : H.IsTransversal (T : Set V) := by
    rw [isTransversal_iff]
    intro e he
    obtain ⟨v, hv⟩ := hT_cov e ((mem_edgeFinset_iff H).mpr he)
    rcases Finset.mem_inter.mp hv with ⟨hvT, hve⟩
    exact ⟨v, hve, Finset.mem_coe.mpr hvT⟩
  have htau_le : (H.transversalNumber : ℝ) ≤ (T.card : ℝ) :=
    Nat.cast_le.mpr hT_isTrans.transversalNumber_le
  have hpot_le :
      ∑ v : V, (harmonic ((H.edgeFinset.filter (v ∈ ·)).card) : ℝ) * y v ≤
        (harmonic Δ : ℝ) * ∑ v : V, y v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hy.1 v)
    have hdeg_le : (H.edgeFinset.filter (v ∈ ·)).card ≤ Δ := by
      rw [← Combinatorics.UniformHypergraph.vertexDegree_def]
      exact hΔ v
    have hmono : harmonic ((H.edgeFinset.filter (v ∈ ·)).card) ≤ harmonic Δ :=
      harmonic_le_harmonic hdeg_le
    exact_mod_cast hmono
  rw [hsum_y] at hpot_le
  linarith

/-- **Logarithmic Greedy Transversal Bound** (Johnson 1974 / Lovász 1975 / Stein 1974):
for every `r`-uniform hypergraph `H` (`1 ≤ r`) on a finite vertex set `V` with maximum vertex
degree at most `Δ`, `τ(H) ≤ (1 + ln Δ) · τ*(H)`. -/
theorem transversalNumber_le_one_add_log_mul_fractionalTransversalNumber
    [Fintype V] [DecidableEq V]
    (H : Combinatorics.UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r)
    {Δ : ℕ} (hΔ : ∀ v : V, H.vertexDegree v ≤ Δ) :
    (H.transversalNumber : ℝ) ≤ (1 + Real.log Δ) * H.fractionalTransversalNumber := by
  have hharm := transversalNumber_le_harmonic_mul_fractionalTransversalNumber H hr hΔ
  have hlog : (harmonic Δ : ℝ) ≤ 1 + Real.log Δ := harmonic_le_one_add_log Δ
  have htau_nonneg : 0 ≤ H.fractionalTransversalNumber := by
    have h1 := matchingNumber_le_fractionalMatchingNumber H hr
    have h2 := fractionalMatchingNumber_eq_fractionalTransversalNumber H hr
    linarith [Nat.cast_nonneg (α := ℝ) H.matchingNumber]
  exact hharm.trans (mul_le_mul_of_nonneg_right hlog htau_nonneg)

example :
    (fanoHypergraph.matchingNumber : ℝ) = 1 ∧
      fanoHypergraph.fractionalMatchingNumber = 7 / 3 ∧
      fanoHypergraph.fractionalTransversalNumber = 7 / 3 ∧
      (fanoHypergraph.transversalNumber : ℝ) = 3 ∧
      (fanoHypergraph.transversalNumber : ℝ) ≤
        (harmonic 3 : ℝ) * fanoHypergraph.fractionalTransversalNumber := by
  refine ⟨by simp only [matchingNumber_fanoHypergraph, Nat.cast_one],
    fractionalMatchingNumber_fanoHypergraph.1,
    fractionalMatchingNumber_fanoHypergraph.2,
    by simp only [transversalNumber_fanoHypergraph, Nat.cast_ofNat], ?_⟩
  exact transversalNumber_le_harmonic_mul_fractionalTransversalNumber fanoHypergraph (by omega)
    (fun v ↦ by rw [vertexDegree_fanoHypergraph v])

end PaperLib.UniformHypergraph
