module

public import PaperLib.Combinatorics.ExpanderRouting.AllPairsRouting
public import PaperLib.Combinatorics.ExpanderRouting.ResidualEscape

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hop-Bounded Partial-Matching Routing on Edge Expanders

This module proves hop-bounded partial-matching routing on general-degree finite
`β`-edge-expanders (`0 < β ≤ 1`, `2 ≤ Fintype.card V`) from standard Lean axioms:

1. **Support-preserving Raghavan--Thompson integral rounding**: refines exponential-moment
   product-measure rounding so that every selected integral path lies strictly inside the positive
   support of the unit fractional flow (`SimpleGraph.exists_paths_mem_support_edgeLoad_le`),
   preserving any path-level property such as hop-length upper bounds alongside the integral
   congestion bound `2 * B + 2 * log |V|`.
2. **Good-hub extraction via all-pairs congestion**: combines the unconditional all-pairs simple
   paths of `SimpleGraph.IsEdgeExpander.exists_allPairs_paths_edgeLoad_le` with Markov's inequality
   to isolate an exceptional set `B₀` of size `4 * #B₀ ≤ |V|` such that every pair of good hubs
   `h₁, h₂ ∉ B₀` shares strictly more than `|V| / 2` intermediate vertices within hop distance
   `24640 * G.maxDegree * log |V| / β` (`SimpleGraph.IsEdgeExpander.exists_good_hub_finset`).
3. **Hop-bounded fractional and integral partial-matching routing**: splices the short escape paths
   of `SimpleGraph.IsEdgeExpander.exists_short_escape_paths` with good-hub intermediate routing and
   loop erasure to construct a unit fractional path flow supported on simple paths of hop length at
   most `49316 * G.maxDegree * log |V| / β` with fractional edge load at most `6170 * log |V| / β`
   (`SimpleGraph.IsEdgeExpander.exists_hopBounded_partialMatching_unitFlow`), and rounds
   `⌈log |V|⌉₊` independent copies via `SimpleGraph.exists_paths_mem_support_edgeLoad_le` to obtain
   integral simple paths with hop length at most `49316 * G.maxDegree * log |V| / β` and total edge
   congestion at most `37024 * (log |V|) ^ 2 / β`
   (`SimpleGraph.IsEdgeExpander.exists_short_partialMatching_ceilLog_paths`).

## Main declarations

- **Support-preserving integral rounding**:
  `SimpleGraph.exists_paths_mem_support_edgeLoad_le`.
- **Good-hub extraction and hop-bounded partial-matching routing**:
  `SimpleGraph.IsEdgeExpander.exists_good_hub_finset`,
  `SimpleGraph.IsEdgeExpander.exists_hopBounded_partialMatching_unitFlow`,
  `SimpleGraph.IsEdgeExpander.exists_short_partialMatching_ceilLog_paths`.
-/

public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Support-Preserving Raghavan--Thompson Exponential-Moment Rounding -/

section SupportPreservingRounding

private lemma card_edgeFinset_le_sq_card' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  classical
  have hhand : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v ≤ Fintype.card V ^ 2 := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
        Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
      _ = Fintype.card V ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
  omega

private lemma exp_nat_le_one_add_two_mul' {b : ℕ} (hb : b ≤ 1) :
    Real.exp (b : ℝ) ≤ 1 + 2 * (b : ℝ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · simp
  · push_cast
    linarith [Real.exp_one_lt_three]

/-- **Support-Preserving Raghavan--Thompson Integral Rounding**: on a finite simple graph `G` with
`2 ≤ Fintype.card V`, every unit fractional simple-path flow `F` whose fractional edge load on
every `e ∈ G.edgeFinset` is at most `B` admits an integral selection of simple paths
`P : ∀ i : ι, G.Path (src i) (dst i)` lying strictly inside the positive support of `F`
(`∀ i : ι, 0 < F i (P i)`) whose integral edge load on every `e ∈ G.edgeFinset` is at most
`2 * B + 2 * Real.log (Fintype.card V : ℝ)`. -/
theorem exists_paths_mem_support_edgeLoad_le
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {src dst : ι → V} {F : ∀ i : ι, G.Path (src i) (dst i) → ℝ}
    (hF : IsUnitPathFlow F) {B : ℝ}
    (hload : ∀ e ∈ G.edgeFinset, fractionalEdgeLoad F e ≤ B) :
    ∃ P : ∀ i : ι, G.Path (src i) (dst i),
      (∀ i : ι, 0 < F i (P i)) ∧
      ∀ e ∈ G.edgeFinset,
        ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ) ≤
          2 * B + 2 * Real.log (Fintype.card V : ℝ) := by
  classical
  let μ : (∀ i : ι, G.Path (src i) (dst i)) → ℝ := fun ω ↦ ∏ i : ι, F i (ω i)
  have hμ_nn : ∀ ω : ∀ i : ι, G.Path (src i) (dst i), 0 ≤ μ ω :=
    fun ω ↦ Finset.prod_nonneg fun i _ ↦ hF.1 i (ω i)
  have hμ_sum : ∑ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω = 1 := by
    simpa only [μ, hF.2, Finset.prod_const_one] using
      (Fintype.prod_sum fun (i : ι) (P : G.Path (src i) (dst i)) ↦ F i P).symm
  have hedge_mgf : ∀ e ∈ G.edgeFinset,
      (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
        μ ω * Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ)) ≤
        Real.exp (2 * B) := fun e he ↦ by
    have hfact : (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
          μ ω * Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ)) =
        ∏ i : ι, ∑ P : G.Path (src i) (dst i),
          F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ) := by
      calc
        (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
            μ ω * Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ))
          = ∑ ω : ∀ i : ι, G.Path (src i) (dst i),
              ∏ i : ι, (F i (ω i) * Real.exp (((ω i).1.edges.count e : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun ω _ ↦ by
              rw [Nat.cast_sum, Real.exp_sum, Finset.prod_mul_distrib]
        _ = ∏ i : ι, ∑ P : G.Path (src i) (dst i),
              F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ) :=
            (Fintype.prod_sum fun (i : ι) (P : G.Path (src i) (dst i)) ↦
              F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ)).symm
    have hcoord : ∀ i : ι,
        (∑ P : G.Path (src i) (dst i), F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ)) ≤
          Real.exp (2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)) :=
      fun i ↦ by
        calc
          (∑ P : G.Path (src i) (dst i), F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ))
            ≤ ∑ P : G.Path (src i) (dst i), F i P * (1 + 2 * (P.1.edges.count e : ℝ)) :=
              Finset.sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left
                (exp_nat_le_one_add_two_mul' (P.2.isTrail.count_edges_le_one e)) (hF.1 i P)
          _ = 1 + 2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) := by
              calc
                ∑ P : G.Path (src i) (dst i), F i P * (1 + 2 * (P.1.edges.count e : ℝ))
                  = (∑ P : G.Path (src i) (dst i), F i P) +
                      2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun P _ ↦ by ring
                _ = 1 + 2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) := by
                    rw [hF.2 i]
          _ ≤ Real.exp (2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)) := by
              rw [add_comm]
              exact Real.add_one_le_exp _
    rw [hfact]
    calc
      (∏ i : ι, ∑ P : G.Path (src i) (dst i), F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ))
        ≤ ∏ i : ι,
            Real.exp (2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)) := by
          gcongr with i
          · intro j _
            exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (hF.1 j P) (Real.exp_pos _).le
          · exact hcoord i
      _ = Real.exp (2 * fractionalEdgeLoad F e) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, ← fractionalEdgeLoad_def]
      _ ≤ Real.exp (2 * B) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hload e he) zero_le_two)
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hn_pos : 0 < nR := by linarith
  let target : ℝ := Real.exp (2 * B + 2 * Real.log nR)
  have htot_mgf : (∑ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω *
      (∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ))) ≤ target := by
    have hcard_le : (#G.edgeFinset : ℝ) ≤ Real.exp (2 * Real.log nR) := by
      have hsq : (#G.edgeFinset : ℝ) ≤ nR ^ 2 := by
        dsimp only [nR]
        exact_mod_cast card_edgeFinset_le_sq_card' G
      have hexp_sq : Real.exp (2 * Real.log nR) = nR ^ 2 := by
        rw [two_mul, Real.exp_add, Real.exp_log hn_pos, sq]
      exact hsq.trans_eq hexp_sq.symm
    calc
      (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
          μ ω * (∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ)))
        = ∑ e ∈ G.edgeFinset, ∑ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω *
            Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _e ∈ G.edgeFinset, Real.exp (2 * B) := Finset.sum_le_sum hedge_mgf
      _ = (#G.edgeFinset : ℝ) * Real.exp (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (2 * Real.log nR) * Real.exp (2 * B) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = target := by
          dsimp only [target]
          rw [← Real.exp_add, add_comm]
  obtain ⟨P, hμP_pos, hP_tot⟩ : ∃ P : ∀ i : ι, G.Path (src i) (dst i),
      0 < μ P ∧
      (∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ)) ≤ target := by
    by_contra hall
    push Not at hall
    obtain ⟨ω₀, hω₀⟩ : ∃ ω : ∀ i : ι, G.Path (src i) (dst i), 0 < μ ω := by
      by_contra h0
      push Not at h0
      have hzero : ∀ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω = 0 :=
        fun ω ↦ le_antisymm (h0 ω) (hμ_nn ω)
      simp [hzero] at hμ_sum
    have hpoint : ∀ ω ∈ (Finset.univ : Finset (∀ i : ι, G.Path (src i) (dst i))),
        μ ω * target ≤
          μ ω * ∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ) :=
      fun ω _ ↦ by
        by_cases hpos : 0 < μ ω
        · exact mul_le_mul_of_nonneg_left (hall ω hpos).le hpos.le
        · have hz : μ ω = 0 := le_antisymm (not_lt.mp hpos) (hμ_nn ω)
          simp [hz]
    have hgt := Finset.sum_lt_sum hpoint
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀ hω₀) hω₀⟩
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hgt
    linarith
  have hsupp : ∀ i : ι, 0 < F i (P i) := fun i ↦ by
    by_contra hnp
    have hz : F i (P i) = 0 := le_antisymm (not_lt.mp hnp) (hF.1 i (P i))
    have hprod_z : μ P = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  refine ⟨P, hsupp, fun e he ↦ ?_⟩
  have hsingle : Real.exp ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ) ≤ target :=
    (Finset.single_le_sum
      (f := fun e' ↦ Real.exp ((∑ i : ι, (P i).1.edges.count e' : ℕ) : ℝ))
      (fun _ _ ↦ (Real.exp_pos _).le) he).trans hP_tot
  exact Real.exp_le_exp.mp hsingle

end SupportPreservingRounding

/-! ### 2. Good-Hub Extraction and Hop-Bounded Partial-Matching Routing -/

section HopBoundedMatchingRouting

private lemma sum_edges_count_eq_length_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) :
    (∑ e ∈ G.edgeFinset, (p.edges.count e : ℝ)) = (p.length : ℝ) := by
  have hmap := sum_map_edges_eq_sum_edgeFinset_count p fun _ ↦ (1 : ℝ)
  have hones : (p.edges.map fun _ ↦ (1 : ℝ)).sum = (p.length : ℝ) := by
    rw [List.map_const', List.sum_replicate, nsmul_one, Walk.length_edges]
  rw [hones] at hmap
  simpa only [one_mul] using hmap.symm

private lemma card_edgeFinset_le_half_maxDegree_mul_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * #G.edgeFinset ≤ G.maxDegree * Fintype.card V := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _v : V, G.maxDegree :=
      Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = G.maxDegree * Fintype.card V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Good-Hub Extraction Lemma**: on any finite `β`-edge-expander `G` (`0 < β`) with
`2 ≤ Fintype.card V`, there exist all-pairs simple paths `P₀ : ∀ u v : V, G.Path u v` with integral
edge load at most `770 * |V| * log |V| / β` on every `e ∈ G.edgeFinset` and a bad subset
`B₀ : Finset V` with `4 * #B₀ ≤ Fintype.card V` such that for every pair of good hubs
`h₁ ∉ B₀` and `h₂ ∉ B₀`, strictly more than `|V| / 2` vertices `z : V` satisfy both
`((P₀ h₁ z).1.length : ℝ) ≤ 24640 * G.maxDegree * log |V| / β` and
`((P₀ h₂ z).1.length : ℝ) ≤ 24640 * G.maxDegree * log |V| / β`. -/
theorem IsEdgeExpander.exists_good_hub_finset
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) :
    ∃ (P₀ : ∀ u v : V, G.Path u v) (B₀ : Finset V),
      4 * #B₀ ≤ Fintype.card V ∧
      (∀ e ∈ G.edgeFinset,
        ((∑ u : V, ∑ v : V, (P₀ u v).1.edges.count e : ℕ) : ℝ) ≤
          770 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / β) ∧
      ∀ ⦃h₁ h₂ : V⦄, h₁ ∉ B₀ → h₂ ∉ B₀ →
        Fintype.card V <
          2 * #(univ.filter fun z : V ↦
            ((P₀ h₁ z).1.length : ℝ) ≤
              24640 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β ∧
            ((P₀ h₂ z).1.length : ℝ) ≤
              24640 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β) := by
  classical
  obtain ⟨P₀, -, hload₀⟩ := hexp.exists_allPairs_paths_edgeLoad_le hβ hn
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hn_pos : 0 < nR := by linarith
  have hlog_pos : 0 < Real.log nR := Real.log_pos (by linarith)
  have hΔ_ge : β ≤ (G.maxDegree : ℝ) := hexp.le_maxDegree hn
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := hβ.trans_le hΔ_ge
  let K₀ : ℝ := 385 * (G.maxDegree : ℝ) * Real.log nR / β
  have hK₀_pos : 0 < K₀ := by positivity
  let L₀ : ℝ := 64 * K₀
  have hL₀_eq : L₀ = 24640 * (G.maxDegree : ℝ) * Real.log nR / β := by dsimp only [L₀, K₀]; ring
  have htot_len : (∑ u : V, ∑ v : V, ((P₀ u v).1.length : ℝ)) ≤ K₀ * nR ^ 2 := by
    have hswap : (∑ u : V, ∑ v : V, ((P₀ u v).1.length : ℝ)) =
        ∑ e ∈ G.edgeFinset, ((∑ u : V, ∑ v : V, (P₀ u v).1.edges.count e : ℕ) : ℝ) := by
      simp_rw [← sum_edges_count_eq_length_real]
      calc
        (∑ u : V, ∑ v : V, ∑ e ∈ G.edgeFinset, ((P₀ u v).1.edges.count e : ℝ))
          = ∑ u : V, ∑ e ∈ G.edgeFinset, ∑ v : V, ((P₀ u v).1.edges.count e : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ e ∈ G.edgeFinset, ∑ u : V, ∑ v : V, ((P₀ u v).1.edges.count e : ℝ) := Finset.sum_comm
        _ = ∑ e ∈ G.edgeFinset, ((∑ u : V, ∑ v : V, (P₀ u v).1.edges.count e : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [Nat.cast_sum]
              exact (Finset.sum_congr rfl fun u _ ↦ Nat.cast_sum _ _).symm
    have hedges_real : 2 * (#G.edgeFinset : ℝ) ≤ (G.maxDegree : ℝ) * nR := by
      dsimp only [nR]
      exact_mod_cast card_edgeFinset_le_half_maxDegree_mul_card G
    rw [hswap]
    calc
      ∑ e ∈ G.edgeFinset, ((∑ u : V, ∑ v : V, (P₀ u v).1.edges.count e : ℕ) : ℝ)
        ≤ ∑ _e ∈ G.edgeFinset, (770 * nR * Real.log nR / β) := Finset.sum_le_sum hload₀
      _ = (#G.edgeFinset : ℝ) * (770 * nR * Real.log nR / β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((G.maxDegree : ℝ) * nR / 2) * (770 * nR * Real.log nR / β) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = K₀ * nR ^ 2 := by dsimp only [K₀]; ring
  let B₀ : Finset V := univ.filter fun h : V ↦ 16 * K₀ * nR < ∑ z : V, ((P₀ h z).1.length : ℝ)
  have hB₀_card : 4 * #B₀ ≤ Fintype.card V := by
    by_cases hne : B₀.Nonempty
    · have hgt : (#B₀ : ℝ) * (16 * K₀ * nR) < ∑ h ∈ B₀, ∑ z : V, ((P₀ h z).1.length : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty hne fun h hh ↦ (Finset.mem_filter.mp hh).2
      have hsub : (∑ h ∈ B₀, ∑ z : V, ((P₀ h z).1.length : ℝ)) ≤
          ∑ h : V, ∑ z : V, ((P₀ h z).1.length : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B₀) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have h16 : 16 * (#B₀ : ℝ) < nR := by
        have hcomb : (#B₀ : ℝ) * (16 * K₀ * nR) < K₀ * nR ^ 2 :=
          hgt.trans_le (hsub.trans htot_len)
        have hpos_fac : 0 < K₀ * nR := mul_pos hK₀_pos hn_pos
        nlinarith
      have h16_nat : 16 * #B₀ < Fintype.card V := by
        dsimp only [nR] at h16
        exact_mod_cast h16
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hbad_targets : ∀ h : V, h ∉ B₀ →
      4 * #(univ.filter fun z : V ↦ L₀ < ((P₀ h z).1.length : ℝ)) < Fintype.card V := by
    intro h hh
    have hsum_le : (∑ z : V, ((P₀ h z).1.length : ℝ)) ≤ 16 * K₀ * nR := by
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh
      exact hh
    let C_bad := univ.filter fun z : V ↦ L₀ < ((P₀ h z).1.length : ℝ)
    by_cases hC_ne : C_bad.Nonempty
    · have hgt : (#C_bad : ℝ) * L₀ < ∑ z ∈ C_bad, ((P₀ h z).1.length : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty hC_ne fun z hz ↦ (Finset.mem_filter.mp hz).2
      have hsub : (∑ z ∈ C_bad, ((P₀ h z).1.length : ℝ)) ≤ ∑ z : V, ((P₀ h z).1.length : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C_bad) fun _ _ _ ↦
          Nat.cast_nonneg _
      have h4_real : 4 * (#C_bad : ℝ) < nR := by
        have hcomb : (#C_bad : ℝ) * (64 * K₀) < 16 * K₀ * nR :=
          hgt.trans_le (hsub.trans hsum_le)
        nlinarith
      dsimp only [nR] at h4_real
      exact_mod_cast h4_real
    · change 4 * #C_bad < Fintype.card V
      rw [Finset.not_nonempty_iff_eq_empty.mp hC_ne, Finset.card_empty]
      omega
  refine ⟨P₀, B₀, hB₀_card, hload₀, fun h₁ h₂ hh₁ hh₂ ↦ ?_⟩
  rw [← hL₀_eq]
  let G₁ := univ.filter fun z : V ↦ ((P₀ h₁ z).1.length : ℝ) ≤ L₀
  let G₂ := univ.filter fun z : V ↦ ((P₀ h₂ z).1.length : ℝ) ≤ L₀
  have hinter_eq : (univ.filter fun z : V ↦
      ((P₀ h₁ z).1.length : ℝ) ≤ L₀ ∧ ((P₀ h₂ z).1.length : ℝ) ≤ L₀) = G₁ ∩ G₂ := by
    ext z
    simp [G₁, G₂]
  rw [hinter_eq]
  have hc₁ : G₁ᶜ = univ.filter fun z : V ↦ L₀ < ((P₀ h₁ z).1.length : ℝ) := by
    ext z
    simp [G₁]
  have hc₂ : G₂ᶜ = univ.filter fun z : V ↦ L₀ < ((P₀ h₂ z).1.length : ℝ) := by
    ext z
    simp [G₂]
  have hlt₁ : 4 * #(G₁ᶜ) < Fintype.card V := hc₁ ▸ hbad_targets h₁ hh₁
  have hlt₂ : 4 * #(G₂ᶜ) < Fintype.card V := hc₂ ▸ hbad_targets h₂ hh₂
  have hcompl_inter : #(G₁ ∩ G₂) + #((G₁ ∩ G₂)ᶜ) = Fintype.card V :=
    Finset.card_add_card_compl (G₁ ∩ G₂)
  have hcompl_le : #((G₁ ∩ G₂)ᶜ) ≤ #(G₁ᶜ) + #(G₂ᶜ) := by
    rw [Finset.compl_inter]
    exact Finset.card_union_le _ _
  omega

private lemma count_edges_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    p.bypass.edges.count e ≤ p.edges.count e := by
  have hle1 : p.bypass.edges.count e ≤ 1 := p.bypass_isPath.isTrail.count_edges_le_one e
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · omega
  · rw [h1]
    exact List.count_pos_iff.mpr (p.edges_bypass_subset_edges (List.count_pos_iff.mp (by omega)))

private lemma add_div_split_three {c A B₁ B₂ : ℝ} (hc : c ≠ 0) :
    (c * A + B₁ + B₂) / c = A + (1 / c) * B₁ + (1 / c) * B₂ := by
  field_simp [hc]

private lemma mul_cancel_hub_load {nR L β : ℝ} (hn : nR ≠ 0) :
    (2 / nR) * (2 * (770 * nR * L / β)) = 3080 * L / β := by
  field_simp [hn]
  ring

private lemma sum_card_filter_mul_real {α β' : Type*} [Fintype β'] [DecidableEq β']
    (s : Finset α) (g : α → β') (w : β' → ℝ) :
    (∑ y : β', (#(s.filter fun x ↦ g x = y) : ℝ) * w y) = ∑ x ∈ s, w (g x) := by
  calc
    (∑ y : β', (#(s.filter fun x ↦ g x = y) : ℝ) * w y)
      = ∑ y : β', ∑ x ∈ s, if g x = y then w y else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = ∑ x ∈ s, ∑ y : β', if g x = y then w y else 0 := Finset.sum_comm
    _ = ∑ x ∈ s, w (g x) := Finset.sum_congr rfl fun x _ ↦ by simp

/-- **Hop-Bounded Fractional Partial-Matching Flow**: on any finite `β`-edge-expander `G`
(`0 < β ≤ 1`) with `2 ≤ Fintype.card V`, every partial matching `M` on `V` admits a unit fractional
simple-path flow `F : ∀ p : M, G.Path p.1.1 p.1.2 → ℝ` such that every path `P` in the positive
support of `F` (`0 < F p P`) has hop length at most
`49316 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β` and every edge `e ∈ G.edgeFinset`
has fractional edge load at most `6170 * Real.log (Fintype.card V : ℝ) / β`. -/
theorem IsEdgeExpander.exists_hopBounded_partialMatching_unitFlow
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hn : 2 ≤ Fintype.card V) {M : Finset (V × V)} (hM : IsPartialMatching M) :
    ∃ F : ∀ p : M, G.Path p.1.1 p.1.2 → ℝ,
      IsUnitPathFlow F ∧
      (∀ (p : M) (P : G.Path p.1.1 p.1.2), 0 < F p P →
        ((P.1.length : ℝ) ≤
          49316 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β)) ∧
      ∀ e ∈ G.edgeFinset,
        fractionalEdgeLoad F e ≤ 6170 * Real.log (Fintype.card V : ℝ) / β := by
  classical
  obtain ⟨P₀, B₀, hB₀, hload₀, hgood⟩ := hexp.exists_good_hub_finset hβ hn
  obtain ⟨hub, E, hhub_inj, hhub_notB, hE_len, hE_load⟩ :=
    hexp.exists_short_escape_paths hβ hn hB₀
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hn_pos : 0 < nR := by linarith
  have hlog_half : (1 : ℝ) / 2 ≤ Real.log nR :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hn2)
  have hlog_pos : 0 < Real.log nR := by linarith
  have hΔ_ge : β ≤ (G.maxDegree : ℝ) := hexp.le_maxDegree hn
  have hΔ_ge_one : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by
    have hpos_nat : 0 < G.maxDegree := by
      by_contra h0
      have hz : G.maxDegree = 0 := Nat.eq_zero_of_not_pos h0
      simp [hz] at hΔ_ge
      linarith
    exact_mod_cast hpos_nat
  let L₀ : ℝ := 24640 * (G.maxDegree : ℝ) * Real.log nR / β
  let R : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log nR / β⌉₊
  have hR_le : (R : ℝ) ≤ 18 * (G.maxDegree : ℝ) * Real.log nR / β := by
    have hlt : (R : ℝ) < 16 * (G.maxDegree : ℝ) * Real.log nR / β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hone_le : 1 ≤ 2 * (G.maxDegree : ℝ) * Real.log nR / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    have h18 : 16 * (G.maxDegree : ℝ) * Real.log nR / β +
        2 * (G.maxDegree : ℝ) * Real.log nR / β =
        18 * (G.maxDegree : ℝ) * Real.log nR / β := by ring
    exact hlt.le.trans ((add_le_add le_rfl hone_le).trans_eq h18)
  let rep : V → V := fun x ↦ if hx : x ∈ B₀ then hub ⟨x, hx⟩ else x
  let escWalk : ∀ x : V, G.Walk x (rep x) := fun x ↦
    if hx : x ∈ B₀ then
      (E ⟨x, hx⟩).1.copy rfl (by simp [rep, hx])
    else
      Walk.nil.copy rfl (by simp [rep, hx])
  have hrep_notB : ∀ x : V, rep x ∉ B₀ := fun x ↦ by
    dsimp only [rep]
    split_ifs with hx
    · exact hhub_notB ⟨x, hx⟩
    · exact hx
  have hesc_len : ∀ x : V, ((escWalk x).length : ℝ) ≤
      18 * (G.maxDegree : ℝ) * Real.log nR / β := fun x ↦ by
    dsimp only [escWalk]
    split_ifs with hx
    · rw [Walk.length_copy]
      exact (Nat.cast_le.mpr (hE_len ⟨x, hx⟩)).trans hR_le
    · rw [Walk.length_copy, Walk.length_nil, Nat.cast_zero]
      positivity
  have hrep_preimage : ∀ h : V, #(univ.filter fun x : V ↦ rep x = h) ≤ 2 := fun h ↦ by
    let F_in := B₀.filter fun x ↦ rep x = h
    let F_out := (univ \ B₀).filter fun x ↦ rep x = h
    have hunion : (univ.filter fun x : V ↦ rep x = h) ⊆ F_in ∪ F_out := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      by_cases hxB : x ∈ B₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB, hx.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxB⟩, hx.2⟩)
    have hcard_in : #F_in ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
      obtain ⟨hx₁B, h₁⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hx₂B, h₂⟩ := Finset.mem_filter.mp hx₂
      simp only [rep, hx₁B, ↓reduceDIte] at h₁
      simp only [rep, hx₂B, ↓reduceDIte] at h₂
      exact congrArg Subtype.val (hhub_inj (h₁.trans h₂.symm))
    have hcard_out : #F_out ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
      obtain ⟨hx₁S, h₁⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hx₂S, h₂⟩ := Finset.mem_filter.mp hx₂
      have hx₁nB := (Finset.mem_sdiff.mp hx₁S).2
      have hx₂nB := (Finset.mem_sdiff.mp hx₂S).2
      simp only [rep, hx₁nB, ↓reduceDIte] at h₁
      simp only [rep, hx₂nB, ↓reduceDIte] at h₂
      exact h₁.trans h₂.symm
    exact (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans (by omega))
  let I_set : M → Finset V := fun p ↦
    univ.filter fun z : V ↦
      ((P₀ (rep p.1.1) z).1.length : ℝ) ≤ L₀ ∧ ((P₀ (rep p.1.2) z).1.length : ℝ) ≤ L₀
  have hI_gt : ∀ p : M, Fintype.card V < 2 * #(I_set p) :=
    fun p ↦ hgood (hrep_notB p.1.1) (hrep_notB p.1.2)
  let rawWalk : ∀ p : M, V → G.Walk p.1.1 p.1.2 := fun p z ↦
    (escWalk p.1.1).append ((P₀ (rep p.1.1) z).1.append
      (((P₀ (rep p.1.2) z).1.reverse).append (escWalk p.1.2).reverse))
  let Q_path : ∀ p : M, V → G.Path p.1.1 p.1.2 := fun p z ↦
    ⟨(rawWalk p z).bypass, (rawWalk p z).bypass_isPath⟩
  have hQ_len : ∀ (p : M) {z : V}, z ∈ I_set p →
      ((Q_path p z).1.length : ℝ) ≤ 49316 * (G.maxDegree : ℝ) * Real.log nR / β :=
    fun p {z} hz ↦ by
      obtain ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hz).2
      have hby : (Q_path p z).1.length ≤ (rawWalk p z).length := Walk.length_bypass_le_length _
      have hraw : (rawWalk p z).length =
          (escWalk p.1.1).length + (P₀ (rep p.1.1) z).1.length +
            (P₀ (rep p.1.2) z).1.length + (escWalk p.1.2).length := by
        dsimp only [rawWalk]
        simp only [Walk.length_append, Walk.length_reverse]
        omega
      have hby_real : ((Q_path p z).1.length : ℝ) ≤ ((rawWalk p z).length : ℝ) := by
        exact_mod_cast hby
      rw [hraw] at hby_real
      push_cast at hby_real
      have he1 := hesc_len p.1.1
      have he2 := hesc_len p.1.2
      dsimp only [L₀] at hz1 hz2
      have hsum4 : 18 * (G.maxDegree : ℝ) * Real.log nR / β +
          24640 * (G.maxDegree : ℝ) * Real.log nR / β +
          24640 * (G.maxDegree : ℝ) * Real.log nR / β +
          18 * (G.maxDegree : ℝ) * Real.log nR / β =
          49316 * (G.maxDegree : ℝ) * Real.log nR / β := by ring
      exact hby_real.trans
        ((add_le_add (add_le_add (add_le_add he1 hz1) hz2) he2).trans_eq hsum4)
  have hQ_edges : ∀ (p : M) (z : V) (e : Sym2 V),
      (Q_path p z).1.edges.count e ≤
        (escWalk p.1.1).edges.count e + (escWalk p.1.2).edges.count e +
          (P₀ (rep p.1.1) z).1.edges.count e + (P₀ (rep p.1.2) z).1.edges.count e :=
    fun p z e ↦ by
      refine (count_edges_bypass_le (rawWalk p z) e).trans ?_
      dsimp only [rawWalk]
      simp only [Walk.edges_append, Walk.edges_reverse, List.count_append, List.count_reverse]
      omega
  let F : ∀ p : M, G.Path p.1.1 p.1.2 → ℝ := fun p P ↦
    (#((I_set p).filter fun z ↦ Q_path p z = P) : ℝ) / (#(I_set p) : ℝ)
  have hI_pos : ∀ p : M, 0 < (#(I_set p) : ℝ) := fun p ↦ by
    have hpos : 0 < #(I_set p) := by have := hI_gt p; omega
    exact_mod_cast hpos
  have hF_unit : IsUnitPathFlow F := by
    refine ⟨fun p P ↦ div_nonneg (Nat.cast_nonneg _) (hI_pos p).le, fun p ↦ ?_⟩
    dsimp only [F]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have h1 := sum_card_filter_mul_real (I_set p) (Q_path p) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_one] at h1
    rw [h1, div_self (hI_pos p).ne']
  have hF_supp : ∀ (p : M) (P : G.Path p.1.1 p.1.2), 0 < F p P →
      ((P.1.length : ℝ) ≤ 49316 * (G.maxDegree : ℝ) * Real.log nR / β) := fun p P hpos ↦ by
    dsimp only [F] at hpos
    have hnum_pos : 0 < (#((I_set p).filter fun z ↦ Q_path p z = P) : ℝ) :=
      (div_pos_iff_of_pos_right (hI_pos p)).mp hpos
    have hcard_pos : 0 < #((I_set p).filter fun z ↦ Q_path p z = P) := by exact_mod_cast hnum_pos
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨hzI, rfl⟩ := Finset.mem_filter.mp hz
    exact hQ_len p hzI
  refine ⟨F, hF_unit, hF_supp, fun e he ↦ ?_⟩
  have hp_bound : ∀ p : M,
      (∑ P : G.Path p.1.1 p.1.2, F p P * (P.1.edges.count e : ℝ)) ≤
        ((escWalk p.1.1).edges.count e : ℝ) + ((escWalk p.1.2).edges.count e : ℝ) +
          (2 / nR) * (∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) +
          (2 / nR) * (∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)) := fun p ↦ by
    have hrew : (∑ P : G.Path p.1.1 p.1.2, F p P * (P.1.edges.count e : ℝ)) =
        (∑ z ∈ I_set p, ((Q_path p z).1.edges.count e : ℝ)) / (#(I_set p) : ℝ) := by
      dsimp only [F]
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [sum_card_filter_mul_real (I_set p) (Q_path p) (fun P ↦ (P.1.edges.count e : ℝ))]
    rw [hrew]
    have hsum_I : (∑ z ∈ I_set p, ((Q_path p z).1.edges.count e : ℝ)) ≤
        (#(I_set p) : ℝ) * (((escWalk p.1.1).edges.count e : ℝ) +
          ((escWalk p.1.2).edges.count e : ℝ)) +
        (∑ z ∈ I_set p, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) +
        (∑ z ∈ I_set p, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)) := by
      calc
        (∑ z ∈ I_set p, ((Q_path p z).1.edges.count e : ℝ))
          ≤ ∑ z ∈ I_set p, (((escWalk p.1.1).edges.count e : ℝ) +
              ((escWalk p.1.2).edges.count e : ℝ) +
              ((P₀ (rep p.1.1) z).1.edges.count e : ℝ) +
              ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)) :=
            Finset.sum_le_sum fun z _ ↦ by exact_mod_cast hQ_edges p z e
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
    have hinv_le : 1 / (#(I_set p) : ℝ) ≤ 2 / nR := by
      rw [div_le_div_iff₀ (hI_pos p) hn_pos]
      have hgt_real : nR < 2 * (#(I_set p) : ℝ) := by dsimp only [nR]; exact_mod_cast hI_gt p
      linarith
    have hsub1 : (∑ z ∈ I_set p, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) ≤
        ∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have hsub2 : (∑ z ∈ I_set p, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)) ≤
        ∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have hdiv_step : (∑ z ∈ I_set p, ((Q_path p z).1.edges.count e : ℝ)) / (#(I_set p) : ℝ) ≤
        ((escWalk p.1.1).edges.count e : ℝ) + ((escWalk p.1.2).edges.count e : ℝ) +
          (1 / (#(I_set p) : ℝ)) * (∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) +
          (1 / (#(I_set p) : ℝ)) * (∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)) := by
      have h1 := (div_le_div_of_nonneg_right hsum_I (hI_pos p).le).trans_eq
        (add_div_split_three (hI_pos p).ne')
      have hm1 := mul_le_mul_of_nonneg_left hsub1 (one_div_pos.mpr (hI_pos p)).le
      have hm2 := mul_le_mul_of_nonneg_left hsub2 (one_div_pos.mpr (hI_pos p)).le
      exact h1.trans (add_le_add (add_le_add le_rfl hm1) hm2)
    let S₁ : ℝ := ∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)
    let S₂ : ℝ := ∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hr1 : (1 / (#(I_set p) : ℝ)) * S₁ ≤ (2 / nR) * S₁ :=
      mul_le_mul_of_nonneg_right hinv_le hS₁_nn
    have hr2 : (1 / (#(I_set p) : ℝ)) * S₂ ≤ (2 / nR) * S₂ :=
      mul_le_mul_of_nonneg_right hinv_le hS₂_nn
    exact hdiv_step.trans (add_le_add (add_le_add le_rfl hr1) hr2)
  have hsum_M_le : ∀ g : V → ℝ, (∀ v : V, 0 ≤ g v) →
      (∑ p : M, (g p.1.1 + g p.1.2)) ≤ ∑ v : V, g v := fun g hg ↦ by
    rw [Finset.sum_add_distrib, ← sum_card_filter_mul_real univ (fun p : M ↦ p.1.1) g,
      ← sum_card_filter_mul_real univ (fun p : M ↦ p.1.2) g, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hc1 : #(univ.filter fun p : M ↦ p.1.1 = v) = #(M.filter fun p ↦ p.1 = v) :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hc2 : #(univ.filter fun p : M ↦ p.1.2 = v) = #(M.filter fun p ↦ p.2 = v) :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hle1 : (#(univ.filter fun p : M ↦ p.1.1 = v) : ℝ) +
        (#(univ.filter fun p : M ↦ p.1.2 = v) : ℝ) ≤ 1 := by
      exact_mod_cast (hc1 ▸ hc2 ▸ (isPartialMatching_iff M).mp hM v)
    calc
      (#(univ.filter fun p : M ↦ p.1.1 = v) : ℝ) * g v +
          (#(univ.filter fun p : M ↦ p.1.2 = v) : ℝ) * g v
        = ((#(univ.filter fun p : M ↦ p.1.1 = v) : ℝ) +
            (#(univ.filter fun p : M ↦ p.1.2 = v) : ℝ)) * g v := by ring
      _ ≤ 1 * g v := mul_le_mul_of_nonneg_right hle1 (hg v)
      _ = g v := one_mul _
  have hesc_tot : (∑ p : M, (((escWalk p.1.1).edges.count e : ℝ) +
      ((escWalk p.1.2).edges.count e : ℝ))) ≤ 10 * Real.log nR / β := by
    have hstep1 := hsum_M_le (fun v ↦ ((escWalk v).edges.count e : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)
    have hstep2 : (∑ v : V, ((escWalk v).edges.count e : ℝ)) =
        ∑ b : B₀, ((E b).1.edges.count e : ℝ) := by
      rw [← Finset.sum_add_sum_compl B₀ (fun v ↦ ((escWalk v).edges.count e : ℝ))]
      have hout_z : ∑ v ∈ B₀ᶜ, ((escWalk v).edges.count e : ℝ) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hvnB : v ∉ B₀ := Finset.mem_compl.mp hv
          simp [escWalk, hvnB]
      rw [hout_z, add_zero]
      refine Finset.sum_bij (fun v hv ↦ (⟨v, hv⟩ : B₀)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun b _ ↦ ⟨b.1, b.2, Subtype.ext rfl⟩)
        (fun v hv ↦ ?_)
      simp [escWalk, hv]
    have hceil_le : (⌈4 / β⌉₊ : ℝ) ≤ 10 * Real.log nR / β := by
      have hlt : (⌈4 / β⌉₊ : ℝ) < 4 / β + 1 := Nat.ceil_lt_add_one (by positivity)
      have hone : (1 : ℝ) ≤ 1 / β := (one_le_div hβ).mpr hβ1
      have h41 : 4 / β + 1 / β = 5 / β := by ring
      have hfive : 5 / β ≤ 10 * Real.log nR / β := by
        rw [div_le_div_iff_of_pos_right hβ]
        linarith
      linarith
    have hE_real : (∑ b : B₀, ((E b).1.edges.count e : ℝ)) ≤ (⌈4 / β⌉₊ : ℝ) := by
      exact_mod_cast hE_load e
    exact hstep1.trans (hstep2.trans_le (hE_real.trans hceil_le))
  have hmid_tot : (∑ p : M, ((2 / nR) * (∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) +
      (2 / nR) * (∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)))) ≤
      6160 * Real.log nR / β := by
    let g_hub : V → ℝ := fun h ↦ ∑ z : V, ((P₀ h z).1.edges.count e : ℝ)
    have hg_nn : ∀ h : V, 0 ≤ g_hub h := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hstep1 : (∑ p : M, ((2 / nR) * g_hub (rep p.1.1) + (2 / nR) * g_hub (rep p.1.2))) ≤
        (2 / nR) * ∑ v : V, g_hub (rep v) := by
      have h := hsum_M_le (fun v ↦ (2 / nR) * g_hub (rep v))
        (fun v ↦ mul_nonneg (by positivity) (hg_nn (rep v)))
      rwa [← Finset.mul_sum] at h
    have hstep2 : (∑ v : V, g_hub (rep v)) ≤ 2 * ∑ h : V, g_hub h := by
      rw [← sum_card_filter_mul_real univ rep g_hub, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hcard2 : (#(univ.filter fun x : V ↦ rep x = h) : ℝ) ≤ 2 := by
        exact_mod_cast hrep_preimage h
      exact mul_le_mul_of_nonneg_right hcard2 (hg_nn h)
    have hstep3 : (∑ h : V, g_hub h) ≤ 770 * nR * Real.log nR / β := by
      dsimp only [g_hub, nR]
      exact_mod_cast hload₀ e he
    calc
      (∑ p : M, ((2 / nR) * g_hub (rep p.1.1) + (2 / nR) * g_hub (rep p.1.2)))
        ≤ (2 / nR) * (2 * (770 * nR * Real.log nR / β)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 zero_le_two)) (by positivity))
      _ ≤ 6160 * Real.log nR / β := by
          rw [mul_cancel_hub_load hn_pos.ne', div_le_div_iff_of_pos_right hβ]
          linarith
  rw [fractionalEdgeLoad_def]
  calc
    (∑ p : M, ∑ P : G.Path p.1.1 p.1.2, F p P * (P.1.edges.count e : ℝ))
      ≤ ∑ p : M, ((((escWalk p.1.1).edges.count e : ℝ) +
          ((escWalk p.1.2).edges.count e : ℝ)) +
          ((2 / nR) * (∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) +
          (2 / nR) * (∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)))) :=
        Finset.sum_le_sum fun p _ ↦ (hp_bound p).trans_eq (add_assoc _ _ _)
    _ = (∑ p : M, (((escWalk p.1.1).edges.count e : ℝ) +
          ((escWalk p.1.2).edges.count e : ℝ))) +
        (∑ p : M, ((2 / nR) * (∑ z : V, ((P₀ (rep p.1.1) z).1.edges.count e : ℝ)) +
          (2 / nR) * (∑ z : V, ((P₀ (rep p.1.2) z).1.edges.count e : ℝ)))) :=
        Finset.sum_add_distrib
    _ ≤ 10 * Real.log nR / β + 6160 * Real.log nR / β := add_le_add hesc_tot hmid_tot
    _ = 6170 * Real.log nR / β := by ring

/-- **Hop-Bounded Integral `⌈log |V|⌉₊`-Path Partial-Matching Routing**: on any finite
`β`-edge-expander `G` (`0 < β ≤ 1`) with `2 ≤ Fintype.card V`, every partial matching `M` on `V`
admits `⌈Real.log |V|⌉₊` simple paths per pair `p : M` with hop length at most
`49316 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β` and total integral edge congestion
at most `37024 * (Real.log (Fintype.card V : ℝ)) ^ 2 / β` on every `e ∈ G.edgeFinset`. -/
theorem IsEdgeExpander.exists_short_partialMatching_ceilLog_paths
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hn : 2 ≤ Fintype.card V) {M : Finset (V × V)} (hM : IsPartialMatching M) :
    ∃ P : (p : M) → Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊ → G.Path p.1.1 p.1.2,
      (∀ p k, ((P p k).1.length : ℝ) ≤
        49316 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β) ∧
      ∀ e ∈ G.edgeFinset,
        ((∑ p : M, ∑ k : Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊,
          (P p k).1.edges.count e : ℕ) : ℝ) ≤
          37024 * (Real.log (Fintype.card V : ℝ)) ^ 2 / β := by
  classical
  obtain ⟨F₀, hF₀_unit, hF₀_supp, hF₀_load⟩ :=
    hexp.exists_hopBounded_partialMatching_unitFlow hβ hβ1 hn hM
  let nR : ℝ := (Fintype.card V : ℝ)
  let L : ℝ := Real.log nR
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hL_half : (1 : ℝ) / 2 ≤ L :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hn2)
  have hL_pos : 0 < L := by linarith
  have hk_le : (⌈L⌉₊ : ℝ) ≤ 3 * L := by
    have hlt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    linarith
  let ι := M × Fin ⌈L⌉₊
  let F_rep : ∀ q : ι, G.Path q.1.1.1 q.1.1.2 → ℝ := fun q P ↦ F₀ q.1 P
  have hF_rep_unit : IsUnitPathFlow F_rep :=
    ⟨fun q P ↦ hF₀_unit.1 q.1 P, fun q ↦ hF₀_unit.2 q.1⟩
  let B : ℝ := 18510 * L ^ 2 / β
  have hF_rep_load : ∀ e ∈ G.edgeFinset, fractionalEdgeLoad F_rep e ≤ B := fun e he ↦ by
    rw [fractionalEdgeLoad_def]
    have hprod : (∑ q : ι, ∑ P : G.Path q.1.1.1 q.1.1.2, F_rep q P * (P.1.edges.count e : ℝ)) =
        (⌈L⌉₊ : ℝ) * fractionalEdgeLoad F₀ e := by
      rw [Fintype.sum_prod_type]
      change (∑ p : M, ∑ _k : Fin ⌈L⌉₊, ∑ P : G.Path p.1.1 p.1.2,
          F₀ p P * (P.1.edges.count e : ℝ)) = (⌈L⌉₊ : ℝ) * fractionalEdgeLoad F₀ e
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← fractionalEdgeLoad_def]
    rw [hprod]
    calc
      (⌈L⌉₊ : ℝ) * fractionalEdgeLoad F₀ e
        ≤ (3 * L) * (6170 * L / β) :=
          mul_le_mul hk_le (hF₀_load e he) (fractionalEdgeLoad_nonneg hF₀_unit.1 e) (by positivity)
      _ = B := by dsimp only [B]; ring
  obtain ⟨P₀, hP₀_supp, hP₀_load⟩ :=
    exists_paths_mem_support_edgeLoad_le G hn hF_rep_unit hF_rep_load
  refine ⟨fun p k ↦ P₀ (p, k), fun p k ↦ hF₀_supp p (P₀ (p, k)) (hP₀_supp (p, k)), fun e he ↦ ?_⟩
  have hsum_eq : (∑ p : M, ∑ k : Fin ⌈L⌉₊, (P₀ (p, k)).1.edges.count e) =
      ∑ q : ι, (P₀ q).1.edges.count e :=
    (Fintype.sum_prod_type fun q : ι ↦ (P₀ q).1.edges.count e).symm
  rw [hsum_eq]
  have h2L : 2 * L ≤ 4 * L ^ 2 / β := by
    rw [le_div_iff₀ hβ]
    have h1 : 2 * L ≤ 4 * L ^ 2 := by nlinarith
    have h2 : 2 * L * β ≤ 2 * L * 1 := mul_le_mul_of_nonneg_left hβ1 (by positivity)
    linarith
  calc
    ((∑ q : ι, (P₀ q).1.edges.count e : ℕ) : ℝ)
      ≤ 2 * B + 2 * L := hP₀_load e he
    _ ≤ 2 * B + 4 * L ^ 2 / β := add_le_add_right h2L _
    _ = 37024 * L ^ 2 / β := by dsimp only [B]; ring

end HopBoundedMatchingRouting

end SimpleGraph
