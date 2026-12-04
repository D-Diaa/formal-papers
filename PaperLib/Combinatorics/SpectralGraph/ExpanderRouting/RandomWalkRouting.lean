module

public import PaperLib.Combinatorics.ExpanderRouting.Basic

import PaperLib.Combinatorics.SpectralGraph.ExpanderRouting.BalancedFlow
import PaperLib.Combinatorics.SpectralGraph.ExpanderRouting.LazyWalkBridge
import PaperLib.Combinatorics.ExpanderRouting.ShortPathMatching
import PaperLib.Combinatorics.SpectralGraph.ExpanderRouting.WellSpreadSubset
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random-Walk Sparse-Demand Expander Routing

This module proves the Broder--Frieze--Upfal sparse-demand expander routing theorem
(`PaperLib.ExpanderRouting.broder_frieze_upfal_sparse_routing_proof`) unconditionally under
standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

Given a finite `d`-regular `β`-edge-expander `G` (`0 < β`, `3 ≤ Fintype.card V`) and `1 ≤ K`
vertex pairs `(a i, b i)` (`i : Fin K`) with maximum vertex participation at most `s`, the proof
constructs simple paths `P i : G.Path (a i) (b i)` of hop length `O_{d,β}(log |V|)` and edge
congestion `O_{d,β}(bfuEdgeCongestionBound |V| (K * log |V| / |V|) s)` by combining:

1. **Uniform-target fractional routing (`exists_short_uniform_target_pmf`)**: splices short
   uniform-target multicommodity paths (`exists_short_uniform_target_paths`) with lazy random-walk
   bridges (`exists_lazy_walk_bridge`) to obtain a short simple-path distribution with expected
   edge load `O_{d,β}(s + α)`.
2. **Medium-load LLL routing (`bfu_regime2`)**: handles `1/2 ≤ α < log n`, `s < log n` via
   bundle-sampling + symmetric LLL (`exists_paths_of_pmf_family_lll`) applied to the uniform-target
   distribution.
3. **Sparse-demand three-stage routing (`bfu_regime3`)**: handles `α < 1/2`, `s < log n` by
   combining Stage 1 probabilistic alteration (`exists_well_spread_subset_threshold`), Stage 2 short
   balanced matching (`exists_short_matching_paths_to_finset`), and Stage 3 bundle-sampling LLL
   over lazy random-walk bridges.
4. **Four-regime assembly (`broder_frieze_upfal_sparse_routing_proof`)**: eliminates vacuous
   degrees `d ≤ 1` and `d < β`, handles small graphs / small `K` via expander diameter
   (`exists_short_path_of_le`), handles high-load demands (`log n ≤ s ∨ log n ≤ α`) via
   Raghavan--Thompson rounding (`exists_paths_mem_support_edgeLoad_le`), and dispatches the
   remaining demands to `bfu_regime2` and `bfu_regime3`.

## Main declarations

- `PaperLib.ExpanderRouting.broder_frieze_upfal_sparse_routing_proof`.
-/

public section

open Finset SimpleGraph
open scoped BigOperators

namespace PaperLib.ExpanderRouting

/-! ### 1. Walk Splicing and Uniform-Target Short Simple-Path Distribution -/

section UniformTargetPMF

private noncomputable def uniformFinsetPMF' {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFintype (fun a ↦ if a ∈ s then (#s : ENNReal)⁻¹ else 0) (by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
      (ENNReal.natCast_ne_top #s))

private lemma uniformFinsetPMF'_apply {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF' s hs a = if a ∈ s then (#s : ENNReal)⁻¹ else 0 := rfl

private lemma toPath_edges_count_le' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    p.toPath.1.edges.count e ≤ p.edges.count e := by
  by_cases he : e ∈ p.bypass.edges
  · have h1 : p.bypass.edges.count e = 1 :=
      List.count_eq_one_of_mem p.bypass_isPath.isTrail.edges_nodup he
    have h2 : 1 ≤ p.edges.count e := List.count_pos_iff.mpr (Walk.edges_bypass_subset_edges p he)
    simpa [Walk.toPath, h1] using h2
  · have h0 : p.bypass.edges.count e = 0 := List.count_eq_zero.mpr he
    simp [Walk.toPath, h0]

private lemma splice3_edges_count_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x y v : V} (p₁ : G.Path u x) (p₂ : G.Path x y) (p₃ : G.Path v y) (e : Sym2 V) :
    ((p₁.1.append (p₂.1.append p₃.1.reverse)).toPath).1.edges.count e ≤
      p₁.1.edges.count e + p₂.1.edges.count e + p₃.1.edges.count e := by
  refine (toPath_edges_count_le' _ e).trans ?_
  rw [Walk.edges_append, Walk.edges_append, List.count_append, List.count_append,
    Walk.edges_reverse, List.count_reverse]
  omega

private lemma splice3_length_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x y v : V} (p₁ : G.Path u x) (p₂ : G.Path x y) (p₃ : G.Path v y) :
    ((p₁.1.append (p₂.1.append p₃.1.reverse)).toPath).1.length ≤
      p₁.1.length + p₂.1.length + p₃.1.length := by
  refine (Walk.length_bypass_le_length _).trans ?_
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
  omega

private lemma gamma_pos_and_le {d : ℕ} {β : ℝ} (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ≤ (d : ℝ)) :
    0 < β ^ 2 / (4 * (d : ℝ) ^ 2) ∧ β ^ 2 / (4 * (d : ℝ) ^ 2) ≤ 1 / 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg ((d : ℝ) - β)]

private lemma exists_short_uniform_target_pmf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K s : ℕ} {β : ℝ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hexp : G.IsEdgeExpander β) (hβ : 0 < β)
    (hn : 3 ≤ Fintype.card V) (hs : 1 ≤ s)
    (a b : Fin K → V) (hpart : ∀ v : V, vertexPairParticipation a b v ≤ s) :
    let n := Fintype.card V
    let γ : ℝ := β ^ 2 / (4 * (d : ℝ) ^ 2)
    let R₀ : ℕ := ⌈16 * (d : ℝ) * Real.log (n : ℝ) / β⌉₊
    let T : ℕ := ⌈2 * Real.log (n : ℝ) / γ⌉₊
    let α : ℝ := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
    ∃ p : ∀ i : Fin K, PMF (G.Path (a i) (b i)),
      (∀ i q, q ∈ (p i).support → q.1.length ≤ 4 * R₀ + 2 * T) ∧
      ∀ e ∈ G.edgeFinset,
        ∑ i : Fin K, ((p i).toOuterMeasure {q | e ∈ q.1.edges}).toReal ≤
          (8 / β + 1) * (s : ℝ) + (12 / ((d : ℝ) * γ)) * α := by
  classical
  intro n γ R₀ T α
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβd : β ≤ (d : ℝ) := hexp.le_of_isRegularOfDegree hreg (by omega)
  obtain ⟨hγ_pos, hγ_le⟩ := gamma_pos_and_le hd hβ hβd
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hneV : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hmaxdeg : G.maxDegree = d := hreg.maxDegree_eq
  have ha : ∀ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v) ≤ s := fun v ↦
    (Nat.le_add_right _ _).trans (hpart v)
  have hb : ∀ v : V, #(Finset.univ.filter fun i : Fin K ↦ b i = v) ≤ s := fun v ↦
    (Nat.le_add_left _ _).trans (hpart v)
  have hK_le : K ≤ n * s := by
    have hsum : ∑ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v) = K := by
      calc
        ∑ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v)
          = ∑ v : V, ∑ i : Fin K, if a i = v then 1 else 0 :=
            Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
        _ = ∑ i : Fin K, ∑ v : V, if a i = v then 1 else 0 := Finset.sum_comm
        _ = K := by simp
    calc
      K = ∑ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v) := hsum.symm
      _ ≤ ∑ _v : V, s := Finset.sum_le_sum fun v _ ↦ ha v
      _ = n * s := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨targetA, PA, htargetA, hlenA, hcongA⟩ :=
    exists_short_uniform_target_paths hexp hβ (by omega) hs a ha hK_le
  obtain ⟨targetB, PB, htargetB, hlenB, hcongB⟩ :=
    exists_short_uniform_target_paths hexp hβ (by omega) hs b hb hK_le
  obtain ⟨P, bridge, -, hP_symm, hP_sum, -, -, hbr_len, hbr_hit⟩ :=
    exists_lazy_walk_bridge G hreg hd hexp hβ hn
  let unifV : PMF V := uniformFinsetPMF' Finset.univ hneV
  let splice : ∀ (i : Fin K) (u : V), G.Path (targetA i u) (targetB i u) → G.Path (a i) (b i) :=
    fun i u q ↦ ((PA i u).1.append (q.1.append (PB i u).1.reverse)).toPath
  let p : ∀ i : Fin K, PMF (G.Path (a i) (b i)) := fun i ↦
    unifV.bind fun u ↦ (bridge (targetA i u) (targetB i u)).map (splice i u)
  refine ⟨p, ?_, ?_⟩
  · intro i q hq
    simp only [p, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
    obtain ⟨u, _, q', hq', rfl⟩ := hq
    have hA : (PA i u).1.length ≤ 2 * R₀ := by simpa [R₀, hmaxdeg] using hlenA i u
    have hB : (PB i u).1.length ≤ 2 * R₀ := by simpa [R₀, hmaxdeg] using hlenB i u
    have hM : q'.1.length ≤ 2 * T := hbr_len _ _ _ hq'
    exact (splice3_length_le (PA i u) q' (PB i u)).trans (by omega)
  · intro e he
    induction e using Sym2.ind with
    | _ x₀ y₀ =>
      have hadj : G.Adj x₀ y₀ := G.mem_edgeFinset.mp he
      have hcomm : ∀ i : Fin K,
          ((p i).toOuterMeasure {q | s(x₀, y₀) ∈ q.1.edges}).toReal ≤
            (1 / (n : ℝ)) * ∑ u : V,
              (((PA i u).1.edges.count s(x₀, y₀) : ℝ) + ((PB i u).1.edges.count s(x₀, y₀) : ℝ) +
                (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
                  (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
                   P t (targetB i u) x₀ + P t (targetB i u) y₀)) := fun i ↦ by
        have hprob_eq : ((p i).toOuterMeasure {q | s(x₀, y₀) ∈ q.1.edges}).toReal =
            (1 / (n : ℝ)) * ∑ u : V, ∑ q' : G.Path (targetA i u) (targetB i u),
              (bridge (targetA i u) (targetB i u) q').toReal *
                (((splice i u q').1.edges.count s(x₀, y₀) : ℕ) : ℝ) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          have hstep1 : ∑ q : G.Path (a i) (b i),
                (p i q).toReal * (if q ∈ {q | s(x₀, y₀) ∈ q.1.edges} then (1 : ℝ) else 0) =
              ∑ q : G.Path (a i) (b i), (p i q).toReal * ((q.1.edges.count s(x₀, y₀) : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Set.mem_ofPred_eq]
            by_cases hmem : s(x₀, y₀) ∈ q.1.edges
            · rw [ite_eq_left hmem, List.count_eq_one_of_mem q.2.isTrail.edges_nodup hmem]
              simp
            · rw [ite_eq_right hmem, List.count_eq_zero.mpr hmem]
              simp
          rw [hstep1]
          have hbind_sum : ∀ q : G.Path (a i) (b i),
              (p i q).toReal =
                (1 / (n : ℝ)) * ∑ u : V, ∑ q' : G.Path (targetA i u) (targetB i u),
                  if q = splice i u q' then (bridge (targetA i u) (targetB i u) q').toReal
                  else 0 := fun q ↦ by
            dsimp only [p]
            rw [PMF.bind_apply, tsum_fintype,
              ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
                (PMF.apply_ne_top _ _))]
            have hu_eq : ∀ u : V,
                (unifV u * (bridge (targetA i u) (targetB i u)).map (splice i u) q).toReal =
                  (1 / (n : ℝ)) * ∑ q' : G.Path (targetA i u) (targetB i u),
                    if q = splice i u q' then (bridge (targetA i u) (targetB i u) q').toReal
                    else 0 := fun u ↦ by
              rw [ENNReal.toReal_mul, uniformFinsetPMF'_apply, ite_eq_left (Finset.mem_univ u),
                Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
              congr 1
              rw [PMF.map_apply, tsum_fintype,
                ENNReal.toReal_sum (fun q' _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
              refine Finset.sum_congr rfl fun q' _ ↦ by split_ifs <;> simp
            rw [Finset.sum_congr rfl fun u _ ↦ hu_eq u, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl fun q _ ↦ by rw [hbind_sum q]]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [Finset.sum_eq_single (splice i u q')]
          · simp only [↓reduceIte]; ring
          · intro q _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hprob_eq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
        have hbr_sum1 : ∑ q' : G.Path (targetA i u) (targetB i u),
            (bridge (targetA i u) (targetB i u) q').toReal = 1 := by
          have hs' : ∑ q' : G.Path (targetA i u) (targetB i u),
              bridge (targetA i u) (targetB i u) q' = 1 := by
            simpa only [tsum_fintype] using (bridge (targetA i u) (targetB i u)).tsum_coe
          rw [← ENNReal.toReal_sum (fun q' _ ↦ PMF.apply_ne_top _ _), hs', ENNReal.toReal_one]
        calc
          ∑ q' : G.Path (targetA i u) (targetB i u),
              (bridge (targetA i u) (targetB i u) q').toReal *
                (((splice i u q').1.edges.count s(x₀, y₀) : ℕ) : ℝ)
            ≤ ∑ q' : G.Path (targetA i u) (targetB i u),
                (bridge (targetA i u) (targetB i u) q').toReal *
                  (((PA i u).1.edges.count s(x₀, y₀) : ℝ) +
                   (q'.1.edges.count s(x₀, y₀) : ℝ) +
                   ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) := by
              refine Finset.sum_le_sum fun q' _ ↦
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact_mod_cast splice3_edges_count_le (PA i u) q' (PB i u) s(x₀, y₀)
          _ = ((PA i u).1.edges.count s(x₀, y₀) : ℝ) + ((PB i u).1.edges.count s(x₀, y₀) : ℝ) +
                ∑ q' : G.Path (targetA i u) (targetB i u),
                  (bridge (targetA i u) (targetB i u) q').toReal *
                    (q'.1.edges.count s(x₀, y₀) : ℝ) := by
              have hrew : ∀ q' : G.Path (targetA i u) (targetB i u),
                  (bridge (targetA i u) (targetB i u) q').toReal *
                    (((PA i u).1.edges.count s(x₀, y₀) : ℝ) +
                     (q'.1.edges.count s(x₀, y₀) : ℝ) +
                     ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) =
                  (bridge (targetA i u) (targetB i u) q').toReal *
                    (((PA i u).1.edges.count s(x₀, y₀) : ℝ) +
                     ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) +
                  (bridge (targetA i u) (targetB i u) q').toReal *
                    (q'.1.edges.count s(x₀, y₀) : ℝ) := fun q' ↦ by ring
              rw [Finset.sum_congr rfl fun q' _ ↦ hrew q', Finset.sum_add_distrib,
                ← Finset.sum_mul, hbr_sum1, one_mul]
          _ ≤ ((PA i u).1.edges.count s(x₀, y₀) : ℝ) + ((PB i u).1.edges.count s(x₀, y₀) : ℝ) +
                (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
                  (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
                   P t (targetB i u) x₀ + P t (targetB i u) y₀) :=
              add_le_add le_rfl (hbr_hit _ _ x₀ y₀ hadj)
      refine (Finset.sum_le_sum fun i _ ↦ hcomm i).trans ?_
      rw [← Finset.mul_sum]
      have hsplit : ∑ i : Fin K, ∑ u : V,
            (((PA i u).1.edges.count s(x₀, y₀) : ℝ) + ((PB i u).1.edges.count s(x₀, y₀) : ℝ) +
              (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
                (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
                 P t (targetB i u) x₀ + P t (targetB i u) y₀)) =
          (∑ i : Fin K, ∑ u : V, ((PA i u).1.edges.count s(x₀, y₀) : ℝ)) +
          (∑ i : Fin K, ∑ u : V, ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) +
          (∑ i : Fin K, ∑ u : V, (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
            (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
             P t (targetB i u) x₀ + P t (targetB i u) y₀)) := by
        simp only [Finset.sum_add_distrib]
      rw [hsplit]
      have hPA_le : (∑ i : Fin K, ∑ u : V, ((PA i u).1.edges.count s(x₀, y₀) : ℝ)) ≤
          4 * (n : ℝ) * (s : ℝ) / β + 1 := by
        have hc : ((∑ i : Fin K, ∑ u : V, (PA i u).1.edges.count s(x₀, y₀) : ℕ) : ℝ) ≤
            (⌈4 * ((n * s : ℕ) : ℝ) / β⌉₊ : ℝ) := by exact_mod_cast hcongA s(x₀, y₀)
        have hceil : (⌈4 * ((n * s : ℕ) : ℝ) / β⌉₊ : ℝ) <
            4 * ((n * s : ℕ) : ℝ) / β + 1 := Nat.ceil_lt_add_one (by positivity)
        push_cast at hc hceil
        linarith [show 4 * ((n : ℝ) * (s : ℝ)) / β = 4 * (n : ℝ) * (s : ℝ) / β by ring]
      have hPB_le : (∑ i : Fin K, ∑ u : V, ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) ≤
          4 * (n : ℝ) * (s : ℝ) / β + 1 := by
        have hc : ((∑ i : Fin K, ∑ u : V, (PB i u).1.edges.count s(x₀, y₀) : ℕ) : ℝ) ≤
            (⌈4 * ((n * s : ℕ) : ℝ) / β⌉₊ : ℝ) := by exact_mod_cast hcongB s(x₀, y₀)
        have hceil : (⌈4 * ((n * s : ℕ) : ℝ) / β⌉₊ : ℝ) <
            4 * ((n * s : ℕ) : ℝ) / β + 1 := Nat.ceil_lt_add_one (by positivity)
        push_cast at hc hceil
        linarith [show 4 * ((n : ℝ) * (s : ℝ)) / β = 4 * (n : ℝ) * (s : ℝ) / β by ring]
      have htarget_sum : ∀ (tgt : Fin K → V → V),
          (∀ v : V, #(Finset.univ.filter fun q : Fin K × V ↦ tgt q.1 q.2 = v) = K) →
          ∀ (t : ℕ) (w : V), ∑ i : Fin K, ∑ u : V, P t (tgt i u) w = (K : ℝ) := by
        intro tgt htgt t w
        rw [show (∑ i : Fin K, ∑ u : V, P t (tgt i u) w) =
            ∑ q : Fin K × V, P t (tgt q.1 q.2) w from
          (Fintype.sum_prod_type fun q : Fin K × V ↦ P t (tgt q.1 q.2) w).symm]
        have hfiber : ∑ q : Fin K × V, P t (tgt q.1 q.2) w =
            ∑ v : V, ∑ q ∈ Finset.univ.filter (fun q : Fin K × V ↦ tgt q.1 q.2 = v),
              P t (tgt q.1 q.2) w := by
          simpa using (Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Fin K × V))) (t := (Finset.univ : Finset V))
            (g := fun q : Fin K × V ↦ tgt q.1 q.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun q ↦ P t (tgt q.1 q.2) w)).symm
        rw [hfiber]
        have hterm : ∀ v : V,
            ∑ q ∈ Finset.univ.filter (fun q : Fin K × V ↦ tgt q.1 q.2 = v), P t (tgt q.1 q.2) w =
              (K : ℝ) * P t v w := fun v ↦ by
          rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
            Finset.sum_const, htgt v, nsmul_eq_mul]
        rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Finset.mul_sum]
        have hsum1 : ∑ v : V, P t v w = 1 := by simpa [hP_symm t _ w] using hP_sum t w
        rw [hsum1, mul_one]
      have hbr_tot :
          ∑ i : Fin K, ∑ u : V, (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
            (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
             P t (targetB i u) x₀ + P t (targetB i u) y₀) =
          (4 * (K : ℝ) * (T : ℝ)) / (d : ℝ) := by
        simp_rw [← Finset.mul_sum]
        have hswap : (∑ i : Fin K, ∑ u : V, ∑ t ∈ Finset.range T,
              (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
               P t (targetB i u) x₀ + P t (targetB i u) y₀)) =
            ∑ t ∈ Finset.range T, ∑ i : Fin K, ∑ u : V,
              (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
               P t (targetB i u) x₀ + P t (targetB i u) y₀) := by
          trans ∑ i : Fin K, ∑ t ∈ Finset.range T, ∑ u : V,
              (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
               P t (targetB i u) x₀ + P t (targetB i u) y₀)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ t ∈ Finset.range T,
            ∑ i : Fin K, ∑ u : V,
              (P t (targetA i u) x₀ + P t (targetA i u) y₀ +
               P t (targetB i u) x₀ + P t (targetB i u) y₀) = 4 * (K : ℝ) := fun t _ ↦ by
          simp_rw [Finset.sum_add_distrib]
          rw [htarget_sum targetA htargetA t x₀, htarget_sum targetA htargetA t y₀,
            htarget_sum targetB htargetB t x₀, htarget_sum targetB htargetB t y₀]
          ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [hbr_tot]
      have hT_le : (T : ℝ) ≤ 3 * Real.log (n : ℝ) / γ := by
        have hlt : (T : ℝ) < 2 * Real.log (n : ℝ) / γ + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1 : 1 ≤ Real.log (n : ℝ) / γ := by
          rw [one_le_div hγ_pos]; linarith
        linarith [show 2 * Real.log (n : ℝ) / γ + Real.log (n : ℝ) / γ =
          3 * Real.log (n : ℝ) / γ by ring]
      have h2_le_ns : (2 : ℝ) ≤ (n : ℝ) * (s : ℝ) := by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        nlinarith
      have hbr_le : (1 / (n : ℝ)) * ((4 * (K : ℝ) * (T : ℝ)) / (d : ℝ)) ≤
          (12 / ((d : ℝ) * γ)) * α := by
        dsimp only [α]
        have hmul := mul_le_mul_of_nonneg_left hT_le
          (by positivity : 0 ≤ 4 * (K : ℝ) / ((n : ℝ) * (d : ℝ)))
        have hlhs : 1 / (n : ℝ) * (4 * (K : ℝ) * (T : ℝ) / (d : ℝ)) =
            4 * (K : ℝ) / ((n : ℝ) * (d : ℝ)) * (T : ℝ) := by ring
        have hrhs : 4 * (K : ℝ) / ((n : ℝ) * (d : ℝ)) * (3 * Real.log (n : ℝ) / γ) =
            12 / ((d : ℝ) * γ) * ((K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by ring
        linarith
      have hAB_le : (1 / (n : ℝ)) *
          ((∑ i : Fin K, ∑ u : V, ((PA i u).1.edges.count s(x₀, y₀) : ℝ)) +
           (∑ i : Fin K, ∑ u : V, ((PB i u).1.edges.count s(x₀, y₀) : ℝ))) ≤
          (8 / β + 1) * (s : ℝ) := by
        have hsum : (∑ i : Fin K, ∑ u : V, ((PA i u).1.edges.count s(x₀, y₀) : ℝ)) +
            (∑ i : Fin K, ∑ u : V, ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) ≤
            8 * (n : ℝ) * (s : ℝ) / β + (n : ℝ) * (s : ℝ) := by
          linarith [show 4 * (n : ℝ) * (s : ℝ) / β + 4 * (n : ℝ) * (s : ℝ) / β =
            8 * (n : ℝ) * (s : ℝ) / β by ring]
        calc
          (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * (8 * (n : ℝ) * (s : ℝ) / β + (n : ℝ) * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (8 / β + 1) * (s : ℝ) := by field_simp [hn_pos.ne']
      linarith [show (1 / (n : ℝ)) *
          ((∑ i : Fin K, ∑ u : V, ((PA i u).1.edges.count s(x₀, y₀) : ℝ)) +
           (∑ i : Fin K, ∑ u : V, ((PB i u).1.edges.count s(x₀, y₀) : ℝ)) +
           4 * (K : ℝ) * (T : ℝ) / (d : ℝ)) =
        (1 / (n : ℝ)) *
          ((∑ i : Fin K, ∑ u : V, ((PA i u).1.edges.count s(x₀, y₀) : ℝ)) +
           (∑ i : Fin K, ∑ u : V, ((PB i u).1.edges.count s(x₀, y₀) : ℝ))) +
        (1 / (n : ℝ)) * (4 * (K : ℝ) * (T : ℝ) / (d : ℝ)) by ring]

end UniformTargetPMF

/-! ### 2. Regime 2 (Medium Load) and Regime 3 (Sparse Demand) Routing -/

section Regimes

private lemma hop_bound_4R0_2T {d n : ℕ} {β : ℝ} (hd2 : 2 ≤ d) (hβ : 0 < β) (hβd : β ≤ (d : ℝ))
    (hn : 3 ≤ n) :
    let γ : ℝ := β ^ 2 / (4 * (d : ℝ) ^ 2)
    let R₀ : ℕ := ⌈16 * (d : ℝ) * Real.log (n : ℝ) / β⌉₊
    let T : ℕ := ⌈2 * Real.log (n : ℝ) / γ⌉₊
    ((4 * R₀ + 2 * T : ℕ) : ℝ) ≤ (64 * (d : ℝ) / β + 6 / γ + 4) * Real.log (n : ℝ) := by
  intro γ R₀ T
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hγ_pos, hγ_le⟩ := gamma_pos_and_le hd2 hβ hβd
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hR0_lt : (R₀ : ℝ) < 16 * (d : ℝ) * Real.log (n : ℝ) / β + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hT_lt : (T : ℝ) < 2 * Real.log (n : ℝ) / γ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_le_T : 1 ≤ Real.log (n : ℝ) / γ := by rw [one_le_div hγ_pos]; linarith
  have h2T : 2 * (T : ℝ) ≤ (6 / γ) * Real.log (n : ℝ) := by
    have hmul : 2 * (2 * Real.log (n : ℝ) / γ + 1) = 4 * (Real.log (n : ℝ) / γ) + 2 := by ring
    have hrhs : (6 / γ) * Real.log (n : ℝ) = 6 * (Real.log (n : ℝ) / γ) := by ring
    linarith
  have h4R0 : 4 * (R₀ : ℝ) ≤ (64 * (d : ℝ) / β + 4) * Real.log (n : ℝ) := by
    have hmul : 4 * (16 * (d : ℝ) * Real.log (n : ℝ) / β + 1) =
        64 * (d : ℝ) / β * Real.log (n : ℝ) + 4 := by ring
    linarith
  push_cast
  linarith [show (64 * (d : ℝ) / β + 6 / γ + 4) * Real.log (n : ℝ) =
    (64 * (d : ℝ) / β + 4) * Real.log (n : ℝ) + (6 / γ) * Real.log (n : ℝ) by ring]

private lemma bfu_regime2_lll_bound {C_len C_u L logn s_r α : ℝ} {L_max : ℕ}
    (hC_u_pos : 0 < C_u) (hL_ge4 : 4 ≤ L)
    (hexpL : Real.exp L = logn) (hs_nn : 0 ≤ s_r) (hs_lt : s_r < logn)
    (hα_ge : 1 / 2 ≤ α) (hα_lt : α < logn)
    (hL_max : (L_max : ℝ) ≤ C_len * logn)
    (hA2_le : 4 * Real.exp 1 * (4 + 2 * C_u + C_u) * (8 / C_u + 1) * C_len + 1 ≤
      Real.exp (6 * L)) :
    let C_m2 := 4 * Real.exp 1 ^ 3 * C_u + 10
    let μ := C_u * (s_r + α)
    let M := C_m2 * (s_r + α + L)
    let r := ⌈4 * logn / μ⌉₊
    let D := ⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ * (r * L_max)
    4 * Real.exp 1 ^ 2 * μ ≤ M ∧
    Real.exp 1 * Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ))) *
      ((D : ℝ) + 1) ≤ 1 := by
  intro C_m2 μ M r D
  have hL_pos : 0 < L := by linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hμ_ge : C_u / 2 ≤ μ := by dsimp only [μ]; nlinarith
  have hμ_le : μ ≤ 2 * C_u * Real.exp L := by dsimp only [μ]; rw [hexpL]; nlinarith
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he23 : Real.exp 1 ^ 2 ≤ Real.exp 1 ^ 3 := by
    have : Real.exp 1 ^ 3 = Real.exp 1 ^ 2 * Real.exp 1 := by ring
    rw [this]
    exact le_mul_of_one_le_right (sq_nonneg _) he1
  have hpow : 4 * Real.exp 1 ^ 2 * C_u ≤ C_m2 := by
    dsimp only [C_m2]
    have hmul : 4 * Real.exp 1 ^ 2 * C_u ≤ 4 * Real.exp 1 ^ 3 * C_u := by
      have h1 : 4 * Real.exp 1 ^ 2 * C_u = (4 * C_u) * Real.exp 1 ^ 2 := by ring
      have h2 : 4 * Real.exp 1 ^ 3 * C_u = (4 * C_u) * Real.exp 1 ^ 3 := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left he23 (by positivity)
    linarith
  have hM_low : 4 * Real.exp 1 ^ 2 * μ ≤ M := by
    dsimp only [M, μ]
    have hrew : 4 * Real.exp 1 ^ 2 * (C_u * (s_r + α)) =
        (4 * Real.exp 1 ^ 2 * C_u) * (s_r + α) := by ring
    rw [hrew]
    exact mul_le_mul hpow (by linarith) (by positivity) (by positivity)
  refine ⟨hM_low, ?_⟩
  have hM_div : Real.exp 1 ≤ M / (4 * Real.exp 1 ^ 2 * μ) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp only [M, μ, C_m2]
    have hrew : Real.exp 1 * (4 * Real.exp 1 ^ 2 * (C_u * (s_r + α))) =
        (4 * Real.exp 1 ^ 3 * C_u) * (s_r + α) := by ring
    rw [hrew]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hlogn_pos : 0 < logn := hexpL ▸ Real.exp_pos L
  have hr_lt : (r : ℝ) < 4 * Real.exp L / μ + 1 := by
    simpa [hexpL] using Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * logn / μ)
  have hr_le : (r : ℝ) ≤ (8 / C_u + 1) * Real.exp L := by
    have h1 : 4 * Real.exp L / μ ≤ (8 / C_u) * Real.exp L := by
      rw [div_le_iff₀ hμ_pos]
      have hsimp : 8 / C_u * Real.exp L * μ = 4 * Real.exp L * (2 * μ / C_u) := by ring
      rw [hsimp]
      have hge1 : 1 ≤ 2 * μ / C_u := by rw [one_le_div hC_u_pos]; linarith
      nlinarith [Real.exp_pos L]
    have h2 : 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  have hrmu_le : (r : ℝ) * μ ≤ (4 + 2 * C_u + C_u) * Real.exp L := by
    have h1 : (r : ℝ) * μ ≤ 4 * Real.exp L + μ := by
      have := mul_le_mul_of_nonneg_right hr_lt.le hμ_pos.le
      rw [add_mul, div_mul_cancel₀ _ hμ_pos.ne', one_mul] at this
      exact this
    linarith
  have hD_le : (D : ℝ) + 1 ≤ Real.exp (9 * L) := by
    have hfl : (⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) * μ :=
      Nat.floor_le (by positivity)
    have hlen_r : (L_max : ℝ) ≤ C_len * Real.exp L := by simpa [hexpL] using hL_max
    have hD1 : (D : ℝ) ≤ (4 * Real.exp 1 * ((4 + 2 * C_u + C_u) * Real.exp L)) *
        (((8 / C_u + 1) * Real.exp L) * (C_len * Real.exp L)) := by
      have hcast : (D : ℝ) = (⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ : ℝ) *
          ((r : ℝ) * (L_max : ℝ)) := by dsimp only [D]; push_cast; ring
      rw [hcast]
      refine mul_le_mul ?_ (mul_le_mul hr_le hlen_r (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
      calc
        (⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ : ℝ) ≤ 4 * Real.exp 1 * ((r : ℝ) * μ) := by
          linarith [show 4 * Real.exp 1 * (r : ℝ) * μ = 4 * Real.exp 1 * ((r : ℝ) * μ) by ring]
        _ ≤ 4 * Real.exp 1 * ((4 + 2 * C_u + C_u) * Real.exp L) :=
          mul_le_mul_of_nonneg_left hrmu_le (by positivity)
    have h1_le_exp3 : 1 ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
    let A_d2 : ℝ := 4 * Real.exp 1 * (4 + 2 * C_u + C_u) * (8 / C_u + 1) * C_len + 1
    have hprod : (D : ℝ) + 1 ≤ A_d2 * Real.exp (3 * L) := by
      have hexp3 : Real.exp L * (Real.exp L * Real.exp L) = Real.exp (3 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have hsimp : (4 * Real.exp 1 * ((4 + 2 * C_u + C_u) * Real.exp L)) *
          (((8 / C_u + 1) * Real.exp L) * (C_len * Real.exp L)) =
          (A_d2 - 1) * Real.exp (3 * L) := by
        dsimp only [A_d2]; rw [← hexp3]; ring
      nlinarith
    exact hprod.trans (by
      rw [show 9 * L = 6 * L + 3 * L by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hA2_le (Real.exp_pos _).le)
  have hlog_ge1 : 1 ≤ Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM_div
  have hM_ge : 10 * L ≤ M := by
    dsimp only [M, C_m2]
    have h10 : (10 : ℝ) ≤ 4 * Real.exp 1 ^ 3 * C_u + 10 := by
      have : 0 ≤ 4 * Real.exp 1 ^ 3 * C_u := by positivity
      linarith
    exact mul_le_mul h10 (by linarith) hL_pos.le (by positivity)
  have hMlog : 10 * L ≤ M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by nlinarith
  calc
    Real.exp 1 * Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ))) * ((D : ℝ) + 1)
      ≤ Real.exp 1 * Real.exp (-(10 * L)) * Real.exp (9 * L) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos 1).le)
          hD_le (by positivity) (by positivity)
    _ = Real.exp (1 - L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma bfu_regime2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K s : ℕ} {β : ℝ}
    (hreg : G.IsRegularOfDegree d) (hd2 : 2 ≤ d) (hexp : G.IsEdgeExpander β) (hβ : 0 < β)
    (hβd : β ≤ (d : ℝ)) (hn : d + 3 ≤ Fintype.card V) (hs1 : 1 ≤ s)
    (a b : Fin K → V) (hpart : ∀ v : V, vertexPairParticipation a b v ≤ s)
    (hL_ge4 : 4 ≤ Real.log (Real.log (Fintype.card V : ℝ)))
    (hs_lt : (s : ℝ) < Real.log (Fintype.card V : ℝ))
    (hα_ge : 1 / 2 ≤ (K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ))
    (hα_lt : (K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) <
      Real.log (Fintype.card V : ℝ))
    (hA2_le :
      let γ := β ^ 2 / (4 * (d : ℝ) ^ 2)
      let C_len := 64 * (d : ℝ) / β + 6 / γ + 4
      let C_u := (8 / β + 1) + 12 / ((d : ℝ) * γ)
      4 * Real.exp 1 * (4 + 2 * C_u + C_u) * (8 / C_u + 1) * C_len + 1 ≤
        Real.exp (6 * Real.log (Real.log (Fintype.card V : ℝ)))) :
    let γ := β ^ 2 / (4 * (d : ℝ) ^ 2)
    let C_len := 64 * (d : ℝ) / β + 6 / γ + 4
    let C_u := (8 / β + 1) + 12 / ((d : ℝ) * γ)
    let C_m2 := 4 * Real.exp 1 ^ 3 * C_u + 10
    ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
      (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C_len * Real.log (Fintype.card V : ℝ)) ∧
      ∀ e ∈ G.edgeFinset,
        ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
          C_m2 * bfuEdgeCongestionBound (Fintype.card V)
            ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s := by
  intro γ C_len C_u C_m2
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := by omega
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  let L : ℝ := Real.log (Real.log (n : ℝ))
  have hexpL : Real.exp L = Real.log (n : ℝ) := Real.exp_log hlog_pos
  let α : ℝ := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
  let B : ℝ := bfuEdgeCongestionBound n α s
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hC_u_pos : 0 < C_u := by dsimp only [C_u]; positivity
  have hB_eq : B = (s : ℝ) + α + L := by
    dsimp only [B]; rw [bfuEdgeCongestionBound_def, ite_eq_right (not_lt.mpr hα_ge)]
  obtain ⟨p, hp_len, hp_load⟩ :=
    exists_short_uniform_target_pmf G hreg hd2 hexp hβ hn3 hs1 a b hpart
  let R₀ : ℕ := ⌈16 * (d : ℝ) * Real.log (n : ℝ) / β⌉₊
  let T : ℕ := ⌈2 * Real.log (n : ℝ) / γ⌉₊
  have h4R0_2T_le : ((4 * R₀ + 2 * T : ℕ) : ℝ) ≤ C_len * Real.log (n : ℝ) :=
    hop_bound_4R0_2T hd2 hβ hβd hn3
  let μ : ℝ := C_u * ((s : ℝ) + α)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hload2 : ∀ e ∈ G.edgeFinset,
      ∑ i ∈ (Finset.univ : Finset (Fin K)),
        ((p i).toOuterMeasure {q | e ∈ q.1.edges}).toReal ≤ μ := fun e he ↦ by
    refine (hp_load e he).trans ?_
    dsimp only [μ, C_u]
    nlinarith [show (0 : ℝ) ≤ 8 / β + 1 by positivity,
      show (0 : ℝ) ≤ 12 / ((d : ℝ) * γ) by positivity]
  obtain ⟨hM_low, hlll2⟩ := bfu_regime2_lll_bound hC_u_pos hL_ge4 hexpL
    (Nat.cast_nonneg s) hs_lt hα_ge hα_lt h4R0_2T_le hA2_le
  have hnear2 : ∀ e ∈ G.edgeFinset,
      #(Finset.univ \ (Finset.univ : Finset (Fin K))) ≤ 0 := fun _ _ ↦ by simp
  obtain ⟨P, hPlen, hPcong⟩ :=
    exists_paths_of_pmf_family_lll G hreg hn p hp_len (fun _ ↦ Finset.univ)
      hnear2 hμ_pos hload2 hM_low hlll2
  refine ⟨P, fun i ↦ ?_, fun e he ↦ ?_⟩
  · exact (Nat.cast_le.mpr (hPlen i)).trans h4R0_2T_le
  · have hc := hPcong e he
    rw [← hB_eq] at hc
    simpa only [Nat.cast_zero, zero_add] using hc

private lemma bfu_regime3_M_core {c₅ C_a C_b L α : ℝ}
    (hc₅_pos : 0 < c₅) (hC_a_pos : 0 < C_a) (hC_b_pos : 0 < C_b)
    (hL_ge4 : 4 ≤ L) (hα_pos : 0 < α) (hα_lt_half : α < 1 / 2) :
    let C_ab := C_a + C_b
    let K_lll := max ((⌈24 / c₅⌉₊ : ℕ) : ℝ) (40 * Real.exp 1 ^ 2 * C_ab + 12)
    let μ := C_a * α + C_b * Real.exp (-(c₅ / 2) * L)
    let m := min α (1 / L)
    let k_bfu : ℕ := ⌈L / Real.log (1 / m)⌉₊
    let M := K_lll * (k_bfu : ℝ)
    4 * Real.exp 1 ^ 2 * μ ≤ M ∧
    5 * L ≤ M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by
  intro C_ab K_lll μ m k_bfu M
  have hL_pos : 0 < L := by linarith
  have hC_ab_pos : 0 < C_ab := by dsimp only [C_ab]; positivity
  have hK_lll_pos : 0 < K_lll := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hm_pos : 0 < m := lt_min hα_pos (one_div_pos.mpr hL_pos)
  have hm_lt_half : m < 1 / 2 := (min_le_left _ _).trans_lt hα_lt_half
  have hlog_inv_m_pos : 0 < Real.log (1 / m) :=
    Real.log_pos ((one_lt_div hm_pos).mpr (hm_lt_half.trans (by norm_num)))
  have hk_ge1 : (1 : ℝ) ≤ (k_bfu : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hL_pos hlog_inv_m_pos)
  have hk_ge_div : L / Real.log (1 / m) ≤ (k_bfu : ℝ) := Nat.le_ceil _
  have hK_ge_c5 : 24 / c₅ ≤ K_lll := (Nat.le_ceil _).trans (le_max_left _ _)
  have hK_ge_Cab : 40 * Real.exp 1 ^ 2 * C_ab + 12 ≤ K_lll := le_max_right _ _
  have hM_ge_K : K_lll ≤ M := by dsimp only [M]; nlinarith
  by_cases h3a : α ≤ Real.exp (-(c₅ / 2) * L)
  · have hμ_le : μ ≤ C_ab * Real.exp (-(c₅ / 2) * L) := by dsimp only [μ, C_ab]; nlinarith
    have hratio : Real.exp (c₅ / 2 * L) ≤ M / (4 * Real.exp 1 ^ 2 * μ) := by
      rw [le_div_iff₀ (by positivity)]
      have hprod : Real.exp (c₅ / 2 * L) * Real.exp (-(c₅ / 2) * L) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc
        Real.exp (c₅ / 2 * L) * (4 * Real.exp 1 ^ 2 * μ)
          ≤ Real.exp (c₅ / 2 * L) * (4 * Real.exp 1 ^ 2 * (C_ab * Real.exp (-(c₅ / 2) * L))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_le (by positivity))
              (Real.exp_pos _).le
        _ = 4 * Real.exp 1 ^ 2 * C_ab *
              (Real.exp (c₅ / 2 * L) * Real.exp (-(c₅ / 2) * L)) := by ring
        _ = 4 * Real.exp 1 ^ 2 * C_ab := by rw [hprod, mul_one]
        _ ≤ M := by linarith
    have hone_le_rat : 1 ≤ M / (4 * Real.exp 1 ^ 2 * μ) :=
      (Real.one_le_exp (by positivity)).trans hratio
    refine ⟨(one_le_div (by positivity)).mp hone_le_rat, ?_⟩
    have hlog_ge : c₅ / 2 * L ≤ Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hratio
    have hmul : (24 / c₅) * (c₅ / 2 * L) ≤ M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) :=
      mul_le_mul (hK_ge_c5.trans hM_ge_K) hlog_ge (by positivity) (by linarith)
    have hsimp : (24 / c₅) * (c₅ / 2 * L) = 12 * L := by field_simp [hc₅_pos.ne']; ring
    linarith
  · push Not at h3a
    have hμ_le : μ ≤ C_ab * α := by dsimp only [μ, C_ab]; nlinarith
    by_cases h3b : α ≤ 1 / L
    · have hm_eq : m = α := min_eq_left h3b
      have hratio : 1 / m ≤ M / (4 * Real.exp 1 ^ 2 * μ) := by
        rw [hm_eq, le_div_iff₀ (by positivity)]
        calc
          1 / α * (4 * Real.exp 1 ^ 2 * μ) ≤ 1 / α * (4 * Real.exp 1 ^ 2 * (C_ab * α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_le (by positivity))
              (by positivity)
          _ = 4 * Real.exp 1 ^ 2 * C_ab := by field_simp [hα_pos.ne']
          _ ≤ M := by linarith
      have hone_le_rat : 1 ≤ M / (4 * Real.exp 1 ^ 2 * μ) :=
        ((one_le_div hm_pos).mpr (hm_lt_half.le.trans (by norm_num))).trans hratio
      refine ⟨(one_le_div (by positivity)).mp hone_le_rat, ?_⟩
      have hlog_ge : Real.log (1 / m) ≤ Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) :=
        Real.log_le_log (one_div_pos.mpr hm_pos) hratio
      have hM_ge10 : 10 * (L / Real.log (1 / m)) ≤ M := by
        dsimp only [M]
        have h10 : 10 ≤ K_lll := by
          have : 0 ≤ 40 * Real.exp 1 ^ 2 * C_ab := by positivity
          linarith
        exact mul_le_mul h10 hk_ge_div (div_nonneg hL_pos.le hlog_inv_m_pos.le) hK_lll_pos.le
      have hmul := mul_le_mul hM_ge10 hlog_ge hlog_inv_m_pos.le (by linarith)
      rw [mul_assoc, div_mul_cancel₀ _ hlog_inv_m_pos.ne'] at hmul
      linarith
    · push Not at h3b
      have hm_eq : m = 1 / L := min_eq_right h3b.le
      have hinv_m : 1 / m = L := by rw [hm_eq, one_div_one_div]
      have hlog_eq : Real.log L = Real.log (1 / m) := by rw [hinv_m]
      have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
      have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
      have hlog_le_2sqrt : Real.log L ≤ 2 * Real.sqrt L := by
        have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
          (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
        rw [Real.log_sqrt hL_pos.le] at h1
        linarith
      have hsqrt_le : Real.sqrt L ≤ 20 * (L / Real.log L) := by
        rw [← mul_div_assoc, le_div_iff₀ hlogL_pos]
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        nlinarith
      have hratio : Real.sqrt L ≤ M / (4 * Real.exp 1 ^ 2 * μ) := by
        rw [le_div_iff₀ (by positivity)]
        have hμ_half : μ ≤ C_ab / 2 := by nlinarith
        have hM_div_L : 40 * Real.exp 1 ^ 2 * C_ab * (L / Real.log L) ≤ M := by
          dsimp only [M]
          rw [hlog_eq]
          exact mul_le_mul (by linarith) hk_ge_div (div_nonneg hL_pos.le hlog_inv_m_pos.le)
            hK_lll_pos.le
        calc
          Real.sqrt L * (4 * Real.exp 1 ^ 2 * μ)
            ≤ (20 * (L / Real.log L)) * (4 * Real.exp 1 ^ 2 * (C_ab / 2)) :=
              mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_left hμ_half (by positivity))
                (by positivity) (by positivity)
          _ = 40 * Real.exp 1 ^ 2 * C_ab * (L / Real.log L) := by ring
          _ ≤ M := hM_div_L
      have hone_le_sqrt : 1 ≤ Real.sqrt L := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith)
      refine ⟨(one_le_div (by positivity)).mp (hone_le_sqrt.trans hratio), ?_⟩
      have hlog_ge : (1 / 2) * Real.log L ≤ Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by
        have h := Real.log_le_log hsqrt_pos hratio
        rw [Real.log_sqrt hL_pos.le] at h
        linarith
      have hM_ge12 : 12 * (L / Real.log L) ≤ M := by
        dsimp only [M]
        rw [hlog_eq]
        have h12 : 12 ≤ K_lll := by
          have : 0 ≤ 40 * Real.exp 1 ^ 2 * C_ab := by positivity
          linarith
        exact mul_le_mul h12 hk_ge_div (div_nonneg hL_pos.le hlog_inv_m_pos.le) hK_lll_pos.le
      have hmul := mul_le_mul hM_ge12 hlog_ge (by positivity) (by linarith)
      have hsimp : 12 * (L / Real.log L) * ((1 / 2) * Real.log L) = 6 * L := by
        field_simp [hlogL_pos.ne']; ring
      linarith

private lemma bfu_regime3_lll_bound {γ c₅ C_a C_b L logn α M : ℝ} {T : ℕ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hc₅_pos : 0 < c₅) (hc₅_lt_half : c₅ < 1 / 2)
    (hC_a_pos : 0 < C_a) (hC_b_pos : 0 < C_b) (hL_ge4 : 4 ≤ L) (hexpL : Real.exp L = logn)
    (hα_pos : 0 < α) (hα_lt_half : α < 1 / 2) (hT_eq : T = ⌈2 * logn / γ⌉₊)
    (hM_log : 5 * L ≤ M * Real.log (M / (4 * Real.exp 1 ^ 2 *
      (C_a * α + C_b * Real.exp (-(c₅ / 2) * L)))))
    (hA3_le : Real.exp 1 * (4 * Real.exp 1 * (4 + (C_a + C_b)) * (4 / C_b + 1) * (6 / γ) + 1) ≤
      Real.exp (1 / 2 * L)) :
    let μ := C_a * α + C_b * Real.exp (-(c₅ / 2) * L)
    let r := ⌈4 * logn / μ⌉₊
    let D := ⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ * (r * (2 * T))
    Real.exp 1 * Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ))) *
      ((D : ℝ) + 1) ≤ 1 := by
  intro μ r D
  let C_ab := C_a + C_b
  have hL_pos : 0 < L := by linarith
  have hC_ab_pos : 0 < C_ab := by dsimp only [C_ab]; positivity
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hlogn_pos : 0 < logn := hexpL ▸ Real.exp_pos L
  have hμ_ge_b : C_b * Real.exp (-(c₅ / 2) * L) ≤ μ := by dsimp only [μ]; nlinarith
  have hμ_le_ab : μ ≤ C_ab := by
    dsimp only [μ, C_ab]
    have hexp_le1 : Real.exp (-(c₅ / 2) * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hr_lt : (r : ℝ) < 4 * Real.exp L / μ + 1 := by
    simpa [hexpL] using Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * logn / μ)
  have hr_le : (r : ℝ) ≤ (4 / C_b + 1) * Real.exp ((1 + c₅ / 2) * L) := by
    have h1 : 4 * Real.exp L / μ ≤ (4 / C_b) * Real.exp ((1 + c₅ / 2) * L) := by
      rw [div_le_iff₀ hμ_pos]
      have hprod : Real.exp ((1 + c₅ / 2) * L) * Real.exp (-(c₅ / 2) * L) = Real.exp L := by
        rw [← Real.exp_add]; ring_nf
      have hcb : (4 / C_b) * C_b = 4 := div_mul_cancel₀ 4 hC_b_pos.ne'
      calc
        4 * Real.exp L = (4 / C_b) * Real.exp ((1 + c₅ / 2) * L) *
            (C_b * Real.exp (-(c₅ / 2) * L)) := by
          linear_combination -4 * hprod -
            Real.exp ((1 + c₅ / 2) * L) * Real.exp (-(c₅ / 2) * L) * hcb
        _ ≤ (4 / C_b) * Real.exp ((1 + c₅ / 2) * L) * μ :=
          mul_le_mul_of_nonneg_left hμ_ge_b (by positivity)
    have h2 : 1 ≤ Real.exp ((1 + c₅ / 2) * L) := Real.one_le_exp (by positivity)
    linarith
  have hrmu_le : (r : ℝ) * μ ≤ (4 + C_ab) * Real.exp L := by
    have h1 : (r : ℝ) * μ ≤ 4 * Real.exp L + μ := by
      have := mul_le_mul_of_nonneg_right hr_lt.le hμ_pos.le
      rw [add_mul, div_mul_cancel₀ _ hμ_pos.ne', one_mul] at this
      exact this
    have h2 : 1 ≤ Real.exp L := Real.one_le_exp (by positivity)
    nlinarith
  have h2T_le : ((2 * T : ℕ) : ℝ) ≤ (6 / γ) * Real.exp L := by
    have hT_lt : (T : ℝ) < 2 * Real.exp L / γ + 1 := by
      rw [hT_eq]; simpa [hexpL] using Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * logn / γ)
    have h1_le : 1 ≤ Real.exp L / γ := by
      rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp L]
    push_cast
    have hmul : 2 * (2 * Real.exp L / γ + 1) = 4 * (Real.exp L / γ) + 2 := by ring
    have hrhs : (6 / γ) * Real.exp L = 6 * (Real.exp L / γ) := by ring
    linarith
  have hD_le : Real.exp 1 * ((D : ℝ) + 1) ≤ Real.exp (4 * L) := by
    have hfl : (⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) * μ :=
      Nat.floor_le (by positivity)
    have hD1 : (D : ℝ) ≤ (4 * Real.exp 1 * ((4 + C_ab) * Real.exp L)) *
        (((4 / C_b + 1) * Real.exp ((1 + c₅ / 2) * L)) * ((6 / γ) * Real.exp L)) := by
      have hcast : (D : ℝ) = (⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ : ℝ) *
          ((r : ℝ) * ((2 * T : ℕ) : ℝ)) := by dsimp only [D]; push_cast; ring
      rw [hcast]
      refine mul_le_mul ?_ (mul_le_mul hr_le h2T_le (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
      calc
        (⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ : ℝ) ≤ 4 * Real.exp 1 * ((r : ℝ) * μ) := by
          linarith [show 4 * Real.exp 1 * (r : ℝ) * μ = 4 * Real.exp 1 * ((r : ℝ) * μ) by ring]
        _ ≤ 4 * Real.exp 1 * ((4 + C_ab) * Real.exp L) :=
          mul_le_mul_of_nonneg_left hrmu_le (by positivity)
    have hexp_sum : Real.exp L * (Real.exp ((1 + c₅ / 2) * L) * Real.exp L) =
        Real.exp ((3 + c₅ / 2) * L) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h1_le : 1 ≤ Real.exp ((3 + c₅ / 2) * L) := Real.one_le_exp (by positivity)
    let A_d3 : ℝ := 4 * Real.exp 1 * (4 + C_ab) * (4 / C_b + 1) * (6 / γ) + 1
    have hD2 : (D : ℝ) + 1 ≤ A_d3 * Real.exp ((3 + c₅ / 2) * L) := by
      have hsimp : (4 * Real.exp 1 * ((4 + C_ab) * Real.exp L)) *
          (((4 / C_b + 1) * Real.exp ((1 + c₅ / 2) * L)) * ((6 / γ) * Real.exp L)) =
          (A_d3 - 1) * Real.exp ((3 + c₅ / 2) * L) := by
        dsimp only [A_d3]; rw [← hexp_sum]; ring
      nlinarith
    calc
      Real.exp 1 * ((D : ℝ) + 1)
        ≤ Real.exp 1 * (A_d3 * Real.exp ((3 + c₅ / 2) * L)) :=
          mul_le_mul_of_nonneg_left hD2 (Real.exp_pos 1).le
      _ = (Real.exp 1 * A_d3) * Real.exp ((3 + c₅ / 2) * L) := by ring
      _ ≤ Real.exp (1 / 2 * L) * Real.exp ((3 + c₅ / 2) * L) :=
          mul_le_mul_of_nonneg_right hA3_le (Real.exp_pos _).le
      _ = Real.exp ((7 / 2 + c₅ / 2) * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (4 * L) := Real.exp_le_exp.mpr (by nlinarith)
  calc
    Real.exp 1 * Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ))) * ((D : ℝ) + 1)
      = Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ))) *
          (Real.exp 1 * ((D : ℝ) + 1)) := by ring
    _ ≤ Real.exp (-(5 * L)) * Real.exp (4 * L) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith [hM_log])) hD_le
          (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-L) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma bfu_regime3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K s : ℕ} {β : ℝ}
    (hreg : G.IsRegularOfDegree d) (hd2 : 2 ≤ d) (hexp : G.IsEdgeExpander β) (hβ : 0 < β)
    (hβd : β ≤ (d : ℝ)) (hn : d + 3 ≤ Fintype.card V) (hK32 : 32 ≤ K) (hs1 : 1 ≤ s)
    (a b : Fin K → V) (hpart : ∀ v : V, vertexPairParticipation a b v ≤ s)
    (hL_ge4 : 4 ≤ Real.log (Real.log (Fintype.card V : ℝ)))
    (hα_lt_half : (K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) < 1 / 2)
    (hA3_le :
      let γ := β ^ 2 / (4 * (d : ℝ) ^ 2)
      let C_a := 192 * Real.exp 1 / ((d : ℝ) * γ)
      let C_b := 8 / (d : ℝ)
      let C_ab := C_a + C_b
      Real.exp 1 * (4 * Real.exp 1 * (4 + C_ab) * (4 / C_b + 1) * (6 / γ) + 1) ≤
        Real.exp (1 / 2 * Real.log (Real.log (Fintype.card V : ℝ))))
    (hR_exists :
      let n := Fintype.card V
      let γ := β ^ 2 / (4 * (d : ℝ) ^ 2)
      let c₅ := γ / (100 * Real.log ((d : ℝ) + 1))
      let L := Real.log (Real.log (n : ℝ))
      let T := ⌈2 * Real.log (n : ℝ) / γ⌉₊
      let r₁ := ⌊L / (100 * Real.log ((d : ℝ) + 1))⌋₊
      ∀ (P_rw : ℕ → V → V → ℝ),
        (∀ t u v, 0 ≤ P_rw t u v) → (∀ t u v, P_rw t u v = P_rw t v u) →
        (∀ t u, ∑ v : V, P_rw t u v = 1) →
        (∀ t u v, |P_rw t u v - 1 / (n : ℝ)| ≤ (1 - γ) ^ t) →
        (∀ t u v, v ∉ graphBall G u t → P_rw t u v = 0) →
        ∃ R : Finset V, #R = K ∧
          (∀ u : V, #(R ∩ graphBall G u r₁) ≤ 2) ∧
          ∀ u : V, ∑ x ∈ R \ graphBall G u r₁, ∑ t ∈ Finset.range T, P_rw t x u ≤
            (48 * Real.exp 1 / γ) * ((K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
              2 * Real.exp (-(c₅ / 2) * L)) :
    let γ := β ^ 2 / (4 * (d : ℝ) ^ 2)
    let c₅ := γ / (100 * Real.log ((d : ℝ) + 1))
    let C_len := 64 * (d : ℝ) / β + 6 / γ + 4
    let C_a := 192 * Real.exp 1 / ((d : ℝ) * γ)
    let C_b := 8 / (d : ℝ)
    let K_lll := max ((⌈24 / c₅⌉₊ : ℕ) : ℝ) (40 * Real.exp 1 ^ 2 * (C_a + C_b) + 12)
    ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
      (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C_len * Real.log (Fintype.card V : ℝ)) ∧
      ∀ e ∈ G.edgeFinset,
        ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
          (8 / β + 18 + K_lll) * bfuEdgeCongestionBound (Fintype.card V)
            ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s := by
  classical
  intro γ c₅ C_len C_a C_b K_lll
  let n : ℕ := Fintype.card V
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd1 : 1 < Real.log ((d : ℝ) + 1) := by
    have h3 : ((3 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      norm_num; linarith
    exact lt_of_lt_of_le (one_lt_log_of_three_le (le_refl 3)) (Real.log_le_log (by norm_num) h3)
  obtain ⟨hγ_pos, hγ_le⟩ := gamma_pos_and_le hd2 hβ hβd
  have hc₅_pos : 0 < c₅ := by dsimp only [c₅]; positivity
  have hc₅_lt_half : c₅ < 1 / 2 := by
    dsimp only [c₅]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  let L : ℝ := Real.log (Real.log (n : ℝ))
  have hexpL : Real.exp L = Real.log (n : ℝ) := Real.exp_log hlog_pos
  let α : ℝ := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos (mul_pos hK_pos hlog_pos) hn_pos
  let B : ℝ := bfuEdgeCongestionBound n α s
  have hB_ge_s : (s : ℝ) ≤ B := bfuEdgeCongestionBound_ge_s hn3 hα_pos s
  have hB_ge_one : (1 : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hmaxdeg : G.maxDegree = d := hreg.maxDegree_eq
  let R₀ : ℕ := ⌈16 * (d : ℝ) * Real.log (n : ℝ) / β⌉₊
  let T : ℕ := ⌈2 * Real.log (n : ℝ) / γ⌉₊
  let r₁ : ℕ := ⌊L / (100 * Real.log ((d : ℝ) + 1))⌋₊
  have h4R0_2T_le : ((4 * R₀ + 2 * T : ℕ) : ℝ) ≤ C_len * Real.log (n : ℝ) :=
    hop_bound_4R0_2T hd2 hβ hβd hn3
  have hC_a_pos : 0 < C_a := by dsimp only [C_a]; positivity
  have hC_b_pos : 0 < C_b := by dsimp only [C_b]; positivity
  have hK_lll_pos : 0 < K_lll := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨P_rw, bridge, hP_nn, hP_symm, hP_sum, hP_mix, hP_ball, hbr_len, hbr_hit⟩ :=
    exists_lazy_walk_bridge G hreg hd2 hexp hβ hn3
  obtain ⟨R, hR_card, hR_ball, hR_mass⟩ :=
    hR_exists P_rw hP_nn hP_symm hP_sum hP_mix hP_ball
  have ha : ∀ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v) ≤ s := fun v ↦
    (Nat.le_add_right _ _).trans (hpart v)
  have hb : ∀ v : V, #(Finset.univ.filter fun i : Fin K ↦ b i = v) ≤ s := fun v ↦
    (Nat.le_add_left _ _).trans (hpart v)
  obtain ⟨x, PA, hx_inj, hx_img, hlenPA, hcongPA⟩ :=
    exists_short_matching_paths_to_finset hexp hβ (by omega) hs1 a ha hR_card
  obtain ⟨y, PB, hy_inj, hy_img, hlenPB, hcongPB⟩ :=
    exists_short_matching_paths_to_finset hexp hβ (by omega) hs1 b hb hR_card
  let I_far : Sym2 V → Finset (Fin K) := fun e ↦
    Finset.univ.filter fun i : Fin K ↦
      ∀ w ∈ e, x i ∉ graphBall G w r₁ ∧ y i ∉ graphBall G w r₁
  have hnear : ∀ e ∈ G.edgeFinset, #(Finset.univ \ I_far e) ≤ 8 := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have hcard_f : ∀ (f : Fin K → V), Function.Injective f → Finset.univ.image f = R →
          ∀ w : V, #(Finset.univ.filter fun i : Fin K ↦ f i ∈ graphBall G w r₁) ≤ 2 := by
        intro f hf_inj hf_img w
        calc
          #(Finset.univ.filter fun i : Fin K ↦ f i ∈ graphBall G w r₁)
            = #((Finset.univ.filter fun i : Fin K ↦ f i ∈ graphBall G w r₁).image f) :=
              (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ #(R ∩ graphBall G w r₁) := Finset.card_le_card fun z hz ↦ by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
              exact Finset.mem_inter.mpr
                ⟨hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i),
                 (Finset.mem_filter.mp hi).2⟩
          _ ≤ 2 := hR_ball w
      have hsub : Finset.univ \ I_far s(u, v) ⊆
          (Finset.univ.filter fun i ↦ x i ∈ graphBall G u r₁) ∪
          ((Finset.univ.filter fun i ↦ x i ∈ graphBall G v r₁) ∪
          ((Finset.univ.filter fun i ↦ y i ∈ graphBall G u r₁) ∪
           (Finset.univ.filter fun i ↦ y i ∈ graphBall G v r₁))) := by
        intro i hi
        have hnot : ¬ ∀ w ∈ s(u, v), x i ∉ graphBall G w r₁ ∧ y i ∉ graphBall G w r₁ := by
          intro hall
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        push Not at hnot
        obtain ⟨w, hw, hbad⟩ := hnot
        simp only [Sym2.mem_iff] at hw
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with hwu | hwv
        · rw [hwu] at hbad
          by_cases hx : x i ∈ graphBall G u r₁
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inl (hbad hx)))
        · rw [hwv] at hbad
          by_cases hx : x i ∈ graphBall G v r₁
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inr (hbad hx)))
      let s1 := Finset.univ.filter fun i ↦ x i ∈ graphBall G u r₁
      let s2 := Finset.univ.filter fun i ↦ x i ∈ graphBall G v r₁
      let s3 := Finset.univ.filter fun i ↦ y i ∈ graphBall G u r₁
      let s4 := Finset.univ.filter fun i ↦ y i ∈ graphBall G v r₁
      have h1 : #(Finset.univ \ I_far s(u, v)) ≤ #(s1 ∪ (s2 ∪ (s3 ∪ s4))) :=
        Finset.card_le_card hsub
      have h2 := Finset.card_union_le s1 (s2 ∪ (s3 ∪ s4))
      have h3 := Finset.card_union_le s2 (s3 ∪ s4)
      have h4 := Finset.card_union_le s3 s4
      have hx1 : #s1 ≤ 2 := hcard_f x hx_inj hx_img u
      have hx2 : #s2 ≤ 2 := hcard_f x hx_inj hx_img v
      have hy1 : #s3 ≤ 2 := hcard_f y hy_inj hy_img u
      have hy2 : #s4 ≤ 2 := hcard_f y hy_inj hy_img v
      omega
  let μ : ℝ := C_a * α + C_b * Real.exp (-(c₅ / 2) * L)
  have hμ_pos : 0 < μ := by dsimp only [μ, C_a, C_b]; positivity
  have hload3 : ∀ e ∈ G.edgeFinset,
      ∑ i ∈ I_far e, ((bridge (x i) (y i)).toOuterMeasure {q | e ∈ q.1.edges}).toReal ≤ μ := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have hterm : ∀ i ∈ I_far s(u, v),
          ((bridge (x i) (y i)).toOuterMeasure {q | s(u, v) ∈ q.1.edges}).toReal ≤
            (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
              (P_rw t (x i) u + P_rw t (x i) v + P_rw t (y i) u + P_rw t (y i) v) := fun i _ ↦ by
        have heq : ((bridge (x i) (y i)).toOuterMeasure {q | s(u, v) ∈ q.1.edges}).toReal =
            ∑ q : G.Path (x i) (y i),
              (bridge (x i) (y i) q).toReal * (q.1.edges.count s(u, v) : ℝ) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Set.mem_ofPred_eq]
          by_cases hm : s(u, v) ∈ q.1.edges
          · rw [ite_eq_left hm, List.count_eq_one_of_mem q.2.isTrail.edges_nodup hm]; simp
          · rw [ite_eq_right hm, List.count_eq_zero.mpr hm]; simp
        rw [heq]
        exact hbr_hit (x i) (y i) u v hadj
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hsum_f : ∀ (f : Fin K → V) (hf_inj : Function.Injective f)
          (hf_img : Finset.univ.image f = R) (w : V)
          (hfar : ∀ i ∈ I_far s(u, v), f i ∉ graphBall G w r₁),
          ∑ i ∈ I_far s(u, v), ∑ t ∈ Finset.range T, P_rw t (f i) w ≤
            (48 * Real.exp 1 / γ) * α + 2 * Real.exp (-(c₅ / 2) * L) := by
        intro f hf_inj hf_img w hfar
        have hsub_img : (I_far s(u, v)).image f ⊆ R \ graphBall G w r₁ := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_sdiff.mpr
            ⟨hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i), hfar i hi⟩
        calc
          ∑ i ∈ I_far s(u, v), ∑ t ∈ Finset.range T, P_rw t (f i) w
            = ∑ z ∈ (I_far s(u, v)).image f, ∑ t ∈ Finset.range T, P_rw t z w :=
              (Finset.sum_image (f := fun z ↦ ∑ t ∈ Finset.range T, P_rw t z w)
                (fun i _ j _ h ↦ hf_inj h)).symm
          _ ≤ ∑ z ∈ R \ graphBall G w r₁, ∑ t ∈ Finset.range T, P_rw t z w :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun z _ _ ↦
                Finset.sum_nonneg fun t _ ↦ hP_nn t z w
          _ ≤ (48 * Real.exp 1 / γ) * α + 2 * Real.exp (-(c₅ / 2) * L) := hR_mass w
      have hfar_xu : ∀ i ∈ I_far s(u, v), x i ∉ graphBall G u r₁ := fun i hi ↦
        ((Finset.mem_filter.mp hi).2 u (Sym2.mem_mk_left u v)).1
      have hfar_xv : ∀ i ∈ I_far s(u, v), x i ∉ graphBall G v r₁ := fun i hi ↦
        ((Finset.mem_filter.mp hi).2 v (Sym2.mem_mk_right u v)).1
      have hfar_yu : ∀ i ∈ I_far s(u, v), y i ∉ graphBall G u r₁ := fun i hi ↦
        ((Finset.mem_filter.mp hi).2 u (Sym2.mem_mk_left u v)).2
      have hfar_yv : ∀ i ∈ I_far s(u, v), y i ∉ graphBall G v r₁ := fun i hi ↦
        ((Finset.mem_filter.mp hi).2 v (Sym2.mem_mk_right u v)).2
      simp_rw [Finset.sum_add_distrib]
      have h1 := hsum_f x hx_inj hx_img u hfar_xu
      have h2 := hsum_f x hx_inj hx_img v hfar_xv
      have h3 := hsum_f y hy_inj hy_img u hfar_yu
      have h4 := hsum_f y hy_inj hy_img v hfar_yv
      have htot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
        (by positivity : 0 ≤ 1 / (d : ℝ))
      refine htot.trans_eq ?_
      dsimp only [μ, C_a, C_b]
      ring
  let m : ℝ := min α (1 / L)
  let k_bfu : ℕ := ⌈L / Real.log (1 / m)⌉₊
  let M : ℝ := K_lll * (k_bfu : ℝ)
  obtain ⟨hM_low, hM_log⟩ := bfu_regime3_M_core hc₅_pos hC_a_pos hC_b_pos hL_ge4 hα_pos hα_lt_half
  have hlll3 := bfu_regime3_lll_bound hγ_pos hγ_le hc₅_pos hc₅_lt_half hC_a_pos hC_b_pos
    hL_ge4 hexpL hα_pos hα_lt_half rfl hM_log hA3_le
  obtain ⟨P_mid, hPmid_len, hPmid_cong⟩ :=
    exists_paths_of_pmf_family_lll G hreg hn (fun i ↦ bridge (x i) (y i))
      (fun i q hq ↦ hbr_len (x i) (y i) q hq) I_far hnear hμ_pos hload3 hM_low hlll3
  let P_out : ∀ i : Fin K, G.Path (a i) (b i) := fun i ↦
    ((PA i).1.append ((P_mid i).1.append (PB i).1.reverse)).toPath
  refine ⟨P_out, fun i ↦ ?_, fun e he ↦ ?_⟩
  · have hA : (PA i).1.length ≤ 2 * R₀ := by simpa [R₀, hmaxdeg] using hlenPA i
    have hB : (PB i).1.length ≤ 2 * R₀ := by simpa [R₀, hmaxdeg] using hlenPB i
    have hM' : (P_mid i).1.length ≤ 2 * T := hPmid_len i
    have h1 : ((P_out i).1.length : ℝ) ≤ ((4 * R₀ + 2 * T : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((splice3_length_le (PA i) (P_mid i) (PB i)).trans (by omega))
    exact h1.trans h4R0_2T_le
  · have hsum_le : (∑ i : Fin K, (P_out i).1.edges.count e) ≤
        (∑ i : Fin K, (PA i).1.edges.count e) +
        (∑ i : Fin K, (P_mid i).1.edges.count e) +
        (∑ i : Fin K, (PB i).1.edges.count e) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        splice3_edges_count_le (PA i) (P_mid i) (PB i) e
      simpa [Finset.sum_add_distrib] using h1
    have hPA_c : ((∑ i : Fin K, (PA i).1.edges.count e : ℕ) : ℝ) ≤ 4 * (s : ℝ) / β + 1 := by
      have h1 : ((∑ i : Fin K, (PA i).1.edges.count e : ℕ) : ℝ) ≤ (⌈4 * (s : ℝ) / β⌉₊ : ℝ) := by
        exact_mod_cast hcongPA e
      exact h1.trans (Nat.ceil_lt_add_one (by positivity)).le
    have hPB_c : ((∑ i : Fin K, (PB i).1.edges.count e : ℕ) : ℝ) ≤ 4 * (s : ℝ) / β + 1 := by
      have h1 : ((∑ i : Fin K, (PB i).1.edges.count e : ℕ) : ℝ) ≤ (⌈4 * (s : ℝ) / β⌉₊ : ℝ) := by
        exact_mod_cast hcongPB e
      exact h1.trans (Nat.ceil_lt_add_one (by positivity)).le
    have hM_le_KB : M ≤ K_lll * B := by
      have hk_le_B : (k_bfu : ℝ) ≤ B := by
        dsimp only [B, k_bfu, m]
        rw [bfuEdgeCongestionBound_def, ite_eq_left hα_lt_half]
        linarith [Nat.cast_nonneg (α := ℝ) s]
      exact mul_le_mul_of_nonneg_left hk_le_B hK_lll_pos.le
    have hcast : ((∑ i : Fin K, (P_out i).1.edges.count e : ℕ) : ℝ) ≤
        ((∑ i : Fin K, (PA i).1.edges.count e : ℕ) : ℝ) +
        ((∑ i : Fin K, (P_mid i).1.edges.count e : ℕ) : ℝ) +
        ((∑ i : Fin K, (PB i).1.edges.count e : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    have hmid_c : ((∑ i : Fin K, (P_mid i).1.edges.count e : ℕ) : ℝ) ≤ 8 + M := by
      simpa only [Nat.cast_ofNat] using hPmid_cong e he
    have h8β : 8 * (s : ℝ) / β ≤ (8 / β) * B := by
      rw [show 8 * (s : ℝ) / β = (8 / β) * (s : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hB_ge_s (by positivity)
    have h10 : (10 : ℝ) ≤ 18 * B := by linarith
    have hrhs : (8 / β + 18 + K_lll) * B = (8 / β) * B + 18 * B + K_lll * B := by ring
    have h44 : 4 * (s : ℝ) / β + 4 * (s : ℝ) / β = 8 * (s : ℝ) / β := by ring
    change ((∑ i : Fin K, (P_out i).1.edges.count e : ℕ) : ℝ) ≤ (8 / β + 18 + K_lll) * B
    linarith

end Regimes

/-! ### 3. Main Theorem: Broder--Frieze--Upfal Sparse-Demand Expander Routing -/

section MainTheorem

/-- **Broder--Frieze--Upfal Sparse-Demand Expander Routing** (proved unconditionally under standard
Lean axioms): for every degree `d : ℕ` and expansion parameter `0 < β`, there exists a constant
`0 < C` such that on every finite `d`-regular `β`-edge-expander `G` with `3 ≤ Fintype.card V`,
every family of `1 ≤ K` vertex pairs `(a i, b i)` (`i : Fin K`) with maximum vertex participation
at most `s` admits simple paths `P i : G.Path (a i) (b i)` of hop length at most `C * log |V|` and
edge congestion at most `C * bfuEdgeCongestionBound |V| (K * log |V| / |V|) s`. -/
theorem broder_frieze_upfal_sparse_routing_proof.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (K : ℕ), 1 ≤ K → ∀ (s : ℕ) (a b : Fin K → V),
          (∀ v : V, vertexPairParticipation a b v ≤ s) →
          ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
            (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
                C * bfuEdgeCongestionBound (Fintype.card V)
                  ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s := by
  by_cases hd2 : 2 ≤ d
  swap
  · refine ⟨1, zero_lt_one, fun {V} _ _ G _ hreg hexp hn ↦ ?_⟩
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · have hle := hexp.le_of_isRegularOfDegree hreg (by omega)
      norm_num at hle
      linarith
    · exact (not_isEdgeExpander_of_isRegularOfDegree_one hn hreg hβ hexp).elim
  by_cases hβd : β ≤ (d : ℝ)
  swap
  · refine ⟨1, zero_lt_one, fun {V} _ _ G _ hreg hexp hn ↦ ?_⟩
    exact (hβd (hexp.le_of_isRegularOfDegree hreg (by omega))).elim
  let γ : ℝ := β ^ 2 / (4 * (d : ℝ) ^ 2)
  let c₅ : ℝ := γ / (100 * Real.log ((d : ℝ) + 1))
  obtain ⟨L₁, hL₁_ge4, hstage1⟩ := exists_well_spread_subset_threshold d hd2 hβ hβd
  let C_len : ℝ := 64 * (d : ℝ) / β + 6 / γ + 4
  let C_u : ℝ := (8 / β + 1) + 12 / ((d : ℝ) * γ)
  let C_m2 : ℝ := 4 * Real.exp 1 ^ 3 * C_u + 10
  let C_a : ℝ := 192 * Real.exp 1 / ((d : ℝ) * γ)
  let C_b : ℝ := 8 / (d : ℝ)
  let C_ab : ℝ := C_a + C_b
  let K_lll : ℝ := max ((⌈24 / c₅⌉₊ : ℕ) : ℝ) (40 * Real.exp 1 ^ 2 * C_ab + 12)
  let A_d2 : ℝ := 4 * Real.exp 1 * (4 + 2 * C_u + C_u) * (8 / C_u + 1) * C_len + 1
  obtain ⟨L₂, hL₂⟩ := exists_linear_le_exp 6 (by norm_num) A_d2 0
  let A_d3 : ℝ := 4 * Real.exp 1 * (4 + C_ab) * (4 / C_b + 1) * (6 / γ) + 1
  obtain ⟨L₃, hL₃⟩ := exists_linear_le_exp (1 / 2) (by norm_num) (Real.exp 1 * A_d3) 0
  let L_thr : ℝ := max L₁ (max L₂ L₃)
  have hL_thr_ge4 : 4 ≤ L_thr := hL₁_ge4.trans (le_max_left _ _)
  let n₀ : ℕ := ⌈Real.exp (Real.exp L_thr)⌉₊ + d + 3
  let C : ℝ := max C_len (max (max ((n₀ : ℝ) + 64) (6 * C_u + 6))
    (max C_m2 (8 / β + 18 + K_lll)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_len]; positivity) (le_max_left _ _)
  have hC_len : C_len ≤ C := le_max_left _ _
  have hC_r0 : (n₀ : ℝ) + 64 ≤ C :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC_r1 : 6 * C_u + 6 ≤ C :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC_r2 : C_m2 ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC_r3 : 8 / β + 18 + K_lll ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC_pos, ?_⟩
  intro V _ _ G _ hreg hexp hn K hK s a b hpart
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  let L : ℝ := Real.log (Real.log (n : ℝ))
  let α : ℝ := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos (mul_pos hK_pos hlog_pos) hn_pos
  have hs1 : 1 ≤ s := by
    have hi0 : (⟨0, by omega⟩ : Fin K) ∈
        Finset.univ.filter (fun i : Fin K ↦ a i = a ⟨0, by omega⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h1 : 1 ≤ #(Finset.univ.filter fun i : Fin K ↦ a i = a ⟨0, by omega⟩) :=
      Finset.card_pos.mpr ⟨_, hi0⟩
    exact h1.trans ((Nat.le_add_right _ _).trans (hpart (a ⟨0, by omega⟩)))
  let B : ℝ := bfuEdgeCongestionBound n α s
  have hB_ge_s : (s : ℝ) ≤ B := bfuEdgeCongestionBound_ge_s hn hα_pos s
  have hB_ge_half : (1 : ℝ) / 2 ≤ B := by
    linarith [bfuEdgeCongestionBound_ge_add_half hn hα_pos s, Nat.cast_nonneg (α := ℝ) s]
  have hB_pos : 0 < B := by linarith
  have hmaxdeg : G.maxDegree = d := hreg.maxDegree_eq
  let R₀ : ℕ := ⌈16 * (d : ℝ) * Real.log (n : ℝ) / β⌉₊
  let T : ℕ := ⌈2 * Real.log (n : ℝ) / γ⌉₊
  have h4R0_2T_le : ((4 * R₀ + 2 * T : ℕ) : ℝ) ≤ C_len * Real.log (n : ℝ) :=
    hop_bound_4R0_2T hd2 hβ hβd hn
  -- Regime 0: `n < n₀ ∨ K < 32`
  by_cases hreg0 : n < n₀ ∨ K < 32
  · have hP : ∀ i : Fin K, ∃ p : G.Path (a i) (b i), p.1.length ≤ 2 * R₀ := fun i ↦ by
      obtain ⟨p, hp⟩ := exists_short_path_of_le hexp hβ (by omega) (a i) (b i)
      exact ⟨p, by simpa [R₀, hmaxdeg] using hp⟩
    choose P hPlen using hP
    refine ⟨P, fun i ↦ ?_, fun e _ ↦ ?_⟩
    · have h1 : ((P i).1.length : ℝ) ≤ ((4 * R₀ + 2 * T : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((hPlen i).trans (by omega))
      exact h1.trans (h4R0_2T_le.trans (mul_le_mul_of_nonneg_right hC_len hlog_pos.le))
    · have hcong_K : (∑ i : Fin K, (P i).1.edges.count e) ≤ K := by
        calc
          ∑ i : Fin K, (P i).1.edges.count e ≤ ∑ _i : Fin K, 1 :=
            Finset.sum_le_sum fun i _ ↦ (P i).2.isTrail.count_edges_le_one e
          _ = K := by simp
      have hK_le_CB : (K : ℝ) ≤ C * B := by
        rcases hreg0 with hn_lt | hK_lt
        · have hK_le_ns : K ≤ n * s := by
            have hsum : ∑ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v) = K := by
              calc
                ∑ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v)
                  = ∑ v : V, ∑ i : Fin K, if a i = v then 1 else 0 :=
                    Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
                _ = ∑ i : Fin K, ∑ v : V, if a i = v then 1 else 0 := Finset.sum_comm
                _ = K := by simp
            calc
              K = ∑ v : V, #(Finset.univ.filter fun i : Fin K ↦ a i = v) := hsum.symm
              _ ≤ ∑ _v : V, s := Finset.sum_le_sum fun v _ ↦
                  (Nat.le_add_right _ _).trans (hpart v)
              _ = n * s := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          have h1 : (K : ℝ) ≤ (n₀ : ℝ) * (s : ℝ) := by
            exact_mod_cast hK_le_ns.trans (Nat.mul_le_mul_right s hn_lt.le)
          nlinarith
        · have hK32 : (K : ℝ) ≤ 32 := by exact_mod_cast hK_lt.le
          nlinarith
      exact (by exact_mod_cast hcong_K : ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
        (K : ℝ)).trans hK_le_CB
  push Not at hreg0
  obtain ⟨hn_ge, hK32⟩ := hreg0
  have hn_d3 : d + 3 ≤ n := by dsimp only [n₀] at hn_ge; omega
  have hL_ge_thr : L_thr ≤ L := by
    have h1 : Real.exp (Real.exp L_thr) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp L_thr)⌉₊ ≤ n by
        dsimp only [n₀] at hn_ge; omega))
    have h2 : Real.exp L_thr ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr h1
    exact (Real.le_log_iff_exp_le hlog_pos).mpr h2
  have hL_ge4 : 4 ≤ L := hL_thr_ge4.trans hL_ge_thr
  -- Regime 1: `Real.log n ≤ s ∨ Real.log n ≤ α`
  by_cases hreg1 : Real.log (n : ℝ) ≤ (s : ℝ) ∨ Real.log (n : ℝ) ≤ α
  · obtain ⟨p, hp_len, hp_load⟩ :=
      exists_short_uniform_target_pmf G hreg hd2 hexp hβ hn hs1 a b hpart
    let F : ∀ i : Fin K, G.Path (a i) (b i) → ℝ := fun i q ↦ (p i q).toReal
    have hF : IsUnitPathFlow F := by
      refine ⟨fun i q ↦ ENNReal.toReal_nonneg, fun i ↦ ?_⟩
      have hs' : ∑ q : G.Path (a i) (b i), p i q = 1 := by
        simpa only [tsum_fintype] using (p i).tsum_coe
      rw [← ENNReal.toReal_sum (fun q _ ↦ PMF.apply_ne_top _ _), hs', ENNReal.toReal_one]
    have hF_load : ∀ e ∈ G.edgeFinset, fractionalEdgeLoad F e ≤ C_u * ((s : ℝ) + α) := by
      intro e he
      have hrew : fractionalEdgeLoad F e =
          ∑ i : Fin K, ((p i).toOuterMeasure {q | e ∈ q.1.edges}).toReal := by
        rw [fractionalEdgeLoad_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Set.mem_ofPred_eq, F]
        by_cases hm : e ∈ q.1.edges
        · rw [ite_eq_left hm, List.count_eq_one_of_mem q.2.isTrail.edges_nodup hm]; simp
        · rw [ite_eq_right hm, List.count_eq_zero.mpr hm]; simp
      rw [hrew]
      refine (hp_load e he).trans ?_
      dsimp only [C_u]
      nlinarith [show (0 : ℝ) ≤ 8 / β + 1 by positivity,
        show (0 : ℝ) ≤ 12 / ((d : ℝ) * γ) by positivity]
    obtain ⟨P, hP_supp, hP_cong⟩ :=
      exists_paths_mem_support_edgeLoad_le G (by omega) hF hF_load
    refine ⟨P, fun i ↦ ?_, fun e he ↦ ?_⟩
    · have hmem : P i ∈ (p i).support := by
        rw [PMF.mem_support_iff]
        intro h0
        have := hP_supp i
        simp [F, h0] at this
      have h1 : ((P i).1.length : ℝ) ≤ ((4 * R₀ + 2 * T : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hp_len i (P i) hmem)
      exact h1.trans (h4R0_2T_le.trans (mul_le_mul_of_nonneg_right hC_len hlog_pos.le))
    · refine (hP_cong e he).trans ?_
      have hsαlog : (s : ℝ) + α + Real.log (n : ℝ) ≤ 3 * B := by
        have hα_le_B : α ≤ B := by
          by_cases hlt : α < 1 / 2
          · linarith
          · dsimp only [B]
            rw [bfuEdgeCongestionBound_def, ite_eq_right hlt]
            linarith [Real.log_pos hlog_gt1]
        rcases hreg1 with hlog_s | hlog_α
        · linarith
        · linarith
      have hC_u_pos : 0 < C_u := by dsimp only [C_u]; positivity
      nlinarith [show 2 * (C_u * ((s : ℝ) + α)) + 2 * Real.log (n : ℝ) ≤
        (2 * C_u + 2) * ((s : ℝ) + α + Real.log (n : ℝ)) by nlinarith]
  push Not at hreg1
  obtain ⟨hs_lt_log, hα_lt_log⟩ := hreg1
  -- Regime 2: `1 / 2 ≤ α`
  by_cases hreg2 : 1 / 2 ≤ α
  · have hL2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_thr
    have hA2 : A_d2 ≤ Real.exp (6 * L) := by linarith [hL₂ L hL2]
    obtain ⟨P, hPlen, hPcong⟩ :=
      bfu_regime2 G hreg hd2 hexp hβ hβd hn_d3 hs1 a b hpart hL_ge4 hs_lt_log hreg2 hα_lt_log hA2
    exact ⟨P, fun i ↦ (hPlen i).trans (mul_le_mul_of_nonneg_right hC_len hlog_pos.le),
      fun e he ↦ (hPcong e he).trans (mul_le_mul_of_nonneg_right hC_r2 hB_pos.le)⟩
  -- Regime 3: `α < 1 / 2`
  · have hα_lt_half : α < 1 / 2 := lt_of_not_ge hreg2
    have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL_ge_thr
    have hL3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge_thr
    have hA3 : Real.exp 1 * A_d3 ≤ Real.exp (1 / 2 * L) := by linarith [hL₃ L hL3]
    obtain ⟨P, hPlen, hPcong⟩ :=
      bfu_regime3 G hreg hd2 hexp hβ hβd hn_d3 hK32 hs1 a b hpart hL_ge4 hα_lt_half hA3
        (fun P_rw h1 h2 h3 h4 h5 ↦ hstage1 G hreg hn hL1 P_rw h1 h2 h3 h4 h5 hK32 hα_lt_half)
    exact ⟨P, fun i ↦ (hPlen i).trans (mul_le_mul_of_nonneg_right hC_len hlog_pos.le),
      fun e he ↦ (hPcong e he).trans (mul_le_mul_of_nonneg_right hC_r3 hB_pos.le)⟩

end MainTheorem

end PaperLib.ExpanderRouting
