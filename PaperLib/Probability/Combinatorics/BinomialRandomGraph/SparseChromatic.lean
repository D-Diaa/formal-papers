module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast
import PaperLib.Combinatorics.Enumerative.BinomialStirling.BinomialBounds
import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.BalancedColoring
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DenseChromatic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ImproperTilt
import PaperLib.Probability.Concentration.Martingale.McDiarmid

/-!
# Sparse and Unified Chromatic-Number Upper Bounds for Binomial Random Graphs

Establishes Łuczak's small-subgraph degeneracy coloring bound
(`PaperLib.SimpleGraph.exists_sparse_small_subgraph_colorable`) and the unified
Bollobás–Matula–Kučera–Łuczak asymptotic upper bound on `G.chromaticNumber` across all regimes
`p n ≤ 1 - c₀` and `n * p n → +∞`
(`PaperLib.SimpleGraph.tendsto_binomialRandom_real_chromaticNumber_le`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Off-Diagonal Clique Pairs and Small-Subgraph Degeneracy Coloring -/

section SmallSubgraphDegeneracy

private lemma measureReal_biUnion_finset_le_prob {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
    (measure_biUnion_finset_le s f)).trans_eq ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

private lemma exists_dense_subset_of_not_colorable_induce {n r s_max : ℕ} (_hr1 : 1 ≤ r)
    {G : _root_.SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Finset (Fin n)} (hU_le : #U ≤ s_max)
    (hnot : ¬ (G.induce (U : Set (Fin n))).Colorable (2 * r)) :
    ∃ s ∈ Finset.Icc (2 * r + 1) s_max,
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        r * s ≤ #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) := by
  classical
  have hmad_ge : (2 * (r : ℝ)) ≤ (G.induce (U : Set (Fin n))).maxAverageDegree := by
    by_contra! hlt
    have hlt' : (G.induce (U : Set (Fin n))).maxAverageDegree < ((2 * r - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hdeg := _root_.SimpleGraph.isSubgraphDegenerate_of_maxAverageDegree_lt hlt'
    have hcol := hdeg.colorable_of_finite
    rw [show 2 * r - 1 + 1 = 2 * r by omega] at hcol
    exact hnot hcol
  have hU_ne_sort : Nonempty (U : Set (Fin n)) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hzero := _root_.SimpleGraph.maxAverageDegree_eq_zero_of_isEmpty
      (G.induce (U : Set (Fin n)))
    have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    linarith
  obtain ⟨S₀, hS₀_ne, hS₀_eq⟩ :=
    (G.induce (U : Set (Fin n))).exists_inducedAverageDegree_eq_maxAverageDegree
  let emb : G.induce (U : Set (Fin n)) ↪g G :=
    _root_.SimpleGraph.Embedding.induce (U : Set (Fin n))
  let S : Finset (Fin n) := S₀.map emb.toEmbedding
  have hS_ne : S.Nonempty := hS₀_ne.map
  have hSU : S ⊆ U := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact w.2
  have hS_le_max : #S ≤ s_max := (Finset.card_le_card hSU).trans hU_le
  have had_ge : (2 * (r : ℝ)) ≤ G.inducedAverageDegree S := by
    rw [_root_.SimpleGraph.inducedAverageDegree_map_embedding emb S₀, hS₀_eq]
    exact hmad_ge
  rw [_root_.SimpleGraph.inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
    le_div_iff₀ (Nat.cast_pos.mpr hS_ne.card_pos)] at had_ge
  have hedge_eq : #(G.induce (S : Set (Fin n))).edgeFinset =
      #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) :=
    card_edgeFinset_induce_eq_filter_cliqueSym2 G S
  rw [hedge_eq] at had_ge
  have hrs_le : r * #S ≤ #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) := by
    have hnat : 2 * (r * #S) ≤ 2 * #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) := by
      have hr : (2 * (r * #S : ℕ) : ℝ) ≤
          2 * (#(G.edgeFinset.filter (· ∈ cliqueSym2 S)) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr
    omega
  have hedge_le_ch : #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) ≤ (#S).choose 2 :=
    (Finset.card_le_card (fun _ h ↦ (Finset.mem_filter.mp h).2)).trans_eq (card_cliqueSym2 S)
  have hS_gt_2r : 2 * r + 1 ≤ #S := by
    have h1 : 2 * (r * #S) ≤ 2 * (#S).choose 2 := Nat.mul_le_mul_left 2 (hrs_le.trans hedge_le_ch)
    have h2 : 2 * (#S).choose 2 = #S * (#S - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self #S).two_dvd]
    have h3 : #S * (2 * r) ≤ #S * (#S - 1) := by linarith
    have h4 : 2 * r ≤ #S - 1 := Nat.le_of_mul_le_mul_left h3 hS_ne.card_pos
    omega
  exact ⟨#S, Finset.mem_Icc.mpr ⟨hS_gt_2r, hS_le_max⟩, S,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, hrs_le⟩

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_one_le_27_div_8 : Real.exp 1 ≤ 27 / 8 := by linarith [Real.exp_one_lt_d9]

private lemma half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
  linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]

private lemma pow_div_factorial_le_exp_aux {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.self_mem_range_succ k)).trans
    (Real.sum_le_exp_of_nonneg hx (k + 1))

private lemma sum_Icc_half_pow_le (a b : ℕ) :
    (∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) by ext; simp, Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← Finset.mul_sum]
  rw [geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num),
    show ((1 / 2 : ℝ) ^ (b + 1 - a) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (b + 1 - a) by ring]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) a,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (b + 1 - a)]

private lemma neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 2 * x := by
  have h1 : 0 < 1 - x := by linarith
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1], ?_⟩
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀' h1]; nlinarith
  linarith

/-- **Łuczak's small-subgraph degeneracy coloring bound**: for every `ε ∈ (0, 1 / 2)`, there
exists `D₁ ≥ 200` such that whenever `1 ≤ n` and `d = n * q ≥ D₁`, with
`s_max := ⌊ε * n / (32 * log d)⌋₊` and `r := ⌈ε * d / (8 * log d)⌉₊`, the `G(Fin n, q)`-probability
that some subset `U` of size `≤ s_max` induces a subgraph not properly `(2 * r)`-colorable is at
most `1 / d`. -/
theorem exists_sparse_small_subgraph_colorable {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) :
    ∃ D₁ : ℝ, 200 ≤ D₁ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (q : unitInterval),
      D₁ ≤ (n : ℝ) * (q : ℝ) →
      let d := (n : ℝ) * (q : ℝ)
      let s_max := ⌊ε * (n : ℝ) / (32 * Real.log d)⌋₊
      let r := ⌈ε * d / (8 * Real.log d)⌉₊
      (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
        ∃ U : Finset (Fin n), #U ≤ s_max ∧
          ¬ (G.induce (U : Set (Fin n))).Colorable (2 * r)} ≤ 1 / d := by
  classical
  let D₁ : ℝ := max 200 (Real.exp (max 10 (6144 / ε)))
  refine ⟨D₁, le_max_left _ _, fun n hn1 q hd_ge ↦ ?_⟩
  dsimp only
  obtain ⟨d, hd_def⟩ : ∃ x : ℝ, x = (n : ℝ) * (q : ℝ) := ⟨_, rfl⟩
  rw [← hd_def] at hd_ge ⊢
  have hd_200 : 200 ≤ d := (le_max_left _ _).trans hd_ge
  have hd_pos : 0 < d := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < (q : ℝ) := by
    by_contra! hle
    rw [hd_def, le_antisymm hle (unitInterval.nonneg q), mul_zero] at hd_200; linarith
  have hd_exp : Real.exp (max 10 (6144 / ε)) ≤ d := (le_max_right _ _).trans hd_ge
  have hlogd_max : max 10 (6144 / ε) ≤ Real.log d :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hd_exp)
  have hlogd_10 : 10 ≤ Real.log d := (le_max_left _ _).trans hlogd_max
  have hlogd_ε : 6144 / ε ≤ Real.log d := (le_max_right _ _).trans hlogd_max
  have hlogd_pos : 0 < Real.log d := by linarith
  obtain ⟨s_max, hs_max_def⟩ : ∃ m : ℕ, m = ⌊ε * (n : ℝ) / (32 * Real.log d)⌋₊ := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ m : ℕ, m = ⌈ε * d / (8 * Real.log d)⌉₊ := ⟨_, rfl⟩
  rw [← hs_max_def, ← hr_def]
  have hr_ge_frac : ε * d / (8 * Real.log d) ≤ (r : ℝ) := hr_def ▸ Nat.le_ceil _
  have hlog2_div_d : (Real.log d) ^ 2 / d ≤ ε / 1024 := by
    have h3 : (Real.log d) ^ 3 / 6 ≤ d := by
      simpa [Real.exp_log hd_pos, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] using
        pow_div_factorial_le_exp_aux hlogd_pos.le 3
    have hdiv : (Real.log d) ^ 2 / d ≤ 6 / Real.log d := by
      rw [div_le_div_iff₀ hd_pos hlogd_pos]
      have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h3
      linarith [show (Real.log d) ^ 2 * Real.log d = (Real.log d) ^ 3 by ring]
    exact hdiv.trans (by
      rw [div_le_div_iff₀ hlogd_pos (by norm_num)]; linarith [(div_le_iff₀ hε0).mp hlogd_ε])
  have hr_ge_128log : 128 * Real.log d ≤ (r : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hd_pos).mp hlog2_div_d])
      |>.trans hr_ge_frac
  have hr1 : 1 ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (r : ℝ))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  let badEvt : Set (_root_.SimpleGraph (Fin n)) :=
    {G | ∃ U : Finset (Fin n), #U ≤ s_max ∧ ¬ (G.induce (U : Set (Fin n))).Colorable (2 * r)}
  have hcov : badEvt ⊆ ⋃ s ∈ Finset.Icc (2 * r + 1) s_max,
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {G : _root_.SimpleGraph (Fin n) |
          ((r * s : ℕ) : ℝ) ≤ (#(G.edgeFinset.filter (· ∈ cliqueSym2 S)) : ℝ)} := by
    intro G ⟨U, hU_le, hnot⟩
    obtain ⟨s, hs_mem, S, hS_mem, hrs⟩ := exists_dense_subset_of_not_colorable_induce hr1 hU_le hnot
    exact Set.mem_biUnion hs_mem (Set.mem_biUnion hS_mem (by exact_mod_cast hrs))
  have hs_term : ∀ s ∈ Finset.Icc (2 * r + 1) s_max,
      (G(Fin n, q)).real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {G : _root_.SimpleGraph (Fin n) |
          ((r * s : ℕ) : ℝ) ≤ (#(G.edgeFinset.filter (· ∈ cliqueSym2 S)) : ℝ)}) ≤
        (1 / 2 : ℝ) ^ s := by
    intro s hs_mem
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hs_mem
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hs_le_frac : (s : ℝ) / (n : ℝ) ≤ ε / (32 * Real.log d) := by
      rw [div_le_iff₀ hn_pos]
      have hsl : (s : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_hi
      have hfl : (s_max : ℝ) ≤ ε * (n : ℝ) / (32 * Real.log d) :=
        hs_max_def ▸ Nat.floor_le (by positivity)
      linarith [hsl.trans hfl, show ε * (n : ℝ) / (32 * Real.log d) =
        (ε / (32 * Real.log d)) * (n : ℝ) by ring]
    have hd_2r : d / (2 * (r : ℝ)) ≤ 4 * Real.log d / ε := by
      rw [div_le_div_iff₀ (by positivity) hε0]
      have hm := (div_le_iff₀ (by positivity)).mp hr_ge_frac
      linarith
    have hprod_in : (Real.exp 1 * d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      calc (Real.exp 1 * d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ))
          = Real.exp 1 * (d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) := by ring
        _ ≤ (27 / 8) * (4 * Real.log d / ε) * (ε / (32 * Real.log d)) := by
            have hm1 := mul_le_mul exp_one_le_27_div_8 hd_2r (by positivity) (by norm_num)
            exact mul_le_mul hm1 hs_le_frac (by positivity) (by positivity)
        _ = 27 / 64 := by field_simp [hε0.ne', hlogd_pos.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    have hpt_S : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
          ((r * s : ℕ) : ℝ) ≤ (#(G.edgeFinset.filter (· ∈ cliqueSym2 S)) : ℝ)} ≤
          ((Real.exp 1 * (q : ℝ) * (s : ℝ) / (2 * (r : ℝ))) ^ r) ^ s := by
      intro S hS
      have hS_card : #S = s := (Finset.mem_powersetCard.mp hS).2
      let lam' : ℝ := (q : ℝ) * ((s : ℝ) ^ 2 / 2)
      let t_val : ℝ := ((r * s : ℕ) : ℝ)
      have ht_pos : 0 < t_val := by dsimp [t_val]; positivity
      have hlam_ge : (q : ℝ) * (#(cliqueSym2 S) : ℝ) ≤ lam' := by
        rw [card_cliqueSym2, hS_card]
        refine mul_le_mul_of_nonneg_left ?_ (unitInterval.nonneg q)
        have hch : 2 * s.choose 2 ≤ s * s := by
          have h1 : 2 * s.choose 2 = s * (s - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
          exact h1.trans_le (Nat.mul_le_mul_left s (Nat.sub_le s 1))
        have hcr : 2 * (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hch
        linarith
      have hlam_le_t : lam' ≤ t_val := by
        dsimp [lam', t_val]; push_cast
        have h1 : (q : ℝ) * ((s : ℝ) ^ 2 / 2) =
            ((d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ))) * ((r : ℝ) * (s : ℝ)) := by
          rw [hd_def]; field_simp [hn_pos.ne', hr_pos.ne']
        have h2 : (d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) ≤ 1 := by
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [two_le_exp_one]
          have hm : 1 * (d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) ≤
              Real.exp 1 * (d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right he1 (by positivity)) (by positivity)
          linarith [hprod_in, show Real.exp 1 * (d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) =
            (Real.exp 1 * d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ)) by ring]
        rw [h1]
        exact mul_le_of_le_one_left (by positivity) h2
      have hpen := _root_.SimpleGraph.binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp
        q (cliqueSym2 S) (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e he) hlam_ge hlam_le_t ht_pos
      refine hpen.trans_eq ?_
      dsimp [lam', t_val]
      rw [Real.rpow_natCast, pow_mul]
      congr 2
      push_cast
      field_simp [hs_pos.ne', hr_pos.ne']
    have hun_S : (G(Fin n, q)).real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {G : _root_.SimpleGraph (Fin n) |
          ((r * s : ℕ) : ℝ) ≤ (#(G.edgeFinset.filter (· ∈ cliqueSym2 S)) : ℝ)}) ≤
        (n.choose s : ℝ) * ((Real.exp 1 * (q : ℝ) * (s : ℝ) / (2 * (r : ℝ))) ^ r) ^ s := by
      refine (measureReal_biUnion_finset_le_prob (G(Fin n, q)) _ _).trans ?_
      refine (Finset.sum_le_sum hpt_S).trans_eq ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    refine hun_S.trans ?_
    have hch_s :=
      PaperLib.Combinatorics.Enumerative.BinomialStirling.choose_le_exp_mul_div_pow n hs1
    have hprod_pow : (n.choose s : ℝ) *
        ((Real.exp 1 * (q : ℝ) * (s : ℝ) / (2 * (r : ℝ))) ^ r) ^ s ≤
        ((Real.exp 1 * (n : ℝ) / (s : ℝ)) *
          (Real.exp 1 * (q : ℝ) * (s : ℝ) / (2 * (r : ℝ))) ^ r) ^ s := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hch_s (by positivity)
    refine hprod_pow.trans (pow_le_pow_left₀ (by positivity) ?_ s)
    have hr_split : r = (r - 1) + 1 := by omega
    have hbase_id : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
        (Real.exp 1 * (q : ℝ) * (s : ℝ) / (2 * (r : ℝ))) ^ r =
        (Real.exp 1 ^ 2 * d / (2 * (r : ℝ))) *
          ((Real.exp 1 * d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ))) ^ (r - 1) := by
      have hpow_r : ∀ x : ℝ, x ^ r = x ^ (r - 1) * x := fun x ↦ by
        conv_lhs => rw [hr_split, pow_succ]
      rw [hpow_r, hd_def]
      field_simp [hs_pos.ne', hn_pos.ne', hr_pos.ne']
    rw [hbase_id]
    have hpref : Real.exp 1 ^ 2 * d / (2 * (r : ℝ)) ≤ Real.exp (2 * Real.log d) := by
      have he2 : Real.exp 1 ^ 2 ≤ 12 := by
        calc Real.exp 1 ^ 2 ≤ (27 / 8 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_27_div_8 2
          _ ≤ 12 := by norm_num
      have h48 : 48 * Real.log d / ε ≤ d ^ 2 := by
        have h1 : 48 / ε ≤ Real.log d :=
          (div_le_div_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 6144) hε0.le).trans hlogd_ε
        have h2 : 48 * Real.log d / ε ≤ (Real.log d) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right h1 hlogd_pos.le
          linarith [show 48 / ε * Real.log d = 48 * Real.log d / ε by ring,
            show Real.log d * Real.log d = (Real.log d) ^ 2 by ring]
        have hp := pow_div_factorial_le_exp_aux hlogd_pos.le 2
        rw [Real.exp_log hd_pos, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hp
        have h3 : (Real.log d) ^ 2 ≤ 2 * d := by linarith
        have h4 : 2 * d ≤ d ^ 2 := by nlinarith [hd_200]
        exact h2.trans (h3.trans h4)
      calc Real.exp 1 ^ 2 * d / (2 * (r : ℝ))
          = Real.exp 1 ^ 2 * (d / (2 * (r : ℝ))) := by ring
        _ ≤ 12 * (4 * Real.log d / ε) :=
            mul_le_mul he2 hd_2r (by positivity) (by norm_num)
        _ = 48 * Real.log d / ε := by ring
        _ ≤ d ^ 2 := h48
        _ = Real.exp (2 * Real.log d) := by
            rw [show (2 : ℝ) * Real.log d = (2 : ℕ) * Real.log d by norm_num,
              Real.exp_nat_mul, Real.exp_log hd_pos]
    have htail_r : ((1 / 2 : ℝ)) ^ (r - 1) ≤ Real.exp (-32 * Real.log d) := by
      calc ((1 / 2 : ℝ)) ^ (r - 1)
          ≤ (Real.exp (-1 / 2)) ^ (r - 1) :=
            pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half (r - 1)
        _ = Real.exp (-(((r - 1 : ℕ) : ℝ) / 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-32 * Real.log d) := Real.exp_le_exp.mpr (by
            rw [Nat.cast_sub hr1, Nat.cast_one]
            linarith)
    calc (Real.exp 1 ^ 2 * d / (2 * (r : ℝ))) *
          ((Real.exp 1 * d / (2 * (r : ℝ))) * ((s : ℝ) / (n : ℝ))) ^ (r - 1)
        ≤ Real.exp (2 * Real.log d) * ((1 / 2 : ℝ)) ^ (r - 1) :=
          mul_le_mul hpref (pow_le_pow_left₀ (by positivity) hprod_in (r - 1))
            (by positivity) (by positivity)
      _ ≤ Real.exp (2 * Real.log d) * Real.exp (-32 * Real.log d) :=
          mul_le_mul_of_nonneg_left htail_r (by positivity)
      _ = Real.exp (-30 * Real.log d) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ zero_lt_two two_le_exp_one
  calc (G(Fin n, q)).real badEvt
      ≤ ∑ s ∈ Finset.Icc (2 * r + 1) s_max, (1 / 2 : ℝ) ^ s :=
        (measureReal_mono (μ := G(Fin n, q)) hcov (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le_prob (G(Fin n, q)) _ _).trans
            (Finset.sum_le_sum hs_term))
    _ ≤ 2 * (1 / 2 : ℝ) ^ (2 * r + 1) := sum_Icc_half_pow_le (2 * r + 1) s_max
    _ = (1 / 2 : ℝ) ^ (2 * r) := by rw [pow_succ]; ring
    _ ≤ 1 / d := by
        calc (1 / 2 : ℝ) ^ (2 * r)
            ≤ (Real.exp (-1 / 2)) ^ (2 * r) :=
              pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half (2 * r)
          _ = Real.exp (-(r : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          _ ≤ Real.exp (-Real.log d) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / d := by rw [Real.exp_neg, Real.exp_log hd_pos, one_div]

end SmallSubgraphDegeneracy

/-! ### 2. Shamir–Spencer Vertex Exposure and Unified Upper Bound -/

section VertexExposureAndMain

private abbrev VertexSlice (n : ℕ) (v : Fin n) := {u : Fin n // u < v} → Bool

private def sigmaLtEquivNonDiag (n : ℕ) :
    (Σ v : Fin n, {u : Fin n // u < v}) ≃ {e : Sym2 (Fin n) // ¬ e.IsDiag} where
  toFun p := ⟨s(p.2.1, p.1), by rw [Sym2.mk_isDiag_iff]; exact p.2.2.ne⟩
  invFun e :=
    let pair := Sym2.lift ⟨fun u v : Fin n ↦ (min u v, max u v),
      fun u v ↦ Prod.ext (min_comm u v) (max_comm u v)⟩ e.1
    ⟨pair.2, ⟨pair.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      rw [Sym2.mk_isDiag_iff] at he
      exact min_lt_max.mpr he⟩⟩
  left_inv p := by
    rcases p with ⟨v, ⟨u, huv⟩⟩
    dsimp only [Sym2.lift_mk]
    have hpr : ∀ (a m : Fin n) (ham : a < m), m = v → a = u →
        (⟨m, ⟨a, ham⟩⟩ : Σ w : Fin n, {z : Fin n // z < w}) = ⟨v, ⟨u, huv⟩⟩ := by
      rintro a m ham rfl rfl; rfl
    exact hpr _ _ _ (max_eq_right huv.le) (min_eq_left huv.le)
  right_inv e := by
    rcases e with ⟨e, he⟩
    ext
    induction e using Sym2.ind with | _ u v =>
    dsimp only [Sym2.lift_mk]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]

private noncomputable def vertexExposure {n : ℕ} (v : Fin n)
    (G : _root_.SimpleGraph (Fin n)) : VertexSlice n v :=
  fun u ↦ decide (_root_.SimpleGraph.graphEdgeIndicator s(u.1, v) G = 1)

private lemma measurable_singleton_vertexExposure {n : ℕ} (x : ∀ v : Fin n, VertexSlice n v) :
    MeasurableSet ({x} : Set (∀ v : Fin n, VertexSlice n v)) := by
  rw [show ({x} : Set (∀ v : Fin n, VertexSlice n v)) =
      Set.univ.pi fun v ↦ Set.univ.pi fun u ↦ {x v u} by ext y; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun v ↦ MeasurableSet.univ_pi fun u ↦ measurableSet_singleton _

private lemma measurable_of_pi_vertexSlice {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : (∀ v : Fin n, VertexSlice n v) → β) : Measurable f := fun s _ ↦ by
  let fs := (f ⁻¹' s).toFinite.toFinset
  rw [show f ⁻¹' s = ⋃ x ∈ fs, ({x} : Set (∀ v : Fin n, VertexSlice n v)) by ext x; simp [fs]]
  exact Finset.measurableSet_biUnion fs fun x _ ↦ measurable_singleton_vertexExposure x

private lemma measurable_decide_eq_one : Measurable (fun r : ℝ ↦ decide (r = 1)) := by
  rw [show (fun r : ℝ ↦ decide (r = 1)) = fun r : ℝ ↦ if r = 1 then true else false by
    funext r; by_cases hr : r = 1 <;> simp [hr]]
  exact Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

private lemma measurable_vertexExposure {n : ℕ} (v : Fin n) :
    Measurable (vertexExposure (n := n) v) :=
  measurable_pi_iff.mpr fun u ↦
    measurable_decide_eq_one.comp (_root_.SimpleGraph.measurable_graphEdgeIndicator s(u.1, v))

private lemma iIndepFun_vertexExposure {n : ℕ} (q : unitInterval) :
    iIndepFun (vertexExposure (n := n)) G(Fin n, q) := by
  let toB : ℝ → Bool := fun r ↦ decide (r = 1)
  have htoB : Measurable toB := measurable_decide_eq_one
  let Y : (Σ v : Fin n, {u : Fin n // u < v}) → _root_.SimpleGraph (Fin n) → Bool :=
    fun p G ↦ toB (_root_.SimpleGraph.graphEdgeIndicator (sigmaLtEquivNonDiag n p).1 G)
  have hY_meas : ∀ p, Measurable (Y p) :=
    fun p ↦ htoB.comp (_root_.SimpleGraph.measurable_graphEdgeIndicator _)
  have hY_indep : iIndepFun Y G(Fin n, q) :=
    ((_root_.SimpleGraph.iIndepFun_graphEdgeIndicator_binomialRandom q).precomp
      (sigmaLtEquivNonDiag n).injective).comp (fun _ ↦ toB) (fun _ ↦ htoB)
  have hpi_Y : (G(Fin n, q)).map (fun G p ↦ Y p G) =
      Measure.pi (fun p ↦ (G(Fin n, q)).map (Y p)) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hY_meas p).aemeasurable).mp hY_indep
  have hpi_slice : ∀ v : Fin n,
      (G(Fin n, q)).map (vertexExposure v) =
        Measure.pi (fun u : {u : Fin n // u < v} ↦ (G(Fin n, q)).map (Y ⟨v, u⟩)) := by
    intro v
    have hind_v : iIndepFun (fun u : {u : Fin n // u < v} ↦ Y ⟨v, u⟩) G(Fin n, q) :=
      hY_indep.precomp (fun u₁ u₂ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    exact (iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hY_meas ⟨v, u⟩).aemeasurable).mp hind_v
  rw [iIndepFun_iff_map_fun_eq_pi_map fun v ↦ (measurable_vertexExposure v).aemeasurable]
  let uncurryS : ((Σ v : Fin n, {u : Fin n // u < v}) → Bool) → (∀ v : Fin n, VertexSlice n v) :=
    fun z v u ↦ z ⟨v, u⟩
  have hunc_meas : Measurable uncurryS :=
    measurable_pi_iff.mpr fun v ↦ measurable_pi_iff.mpr fun u ↦
      measurable_pi_apply (⟨v, u⟩ : Σ w : Fin n, {z : Fin n // z < w})
  have hcomp : (fun (G : _root_.SimpleGraph (Fin n)) (v : Fin n) ↦ vertexExposure v G) =
      uncurryS ∘ (fun G p ↦ Y p G) := rfl
  rw [hcomp, ← Measure.map_map hunc_meas (measurable_pi_iff.mpr hY_meas), hpi_Y]
  let ν : (Σ v : Fin n, {u : Fin n // u < v}) → Measure Bool :=
    fun p ↦ (G(Fin n, q)).map (Y p)
  have : ∀ p, IsProbabilityMeasure (ν p) := fun p ↦
    ⟨by rw [Measure.map_apply (hY_meas p) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  simp_rw [hpi_slice]
  refine Measure.ext fun A _ ↦ ?_
  let fA := A.toFinite.toFinset
  have hA_eq : A = ⋃ x ∈ fA, ({x} : Set (∀ v : Fin n, VertexSlice n v)) := by
    ext x; simp [fA]
  have hdisj : (fA : Set (∀ v : Fin n, VertexSlice n v)).PairwiseDisjoint
      (fun x ↦ ({x} : Set (∀ v : Fin n, VertexSlice n v))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  conv_lhs => rw [hA_eq]
  conv_rhs => rw [hA_eq]
  rw [measure_biUnion_finset hdisj fun x _ ↦ measurable_singleton_vertexExposure x,
    measure_biUnion_finset hdisj fun x _ ↦ measurable_singleton_vertexExposure x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.map_apply hunc_meas (measurable_singleton_vertexExposure x)]
  have hpre : uncurryS ⁻¹' {x} = Set.univ.pi fun p ↦ {x p.1 p.2} := by
    ext z
    simp only [uncurryS, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      true_implies, funext_iff]
    exact ⟨fun h ⟨v, u⟩ ↦ h v u, fun h v u ↦ h ⟨v, u⟩⟩
  have hsing_x : ({x} : Set (∀ v : Fin n, VertexSlice n v)) = Set.univ.pi fun v ↦ {x v} := by
    ext z; simp [funext_iff]
  rw [hpre, Measure.pi_pi, hsing_x, Measure.pi_pi, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hsing_v : ({x v} : Set (VertexSlice n v)) = Set.univ.pi fun u ↦ {x v u} := by
    ext w; simp [funext_iff]
  rw [hsing_v, Measure.pi_pi]

private def graphFromExposure {n : ℕ} (x : ∀ v : Fin n, VertexSlice n v) :
    _root_.SimpleGraph (Fin n) where
  Adj a b :=
    if h : a < b then x b ⟨a, h⟩ = true
    else if h' : b < a then x a ⟨b, h'⟩ = true
    else False
  symm := ⟨by
    intro a b hab
    split_ifs at hab with h1 h2
    · have hnot : ¬ b < a := asymm h1
      simp [hnot, h1, hab]
    · simp [h2, hab]⟩
  loopless := ⟨fun a ↦ by simp⟩

private lemma graphFromExposure_vertexExposure {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    graphFromExposure (fun v ↦ vertexExposure v G) = G := by
  ext a b
  change (if h : a < b then vertexExposure b G ⟨a, h⟩ = true
    else if h' : b < a then vertexExposure a G ⟨b, h'⟩ = true else False) ↔ G.Adj a b
  dsimp only [vertexExposure]
  split_ifs with h1 h2
  · simp only [decide_eq_true_iff, _root_.SimpleGraph.graphEdgeIndicator_eq_one_iff,
      _root_.SimpleGraph.mem_edgeSet]
  · simp only [decide_eq_true_iff, _root_.SimpleGraph.graphEdgeIndicator_eq_one_iff,
      _root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.adj_comm]
  · have heq : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst heq; simp

private noncomputable def maxColorableCard {n : ℕ} (q₀ : ℕ) (G : _root_.SimpleGraph (Fin n)) : ℕ :=
  by classical exact
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun U : Finset (Fin n) ↦ (G.induce (U : Set (Fin n))).Colorable q₀)).sup Finset.card

private lemma card_le_maxColorableCard {n q₀ : ℕ} {G : _root_.SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hcol : (G.induce (U : Set (Fin n))).Colorable q₀) :
    #U ≤ maxColorableCard q₀ G := by
  classical
  dsimp [maxColorableCard]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hcol⟩)

private lemma exists_induce_colorable_eq_maxColorableCard {n q₀ : ℕ}
    (G : _root_.SimpleGraph (Fin n)) :
    ∃ U : Finset (Fin n), (G.induce (U : Set (Fin n))).Colorable q₀ ∧
      #U = maxColorableCard q₀ G := by
  classical
  let colSets := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun U : Finset (Fin n) ↦ (G.induce (U : Set (Fin n))).Colorable q₀)
  have hemp_col : (G.induce ((∅ : Finset (Fin n)) : Set (Fin n))).Colorable q₀ :=
    ⟨_root_.SimpleGraph.Coloring.mk (fun v ↦ False.elim (by simpa using v.2))
      fun {v _} _ ↦ False.elim (by simpa using v.2)⟩
  have hne : colSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, hemp_col⟩⟩
  obtain ⟨U, hU_mem, hU_sup⟩ := Finset.exists_mem_eq_sup colSets hne Finset.card
  exact ⟨U, (Finset.mem_filter.mp hU_mem).2, hU_sup.symm⟩

private lemma hasBoundedDifferences_maxColorableCard {n q₀ : ℕ} :
    ProbabilityTheory.MartingaleConc.HasBoundedDifferences (fun _ : Fin n ↦ (1 : ℝ))
      (fun x : ∀ v : Fin n, VertexSlice n v ↦ (maxColorableCard q₀ (graphFromExposure x) : ℝ)) := by
  classical
  rw [ProbabilityTheory.MartingaleConc.hasBoundedDifferences_iff_update]
  intro v₀ x y
  have step_le : ∀ (z₁ z₂ : ∀ v : Fin n, VertexSlice n v),
      (∀ v, v ≠ v₀ → z₁ v = z₂ v) →
      maxColorableCard q₀ (graphFromExposure z₁) ≤
        maxColorableCard q₀ (graphFromExposure z₂) + 1 := by
    intro z₁ z₂ hagree
    obtain ⟨U, hU_col, hU_card⟩ :=
      exists_induce_colorable_eq_maxColorableCard (q₀ := q₀) (graphFromExposure z₁)
    let U' := U.erase v₀
    have hEq_ind : (graphFromExposure z₁).induce (U' : Set (Fin n)) =
        (graphFromExposure z₂).induce (U' : Set (Fin n)) := by
      ext a b
      have ha_ne : a.1 ≠ v₀ := (Finset.mem_erase.mp a.2).1
      have hb_ne : b.1 ≠ v₀ := (Finset.mem_erase.mp b.2).1
      change (graphFromExposure z₁).Adj a.1 b.1 ↔ (graphFromExposure z₂).Adj a.1 b.1
      dsimp only [graphFromExposure]
      split_ifs with h1 h2
      · rw [hagree b.1 hb_ne]
      · rw [hagree a.1 ha_ne]
      · rfl
    have hU'_col : ((graphFromExposure z₂).induce (U' : Set (Fin n))).Colorable q₀ := by
      rw [← hEq_ind]
      obtain ⟨C⟩ := hU_col
      exact ⟨_root_.SimpleGraph.Coloring.mk
        (fun w ↦ C ⟨w.1, Finset.erase_subset v₀ U w.2⟩)
        fun hadj ↦ C.valid hadj⟩
    have hle := card_le_maxColorableCard hU'_col
    have herase : #U ≤ #U' + 1 := by
      dsimp only [U']
      by_cases hv : v₀ ∈ U
      · rw [Finset.card_erase_of_mem hv]; omega
      · rw [Finset.erase_eq_of_notMem hv]; omega
    omega
  have h1 : (maxColorableCard q₀ (graphFromExposure (Function.update x v₀ y)) : ℝ) ≤
      (maxColorableCard q₀ (graphFromExposure x) : ℝ) + 1 := by
    exact_mod_cast step_le (Function.update x v₀ y) x fun v hv ↦ Function.update_of_ne hv y x
  have h2 : (maxColorableCard q₀ (graphFromExposure x) : ℝ) ≤
      (maxColorableCard q₀ (graphFromExposure (Function.update x v₀ y)) : ℝ) + 1 := by
    exact_mod_cast step_le x (Function.update x v₀ y) fun v hv ↦ (Function.update_of_ne hv y x).symm
  rw [abs_le]; constructor <;> linarith

private lemma colorable_add_of_induce_compl {n a b : ℕ} {G : _root_.SimpleGraph (Fin n)}
    (U : Finset (Fin n))
    (ha : (G.induce (U : Set (Fin n))).Colorable a)
    (hb : (G.induce ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n))).Colorable b) :
    G.Colorable (a + b) := by
  classical
  obtain ⟨Ca⟩ := ha
  obtain ⟨Cb⟩ := hb
  refine ⟨_root_.SimpleGraph.Coloring.mk
    (fun v ↦
      if hv : v ∈ U then finSumFinEquiv (Sum.inl (Ca ⟨v, hv⟩))
      else finSumFinEquiv (Sum.inr (Cb ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)))
    fun {u v} hadj heq ↦ ?_⟩
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp only [hu, hv, ↓reduceDIte] at heq
  · exact Ca.valid (show (G.induce (U : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
      (Sum.inl.inj (finSumFinEquiv.injective heq))
  · cases finSumFinEquiv.injective heq
  · cases finSumFinEquiv.injective heq
  · exact Cb.valid
      (show (G.induce ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n))).Adj
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ from hadj)
      (Sum.inr.inj (finSumFinEquiv.injective heq))

private lemma sparse_mcdiarmid_rate_bounds {n q₀ k₀ : ℕ} {q_val d L b c_ε t : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hq_pos : 0 < q_val) (hd_def : d = (n : ℝ) * q_val)
    (hd_pos : 0 < d) (hlogd_pos : 0 < Real.log d) (hL200 : 200 ≤ L)
    (hexpL : Real.exp L = (n : ℝ)) (hlogd_le_L : Real.log d ≤ L)
    (hq_dense : q_val < L⁻¹ ^ 4) (hb_pos : 0 < b) (hb_lo : q_val ≤ b)
    (hc_ε_pos : 0 < c_ε) (hL_c1 : 36 / c_ε ≤ L) (hL_c2 : 192 / c_ε ≤ L)
    (hlogd_c : 3932160 / c_ε ≤ Real.log d)
    (hq_nb : (n : ℝ) * b / (2 * Real.log d) ≤ (q₀ : ℝ))
    (hq₀_le_3d : (q₀ : ℝ) ≤ 3 * d / Real.log d) (hk₀_le_div : (k₀ : ℝ) ≤ (n : ℝ) / (q₀ : ℝ))
    (h2t2_lo : c_ε * ((n : ℝ) / (Real.log d) ^ 2) ≤ 2 * t ^ 2 / (n : ℝ)) :
    3 * (q₀ : ℝ) * L + 2048 * b * (k₀ : ℝ) ^ 2 + 1 < 2 * t ^ 2 / (n : ℝ) ∧
      L ≤ 2 * t ^ 2 / (n : ℝ) := by
  have hL_pos : 0 < L := by linarith
  have hp4_L := pow_div_factorial_le_exp_aux hL_pos.le 4
  rw [hexpL, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hp4_L
  have hL_part : L ≤ (c_ε / 8) * ((n : ℝ) / (Real.log d) ^ 2) := by
    have h1 : L ≤ (c_ε / 8) * ((n : ℝ) / L ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hm1 := (div_le_iff₀ hc_ε_pos).mp hL_c2
      have hm2 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hp4_L
      have hm3 := mul_le_mul_of_nonneg_right hm1 (pow_nonneg hL_pos.le 3)
      have hid1 : 192 / c_ε * c_ε * L ^ 3 = 192 * L ^ 3 := by field_simp [hc_ε_pos.ne']
      have hid2 : L * c_ε * L ^ 3 = c_ε * L ^ 4 := by ring
      have hm4 := mul_le_mul_of_nonneg_left hm2 hc_ε_pos.le
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact div_le_div_of_nonneg_left hn_pos.le (by positivity)
      (pow_le_pow_left₀ hlogd_pos.le hlogd_le_L 2)
  have h1_part : 1 < (c_ε / 8) * ((n : ℝ) / (Real.log d) ^ 2) :=
    (by linarith : (1 : ℝ) < L).trans_le hL_part
  have hq₀L_part : 3 * (q₀ : ℝ) * L ≤ (c_ε / 4) * ((n : ℝ) / (Real.log d) ^ 2) := by
    have h1 : 3 * (q₀ : ℝ) * L ≤
        (9 * q_val * L * Real.log d) * ((n : ℝ) / (Real.log d) ^ 2) := by
      calc 3 * (q₀ : ℝ) * L ≤ 3 * (3 * d / Real.log d) * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq₀_le_3d (by norm_num)) hL_pos.le
        _ = (9 * q_val * L * Real.log d) * ((n : ℝ) / (Real.log d) ^ 2) := by
            rw [hd_def]; field_simp [hlogd_pos.ne']; ring
    have h2 : 9 * q_val * L * Real.log d ≤ c_ε / 4 := by
      have hq_L : q_val * L * Real.log d ≤ 1 / L ^ 2 := by
        calc q_val * L * Real.log d
            ≤ L⁻¹ ^ 4 * L * L :=
              mul_le_mul (mul_le_mul_of_nonneg_right hq_dense.le hL_pos.le)
                hlogd_le_L hlogd_pos.le (by positivity)
          _ = 1 / L ^ 2 := by field_simp [hL_pos.ne']
      calc 9 * q_val * L * Real.log d
          = 9 * (q_val * L * Real.log d) := by ring
        _ ≤ 9 * (1 / L ^ 2) := mul_le_mul_of_nonneg_left hq_L (by norm_num)
        _ = 9 / L ^ 2 := by ring
        _ ≤ 9 / L := div_le_div_of_nonneg_left (by norm_num) hL_pos
            (by rw [sq]; exact le_mul_of_one_le_right hL_pos.le (by linarith))
        _ ≤ c_ε / 4 := by
            rw [div_le_div_iff₀ hL_pos (by norm_num)]
            have := (div_le_iff₀ hc_ε_pos).mp hL_c1
            linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hbk2_part : 2048 * b * (k₀ : ℝ) ^ 2 ≤
      (c_ε / 4) * ((n : ℝ) / (Real.log d) ^ 2) := by
    have hk_ub : (k₀ : ℝ) ≤ 2 * Real.log d / b := by
      refine hk₀_le_div.trans ?_
      calc (n : ℝ) / (q₀ : ℝ)
          ≤ (n : ℝ) / ((n : ℝ) * b / (2 * Real.log d)) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hq_nb
        _ = 2 * Real.log d / b := by field_simp [hn_pos.ne', hb_pos.ne', hlogd_pos.ne']
    have h1 : 2048 * b * (k₀ : ℝ) ^ 2 ≤
        (8192 * (Real.log d) ^ 4 / d) * ((n : ℝ) / (Real.log d) ^ 2) := by
      calc 2048 * b * (k₀ : ℝ) ^ 2
          ≤ 2048 * b * (2 * Real.log d / b) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg k₀) hk_ub 2) (by positivity)
        _ = 8192 * (Real.log d) ^ 2 / b := by field_simp [hb_pos.ne']; ring
        _ ≤ 8192 * (Real.log d) ^ 2 / q_val :=
            div_le_div_of_nonneg_left (by positivity) hq_pos hb_lo
        _ = (8192 * (Real.log d) ^ 4 / d) * ((n : ℝ) / (Real.log d) ^ 2) := by
            rw [hd_def]; field_simp [hq_pos.ne', hn_pos.ne', hlogd_pos.ne']
    have hp5_d := pow_div_factorial_le_exp_aux hlogd_pos.le 5
    rw [Real.exp_log hd_pos, show ((5 : ℕ).factorial : ℝ) = 120 by norm_num] at hp5_d
    have h2 : 8192 * (Real.log d) ^ 4 / d ≤ c_ε / 4 := by
      have hd1 : 8192 * (Real.log d) ^ 4 / d ≤ 983040 / Real.log d := by
        rw [div_le_div_iff₀ hd_pos hlogd_pos]
        have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mp hp5_d
        have hid : (Real.log d) ^ 4 * Real.log d = (Real.log d) ^ 5 := by ring
        linarith
      refine hd1.trans ?_
      rw [div_le_div_iff₀ hlogd_pos (by norm_num)]
      have hm := (div_le_iff₀ hc_ε_pos).mp hlogd_c
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hpos_nd : 0 < c_ε * ((n : ℝ) / (Real.log d) ^ 2) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma shamir_spencer_mcdiarmid_step {n q₀ n' : ℕ} (hn'_le_n : n' ≤ n)
    (q : unitInterval) {L t R : ℝ} (hexpL : Real.exp L = (n : ℝ)) (ht_nn : 0 ≤ t)
    (hrate_lt : R < 2 * t ^ 2 / (n : ℝ) ∧ L ≤ 2 * t ^ 2 / (n : ℝ))
    (hpz : Real.exp (-R) ≤ (G(Fin n', q)).real {H : _root_.SimpleGraph (Fin n') | H.Colorable q₀}) :
    (G(Fin n, q)).real
      {G : _root_.SimpleGraph (Fin n) |
        (maxColorableCard q₀ G : ℝ) ≤ (n' : ℝ) - 2 * t} ≤ 1 / (n : ℝ) := by
  let f_obs : (∀ v : Fin n, VertexSlice n v) → ℝ :=
    fun x ↦ (maxColorableCard q₀ (graphFromExposure x) : ℝ)
  have hf_meas : Measurable f_obs := measurable_of_pi_vertexSlice f_obs
  have hf_bd := hasBoundedDifferences_maxColorableCard (n := n) (q₀ := q₀)
  have hX_meas : ∀ v : Fin n, Measurable (vertexExposure (n := n) v) := measurable_vertexExposure
  have hX_indep := iIndepFun_vertexExposure (n := n) q
  have hZ_eq : ∀ G : _root_.SimpleGraph (Fin n),
      f_obs (fun v ↦ vertexExposure v G) = (maxColorableCard q₀ G : ℝ) := fun G ↦ by
    dsimp [f_obs]; rw [graphFromExposure_vertexExposure]
  have hsum_c : (∑ _v : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  obtain ⟨μ_Z, hμ_Z_def⟩ : ∃ x : ℝ,
      x = ∫ G, f_obs (fun v ↦ vertexExposure v G) ∂G(Fin n, q) := ⟨_, rfl⟩
  have hμ_Z_gt : (n' : ℝ) - t < μ_Z := by
    by_contra! hle_μ
    let emb_n' := Fin.castLEEmb hn'_le_n
    have hmp_emb := _root_.SimpleGraph.measurePreserving_comap_embedding_binomialRandom emb_n' q
    let E_col : Set (_root_.SimpleGraph (Fin n)) :=
      (_root_.SimpleGraph.comap emb_n') ⁻¹' {H : _root_.SimpleGraph (Fin n') | H.Colorable q₀}
    have hprob_E : (G(Fin n, q)).real E_col =
        (G(Fin n', q)).real {H : _root_.SimpleGraph (Fin n') | H.Colorable q₀} := by
      rw [measureReal_def, measureReal_def,
        hmp_emb.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
    have hsub_E : E_col ⊆
        {G : _root_.SimpleGraph (Fin n) | t ≤ f_obs (fun v ↦ vertexExposure v G) - μ_Z} := by
      intro G hG
      obtain ⟨C_sub⟩ := hG
      let U₀ : Finset (Fin n) := Finset.univ.map emb_n'
      have hU₀_card : #U₀ = n' := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hmem_lt : ∀ w : U₀, w.1.1 < n' := fun w ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp w.2
        exact (congrArg Fin.val hi.symm) ▸ i.2
      have hU₀_col : (G.induce (U₀ : Set (Fin n))).Colorable q₀ := by
        refine ⟨_root_.SimpleGraph.Coloring.mk (fun v ↦ C_sub ⟨v.1.1, hmem_lt v⟩)
          fun {u v} hadj heq ↦ ?_⟩
        have hadj' : (G.comap emb_n').Adj ⟨u.1.1, hmem_lt u⟩ ⟨v.1.1, hmem_lt v⟩ := by
          change G.Adj (emb_n' ⟨u.1.1, hmem_lt u⟩) (emb_n' ⟨v.1.1, hmem_lt v⟩)
          have hu_eq : emb_n' ⟨u.1.1, hmem_lt u⟩ = u.1 := Fin.ext rfl
          have hv_eq : emb_n' ⟨v.1.1, hmem_lt v⟩ = v.1 := Fin.ext rfl
          rwa [hu_eq, hv_eq]
        exact C_sub.valid hadj' heq
      have hle_Z : (n' : ℝ) ≤ f_obs (fun v ↦ vertexExposure v G) := by
        rw [hZ_eq, ← hU₀_card]
        exact_mod_cast card_le_maxColorableCard hU₀_col
      simp only [Set.mem_ofPred_eq]
      linarith
    have hmcd_up := ProbabilityTheory.MartingaleConc.mcdiarmid_ge
      hX_meas hX_indep hf_meas hf_bd ht_nn
    rw [← hμ_Z_def, hsum_c] at hmcd_up
    have hle_exp : (G(Fin n, q)).real E_col ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
      (measureReal_mono (μ := G(Fin n, q)) hsub_E (measure_ne_top _ _)).trans hmcd_up
    rw [hprob_E] at hle_exp
    have hlt_exp : Real.exp (-2 * t ^ 2 / (n : ℝ)) < Real.exp (-R) := by
      rw [show -2 * t ^ 2 / (n : ℝ) = -(2 * t ^ 2 / (n : ℝ)) by ring]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hrate_lt.1)
    exact not_lt_of_ge (hpz.trans hle_exp) hlt_exp
  have hsub_lo : {G : _root_.SimpleGraph (Fin n) |
      (maxColorableCard q₀ G : ℝ) ≤ (n' : ℝ) - 2 * t} ⊆
      {G | f_obs (fun v ↦ vertexExposure v G) - μ_Z ≤ -t} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hZ_eq]
    linarith
  have hmcd := ProbabilityTheory.MartingaleConc.mcdiarmid_le_neg
    hX_meas hX_indep hf_meas hf_bd ht_nn
  rw [← hμ_Z_def, hsum_c] at hmcd
  refine (measureReal_mono (μ := G(Fin n, q)) hsub_lo (measure_ne_top _ _)).trans (hmcd.trans ?_)
  calc Real.exp (-2 * t ^ 2 / (n : ℝ))
      ≤ Real.exp (-L) := by
        rw [show -2 * t ^ 2 / (n : ℝ) = -(2 * t ^ 2 / (n : ℝ)) by ring]
        exact Real.exp_le_exp.mpr (by linarith [hrate_lt.2])
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, hexpL, one_div]

private lemma balanced_second_moment_colorable_lower_sparse {q₀ k₀ n' : ℕ}
    (hq₀1 : 1 ≤ q₀) (hk₀1 : 1 ≤ k₀) (hn' : n' = q₀ * k₀) (q : unitInterval) {b L d δ : ℝ}
    (h1q_exp : 1 - (q : ℝ) = Real.exp (-b)) (hb_pos : 0 < b) (hb_small : b ≤ 2 / L ^ 4)
    (hL200 : 200 ≤ L) (hd_pos : 0 < d) (hlogd_pos : 0 < Real.log d) (hδ_nn : 0 ≤ δ)
    (hbk_le : b * (k₀ : ℝ) / 2 ≤ (1 - δ) * Real.log d) (hq₀_lo : d / (2 * Real.log d) ≤ (q₀ : ℝ))
    (hq₀_hi_exp : (q₀ : ℝ) ≤ Real.exp L) (hk₀_hi_exp : (k₀ : ℝ) ≤ Real.exp L)
    (hlogd_decay : 8 * (Real.log d) ^ 2 * Real.exp (-δ * Real.log d) ≤ 1 / 2) :
    Real.exp (-(3 * (q₀ : ℝ) * L + 2048 * b * (k₀ : ℝ) ^ 2 + 1)) ≤
      (G(Fin n', q)).real {H : _root_.SimpleGraph (Fin n') | H.Colorable q₀} := by
  have hL_pos : 0 < L := by linarith
  have hbt : b * (4 * Real.log (q₀ : ℝ) + 3) ^ 2 ≤ 1 := by
    have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀1)
    have hlogq_le : Real.log (q₀ : ℝ) ≤ L :=
      (Real.log_le_log (Nat.cast_pos.mpr hq₀1) hq₀_hi_exp).trans_eq (Real.log_exp L)
    have h1 := mul_le_mul hb_small (pow_le_pow_left₀ (by linarith)
      (show 4 * Real.log (q₀ : ℝ) + 3 ≤ 5 * L by linarith) 2) (by positivity) (by positivity)
    have h2 : 2 / L ^ 4 * (5 * L) ^ 2 = 50 / L ^ 2 := by field_simp [hL_pos.ne']; ring
    have h3 : (50 : ℝ) ≤ L ^ 2 :=
      (by norm_num : (50 : ℝ) ≤ 200 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hL200 2)
    exact h1.trans (h2 ▸ (div_le_one (by positivity)).mpr h3)
  have hbo : Real.exp 1 * (b * (k₀ : ℝ) / 2) * Real.exp (b * (k₀ : ℝ) / 2) ≤ (q₀ : ℝ) / 2 := by
    have hbk_log : b * (k₀ : ℝ) / 2 ≤ Real.log d :=
      hbk_le.trans (mul_le_of_le_one_left hlogd_pos.le (by linarith))
    have hexp_bk : Real.exp (b * (k₀ : ℝ) / 2) ≤ d * Real.exp (-δ * Real.log d) := by
      refine (Real.exp_le_exp.mpr hbk_le).trans_eq ?_
      rw [show (1 - δ) * Real.log d = Real.log d + (-δ * Real.log d) by ring,
        Real.exp_add, Real.exp_log hd_pos]
    have h1 : Real.exp 1 * (b * (k₀ : ℝ) / 2) * Real.exp (b * (k₀ : ℝ) / 2) ≤
        4 * Real.log d * (d * Real.exp (-δ * Real.log d)) :=
      mul_le_mul (mul_le_mul (by linarith [Real.exp_one_lt_d9]) hbk_log (by positivity)
        (by norm_num)) hexp_bk (by positivity) (by positivity)
    have h2 : 4 * Real.log d * (d * Real.exp (-δ * Real.log d)) =
        (d / (4 * Real.log d)) * (16 * (Real.log d) ^ 2 * Real.exp (-δ * Real.log d)) := by
      field_simp [hlogd_pos.ne']; ring
    exact h1.trans (h2 ▸ (mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (by linarith [show d / (4 * Real.log d) = (d / (2 * Real.log d)) / 2 by ring]))
  refine (?_ : Real.exp (-(3 * (q₀ : ℝ) * L + 2048 * b * (k₀ : ℝ) ^ 2 + 1)) ≤ _).trans
    (balanced_second_moment_colorable_lower hq₀1 hk₀1 hn' q h1q_exp hb_pos hbt hbo)
  rw [Real.exp_neg, show 3 * (q₀ : ℝ) * L + 2048 * b * (k₀ : ℝ) ^ 2 + 1 =
    3 * (q₀ : ℝ) * L + (2048 * b * (k₀ : ℝ) ^ 2 + 1) by ring, Real.exp_add]
  refine inv_anti₀ (by positivity) (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · have hek : Real.exp 1 * (k₀ : ℝ) ≤ Real.exp (3 / 2 * L) :=
      (mul_le_mul_of_nonneg_left hk₀_hi_exp (by positivity)).trans
        ((Real.exp_add 1 L).symm.trans_le (Real.exp_le_exp.mpr (by linarith)))
    exact (pow_le_pow_left₀ (by positivity) hek (2 * q₀)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  · have he4 : 2 * Real.exp 4 ≤ 2048 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]]
      have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_27_div_8 4
      linarith [show (27 / 8 : ℝ) ^ 4 ≤ 1024 by norm_num]
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right he4 (show 0 ≤ b * (k₀ : ℝ) ^ 2 by positivity)
    linarith [show 2 * Real.exp 4 * b * (k₀ : ℝ) ^ 2 = (2 * Real.exp 4) * (b * (k₀ : ℝ) ^ 2) by
      ring, show 2048 * b * (k₀ : ℝ) ^ 2 = 2048 * (b * (k₀ : ℝ) ^ 2) by ring]

/-- **Bollobás–Matula–Kučera–Łuczak unified chromatic-number upper bound**: for any `0 < c₀ < 1`,
if `p n ≤ 1 - c₀` eventually and `n * p n → +∞`, then for every `ε > 0`, the `G(Fin n, p n)`
probability that `G.chromaticNumber ≤ (1 + ε) * (n * (-log (1 - p n)) / (2 * log (n * p n)))`
converges to `1`. -/
theorem tendsto_binomialRandom_real_chromaticNumber_le {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1)
    (p : ℕ → unitInterval) (hp_hi : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 - c₀)
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (G(Fin n, p n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ))))})
      Filter.atTop (nhds 1) := by
  obtain ⟨ε', hε'_def⟩ : ∃ x : ℝ, x = min ε (1 / 4) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'_def]; exact lt_min hε (by norm_num)
  have hε'1 : ε' < 1 / 2 := by rw [hε'_def]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε := by rw [hε'_def]; exact min_le_left _ _
  obtain ⟨N_dense, hN_dense⟩ :=
    exists_dense_binomialRandom_chromaticNumber_upper_tail hc₀ hc₁ hε'0 hε'1
  obtain ⟨D₁, hD₁_200, h_small_col⟩ := exists_sparse_small_subgraph_colorable hε'0 hε'1
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = ε' / 8 := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hδ_lt : δ < 1 / 16 := by rw [hδ_def]; linarith
  obtain ⟨c_ε, hc_ε_def⟩ : ∃ x : ℝ, x = ε' ^ 2 / 32768 := ⟨_, rfl⟩
  have hc_ε_pos : 0 < c_ε := by rw [hc_ε_def]; positivity
  let D₀ : ℝ := max D₁ (Real.exp (max (96 / δ ^ 3) (max (3932160 / c_ε) (24 / ε'))))
  let L₀ : ℝ := max 200 (max (36 / c_ε) (max (192 / c_ε) (256 / ε')))
  have hL_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfail_zero : Tendsto
      (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 + ε') * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
              (2 * Real.log ((n : ℝ) * (p n : ℝ)))) < (G.chromaticNumber.toNat : ℝ)})
      atTop (nhds 0) := by
    have hmaj : Tendsto
        (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ)) + 1 / (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ))) atTop (nhds 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnp
      have h2 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) := by
        simpa [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmaj
    filter_upwards [eventually_ge_atTop (max N_dense 16), hp_hi,
      hnp.eventually_ge_atTop D₀, hL_top.eventually_ge_atTop L₀] with
      n hn_ge hp_le hd_ge hL_ge
    obtain ⟨d, hd_def⟩ : ∃ x : ℝ, x = (n : ℝ) * (p n : ℝ) := ⟨_, rfl⟩
    rw [← hd_def] at hd_ge ⊢
    have hd_D₁ : D₁ ≤ d := (le_max_left _ _).trans hd_ge
    have hd_200 : 200 ≤ d := hD₁_200.trans hd_D₁
    have hd_pos : 0 < d := by linarith
    by_cases hq_dense : (Real.log (n : ℝ))⁻¹ ^ 4 ≤ (p n : ℝ)
    · have hd_dense := hN_dense n ((le_max_left _ _).trans hn_ge) (p n) hq_dense hp_le
      rw [← hd_def] at hd_dense
      exact hd_dense.trans (by linarith [show 0 ≤ 1 / d by positivity])
    · push Not at hq_dense
      obtain ⟨L, hL_def⟩ : ∃ x : ℝ, x = Real.log (n : ℝ) := ⟨_, rfl⟩
      rw [← hL_def] at hq_dense hL_ge
      have hL200 : 200 ≤ L := (le_max_left _ _).trans hL_ge
      have hL_pos : 0 < L := by linarith
      have hL_c1 : 36 / c_ε ≤ L :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
      have hL_c2 : 192 / c_ε ≤ L :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
      have hL_ε : 256 / ε' ≤ L :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
      have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 16) ((le_max_right _ _).trans hn_ge)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hexpL : Real.exp L = (n : ℝ) := by rw [hL_def]; exact Real.exp_log hn_pos
      have hq_pos : 0 < (p n : ℝ) := by
        by_contra! hle
        have h0 : (p n : ℝ) = 0 := le_antisymm hle (unitInterval.nonneg (p n))
        rw [hd_def, h0, mul_zero] at hd_200; linarith
      have hq_half : (p n : ℝ) ≤ 1 / 2 := by
        have : L⁻¹ ^ 4 ≤ (200 : ℝ)⁻¹ ^ 4 :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hL200) 4
        linarith [show (200 : ℝ)⁻¹ ^ 4 ≤ 1 / 2 by norm_num]
      obtain ⟨b, hb_def⟩ : ∃ x : ℝ, x = -Real.log (1 - (p n : ℝ)) := ⟨_, rfl⟩
      rw [← hb_def]
      have h1q_pos : 0 < 1 - (p n : ℝ) := by linarith
      have h1q_exp : 1 - (p n : ℝ) = Real.exp (-b) := by
        rw [hb_def, neg_neg, Real.exp_log h1q_pos]
      have hb_bds := neg_log_one_sub_bounds (unitInterval.nonneg (p n)) hq_half
      rw [← hb_def] at hb_bds
      have hb_pos : 0 < b := lt_of_lt_of_le hq_pos hb_bds.1
      have hb_small : b ≤ 2 / L ^ 4 := by
        have h1 : 2 * (p n : ℝ) ≤ 2 * L⁻¹ ^ 4 := by linarith
        exact hb_bds.2.trans (h1.trans_eq (by ring))
      have hd_exp : Real.exp (max (96 / δ ^ 3) (max (3932160 / c_ε) (24 / ε'))) ≤ d :=
        (le_max_right _ _).trans hd_ge
      have hlogd_max : max (96 / δ ^ 3) (max (3932160 / c_ε) (24 / ε')) ≤ Real.log d :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hd_exp)
      have hlogd_δ : 96 / δ ^ 3 ≤ Real.log d := (le_max_left _ _).trans hlogd_max
      have hlogd_c : 3932160 / c_ε ≤ Real.log d :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hlogd_max)
      have hlogd_ε : 24 / ε' ≤ Real.log d :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hlogd_max)
      have hlogd_ge2 : 2 ≤ Real.log d := by
        have : (2 : ℝ) ≤ 24 / ε' := by rw [le_div_iff₀ hε'0]; linarith
        linarith
      have hlogd_pos : 0 < Real.log d := by linarith
      have hd_le_n : d ≤ (n : ℝ) := by
        rw [hd_def]; exact mul_le_of_le_one_right hn_pos.le (unitInterval.le_one (p n))
      have hlogd_le_L : Real.log d ≤ L := by
        rw [hL_def]; exact Real.log_le_log hd_pos hd_le_n
      have hlogd_decay : 8 * (Real.log d) ^ 2 * Real.exp (-δ * Real.log d) ≤ 1 / 2 := by
        have hp3 := pow_div_factorial_le_exp_aux (show 0 ≤ δ * Real.log d by positivity) 3
        rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hp3
        have hexp_inv : Real.exp (-δ * Real.log d) ≤ 6 / (δ * Real.log d) ^ 3 := by
          rw [show -δ * Real.log d = -(δ * Real.log d) by ring, Real.exp_neg, ← one_div,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          linarith
        calc 8 * (Real.log d) ^ 2 * Real.exp (-δ * Real.log d)
            ≤ 8 * (Real.log d) ^ 2 * (6 / (δ * Real.log d) ^ 3) :=
              mul_le_mul_of_nonneg_left hexp_inv (by positivity)
          _ = 48 / (δ ^ 3 * Real.log d) := by
              rw [mul_pow]; field_simp [hδ_pos.ne', hlogd_pos.ne']; ring
          _ ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              have hm := (div_le_iff₀ (pow_pos hδ_pos 3)).mp hlogd_δ
              linarith
      obtain ⟨s_max, hs_max_def⟩ : ∃ m : ℕ, m = ⌊ε' * (n : ℝ) / (32 * Real.log d)⌋₊ := ⟨_, rfl⟩
      obtain ⟨r, hr_def⟩ : ∃ m : ℕ, m = ⌈ε' * d / (8 * Real.log d)⌉₊ := ⟨_, rfl⟩
      obtain ⟨q₀, hq₀_def⟩ : ∃ m : ℕ,
          m = ⌈(1 + 2 * δ) * ((n : ℝ) * b / (2 * Real.log d))⌉₊ := ⟨_, rfl⟩
      obtain ⟨k₀, hk₀_def⟩ : ∃ m : ℕ, m = n / q₀ := ⟨_, rfl⟩
      obtain ⟨n', hn'_def⟩ : ∃ m : ℕ, m = q₀ * k₀ := ⟨_, rfl⟩
      have hnb_ge_d : d ≤ (n : ℝ) * b := by
        rw [hd_def]; exact mul_le_mul_of_nonneg_left hb_bds.1 hn_pos.le
      have hnb_le_2d : (n : ℝ) * b ≤ 2 * d := by
        rw [hd_def]; linarith [mul_le_mul_of_nonneg_left hb_bds.2 hn_pos.le]
      have hd_div_log_big : 24 / ε' ≤ d / (2 * Real.log d) := by
        have hp2 : (Real.log d) ^ 2 / 2 ≤ d := by
          simpa [Real.exp_log hd_pos] using pow_div_factorial_le_exp_aux hlogd_pos.le 2
        have h1 : Real.log d / 4 ≤ d / (2 * Real.log d) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith [show Real.log d * (2 * Real.log d) = 4 * ((Real.log d) ^ 2 / 2) by ring]
        have hδ3_le : δ ^ 3 ≤ ε' / 8 :=
          (pow_le_pow_of_le_one hδ_pos.le (by linarith) (by decide : 1 ≤ 3)).trans_eq
            (by rw [pow_one, hδ_def])
        have h96_ε : 96 / ε' ≤ Real.log d :=
          (div_le_div_of_nonneg_right (by norm_num : (96 : ℝ) ≤ 768) hε'0.le).trans
            (((show 96 / (ε' / 8) = 768 / ε' by ring) ▸
              div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ_pos 3) hδ3_le).trans hlogd_δ)
        linarith [show 96 / ε' = 4 * (24 / ε') by ring]
      have hq₀_ge_frac : (1 + 2 * δ) * ((n : ℝ) * b / (2 * Real.log d)) ≤ (q₀ : ℝ) :=
        hq₀_def ▸ Nat.le_ceil _
      have hq_nb : (n : ℝ) * b / (2 * Real.log d) ≤ (q₀ : ℝ) :=
        (le_mul_of_one_le_left (by positivity) (by linarith)).trans hq₀_ge_frac
      have hq₀_lo : d / (2 * Real.log d) ≤ (q₀ : ℝ) :=
        (div_le_div_of_nonneg_right hnb_ge_d (by positivity)).trans hq_nb
      have hq₀1 : 1 ≤ q₀ := by
        exact_mod_cast ((le_div_iff₀ hε'0).mpr (by linarith) : (1 : ℝ) ≤ 24 / ε').trans
          (hd_div_log_big.trans hq₀_lo)
      have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀1
      have hq₀_le_3d : (q₀ : ℝ) ≤ 3 * d / Real.log d := by
        have hcl : (q₀ : ℝ) < (1 + 2 * δ) * ((n : ℝ) * b / (2 * Real.log d)) + 1 :=
          hq₀_def ▸ Nat.ceil_lt_add_one (by positivity)
        have h2d : (1 + 2 * δ) * ((n : ℝ) * b / (2 * Real.log d)) ≤ 2 * d / Real.log d :=
          (mul_le_mul (by linarith) (div_le_div_of_nonneg_right hnb_le_2d (by positivity))
            (by positivity) zero_le_two).trans_eq (by field_simp [hlogd_pos.ne'])
        have h1_le : 1 ≤ d / Real.log d :=
          ((le_div_iff₀ hε'0).mpr (by linarith) : (1 : ℝ) ≤ 24 / ε').trans
            (hd_div_log_big.trans (div_le_div_of_nonneg_left hd_pos.le hlogd_pos (by linarith)))
        linarith [show 2 * d / Real.log d + d / Real.log d = 3 * d / Real.log d by ring]
      have hq₀_le_nL3 : (q₀ : ℝ) ≤ 3 * (n : ℝ) / L ^ 4 := by
        have hd_lt : d ≤ (n : ℝ) / L ^ 4 := by
          rw [hd_def, div_eq_mul_inv, ← inv_pow]
          exact mul_le_mul_of_nonneg_left hq_dense.le hn_pos.le
        calc (q₀ : ℝ) ≤ 3 * d / Real.log d := hq₀_le_3d
          _ ≤ 3 * d / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
          _ ≤ 3 * (n : ℝ) / L ^ 4 := by
            linarith [show 3 * ((n : ℝ) / L ^ 4) = 3 * (n : ℝ) / L ^ 4 by ring]
      have hq₀_hi_exp : (q₀ : ℝ) ≤ Real.exp L := by
        rw [hexpL]
        have hL4 : (3 : ℝ) ≤ L ^ 4 :=
          (by norm_num : (3 : ℝ) ≤ 200 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hL200 4)
        rw [le_div_iff₀ (by positivity)] at hq₀_le_nL3
        linarith [mul_le_mul_of_nonneg_left hL4 hq₀_pos.le]
      have hk₀_le_div : (k₀ : ℝ) ≤ (n : ℝ) / (q₀ : ℝ) := by
        rw [le_div_iff₀ hq₀_pos, hk₀_def]; exact_mod_cast Nat.div_mul_le_self n q₀
      have hk₀1 : 1 ≤ k₀ := by
        rw [hk₀_def]; refine (Nat.le_div_iff_mul_le hq₀1).mpr ?_
        simpa using (show q₀ ≤ n by exact_mod_cast hq₀_hi_exp.trans_eq hexpL)
      have hk₀_hi_exp : (k₀ : ℝ) ≤ Real.exp L := by
        rw [hexpL]; exact_mod_cast (hk₀_def ▸ Nat.div_le_self n q₀)
      have hbk_le : b * (k₀ : ℝ) / 2 ≤ (1 - δ) * Real.log d := by
        have h1 : (k₀ : ℝ) ≤ 2 * Real.log d / ((1 + 2 * δ) * b) := by
          refine hk₀_le_div.trans ?_
          calc (n : ℝ) / (q₀ : ℝ)
              ≤ (n : ℝ) / ((1 + 2 * δ) * ((n : ℝ) * b / (2 * Real.log d))) :=
                div_le_div_of_nonneg_left hn_pos.le (by positivity) hq₀_ge_frac
            _ = 2 * Real.log d / ((1 + 2 * δ) * b) := by
                field_simp [hn_pos.ne', hb_pos.ne', hlogd_pos.ne',
                  (show 1 + 2 * δ ≠ 0 by linarith)]
        have h2 : b * (k₀ : ℝ) / 2 ≤ Real.log d / (1 + 2 * δ) := by
          have hm := mul_le_mul_of_nonneg_left h1 hb_pos.le
          have hrw : b * (2 * Real.log d / ((1 + 2 * δ) * b)) =
              2 * (Real.log d / (1 + 2 * δ)) := by
            field_simp [hb_pos.ne', (show 1 + 2 * δ ≠ 0 by linarith)]
          linarith
        refine h2.trans ?_
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ δ * (1 - 2 * δ) := mul_nonneg hδ_pos.le (by linarith)
        have hid : (1 - δ) * Real.log d * (1 + 2 * δ) =
            Real.log d * (1 + δ * (1 - 2 * δ)) := by ring
        linarith [mul_nonneg hlogd_pos.le hnn]
      have hn'_le_n : n' ≤ n := by
        rw [hn'_def, hk₀_def, mul_comm]
        exact Nat.div_mul_le_self n q₀
      have hn_sub_n' : n - n' < q₀ := by
        have hdiv := Nat.div_add_mod n q₀
        rw [← hk₀_def, ← hn'_def] at hdiv
        have hmod := Nat.mod_lt n hq₀1
        omega
      have hs_max_lo : ε' * (n : ℝ) / (64 * Real.log d) ≤ (s_max : ℝ) := by
        have h2_le : 2 ≤ ε' * (n : ℝ) / (32 * Real.log d) := by
          rw [le_div_iff₀ (by positivity)]
          have hp2 := pow_div_factorial_le_exp_aux hL_pos.le 2
          rw [hexpL, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hp2
          have h1 : 64 * L / ε' ≤ L ^ 2 / 2 := by
            have hm := mul_le_mul_of_nonneg_right hL_ε hL_pos.le
            have hrw : 256 / ε' * L = 4 * (64 * L / ε') := by ring
            linarith [sq_nonneg L, show L * L = L ^ 2 by ring]
          have h2 : 64 * Real.log d ≤ ε' * (n : ℝ) := by
            have := (div_le_iff₀ hε'0).mp (h1.trans hp2)
            have hm := mul_le_mul_of_nonneg_left hlogd_le_L (by norm_num : (0 : ℝ) ≤ 64)
            linarith
          linarith
        have hfl : ε' * (n : ℝ) / (32 * Real.log d) - 1 < (s_max : ℝ) := by
          have := hs_max_def ▸ Nat.lt_floor_add_one (ε' * (n : ℝ) / (32 * Real.log d))
          linarith
        have hhalf : ε' * (n : ℝ) / (64 * Real.log d) =
            (ε' * (n : ℝ) / (32 * Real.log d)) / 2 := by ring
        linarith
      obtain ⟨t, ht_def⟩ : ∃ x : ℝ, x = (s_max : ℝ) / 4 := ⟨_, rfl⟩
      have ht_nn : 0 ≤ t := by rw [ht_def]; positivity
      have h2t2_lo : c_ε * ((n : ℝ) / (Real.log d) ^ 2) ≤ 2 * t ^ 2 / (n : ℝ) := by
        have ht_lo : ε' * (n : ℝ) / (256 * Real.log d) ≤ t := by
          rw [ht_def]; linarith [show (ε' * (n : ℝ) / (64 * Real.log d)) / 4 =
            ε' * (n : ℝ) / (256 * Real.log d) by ring]
        calc c_ε * ((n : ℝ) / (Real.log d) ^ 2)
            = 2 * (ε' * (n : ℝ) / (256 * Real.log d)) ^ 2 / (n : ℝ) := by
              rw [hc_ε_def]; field_simp [hn_pos.ne', hlogd_pos.ne']; ring
          _ ≤ 2 * t ^ 2 / (n : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hn_pos.le
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) ht_lo 2) zero_le_two
      have hrate_lt := sparse_mcdiarmid_rate_bounds hn_pos hq_pos hd_def hd_pos hlogd_pos hL200
        hexpL hlogd_le_L hq_dense hb_pos hb_bds.1 hc_ε_pos hL_c1 hL_c2 hlogd_c hq_nb hq₀_le_3d
        hk₀_le_div h2t2_lo
      have hq₀_le_smax_half : (q₀ : ℝ) ≤ (s_max : ℝ) / 2 := by
        have h1 : 3 * (n : ℝ) / L ^ 4 ≤ ε' * (n : ℝ) / (128 * L) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp2 : 384 / ε' ≤ L ^ 3 := by
            have hL2 : 40000 ≤ L ^ 2 := by
              calc (40000 : ℝ) = 200 ^ 2 := by norm_num
                _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL200 2
            have hm := mul_le_mul hL_ε hL2 (by norm_num) (by positivity)
            have hpos384 : 0 < 384 / ε' := by positivity
            linarith [show 256 / ε' * 40000 = (80000 / 3) * (384 / ε') by ring,
              show L * L ^ 2 = L ^ 3 by ring]
          have hm := (div_le_iff₀ hε'0).mp hp2
          have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hn_pos.le hL_pos.le)
          linarith [show L ^ 3 * ε' * ((n : ℝ) * L) = ε' * (n : ℝ) * L ^ 4 by ring,
            show 384 * ((n : ℝ) * L) = 3 * (n : ℝ) * (128 * L) by ring]
        have h2 : ε' * (n : ℝ) / (128 * L) ≤ ε' * (n : ℝ) / (128 * Real.log d) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlogd_le_L (by norm_num))
        have h3 : ε' * (n : ℝ) / (128 * Real.log d) =
            (ε' * (n : ℝ) / (64 * Real.log d)) / 2 := by ring
        linarith
      have hcol_sum_le : ((q₀ + 2 * r : ℕ) : ℝ) ≤
          (1 + ε') * ((n : ℝ) * b / (2 * Real.log d)) := by
        have hq₀_up : (q₀ : ℝ) ≤
            (1 + ε' / 4) * ((n : ℝ) * b / (2 * Real.log d)) + 1 := by
          have hcl := (hq₀_def ▸ Nat.ceil_lt_add_one (by positivity)).le
          rwa [hδ_def, show 2 * (ε' / 8) = ε' / 4 by ring] at hcl
        have h2r_up : 2 * (r : ℝ) ≤
            (ε' / 2) * ((n : ℝ) * b / (2 * Real.log d)) + 2 := by
          have hcl := (hr_def ▸ Nat.ceil_lt_add_one (by positivity)).le
          have h1 : 2 * (ε' * d / (8 * Real.log d)) ≤
              (ε' / 2) * ((n : ℝ) * b / (2 * Real.log d)) := by
            calc 2 * (ε' * d / (8 * Real.log d))
                = (ε' / 2) * (d / (2 * Real.log d)) := by ring
              _ ≤ (ε' / 2) * ((n : ℝ) * b / (2 * Real.log d)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right hnb_ge_d (by positivity)) (by positivity)
          linarith
        have h3_le : 3 ≤ (ε' / 4) * ((n : ℝ) * b / (2 * Real.log d)) := by
          have h1 : 12 / ε' ≤ (n : ℝ) * b / (2 * Real.log d) :=
            (div_le_div_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 24) hε'0.le).trans
              (hd_div_log_big.trans (div_le_div_of_nonneg_right hnb_ge_d (by positivity)))
          have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε' / 4 by positivity)
          have hrw : (ε' / 4) * (12 / ε') = 3 := by field_simp [hε'0.ne']; ring
          linarith
        push_cast
        linarith
      have hfail_sub : {G : _root_.SimpleGraph (Fin n) |
          (1 + ε') * ((n : ℝ) * b / (2 * Real.log d)) < (G.chromaticNumber.toNat : ℝ)} ⊆
          {G | ∃ U : Finset (Fin n), #U ≤ s_max ∧
            ¬ (G.induce (U : Set (Fin n))).Colorable (2 * r)} ∪
            {G | (maxColorableCard q₀ G : ℝ) ≤ (n' : ℝ) - 2 * t} := by
        intro G hG
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hG ⊢
        by_contra! hboth
        obtain ⟨hsmall_ok, hZ_gt⟩ := hboth
        obtain ⟨U, hU_col, hU_card⟩ := exists_induce_colorable_eq_maxColorableCard (q₀ := q₀) G
        let U_rem : Finset (Fin n) := Finset.univ \ U
        have hrem_le : #U_rem ≤ s_max := by
          have hcard_rem : (#U_rem : ℝ) = (n : ℝ) - (#U : ℝ) := by
            have hnU : #U ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
              Fintype.card_fin, Nat.cast_sub hnU]
          have hsub_r : (n : ℝ) - (n' : ℝ) < (q₀ : ℝ) := by
            have := (Nat.cast_lt (α := ℝ)).mpr hn_sub_n'
            rwa [Nat.cast_sub hn'_le_n] at this
          have hlt_smax : (#U_rem : ℝ) < (s_max : ℝ) := by
            rw [hcard_rem, hU_card]
            rw [ht_def] at hZ_gt
            linarith
          exact_mod_cast hlt_smax.le
        have hrem_col : (G.induce (U_rem : Set (Fin n))).Colorable (2 * r) :=
          hsmall_ok U_rem hrem_le
        have hG_col : G.Colorable (q₀ + 2 * r) :=
          colorable_add_of_induce_compl U hU_col hrem_col
        have hchr_le : (G.chromaticNumber.toNat : ℝ) ≤ ((q₀ + 2 * r : ℕ) : ℝ) := by
          have hen := hG_col.chromaticNumber_le
          have hfin : G.chromaticNumber ≠ ⊤ :=
            (lt_of_le_of_lt hen (ENat.natCast_lt_top (q₀ + 2 * r))).ne
          have hnat : G.chromaticNumber.toNat ≤ q₀ + 2 * r := by
            rwa [← ENat.natCast_le_natCast, ENat.natCast_toNat hfin]
          exact_mod_cast hnat
        linarith [hchr_le.trans hcol_sum_le]
      have hmcd_lo := shamir_spencer_mcdiarmid_step hn'_le_n (p n) hexpL ht_nn hrate_lt
        (balanced_second_moment_colorable_lower_sparse hq₀1 hk₀1 hn'_def (p n)
          h1q_exp hb_pos hb_small hL200 hd_pos hlogd_pos hδ_pos.le hbk_le
          hq₀_lo hq₀_hi_exp hk₀_hi_exp hlogd_decay)
      have hsmall_prob : (G(Fin n, p n)).real
          {G : _root_.SimpleGraph (Fin n) |
            ∃ U : Finset (Fin n), #U ≤ s_max ∧
              ¬ (G.induce (U : Set (Fin n))).Colorable (2 * r)} ≤ 1 / d := by
        have h := h_small_col n hn1 (p n) (by rwa [← hd_def])
        dsimp only at h
        rwa [← hd_def, ← hs_max_def, ← hr_def] at h
      exact (measureReal_mono (μ := G(Fin n, p n)) hfail_sub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add hsmall_prob hmcd_lo))
  have hsucc_ε' : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : _root_.SimpleGraph (Fin n) | (G.chromaticNumber.toNat : ℝ) ≤
        (1 + ε') * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
          (2 * Real.log ((n : ℝ) * (p n : ℝ))))}) atTop (nhds 1) := by
    refine (show Tendsto (fun n : ℕ ↦ 1 - (G(Fin n, p n)).real
      {G : _root_.SimpleGraph (Fin n) | (1 + ε') * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
        (2 * Real.log ((n : ℝ) * (p n : ℝ)))) < (G.chromaticNumber.toNat : ℝ)})
      atTop (nhds 1) by simpa using tendsto_const_nhds.sub hfail_zero).congr fun n ↦ ?_
    rw [show {G : _root_.SimpleGraph (Fin n) | (1 + ε') * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
          (2 * Real.log ((n : ℝ) * (p n : ℝ)))) < (G.chromaticNumber.toNat : ℝ)} =
        {G : _root_.SimpleGraph (Fin n) | (G.chromaticNumber.toNat : ℝ) ≤
          (1 + ε') * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
            (2 * Real.log ((n : ℝ) * (p n : ℝ))))}ᶜ by ext G; simp [not_le],
      measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsucc_ε' tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦
      (measureReal_mono (μ := G(Fin n, p n)) (Set.subset_univ _)
        (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hp_hi, hnp.eventually_gt_atTop 1] with n hp_le hd_gt1
  refine measureReal_mono (μ := G(Fin n, p n)) (fun G hG ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hG ⊢
  have h1q : 0 < 1 - (p n : ℝ) := by linarith
  have hb_nn : 0 ≤ -Real.log (1 - (p n : ℝ)) := by
    linarith [Real.log_nonpos h1q.le (sub_le_self 1 (unitInterval.nonneg (p n)))]
  have hlogd_pos : 0 < Real.log ((n : ℝ) * (p n : ℝ)) := Real.log_pos hd_gt1
  exact hG.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma binomialRandom_real_indepNum_ge_le_aux (n k : ℕ) (p : unitInterval) :
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) | k ≤ G.indepNum} ≤
      (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose 2) := by
  classical
  have his_indep : ∀ s : Finset (Fin n),
      (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) | G.IsIndepSet (s : Set (Fin n))} =
        (1 - (p : ℝ)) ^ (#s).choose 2 := fun s ↦ by
    let H := _root_.SimpleGraph.fromEdgeSet (cliqueSym2 s : Set (Sym2 (Fin n)))
    have hH_edge : H.edgeSet = (cliqueSym2 s : Set (Sym2 (Fin n))) := by
      rw [_root_.SimpleGraph.edgeSet_fromEdgeSet]
      exact Disjoint.sdiff_eq_left
        (Set.disjoint_left.mpr fun e he hd ↦ not_isDiag_of_mem_cliqueSym2 e he hd)
    have hset : {G : _root_.SimpleGraph (Fin n) | G.IsIndepSet (s : Set (Fin n))} =
        {G : _root_.SimpleGraph (Fin n) | Disjoint H G} := by
      ext G
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, disjoint_iff, _root_.SimpleGraph.ext_iff]
      constructor
      · intro h
        ext u v
        simp only [_root_.SimpleGraph.inf_adj, _root_.SimpleGraph.bot_adj, iff_false, not_and]
        intro hH hadj
        rw [_root_.SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_cliqueSym2_iff] at hH
        exact h hH.1.1 hH.1.2.1 hH.1.2.2 hadj
      · intro h u hu v hv hne hadj
        have hbot : (H ⊓ G).Adj u v ↔ False := by rw [h]; rfl
        have hH_uv : H.Adj u v := by
          dsimp only [H]; rw [_root_.SimpleGraph.fromEdgeSet_adj]
          exact ⟨Finset.mem_coe.mpr (mem_cliqueSym2_iff.mpr ⟨hu, hv, hne⟩), hne⟩
        exact hbot.mp ⟨hH_uv, hadj⟩
    rw [hset, _root_.SimpleGraph.binomialRandom_real_disjoint p (Set.toFinite H.edgeSet),
      hH_edge, Set.ncard_coe_finset, card_cliqueSym2]
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : {G : _root_.SimpleGraph (Fin n) | k ≤ G.indepNum} ⊆
      ⋃ s ∈ P, {G : _root_.SimpleGraph (Fin n) | G.IsIndepSet (s : Set (Fin n))} := by
    intro G hG
    rw [Set.mem_ofPred_eq] at hG
    obtain ⟨t, ht_ind, ht_card⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (ht_card ▸ hG)
    exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      ht_ind.mono (Finset.coe_subset.mpr hs_sub)⟩
  calc (G(Fin n, p)).real {G | k ≤ G.indepNum}
      ≤ ∑ s ∈ P, (G(Fin n, p)).real {G | G.IsIndepSet (s : Set (Fin n))} :=
        (measureReal_mono (μ := G(Fin n, p)) hsub (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le_prob (G(Fin n, p)) P _)
    _ = ∑ _s ∈ P, (1 - (p : ℝ)) ^ (k.choose 2) :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [his_indep s, (Finset.mem_powersetCard.mp hs).2]
    _ = (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

private lemma tendsto_indepNum_le_aux {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1)
    (p : ℕ → unitInterval) (hp_ub : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 - c₀)
    (hp_np : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (G(Fin n, p n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (G.indepNum : ℝ) ≤
              (1 + ε) * (2 * Real.log ((n : ℝ) * (p n : ℝ)) / (-Real.log (1 - (p n : ℝ))))})
      Filter.atTop (nhds 1) := by
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) * (p n : ℝ)
  let L : ℕ → ℝ := fun n ↦ -Real.log (1 - (p n : ℝ))
  let u : ℕ → ℝ := fun n ↦ (1 + ε) * (2 * Real.log (M n) / L n)
  let k : ℕ → ℕ := fun n ↦ ⌊u n⌋₊ + 1
  have hlogM_top : Tendsto (fun n ↦ Real.log (M n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_np
  have hL_ub : ∀ᶠ n in atTop, L n ≤ -Real.log c₀ := by
    filter_upwards [hp_ub] with n hn
    exact neg_le_neg (Real.log_le_log hc₀ (by linarith))
  let C : ℝ := Real.log (Real.exp 1 / (2 * (1 + ε) * c₀)) + (-Real.log c₀) / 2
  have hC_ev : ∀ᶠ n in atTop, C - ε * Real.log (M n) ≤ -1 := by
    filter_upwards [(Tendsto.const_mul_atTop hε hlogM_top).eventually_ge_atTop (C + 1)] with n hn
    linarith
  have hM_ev : ∀ᶠ n in atTop, Real.exp 1 ≤ M n := hp_np.eventually_ge_atTop (Real.exp 1)
  have hk_top : Tendsto k atTop atTop := by
    have hLc_pos : 0 < -Real.log c₀ := neg_pos.mpr (Real.log_neg hc₀ hc₁)
    have hu_top : Tendsto u atTop atTop := by
      have hscale : Tendsto (fun n ↦ (1 + ε) * (2 * Real.log (M n) / (-Real.log c₀)))
          atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((Tendsto.const_mul_atTop zero_lt_two hlogM_top).atTop_div_const hLc_pos)
      refine tendsto_atTop_mono' atTop ?_ hscale
      filter_upwards [hp_ub, hM_ev, hL_ub] with n hpub hM hLub
      have hM_pos : 0 < M n := (Real.exp_pos 1).trans_le hM
      have hp_pos : 0 < (p n : ℝ) := by
        by_contra! hp0; linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hp0]
      have hp_lt1 : (p n : ℝ) < 1 := hpub.trans_lt (by linarith)
      have hL_pos : 0 < L n := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp_lt1) (by linarith))
      have hlogM_nn : 0 ≤ Real.log (M n) := Real.log_nonneg (by linarith [two_le_exp_one])
      dsimp only [u]; gcongr
    exact tendsto_atTop_mono (fun _ ↦ Nat.le_succ _)
      (tendsto_atTop.mpr fun N ↦ by
        filter_upwards [hu_top.eventually_ge_atTop (N : ℝ)] with _ hn; exact Nat.le_floor hn)
  have hbad_le : ∀ᶠ n in atTop,
      (G(Fin n, p n)).real {G : _root_.SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)} ≤
        Real.exp (-(k n : ℝ)) := by
    filter_upwards [hp_ub, hM_ev, hL_ub, hC_ev] with n hpub hM hLub hC
    have hM_pos : 0 < M n := (Real.exp_pos 1).trans_le hM
    have hn_pos : (0 : ℝ) < n := by
      by_contra! hn0; simp [M, le_antisymm hn0 (Nat.cast_nonneg n)] at hM_pos
    have hp_pos : 0 < (p n : ℝ) := by
      by_contra! hp0; linarith [mul_nonpos_of_nonneg_of_nonpos hn_pos.le hp0]
    have hp_lt1 : (p n : ℝ) < 1 := hpub.trans_lt (by linarith)
    have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
    have hL_pos : 0 < L n := neg_pos.mpr (Real.log_neg h1p_pos (by linarith))
    have hlogM_ge1 : 1 ≤ Real.log (M n) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hM)
    have hu_pos : 0 < u n := by dsimp only [u]; positivity
    have hsub_ev : {G : _root_.SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)} ⊆
        {G : _root_.SimpleGraph (Fin n) | k n ≤ G.indepNum} :=
      fun _ hG ↦ (Nat.floor_lt hu_pos.le).mpr hG
    have hprob_le := measureReal_mono (μ := G(Fin n, p n)) hsub_ev (measure_ne_top _ _)
    have hfirst := binomialRandom_real_indepNum_ge_le_aux n (k n) (p n)
    have hchoose_le :=
      PaperLib.Combinatorics.Enumerative.BinomialStirling.choose_le_exp_mul_div_pow
        n (Nat.le_add_left 1 ⌊u n⌋₊)
    have h1p_exp : (1 - (p n : ℝ)) ^ ((k n).choose 2) =
        Real.exp (-(((k n).choose 2 : ℝ) * L n)) := by
      have h1p_eq : 1 - (p n : ℝ) = Real.exp (-L n) := by
        dsimp only [L]; rw [neg_neg, Real.exp_log h1p_pos]
      rw [h1p_eq, ← Real.exp_nat_mul]; congr 1; ring
    have hpow_exp : (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ (k n) =
        Real.exp ((k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hL_le_p : L n ≤ (p n : ℝ) / c₀ := by
      have h1 : L n = Real.log ((1 - (p n : ℝ))⁻¹) := by dsimp only [L]; rw [Real.log_inv]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
      have h3 : (1 - (p n : ℝ))⁻¹ - 1 = (p n : ℝ) / (1 - (p n : ℝ)) := by
        field_simp [h1p_pos.ne']; ring
      have h4 : (p n : ℝ) / (1 - (p n : ℝ)) ≤ (p n : ℝ) / c₀ :=
        div_le_div_of_nonneg_left hp_pos.le hc₀ (by linarith)
      linarith
    have hu_lt_k : u n < (k n : ℝ) := by simpa [k] using Nat.lt_floor_add_one (u n)
    have hfrac_le : Real.exp 1 * (n : ℝ) / (k n : ℝ) ≤
        (Real.exp 1 / (2 * (1 + ε) * c₀)) * M n := by
      calc Real.exp 1 * (n : ℝ) / (k n : ℝ)
          ≤ Real.exp 1 * (n : ℝ) / u n :=
            div_le_div_of_nonneg_left (by positivity) hu_pos hu_lt_k.le
        _ = Real.exp 1 * ((n : ℝ) * L n) / (2 * (1 + ε) * Real.log (M n)) := by
            dsimp only [u]; field_simp [hL_pos.ne', (zero_lt_one.trans_le hlogM_ge1).ne']
        _ ≤ Real.exp 1 * ((n : ℝ) * ((p n : ℝ) / c₀)) / (2 * (1 + ε) * 1) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hL_le_p hn_pos.le) (Real.exp_pos 1).le)
              (by positivity)
              (mul_le_mul_of_nonneg_left hlogM_ge1 (by positivity))
        _ = (Real.exp 1 / (2 * (1 + ε) * c₀)) * M n := by
            dsimp only [M]; field_simp [hc₀.ne', (show (2 : ℝ) * (1 + ε) ≠ 0 by positivity)]
    have hlog_frac_le : Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ≤
        Real.log (Real.exp 1 / (2 * (1 + ε) * c₀)) + Real.log (M n) := by
      rw [← Real.log_mul (by positivity) hM_pos.ne']
      exact Real.log_le_log (by positivity) hfrac_le
    have hkl_ge : (1 + ε) * Real.log (M n) - (-Real.log c₀) / 2 ≤
        ((k n : ℝ) - 1) / 2 * L n := by
      have hmul : u n * L n ≤ (k n : ℝ) * L n := mul_le_mul_of_nonneg_right hu_lt_k.le hL_pos.le
      have huL : u n * L n = 2 * ((1 + ε) * Real.log (M n)) := by
        dsimp only [u]; field_simp [hL_pos.ne']
      linarith
    have hexp_arg : (k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
        (((k n).choose 2 : ℕ) : ℝ) * L n ≤ -(k n : ℝ) := by
      rw [Nat.cast_choose_two]
      have hinner : Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) - ((k n : ℝ) - 1) / 2 * L n ≤
          -1 := by dsimp only [C] at hC; linarith
      have heq : (k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
          (k n : ℝ) * ((k n : ℝ) - 1) / 2 * L n =
          (k n : ℝ) * (Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
            ((k n : ℝ) - 1) / 2 * L n) := by ring
      rw [heq]; nlinarith
    calc (G(Fin n, p n)).real {G | u n < (G.indepNum : ℝ)}
        ≤ (n.choose (k n) : ℝ) * (1 - (p n : ℝ)) ^ ((k n).choose 2) := hprob_le.trans hfirst
      _ ≤ (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ (k n) *
            (1 - (p n : ℝ)) ^ ((k n).choose 2) := by gcongr
      _ = Real.exp ((k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
            (((k n).choose 2 : ℕ) : ℝ) * L n) := by
          rw [hpow_exp, h1p_exp, ← Real.exp_add]; congr 1
      _ ≤ Real.exp (-(k n : ℝ)) := Real.exp_le_exp.mpr hexp_arg
  have hexp_zero : Tendsto (fun n ↦ Real.exp (-(k n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp hk_top))
  have hbad_zero := squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbad_le
    hexp_zero
  refine (show Tendsto (fun n ↦ 1 -
      (G(Fin n, p n)).real {G : _root_.SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)})
      atTop (nhds 1) by simpa using tendsto_const_nhds.sub hbad_zero).congr fun n ↦ ?_
  have hset : ({G : _root_.SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)}) =
      ({G : _root_.SimpleGraph (Fin n) | (G.indepNum : ℝ) ≤ u n})ᶜ := by ext G; simp [not_le]
  rw [hset, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]; ring

/-- **Bollobás–Matula–Kučera–Łuczak two-sided chromatic-number asymptotic**: combines the
first-moment independence-number lower bound with
`tendsto_binomialRandom_real_chromaticNumber_le`. -/
theorem luczak_binomialRandom_chromaticNumber_aux :
    ∀ {c₀ : ℝ}, 0 < c₀ → c₀ < 1 →
    ∀ (p : ℕ → unitInterval),
      (∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 - c₀) →
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop →
      ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun n ↦
          (G(Fin n, p n)).real
            {G : _root_.SimpleGraph (Fin n) |
              (1 - ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
              (G.chromaticNumber.toNat : ℝ) ≤
                (1 + ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ))))})
        Filter.atTop (nhds 1) := by
  intro c₀ hc₀ hc₁ p hp_hi hnp ε hε
  have hhi := tendsto_binomialRandom_real_chromaticNumber_le hc₀ hc₁ p hp_hi hnp hε
  have hind := tendsto_indepNum_le_aux hc₀ hc₁ p hp_hi hnp hε
  let E_lo : ∀ n, Set (_root_.SimpleGraph (Fin n)) := fun n ↦
    {G | (1 - ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
      (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ)}
  let E_hi : ∀ n, Set (_root_.SimpleGraph (Fin n)) := fun n ↦
    {G | (G.chromaticNumber.toNat : ℝ) ≤
      (1 + ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
        (2 * Real.log ((n : ℝ) * (p n : ℝ))))}
  have hlo : Tendsto (fun n ↦ (G(Fin n, p n)).real (E_lo n)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hind tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦
        (measureReal_mono (μ := G(Fin n, p n)) (Set.subset_univ _)
          (measure_ne_top _ _)).trans_eq probReal_univ)
    filter_upwards [hp_hi, hnp.eventually_gt_atTop 1] with n hp_le hd_gt1
    refine measureReal_mono (μ := G(Fin n, p n)) (fun G hG ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq, E_lo] at hG ⊢
    have hp_pos : 0 < (p n : ℝ) := by
      by_contra! hp0
      have : (n : ℝ) * (p n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hp0
      linarith
    have h1p : 0 < 1 - (p n : ℝ) := by linarith
    have hb_pos : 0 < -Real.log (1 - (p n : ℝ)) :=
      neg_pos.mpr (Real.log_neg h1p (by linarith))
    have hlogd_pos : 0 < Real.log ((n : ℝ) * (p n : ℝ)) := Real.log_pos hd_gt1
    have hcard := G.card_le_toNat_improperChromaticNumber_mul_localStabilityNumber 0
    rw [Fintype.card_fin, _root_.SimpleGraph.localStabilityNumber_zero_eq_indepNum] at hcard
    have h0_le : (G.improperChromaticNumber 0).toNat ≤ G.chromaticNumber.toNat := by
      have hg := G.globalImproperColorable_toNat_globalImproperChromaticNumber (le_refl (0 : ℝ))
      rw [_root_.SimpleGraph.globalImproperChromaticNumber_zero_eq_chromaticNumber,
        _root_.SimpleGraph.globalImproperColorable_zero_iff_colorable] at hg
      obtain ⟨C⟩ := hg
      refine _root_.SimpleGraph.toNat_improperChromaticNumber_le_iff.mpr
        ⟨C, (_root_.SimpleGraph.isImproperColoring_def G 0 C).mpr fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
      have hemp : G.monoNeighborSet C v = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hw ↦
          C.valid (_root_.SimpleGraph.mem_monoNeighborSet_iff.mp hw).1
            (_root_.SimpleGraph.mem_monoNeighborSet_iff.mp hw).2.symm
      simp [hemp]
    have hprod_nat : n ≤ G.chromaticNumber.toNat * G.indepNum :=
      hcard.trans (Nat.mul_le_mul_right G.indepNum h0_le)
    have hprod : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (G.indepNum : ℝ) := by
      exact_mod_cast hprod_nat
    have hmul := hprod.trans (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _))
    have hden_pos : 0 < (1 + ε) *
        (2 * Real.log ((n : ℝ) * (p n : ℝ)) / (-Real.log (1 - (p n : ℝ)))) := by positivity
    have hdiv := (div_le_iff₀ hden_pos).mpr hmul
    have hrew : (n : ℝ) /
        ((1 + ε) * (2 * Real.log ((n : ℝ) * (p n : ℝ)) / (-Real.log (1 - (p n : ℝ))))) =
        (1 / (1 + ε)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
          (2 * Real.log ((n : ℝ) * (p n : ℝ)))) := by
      field_simp [hb_pos.ne', hlogd_pos.ne', (show 1 + ε ≠ 0 by linarith)]
    rw [hrew] at hdiv
    have h1_sub_le : 1 - ε ≤ 1 / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg ε]
    exact (mul_le_mul_of_nonneg_right h1_sub_le (by positivity)).trans hdiv
  have hcompl0 : ∀ (E : ∀ n, Set (_root_.SimpleGraph (Fin n))),
      Tendsto (fun n ↦ (G(Fin n, p n)).real (E n)) atTop (nhds 1) →
      Tendsto (fun n ↦ (G(Fin n, p n)).real (E n)ᶜ) atTop (nhds 0) := fun E hE ↦ by
    have h1 : Tendsto (fun n ↦ 1 - (G(Fin n, p n)).real (E n)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    exact h1.congr fun n ↦ by
      rw [measureReal_compl (Set.toFinite (E n)).measurableSet, probReal_univ]
  have hbad : Tendsto (fun n ↦ (G(Fin n, p n)).real (E_lo n ∩ E_hi n)ᶜ) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using (hcompl0 E_lo hlo).add (hcompl0 E_hi hhi))
    rw [Set.compl_inter]; exact measureReal_union_le _ _
  have hgood : Tendsto (fun n ↦ 1 - (G(Fin n, p n)).real (E_lo n ∩ E_hi n)ᶜ) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  refine hgood.congr fun n ↦ ?_
  change 1 - (G(Fin n, p n)).real (E_lo n ∩ E_hi n)ᶜ = (G(Fin n, p n)).real (E_lo n ∩ E_hi n)
  rw [measureReal_compl (Set.toFinite (E_lo n ∩ E_hi n)).measurableSet, probReal_univ]; ring

end VertexExposureAndMain

end PaperLib.SimpleGraph
