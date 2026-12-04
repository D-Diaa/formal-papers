module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import PaperLib.Combinatorics.BooleanFunction.HypercontractiveBasis
import PaperLib.Combinatorics.BooleanFunction.SharpThreshold
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ListSprinkling
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Pseudoforest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Achlioptas–Friedgut Sharp Threshold for `k`-Colorability in Sparse Random Graphs

Proves `PaperLib.SimpleGraph.achlioptasFriedgut_colorability_threshold_aux` (`k ≥ 3`) via
`BooleanFunction.friedgut_bourgain_sharp_threshold`, pseudoforest booster extraction on a trimmed
upper set, independent neighborhood exposure, backward list-coloring-to-sprinkling induction, and
the level-1 Parseval slope bound from `ListSprinkling`.

## References
- D. Achlioptas and E. Friedgut, Random Structures Algorithms **14**(1) (1999), 63–70.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology unitInterval

namespace PaperLib.SimpleGraph

section ColorabilitySharpThreshold

/-! ### 1. Coarse Subcritical and Supercritical Threshold Bounds -/

private lemma tendsto_colorable_of_lt_one {k : ℕ} (hk : 3 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto
      (fun n : ℕ ↦
        (G(Fin n, Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ)))).real
          {G : _root_.SimpleGraph (Fin n) | G.Colorable k})
      atTop (𝓝 1) := by
  let q : ℕ → unitInterval := fun n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ))
  have hq_val : ∀ n : ℕ, 1 ≤ n → (q n : ℝ) = c / (n : ℝ) := fun n hn ↦ by
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one (by positivity)).mpr (hc1.le.trans hn_r)⟩)
  have hpf : Tendsto (fun n : ℕ ↦ (G(Fin n, q n)).real {G | G.HasPseudoforestDensity})
      atTop (𝓝 1) := by
    refine _root_.SimpleGraph.tendsto_binomialRandom_real_hasPseudoforestDensity_one ?_
    have hc3 : 0 < (1 - c) ^ 3 := pow_pos (sub_pos.mpr hc1) 3
    refine (Filter.Tendsto.const_mul_atTop hc3 tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [hq_val n hn, mul_div_cancel₀ _ hn_ne]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpf tendsto_const_nhds
    (fun _ ↦ measureReal_mono fun _ hG ↦ (HasPseudoforestDensity.colorable_three hG).mono hk)
    (fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

private def monoSimpleGraph {n k : ℕ} (col : Fin n → Fin k) : _root_.SimpleGraph (Fin n) where
  Adj u v := col u = col v ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hc, hne⟩ ↦ ⟨hc.symm, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩

private lemma tendsto_not_colorable_of_gt {k : ℕ} (hk : 3 ≤ k) {c : ℝ}
    (hc : 2 * (k : ℝ) * Real.log (k : ℝ) < c) :
    Tendsto
      (fun n : ℕ ↦
        (G(Fin n, Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ)))).real
          {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k})
      atTop (𝓝 1) := by
  classical
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hc_pos : 0 < c := by nlinarith
  let q : ℕ → unitInterval := fun n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ))
  have hcol_zero : Tendsto
      (fun n : ℕ ↦ (G(Fin n, q n)).real {G : _root_.SimpleGraph (Fin n) | G.Colorable k})
      atTop (𝓝 0) := by
    have hrate : 0 < c / (2 * (k : ℝ)) - Real.log (k : ℝ) := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
    have hmaj : Tendsto (fun n : ℕ ↦
        Real.exp (c / 2) * Real.exp (-(c / (2 * (k : ℝ)) - Real.log (k : ℝ)) * (n : ℝ)))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (c / (2 * (k : ℝ)) - Real.log (k : ℝ)) * (n : ℝ))
          atTop atTop := Filter.Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop
      have hb : Tendsto (fun n : ℕ ↦ -(c / (2 * (k : ℝ)) - Real.log (k : ℝ)) * (n : ℝ))
          atTop atBot := (tendsto_neg_atTop_atBot.comp ht).congr fun n ↦ by
            dsimp only [Function.comp_def]; ring
      simpa using (Real.tendsto_exp_atBot.comp hb).const_mul (Real.exp (c / 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmaj
    filter_upwards [eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (c + 1)] with n _ hnc
    have hn_pos : (0 : ℝ) < n := by positivity
    have hq_val : (q n : ℝ) = c / (n : ℝ) := congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩)
    have hcov : {G : _root_.SimpleGraph (Fin n) | G.Colorable k} ⊆
        ⋃ col : Fin n → Fin k, {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet} := by
      intro G ⟨C⟩
      refine Set.mem_iUnion.mpr ⟨C, Set.disjoint_left.mpr fun e he1 he2 ↦ ?_⟩
      induction e using Sym2.ind with | _ u v =>
      exact C.valid he2 he1.1
    have hpt_col : ∀ col : Fin n → Fin k,
        (G(Fin n, q n)).real {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet} ≤
          Real.exp (c / 2 - (c / (2 * (k : ℝ))) * (n : ℝ)) := fun col ↦ by
      have hdisj_prob : (G(Fin n, q n)).real
          {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet} =
          (1 - (q n : ℝ)) ^ (monoSimpleGraph col).edgeSet.ncard := by
        have h := _root_.SimpleGraph.binomialRandom_real_le_inter_disjoint (q n)
          (H₁ := (⊥ : _root_.SimpleGraph (Fin n))) (H₂ := monoSimpleGraph col)
          (Set.toFinite _) (Set.toFinite _) (by simp)
        simpa using h
      rw [hdisj_prob]
      have hncard_ge : (n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / 2 ≤
          ((monoSimpleGraph col).edgeSet.ncard : ℝ) := by
        let nc : Fin k → ℕ := fun i ↦ #(Finset.univ.filter fun u : Fin n ↦ col u = i)
        have hsum_nc : ∑ i : Fin k, (nc i : ℝ) = n := by
          exact_mod_cast (show ∑ i : Fin k, nc i = n by
            simpa [nc] using (Finset.card_eq_sum_card_fiberwise
              (s := (Finset.univ : Finset (Fin n))) (f := col)
              (fun u _ ↦ Finset.mem_univ (col u))).symm)
        have hcs : (n : ℝ) ^ 2 / (k : ℝ) ≤ ∑ i : Fin k, (nc i : ℝ) ^ 2 := by
          rw [div_le_iff₀ hk_pos, ← hsum_nc, mul_comm]
          have h0 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ((nc i : ℝ) - (nc j : ℝ)) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul] at h0
          nlinarith [sq (∑ i : Fin k, (nc i : ℝ))]
        let OP := Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2 ∧ p.1 ≠ p.2
        have hOP_eq : (#OP : ℝ) + (n : ℝ) = ∑ i : Fin k, (nc i : ℝ) ^ 2 := by
          have h1 : #OP + n = #(Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2) := by
            have hd : #(Finset.univ.filter
                fun p : Fin n × Fin n ↦ col p.1 = col p.2 ∧ p.1 = p.2) = n := by
              have hset : (Finset.univ.filter
                  fun p : Fin n × Fin n ↦ col p.1 = col p.2 ∧ p.1 = p.2) =
                  (Finset.univ : Finset (Fin n)).map
                    ⟨fun u ↦ (u, u), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
                ext ⟨u, v⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
                exact ⟨fun ⟨_, huv⟩ ↦ ⟨u, Prod.ext rfl huv⟩,
                  fun ⟨a, ha⟩ ↦ by cases ha; exact ⟨rfl, rfl⟩⟩
              rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
            have hun : (Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2) =
                OP ∪ Finset.univ.filter
                  (fun p : Fin n × Fin n ↦ col p.1 = col p.2 ∧ p.1 = p.2) := by
              ext p; simp only [OP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h : p.1 = p.2 <;> simp [h]
            have hdj : Disjoint OP
                (Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2 ∧ p.1 = p.2) :=
              Finset.disjoint_left.mpr fun _ h1 h2 ↦
                (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
            rw [hun, Finset.card_union_of_disjoint hdj, hd]
          have h2 : ∑ i : Fin k, (nc i) ^ 2 =
              #(Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2) := by
            dsimp only [nc]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
            simp_rw [sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : col u = col v <;> simp [huv]
          exact_mod_cast h1.trans h2.symm
        have hOP_two : #OP = 2 * (monoSimpleGraph col).edgeSet.ncard := by
          rw [← _root_.SimpleGraph.coe_edgeFinset,
            Set.ncard_coe_finset (monoSimpleGraph col).edgeFinset]
          have hmaps : ∀ p ∈ OP, s(p.1, p.2) ∈ (monoSimpleGraph col).edgeFinset := fun p hp ↦
            _root_.SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
          have hfib : ∀ e ∈ (monoSimpleGraph col).edgeFinset,
              #(OP.filter fun p ↦ s(p.1, p.2) = e) = 2 := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            obtain ⟨hcu, huv⟩ := _root_.SimpleGraph.mem_edgeFinset.mp he
            have hne_pair : ((u, v) : Fin n × Fin n) ≠ (v, u) :=
              fun h ↦ huv (congrArg Prod.fst h)
            have hset : (OP.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
              ext p
              simp only [OP, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
                Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨_, h⟩ ↦ h.imp (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
                (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2),
                by rintro (rfl | rfl); exacts [⟨⟨hcu, huv⟩, Or.inl ⟨rfl, rfl⟩⟩,
                  ⟨⟨hcu.symm, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩]⟩
            rw [hset, Finset.card_pair hne_pair]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
        have hOP_r : (#OP : ℝ) = 2 * ((monoSimpleGraph col).edgeSet.ncard : ℝ) := by
          exact_mod_cast hOP_two
        have hdiv2 : (n : ℝ) ^ 2 / (2 * (k : ℝ)) = ((n : ℝ) ^ 2 / (k : ℝ)) / 2 := by ring
        linarith
      have h1_le : 1 - (q n : ℝ) ≤ Real.exp (-(q n : ℝ)) := by
        linarith [Real.add_one_le_exp (-(q n : ℝ))]
      calc (1 - (q n : ℝ)) ^ (monoSimpleGraph col).edgeSet.ncard
          ≤ (Real.exp (-(q n : ℝ))) ^ (monoSimpleGraph col).edgeSet.ncard :=
            pow_le_pow_left₀ (sub_nonneg.mpr (q n).2.2) h1_le _
        _ = Real.exp (-(c / (n : ℝ)) * ((monoSimpleGraph col).edgeSet.ncard : ℝ)) := by
            rw [← Real.exp_nat_mul, hq_val]; ring_nf
        _ ≤ Real.exp (c / 2 - (c / (2 * (k : ℝ))) * (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hncard_ge (by positivity : 0 ≤ c / (n : ℝ))
            have hrw : (c / (n : ℝ)) * ((n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / 2) =
                (c / (2 * (k : ℝ))) * (n : ℝ) - c / 2 := by
              field_simp [hn_pos.ne', hk_pos.ne']
            linarith
    have hunion : (G(Fin n, q n)).real
        (⋃ col : Fin n → Fin k, {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet}) ≤
        ∑ col : Fin n → Fin k,
          (G(Fin n, q n)).real {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet} := by
      simpa using measureReal_biUnion_finset_le (μ := G(Fin n, q n))
        (Finset.univ : Finset (Fin n → Fin k))
        (fun col ↦ {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet})
    have hk_pow : (Fintype.card (Fin n → Fin k) : ℝ) = Real.exp ((n : ℝ) * Real.log (k : ℝ)) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hk_pos]
    calc (G(Fin n, q n)).real {G | G.Colorable k}
        ≤ ∑ col : Fin n → Fin k,
            (G(Fin n, q n)).real {G | Disjoint (monoSimpleGraph col).edgeSet G.edgeSet} :=
          (measureReal_mono hcov).trans hunion
      _ ≤ ∑ _col : Fin n → Fin k, Real.exp (c / 2 - (c / (2 * (k : ℝ))) * (n : ℝ)) :=
          Finset.sum_le_sum fun col _ ↦ hpt_col col
      _ = Real.exp (c / 2) * Real.exp (-(c / (2 * (k : ℝ)) - Real.log (k : ℝ)) * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk_pow, ← Real.exp_add,
            ← Real.exp_add]
          congr 1; ring
  have h1 : Tendsto (fun n : ℕ ↦
      1 - (G(Fin n, q n)).real {G : _root_.SimpleGraph (Fin n) | G.Colorable k}) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hcol_zero
  refine h1.congr fun n ↦ ?_
  rw [show {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} = {G | G.Colorable k}ᶜ from rfl,
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]

private lemma eventually_thresholdProb_mem_Ioc {k : ℕ} (hk : 3 ≤ k)
    {α c_lo c_hi : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlo0 : 0 < c_lo) (hlo1 : c_lo < 1)
    (hhi : 2 * (k : ℝ) * Real.log (k : ℝ) < c_hi) :
    ∀ᶠ n : ℕ in atTop,
      c_lo / (n : ℝ) < BooleanFunction.thresholdProb α (rawNotCol n k) ∧
        BooleanFunction.thresholdProb α (rawNotCol n k) ≤ c_hi / (n : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hhi_pos : 0 < c_hi := by
    have : (0 : ℝ) < 2 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    linarith
  have hcol_lo := (tendsto_colorable_of_lt_one hk hlo0 hlo1).eventually
    (Ioi_mem_nhds (sub_lt_self 1 hα.1))
  have hnot_hi := (tendsto_not_colorable_of_gt hk hhi).eventually (Ioi_mem_nhds hα.2)
  filter_upwards [eventually_ge_atTop (k + 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (c_hi + 1), hcol_lo, hnot_hi] with
    n hnk hnhi h1 h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnt : BooleanFunction.IsNontrivialUpperSet (rawNotCol n k) :=
    isNontrivialUpperSet_rawNotCol hk1 hnk
  let q_lo : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (c_lo / (n : ℝ))
  let q_hi : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (c_hi / (n : ℝ))
  have hq_lo_val : (q_lo : ℝ) = c_lo / (n : ℝ) := congrArg Subtype.val
    (Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩)
  have hq_hi_val : (q_hi : ℝ) = c_hi / (n : ℝ) := congrArg Subtype.val
    (Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩)
  have hcompl_lo : (G(Fin n, q_lo)).real {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} =
      1 - (G(Fin n, q_lo)).real {G : _root_.SimpleGraph (Fin n) | G.Colorable k} := by
    rw [show {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} = {G | G.Colorable k}ᶜ from rfl,
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hraw_eq : {A : Finset (BooleanFunction.GraphEdge (Fin n)) |
      graphOfEdges A ∈ {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}} =
      rawNotCol n k := by ext A; simp [mem_rawNotCol_iff]
  have hmeas_lo : BooleanFunction.pBiasedMeasure (c_lo / (n : ℝ)) (rawNotCol n k) < α := by
    have hbr := binomialRandom_real_eq_pBiasedMeasure q_lo
      {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}
    rw [hq_lo_val, hraw_eq] at hbr
    change 1 - α < (G(Fin n, q_lo)).real {G | G.Colorable k} at h1
    linarith [hbr]
  have hmeas_hi : α < BooleanFunction.pBiasedMeasure (c_hi / (n : ℝ)) (rawNotCol n k) := by
    have hbr := binomialRandom_real_eq_pBiasedMeasure q_hi
      {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}
    rw [hq_hi_val, hraw_eq] at hbr
    change α < (G(Fin n, q_hi)).real {G | ¬ G.Colorable k} at h2
    linarith [hbr]
  have hlo_Icc : c_lo / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
  have hhi_Icc : c_hi / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
  refine ⟨?_, (BooleanFunction.thresholdProb_le_iff hnt hα hhi_Icc).mpr hmeas_hi.le⟩
  by_contra! hle
  exact hmeas_lo.not_ge ((BooleanFunction.thresholdProb_le_iff hnt hα hlo_Icc).mp hle)

/-! ### 2. Trimmed Family and Pseudoforest Booster Extraction -/

private def denseObstructions (n k₀ : ℕ) : Set (Finset (BooleanFunction.GraphEdge (Fin n))) :=
  {A | ∃ J ⊆ A, J.Nonempty ∧ #J ≤ k₀ ∧ #(incVerts J) < #J}

private def trimNotCol (n k k₀ : ℕ) : Set (Finset (BooleanFunction.GraphEdge (Fin n))) :=
  {A | ∃ A' ⊆ A, A' ∈ rawNotCol n k ∧ A' ∉ denseObstructions n k₀}

private lemma isUpperSet_trimNotCol (n k k₀ : ℕ) : IsUpperSet (trimNotCol n k k₀) :=
  fun _ _ hsub ⟨A', hA', h1, h2⟩ ↦ ⟨A', hA'.trans hsub, h1, h2⟩

private lemma trimNotCol_subset_rawNotCol (n k k₀ : ℕ) :
    trimNotCol n k k₀ ⊆ rawNotCol n k :=
  fun _ ⟨_, hA', h1, _⟩ ↦ isUpperSet_rawNotCol n k hA' h1

private lemma rawNotCol_diff_trimNotCol_subset (n k k₀ : ℕ) :
    rawNotCol n k \ trimNotCol n k k₀ ⊆ denseObstructions n k₀ := by
  intro A ⟨hraw, hnot⟩
  by_contra hnd
  exact hnot ⟨A, Finset.Subset.refl A, hraw, hnd⟩

private lemma pBiasedMeasure_denseObstructions_le {n k₀ : ℕ} {C_up p : ℝ}
    (hk₀_le : k₀ ≤ n) (_hC_nn : 0 ≤ C_up) (hn_pos : 1 ≤ n)
    (hpIcc : p ∈ Set.Icc (0 : ℝ) 1) (hp_le : p ≤ C_up / (n : ℝ)) :
    BooleanFunction.pBiasedMeasure p (denseObstructions n k₀) ≤
      (∑ m ∈ Finset.Icc 1 k₀, ((((m - 1).choose 2).choose m : ℕ) : ℝ) * C_up ^ m) / (n : ℝ) := by
  classical
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hcov : denseObstructions n k₀ ⊆
      ⋃ m ∈ Finset.Icc 1 k₀,
        ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1),
          ⋃ J ∈ (BooleanFunction.cliqueEdges S).powersetCard m,
            BooleanFunction.principalUpper J := by
    intro A ⟨J, hJA, hJne, hJk₀, hlt⟩
    set m := #J
    have hm_mem : m ∈ Finset.Icc 1 k₀ := Finset.mem_Icc.mpr ⟨hJne.card_pos, hJk₀⟩
    let rem : Finset (Fin n) := Finset.univ \ incVerts J
    have hrem_card : m - 1 - #(incVerts J) ≤ #rem := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTrem, hTcard⟩ := Finset.exists_subset_card_eq hrem_card
    let S : Finset (Fin n) := incVerts J ∪ T
    have hdisj : Disjoint (incVerts J) T :=
      Finset.disjoint_left.mpr fun v hvI hvT ↦ (Finset.mem_sdiff.mp (hTrem hvT)).2 hvI
    have hS_card : #S = m - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    have hJ_clique : J ⊆ BooleanFunction.cliqueEdges S := by
      intro e heJ
      rw [BooleanFunction.mem_cliqueEdges_iff]
      intro v hv
      refine Finset.mem_union_left _ ?_
      rw [incVerts_def]
      exact Finset.mem_biUnion.mpr ⟨e, heJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    exact Set.mem_biUnion hm_mem (Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hJ_clique, rfl⟩) hJA))
  refine (BooleanFunction.pBiasedMeasure_mono hpIcc hcov).trans ?_
  refine (BooleanFunction.pBiasedMeasure_biUnion_le hpIcc _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  refine (BooleanFunction.pBiasedMeasure_biUnion_le hpIcc _ _).trans ?_
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1),
      BooleanFunction.pBiasedMeasure p
        (⋃ J ∈ (BooleanFunction.cliqueEdges S).powersetCard m, BooleanFunction.principalUpper J) ≤
      ((((m - 1).choose 2).choose m : ℕ) : ℝ) * p ^ m := fun S hS ↦ by
    have hSc : #S = m - 1 := (Finset.mem_powersetCard.mp hS).2
    refine (BooleanFunction.pBiasedMeasure_biUnion_le hpIcc _ _).trans ?_
    have heq : ∀ J ∈ (BooleanFunction.cliqueEdges S).powersetCard m,
        BooleanFunction.pBiasedMeasure p (BooleanFunction.principalUpper J) = p ^ m :=
      fun J hJ ↦ by
        rw [BooleanFunction.pBiasedMeasure_principalUpper, (Finset.mem_powersetCard.mp hJ).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_powersetCard,
      BooleanFunction.card_cliqueEdges, hSc, nsmul_eq_mul]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hchoose_pow : (n.choose (m - 1) : ℝ) ≤ (n : ℝ) ^ (m - 1) := by
    have hnat : n.choose (m - 1) ≤ n ^ (m - 1) := by
      calc n.choose (m - 1)
          ≤ (m - 1).factorial * n.choose (m - 1) :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ = n.descFactorial (m - 1) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ n ^ (m - 1) := Nat.descFactorial_le_pow n (m - 1)
    exact_mod_cast hnat
  have hpm : p ^ m ≤ (C_up / (n : ℝ)) ^ m := pow_le_pow_left₀ hpIcc.1 hp_le m
  calc (n.choose (m - 1) : ℝ) * (((((m - 1).choose 2).choose m : ℕ) : ℝ) * p ^ m)
      = ((((m - 1).choose 2).choose m : ℕ) : ℝ) * ((n.choose (m - 1) : ℝ) * p ^ m) := by ring
    _ ≤ ((((m - 1).choose 2).choose m : ℕ) : ℝ) *
          ((n : ℝ) ^ (m - 1) * (C_up / (n : ℝ)) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul hchoose_pow hpm (pow_nonneg hpIcc.1 m) (by positivity)
    _ = ((((m - 1).choose 2).choose m : ℕ) : ℝ) * C_up ^ m / (n : ℝ) := by
        have hpow_n : (n : ℝ) ^ (m - 1) * (C_up / (n : ℝ)) ^ m = C_up ^ m / (n : ℝ) := by
          rw [div_pow, show (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) by
            rw [← pow_succ, Nat.sub_add_cancel hm1]]
          field_simp [hn_r_pos.ne']
        rw [hpow_n, mul_div_assoc]

private lemma exists_pseudoforest_booster {n k k₀ : ℕ} {p δ : ℝ}
    (hpIcc : p ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    {B : Finset (BooleanFunction.GraphEdge (Fin n))} (hB_card : #B ≤ k₀)
    (hboost : BooleanFunction.pBiasedMeasure p (trimNotCol n k k₀) + δ ≤
      BooleanFunction.pBiasedCondMeasure p (trimNotCol n k k₀) B) :
    ∃ B₀ ⊆ B, B₀.Nonempty ∧ #B₀ ≤ k₀ ∧ IsEdgePseudoforest B₀ ∧
      δ / (2 : ℝ) ^ k₀ - BooleanFunction.pBiasedMeasure p (denseObstructions n k₀) ≤
        BooleanFunction.pBiasedCondMeasure p (rawNotCol n k) B₀ -
          BooleanFunction.pBiasedMeasure p (rawNotCol n k) := by
  classical
  let 𝒰 := trimNotCol n k k₀
  have h𝒰_up : IsUpperSet 𝒰 := isUpperSet_trimNotCol n k k₀
  have hdiff_eq : ∀ S : Finset (BooleanFunction.GraphEdge (Fin n)),
      BooleanFunction.pBiasedMeasure p ({A | A ∪ S ∈ 𝒰} \ 𝒰) =
        BooleanFunction.pBiasedCondMeasure p 𝒰 S - BooleanFunction.pBiasedMeasure p 𝒰 := fun S ↦ by
    have hun : {A | A ∪ S ∈ 𝒰} = 𝒰 ∪ ({A | A ∪ S ∈ 𝒰} \ 𝒰) := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
      exact ⟨fun h ↦ by by_cases hA : A ∈ 𝒰; exacts [Or.inl hA, Or.inr ⟨h, hA⟩],
        fun h ↦ h.elim (fun hA ↦ h𝒰_up Finset.subset_union_left hA) And.left⟩
    have hinter : 𝒰 ∩ ({A | A ∪ S ∈ 𝒰} \ 𝒰) = ∅ := by ext A; simp
    have hid := BooleanFunction.pBiasedMeasure_union_add_inter p 𝒰 ({A | A ∪ S ∈ 𝒰} \ 𝒰)
    rw [← hun, hinter, BooleanFunction.pBiasedMeasure_empty, add_zero,
      ← BooleanFunction.pBiasedCondMeasure_def] at hid
    linarith
  let PFs := B.powerset.filter fun B₀ ↦ B₀.Nonempty ∧ IsEdgePseudoforest B₀
  have hcov : {A | A ∪ B ∈ 𝒰} \ 𝒰 ⊆ ⋃ B₀ ∈ PFs, ({A | A ∪ B₀ ∈ 𝒰} \ 𝒰) := by
    intro A ⟨hAB, hnotA⟩
    obtain ⟨A', hA'_sub, hA'_raw, hA'_nd⟩ := hAB
    let B₀ := A' ∩ B
    have hB₀_sub : B₀ ⊆ B := Finset.inter_subset_right
    have hB₀_ne : B₀.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsubA : A' ⊆ A := fun e he ↦ by
        rcases Finset.mem_union.mp (hA'_sub he) with heA | heB
        · exact heA
        · exfalso; have : e ∈ B₀ := Finset.mem_inter.mpr ⟨he, heB⟩; simp [hemp] at this
      exact hnotA ⟨A', hsubA, hA'_raw, hA'_nd⟩
    have hB₀_pf : IsEdgePseudoforest B₀ := by
      rw [isEdgePseudoforest_def]
      intro J hJB₀ hJne
      by_contra! hlt
      exact hA'_nd ⟨J, hJB₀.trans Finset.inter_subset_left, hJne,
        (Finset.card_le_card (hJB₀.trans hB₀_sub)).trans hB_card, hlt⟩
    have hA'_sub0 : A' ⊆ A ∪ B₀ := fun e he ↦ by
      rcases Finset.mem_union.mp (hA'_sub he) with heA | heB
      · exact Finset.mem_union_left _ heA
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, heB⟩)
    exact Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀_sub, hB₀_ne, hB₀_pf⟩)
      ⟨⟨A', hA'_sub0, hA'_raw, hA'_nd⟩, hnotA⟩
  have hsum_ge : δ ≤ ∑ B₀ ∈ PFs,
      (BooleanFunction.pBiasedCondMeasure p 𝒰 B₀ - BooleanFunction.pBiasedMeasure p 𝒰) := by
    have h1 := (BooleanFunction.pBiasedMeasure_mono hpIcc hcov).trans
      (BooleanFunction.pBiasedMeasure_biUnion_le hpIcc PFs fun B₀ ↦ {A | A ∪ B₀ ∈ 𝒰} \ 𝒰)
    rw [hdiff_eq B] at h1
    simp_rw [hdiff_eq] at h1
    linarith
  have hPFs_card : (#PFs : ℝ) ≤ (2 : ℝ) ^ k₀ := by
    have hnat : #PFs ≤ 2 ^ k₀ :=
      (Finset.card_filter_le _ _).trans
        ((Finset.card_powerset B).trans_le (Nat.pow_le_pow_right (by norm_num) hB_card))
    exact_mod_cast hnat
  have hex : ∃ B₀ ∈ PFs,
      δ / (2 : ℝ) ^ k₀ ≤
        BooleanFunction.pBiasedCondMeasure p 𝒰 B₀ - BooleanFunction.pBiasedMeasure p 𝒰 := by
    by_contra! hall
    rcases PFs.eq_empty_or_nonempty with hemp | ⟨B₁, hB₁⟩
    · simp [hemp] at hsum_ge; linarith
    · have hstrict : ∑ B₀ ∈ PFs,
          (BooleanFunction.pBiasedCondMeasure p 𝒰 B₀ - BooleanFunction.pBiasedMeasure p 𝒰) <
          ∑ _B₀ ∈ PFs, (δ / (2 : ℝ) ^ k₀) :=
        Finset.sum_lt_sum (fun B₀ hB₀ ↦ (hall B₀ hB₀).le) ⟨B₁, hB₁, hall B₁ hB₁⟩
      rw [Finset.sum_const, nsmul_eq_mul] at hstrict
      have hmul : (#PFs : ℝ) * (δ / (2 : ℝ) ^ k₀) ≤ δ := by
        calc (#PFs : ℝ) * (δ / (2 : ℝ) ^ k₀)
            ≤ (2 : ℝ) ^ k₀ * (δ / (2 : ℝ) ^ k₀) :=
              mul_le_mul_of_nonneg_right hPFs_card (by positivity)
          _ = δ := mul_div_cancel₀ _ (by positivity)
      linarith
  obtain ⟨B₀, hB₀_mem, hB₀_boost⟩ := hex
  obtain ⟨hB₀_pow, hB₀_ne, hB₀_pf⟩ := Finset.mem_filter.mp hB₀_mem
  have hB₀_sub : B₀ ⊆ B := Finset.mem_powerset.mp hB₀_pow
  refine ⟨B₀, hB₀_sub, hB₀_ne, (Finset.card_le_card hB₀_sub).trans hB_card, hB₀_pf, ?_⟩
  have hcond_le : BooleanFunction.pBiasedCondMeasure p 𝒰 B₀ ≤
      BooleanFunction.pBiasedCondMeasure p (rawNotCol n k) B₀ := by
    rw [BooleanFunction.pBiasedCondMeasure_def, BooleanFunction.pBiasedCondMeasure_def]
    exact BooleanFunction.pBiasedMeasure_mono hpIcc fun _ hA ↦
      trimNotCol_subset_rawNotCol n k k₀ hA
  have hraw_le : BooleanFunction.pBiasedMeasure p (rawNotCol n k) ≤
      BooleanFunction.pBiasedMeasure p 𝒰 +
        BooleanFunction.pBiasedMeasure p (denseObstructions n k₀) := by
    have hsub : rawNotCol n k ⊆ 𝒰 ∪ denseObstructions n k₀ := fun A hA ↦ by
      by_cases hAU : A ∈ 𝒰
      · exact Or.inl hAU
      · exact Or.inr (rawNotCol_diff_trimNotCol_subset n k k₀ ⟨hA, hAU⟩)
    exact (BooleanFunction.pBiasedMeasure_mono hpIcc hsub).trans
      (BooleanFunction.pBiasedMeasure_union_le hpIcc _ _)
  linarith

/-! ### 3. Universal Parseval Slope Bound and Sharp-Threshold Width `o(1 / n)` -/

private lemma pBiasedTotalInf_le_sqrt_card_div {X : Type*} [Fintype X]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {𝒜 : Set (Finset X)} (h𝒜 : IsUpperSet 𝒜) :
    BooleanFunction.pBiasedTotalInf q 𝒜 ≤
      Real.sqrt ((Fintype.card X : ℝ) / (q * (1 - q))) := by
  classical
  have hq1q : 0 < q * (1 - q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  set sd : ℝ := Real.sqrt (q * (1 - q))
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hq1q
  have hsd_sq : sd ^ 2 = q * (1 - q) := Real.sq_sqrt hq1q.le
  let f : Finset X → ℝ := fun A ↦ if A ∈ 𝒜 then 1 else 0
  have hcoeff : ∀ x : X,
      BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x} =
        sd * BooleanFunction.pBiasedCoordInf q x 𝒜 := fun x ↦ by
    rw [BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff_def,
      BooleanFunction.GlobalHypercontractivity.pBiasedExpect_split_coord q x]
    have h1 : BooleanFunction.GlobalHypercontractivity.pBiasedExpect q
          (fun A ↦ f (insert x A) *
            BooleanFunction.GlobalHypercontractivity.pBiasedBasis q {x} (insert x A)) =
        ((1 - q) / sd) *
          BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (insert x A)) := by
      rw [← BooleanFunction.GlobalHypercontractivity.pBiasedExpect_mul_left]
      refine BooleanFunction.GlobalHypercontractivity.pBiasedExpect_congr fun A ↦ ?_
      rw [BooleanFunction.GlobalHypercontractivity.pBiasedBasis_singleton,
        BooleanFunction.GlobalHypercontractivity.pBiasedChar_of_mem
          (Finset.mem_insert_self x A)]
      ring
    have h2 : BooleanFunction.GlobalHypercontractivity.pBiasedExpect q
          (fun A ↦ f (A.erase x) *
            BooleanFunction.GlobalHypercontractivity.pBiasedBasis q {x} (A.erase x)) =
        (-q / sd) *
          BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (A.erase x)) := by
      rw [← BooleanFunction.GlobalHypercontractivity.pBiasedExpect_mul_left]
      refine BooleanFunction.GlobalHypercontractivity.pBiasedExpect_congr fun A ↦ ?_
      rw [BooleanFunction.GlobalHypercontractivity.pBiasedBasis_singleton,
        BooleanFunction.GlobalHypercontractivity.pBiasedChar_of_notMem
          (Finset.notMem_erase x A)]
      ring
    rw [h1, h2]
    have hdiff :
        BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (insert x A)) -
          BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (A.erase x)) =
        BooleanFunction.pBiasedCoordInf q x 𝒜 := by
      rw [← BooleanFunction.GlobalHypercontractivity.pBiasedExpect_sub,
        BooleanFunction.pBiasedCoordInf_upperSet_eq h𝒜,
        ← BooleanFunction.GlobalHypercontractivity.pBiasedExpect_indicator]
      refine BooleanFunction.GlobalHypercontractivity.pBiasedExpect_congr fun A ↦ ?_
      have hmono : A.erase x ∈ 𝒜 → insert x A ∈ 𝒜 :=
        h𝒜 ((Finset.erase_subset x A).trans (Finset.subset_insert x A))
      dsimp only [f]
      by_cases hi : insert x A ∈ 𝒜 <;> by_cases he : A.erase x ∈ 𝒜
      · simp [hi, he]
      · simp [hi, he]
      · exact False.elim (hi (hmono he))
      · simp [hi, he]
    have halg : q * ((1 - q) / sd *
          BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (insert x A))) +
        (1 - q) * (-q / sd *
          BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (A.erase x))) =
        (q * (1 - q) / sd) *
          (BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (insert x A)) -
            BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ f (A.erase x))) := by
      ring
    rw [halg, hdiff, ← hsd_sq, sq, mul_div_cancel_right₀ _ hsd_pos.ne']
  have hsum_sq_le :
      ∑ x : X, (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x}) ^ 2 ≤ 1 := by
    have hinj : Set.InjOn (fun x : X ↦ ({x} : Finset X)) ↑(Finset.univ : Finset X) :=
      fun _ _ _ _ h ↦ Finset.singleton_injective h
    calc ∑ x : X, (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x}) ^ 2
        = ∑ S ∈ (Finset.univ : Finset X).image (fun x ↦ ({x} : Finset X)),
            (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f S) ^ 2 :=
          (Finset.sum_image
            (f := fun S ↦ (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f S) ^ 2)
            hinj).symm
      _ ≤ ∑ S : Finset X,
            (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun A ↦ (f A) ^ 2) :=
          (BooleanFunction.GlobalHypercontractivity.pBiasedParseval_sq hq f).symm
      _ ≤ BooleanFunction.GlobalHypercontractivity.pBiasedExpect q (fun _ ↦ 1) :=
          BooleanFunction.GlobalHypercontractivity.pBiasedExpect_mono ⟨hq.1.le, hq.2.le⟩
            fun A ↦ by dsimp [f]; split_ifs <;> norm_num
      _ = 1 := BooleanFunction.GlobalHypercontractivity.pBiasedExpect_const q 1
  have hcs :
      (∑ x : X, BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x}) ^ 2 ≤
        (Fintype.card X : ℝ) *
          ∑ x : X,
            (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x}) ^ 2 := by
    have h0 : 0 ≤ ∑ x : X, ∑ y : X,
        (BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x} -
          BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {y}) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h0
    nlinarith [sq (∑ x : X, BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x})]
  have hsum_eq :
      (∑ x : X, BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff q f {x}) =
        sd * BooleanFunction.pBiasedTotalInf q 𝒜 := by
    simp_rw [hcoeff, ← Finset.mul_sum, BooleanFunction.pBiasedTotalInf_def]
  have hsq_le : (BooleanFunction.pBiasedTotalInf q 𝒜) ^ 2 ≤
      (Fintype.card X : ℝ) / (q * (1 - q)) := by
    rw [le_div_iff₀ hq1q, ← hsd_sq]
    have h1 : (sd * BooleanFunction.pBiasedTotalInf q 𝒜) ^ 2 ≤ (Fintype.card X : ℝ) := by
      rw [← hsum_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma pBiasedMeasure_sub_le_sqrt {X : Type*} [Fintype X]
    {p₁ p₂ c₀ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ < 1) (hc₀ : 0 < c₀)
    (hprod : ∀ q ∈ Set.Icc p₁ p₂, c₀ ≤ q * (1 - q))
    {𝒜 : Set (Finset X)} (h𝒜 : IsUpperSet 𝒜) :
    BooleanFunction.pBiasedMeasure p₂ 𝒜 - BooleanFunction.pBiasedMeasure p₁ 𝒜 ≤
      (p₂ - p₁) * Real.sqrt ((Fintype.card X : ℝ) / c₀) := by
  rcases hp₁₂.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨q, hqIoo, hslope⟩ := exists_hasDerivAt_eq_slope
      (f := fun t ↦ BooleanFunction.pBiasedMeasure t 𝒜)
      (f' := fun t ↦ BooleanFunction.pBiasedTotalInf t 𝒜) hlt
      (BooleanFunction.continuous_pBiasedMeasure 𝒜).continuousOn
      (fun t _ ↦ BooleanFunction.hasDerivAt_pBiasedMeasure h𝒜 t)
    have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₁.trans hqIoo.1, hqIoo.2.trans hp₂⟩
    have hinf_le : BooleanFunction.pBiasedTotalInf q 𝒜 ≤
        Real.sqrt ((Fintype.card X : ℝ) / c₀) :=
      (pBiasedTotalInf_le_sqrt_card_div hq01 h𝒜).trans (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc₀ (hprod q ⟨hqIoo.1.le, hqIoo.2.le⟩)))
    have hpos : 0 < p₂ - p₁ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    linarith [mul_le_mul_of_nonneg_right hinf_le hpos.le]

private lemma one_sub_div_sq_pow_choose_le {n m₀ u : ℕ} {η₁ R q' : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hη₁_pos : 0 < η₁) (hq'_pos : 0 < q') (hq'_lt1 : q' < 1)
    (hq'_def : q' = R / (n : ℝ) ^ 2)
    (hR_def : R = 16 * (Real.log (1 / η₁) + 1) / η₁ ^ 2)
    (hn_η₁ : 8 / η₁ < (n : ℝ)) (hm₀_ge_half : (n : ℝ) / 2 ≤ (m₀ : ℝ))
    (hu : η₁ * (m₀ : ℝ) ≤ (u : ℝ)) :
    (1 - q') ^ (u.choose 2) ≤ η₁ := by
  have hu_gt4 : 4 < (u : ℝ) := by
    have h1 : 4 < η₁ * ((n : ℝ) / 2) := by
      have := (div_lt_iff₀ hη₁_pos).mp hn_η₁
      linarith
    linarith [mul_le_mul_of_nonneg_left hm₀_ge_half hη₁_pos.le]
  have hu_ge1 : 1 ≤ u := by
    have : (4 : ℕ) < u := by exact_mod_cast hu_gt4
    omega
  have hch_ge : (u : ℝ) ^ 2 / 4 ≤ (u.choose 2 : ℝ) := by
    have hnat : u * (u - 1) = 2 * u.choose 2 := (Nat.choose_two_right u).symm ▸
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self u).two_dvd).symm
    have hr : (u : ℝ) * ((u : ℝ) - 1) = 2 * (u.choose 2 : ℝ) := by
      have h1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by rw [Nat.cast_sub hu_ge1, Nat.cast_one]
      have h2 : ((u * (u - 1) : ℕ) : ℝ) = ((2 * u.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at h2; rw [h1] at h2; exact h2
    have hu_half : (u : ℝ) / 2 ≤ (u : ℝ) - 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hu_half (Nat.cast_nonneg u)
    linarith [show (u : ℝ) * ((u : ℝ) / 2) = (u : ℝ) ^ 2 / 2 by ring]
  have h1q : 1 - q' ≤ Real.exp (-q') := by linarith [Real.add_one_le_exp (-q')]
  have hexp_bound : Real.log (1 / η₁) ≤ (u.choose 2 : ℝ) * q' := by
    have hu_n : η₁ * (n : ℝ) / 2 ≤ (u : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hm₀_ge_half hη₁_pos.le]
    have hsq : (η₁ * (n : ℝ) / 2) ^ 2 / 4 ≤ (u.choose 2 : ℝ) := by
      have : (η₁ * (n : ℝ) / 2) ^ 2 ≤ (u : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hu_n 2
      linarith
    have hstep1 : ((η₁ * (n : ℝ) / 2) ^ 2 / 4) * (R / (n : ℝ) ^ 2) = (η₁ ^ 2 / 16) * R := by
      calc ((η₁ * (n : ℝ) / 2) ^ 2 / 4) * (R / (n : ℝ) ^ 2)
          = ((η₁ ^ 2 / 16) * R) * ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
        _ = (η₁ ^ 2 / 16) * R := by rw [div_self (pow_ne_zero 2 hn_pos.ne'), mul_one]
    have hstep2 : (η₁ ^ 2 / 16) * R = Real.log (1 / η₁) + 1 := by
      rw [hR_def]
      calc (η₁ ^ 2 / 16) * (16 * (Real.log (1 / η₁) + 1) / η₁ ^ 2)
          = (Real.log (1 / η₁) + 1) * (η₁ ^ 2 / η₁ ^ 2) := by ring
        _ = Real.log (1 / η₁) + 1 := by rw [div_self (pow_ne_zero 2 hη₁_pos.ne'), mul_one]
    have hm := mul_le_mul_of_nonneg_right hsq hq'_pos.le
    rw [hq'_def, hstep1, hstep2, ← hq'_def] at hm
    linarith
  calc (1 - q') ^ (u.choose 2)
      ≤ (Real.exp (-q')) ^ (u.choose 2) := pow_le_pow_left₀ (sub_nonneg.mpr hq'_lt1.le) h1q _
    _ = Real.exp (-(u.choose 2 : ℝ) * q') := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / η₁)) := Real.exp_le_exp.mpr (by linarith)
    _ = η₁ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

private lemma achlioptasFriedgut_width_eventually_lt {k : ℕ} (hk : 3 ≤ k)
    {ε η₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hη₀ : 0 < η₀) :
    ∀ᶠ n : ℕ in atTop,
      BooleanFunction.thresholdProb (1 - ε) (rawNotCol n k) -
        BooleanFunction.thresholdProb ε (rawNotCol n k) < η₀ / (n : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨C_up, hC_up_def⟩ : ∃ x : ℝ, x = 2 * (k : ℝ) * Real.log (k : ℝ) + 1 := ⟨_, rfl⟩
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hC_up_pos : 1 < C_up := by
    rw [hC_up_def]
    have : (0 : ℝ) < 2 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    linarith
  have hC_up_pos0 : 0 < C_up := zero_lt_one.trans hC_up_pos
  obtain ⟨τ, hτ_def⟩ : ∃ x : ℝ, x = ε / 2 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ_def]; exact half_pos hε0
  have hτ_half : τ ≤ 1 / 2 := by rw [hτ_def]; linarith
  obtain ⟨C_inf, hC_inf_def⟩ : ∃ x : ℝ, x = C_up / η₀ := ⟨_, rfl⟩
  have hC_inf_pos : 0 < C_inf := by rw [hC_inf_def]; exact div_pos hC_up_pos0 hη₀
  obtain ⟨k₀_raw, δ_raw, hδ_raw_pos, hFB⟩ :=
    BooleanFunction.friedgut_bourgain_sharp_threshold.{0} hC_inf_pos hτ0 hτ_half
  obtain ⟨k₀, hk₀_def⟩ : ∃ m : ℕ, m = max k₀_raw 1 := ⟨_, rfl⟩
  have hk₀1 : 1 ≤ k₀ := by rw [hk₀_def]; exact le_max_right _ _
  have hk₀_raw_le : k₀_raw ≤ k₀ := by rw [hk₀_def]; exact le_max_left _ _
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min δ_raw 1 := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min hδ_raw_pos zero_lt_one
  have hδ_le1 : δ ≤ 1 := by rw [hδ_def]; exact min_le_right _ _
  have hδ_le_raw : δ ≤ δ_raw := by rw [hδ_def]; exact min_le_left _ _
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ x : ℝ, x = δ / (2 * (2 : ℝ) ^ k₀) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_def]; positivity
  have hδ₁_le : δ₁ ≤ 1 / 4 := by
    rw [hδ₁_def, div_le_iff₀ (by positivity)]
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k₀ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk₀1
    linarith
  obtain ⟨A_dense, hA_dense_def⟩ : ∃ x : ℝ,
      x = ∑ m ∈ Finset.Icc 1 k₀, ((((m - 1).choose 2).choose m : ℕ) : ℝ) * C_up ^ m := ⟨_, rfl⟩
  have hA_nn : 0 ≤ A_dense := by rw [hA_dense_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨D, hD_def⟩ : ∃ m : ℕ, m = ⌊32 * (k₀ : ℝ) * C_up / δ₁⌋₊ + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD_def]; exact Nat.succ_pos _
  have hD_gt : 32 * (k₀ : ℝ) * C_up / δ₁ < (D : ℝ) := by
    rw [hD_def]; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨M_max, hM_max_def⟩ : ∃ m : ℕ, m = 2 * k₀ * D := ⟨_, rfl⟩
  have hM_max_pos : 1 ≤ M_max := by
    rw [hM_max_def]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨η₁, hη₁_def⟩ : ∃ x : ℝ, x = δ₁ / (8 * (M_max : ℝ)) := ⟨_, rfl⟩
  have hη₁_pos : 0 < η₁ := by rw [hη₁_def]; positivity
  have hη₁_lt1 : η₁ < 1 := by
    rw [hη₁_def, div_lt_one (by positivity)]
    have hM1 : (1 : ℝ) ≤ M_max := by exact_mod_cast hM_max_pos
    linarith
  have hlog_η₁_pos : 0 < Real.log (1 / η₁) :=
    Real.log_pos ((one_lt_div hη₁_pos).mpr hη₁_lt1)
  obtain ⟨R, hR_def⟩ : ∃ x : ℝ, x = 16 * (Real.log (1 / η₁) + 1) / η₁ ^ 2 := ⟨_, rfl⟩
  have hR_pos : 0 < R := by rw [hR_def]; positivity
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have h1ε_Ioo : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hev_p1 := eventually_thresholdProb_mem_Ioc hk hε_Ioo (c_lo := 1 / 2) (c_hi := C_up)
    (by norm_num) (by norm_num) (by rw [hC_up_def]; linarith)
  have hev_p2 := eventually_thresholdProb_mem_Ioc hk h1ε_Ioo (c_lo := 1 / 2) (c_hi := C_up)
    (by norm_num) (by norm_num) (by rw [hC_up_def]; linarith)
  filter_upwards [eventually_ge_atTop (max (k + 1) (4 * k₀ + 2 * D + 4)),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop
      (8 / η₁ + (2 * A_dense / ε + 4 * A_dense / δ₁) + 1),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop
      (16 * (((2 * k₀).choose 2 : ℕ) : ℝ) * C_up / δ₁ +
        64 * (k₀ : ℝ) * (D ^ 2 : ℝ) / δ₁ + 1),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop
      (R + 4 * C_up + 4 * (M_max : ℝ) * R + 8 * ((M_max : ℝ) * R / δ₁) ^ 2 + 1),
    hev_p1, hev_p2] with n hn_nat hb1 hb2 hb3 hp1_bds hp2_bds
  by_contra! hwidth_ge
  have hnk : k + 1 ≤ n := (le_max_left _ _).trans hn_nat
  have hn_comb : 4 * k₀ + 2 * D + 4 ≤ n := (le_max_right _ _).trans hn_nat
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_η₁ : 8 / η₁ < (n : ℝ) := by
    have : 0 ≤ 2 * A_dense / ε + 4 * A_dense / δ₁ := by positivity
    linarith
  have hn_Ad : 2 * A_dense / ε + 4 * A_dense / δ₁ < (n : ℝ) := by
    have : 0 ≤ 8 / η₁ := by positivity
    linarith
  have hn_err : 16 * (((2 * k₀).choose 2 : ℕ) : ℝ) * C_up / δ₁ +
      64 * (k₀ : ℝ) * (D ^ 2 : ℝ) / δ₁ < (n : ℝ) := by linarith
  have hn_R : R + 4 * C_up + 4 * (M_max : ℝ) * R < (n : ℝ) := by
    have : 0 ≤ 8 * ((M_max : ℝ) * R / δ₁) ^ 2 := by positivity
    linarith
  have hn_slope : 8 * ((M_max : ℝ) * R / δ₁) ^ 2 < (n : ℝ) := by
    have : 0 ≤ R + 4 * C_up + 4 * (M_max : ℝ) * R := by positivity
    linarith
  have hnt : BooleanFunction.IsNontrivialUpperSet (rawNotCol n k) :=
    isNontrivialUpperSet_rawNotCol hk1 hnk
  obtain ⟨p₁, hp₁_def⟩ : ∃ x : ℝ, x = BooleanFunction.thresholdProb ε (rawNotCol n k) := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂_def⟩ : ∃ x : ℝ,
      x = BooleanFunction.thresholdProb (1 - ε) (rawNotCol n k) := ⟨_, rfl⟩
  rw [← hp₁_def] at hp1_bds hwidth_ge
  rw [← hp₂_def] at hp2_bds hwidth_ge
  have hp₁_Ioo : p₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    hp₁_def ▸ BooleanFunction.thresholdProb_mem_Ioo hnt hε_Ioo
  have hp₂_Ioo : p₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    hp₂_def ▸ BooleanFunction.thresholdProb_mem_Ioo hnt h1ε_Ioo
  have hw_pos : 0 < η₀ / (n : ℝ) := div_pos hη₀ hn_pos
  have hp₁₂_lt : p₁ < p₂ := by linarith
  obtain ⟨𝒰, h𝒰_def⟩ : ∃ S : Set (Finset (BooleanFunction.GraphEdge (Fin n))),
      S = trimNotCol n k k₀ := ⟨_, rfl⟩
  have h𝒰_up : IsUpperSet 𝒰 := h𝒰_def ▸ isUpperSet_trimNotCol n k k₀
  have hk₀_le_n : k₀ ≤ n := by omega
  have hAd_ε : A_dense / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hlt : 2 * A_dense / ε < (n : ℝ) := by
      have : 0 ≤ 4 * A_dense / δ₁ := by positivity
      linarith
    have hmul := (div_lt_iff₀ hε0).mp hlt
    linarith
  have hAd_δ₁ : A_dense / (n : ℝ) < δ₁ / 4 := by
    rw [div_lt_iff₀ hn_pos]
    have hlt : 4 * A_dense / δ₁ < (n : ℝ) := by
      have : 0 ≤ 2 * A_dense / ε := by positivity
      linarith
    have hmul := (div_lt_iff₀ hδ₁_pos).mp hlt
    linarith
  have hdense_p₁ : BooleanFunction.pBiasedMeasure p₁ (denseObstructions n k₀) ≤
      A_dense / (n : ℝ) := by
    have h := pBiasedMeasure_denseObstructions_le hk₀_le_n hC_up_pos0.le hn1
      ⟨hp₁_Ioo.1.le, hp₁_Ioo.2.le⟩ (hp₁₂_lt.le.trans hp2_bds.2)
    rwa [← hA_dense_def] at h
  have hraw_p₁_eq : BooleanFunction.pBiasedMeasure p₁ (rawNotCol n k) = ε :=
    hp₁_def ▸ BooleanFunction.pBiasedMeasure_thresholdProb hnt hε_Ioo
  have hraw_p₂_eq : BooleanFunction.pBiasedMeasure p₂ (rawNotCol n k) = 1 - ε :=
    hp₂_def ▸ BooleanFunction.pBiasedMeasure_thresholdProb hnt h1ε_Ioo
  have h𝒰_p₁_ge : τ ≤ BooleanFunction.pBiasedMeasure p₁ 𝒰 := by
    have hsub : rawNotCol n k ⊆ 𝒰 ∪ denseObstructions n k₀ := fun A hA ↦ by
      by_cases hAU : A ∈ 𝒰
      · exact Or.inl hAU
      · rw [h𝒰_def] at hAU
        exact Or.inr (rawNotCol_diff_trimNotCol_subset n k k₀ ⟨hA, hAU⟩)
    have hle := (BooleanFunction.pBiasedMeasure_mono ⟨hp₁_Ioo.1.le, hp₁_Ioo.2.le⟩ hsub).trans
      (BooleanFunction.pBiasedMeasure_union_le ⟨hp₁_Ioo.1.le, hp₁_Ioo.2.le⟩ _ _)
    rw [hτ_def]; linarith
  have h𝒰_p₂_le : BooleanFunction.pBiasedMeasure p₂ 𝒰 ≤ 1 - τ := by
    have hle := BooleanFunction.pBiasedMeasure_mono ⟨hp₂_Ioo.1.le, hp₂_Ioo.2.le⟩
      (h𝒰_def ▸ trimNotCol_subset_rawNotCol n k k₀)
    rw [hτ_def]; linarith
  obtain ⟨p, hpIoo, hslope⟩ := exists_hasDerivAt_eq_slope
    (f := fun t ↦ BooleanFunction.pBiasedMeasure t 𝒰)
    (f' := fun t ↦ BooleanFunction.pBiasedTotalInf t 𝒰) hp₁₂_lt
    (BooleanFunction.continuous_pBiasedMeasure 𝒰).continuousOn
    (fun t _ ↦ BooleanFunction.hasDerivAt_pBiasedMeasure h𝒰_up t)
  have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₁_Ioo.1.trans hpIoo.1, hpIoo.2.trans hp₂_Ioo.2⟩
  have hp_pos : 0 < p := hp01.1
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp01.1.le, hp01.2.le⟩
  have hp_le_Cup : p ≤ C_up / (n : ℝ) := hpIoo.2.le.trans hp2_bds.2
  have hp_ge_half : (1 / 2 : ℝ) / (n : ℝ) < p := hp1_bds.1.trans hpIoo.1
  have hμp_lo : τ ≤ BooleanFunction.pBiasedMeasure p 𝒰 :=
    h𝒰_p₁_ge.trans (BooleanFunction.monotoneOn_pBiasedMeasure h𝒰_up
      ⟨hp₁_Ioo.1.le, hp₁_Ioo.2.le⟩ hpIcc hpIoo.1.le)
  have hμp_hi : BooleanFunction.pBiasedMeasure p 𝒰 ≤ 1 - τ :=
    (BooleanFunction.monotoneOn_pBiasedMeasure h𝒰_up
      hpIcc ⟨hp₂_Ioo.1.le, hp₂_Ioo.2.le⟩ hpIoo.2.le).trans h𝒰_p₂_le
  have hpinf : p * BooleanFunction.pBiasedTotalInf p 𝒰 ≤ C_inf := by
    have hdiff_le1 : BooleanFunction.pBiasedMeasure p₂ 𝒰 -
        BooleanFunction.pBiasedMeasure p₁ 𝒰 ≤ 1 := by
      linarith [BooleanFunction.pBiasedMeasure_nonneg ⟨hp₁_Ioo.1.le, hp₁_Ioo.2.le⟩ 𝒰,
        BooleanFunction.pBiasedMeasure_le_one ⟨hp₂_Ioo.1.le, hp₂_Ioo.2.le⟩ 𝒰]
    have hinf_le : BooleanFunction.pBiasedTotalInf p 𝒰 ≤ (n : ℝ) / η₀ := by
      rw [hslope]
      calc (BooleanFunction.pBiasedMeasure p₂ 𝒰 - BooleanFunction.pBiasedMeasure p₁ 𝒰) /
            (p₂ - p₁)
          ≤ 1 / (p₂ - p₁) := div_le_div_of_nonneg_right hdiff_le1 (sub_pos.mpr hp₁₂_lt).le
        _ ≤ 1 / (η₀ / (n : ℝ)) := div_le_div_of_nonneg_left zero_le_one hw_pos hwidth_ge
        _ = (n : ℝ) / η₀ := one_div_div η₀ (n : ℝ)
    calc p * BooleanFunction.pBiasedTotalInf p 𝒰
        ≤ (C_up / (n : ℝ)) * ((n : ℝ) / η₀) :=
          mul_le_mul hp_le_Cup hinf_le (BooleanFunction.pBiasedTotalInf_nonneg hpIcc 𝒰)
            (by positivity)
      _ = C_inf := by
          rw [hC_inf_def, div_mul_div_cancel₀ hn_pos.ne']
  obtain ⟨B, _, hB_card_raw, hB_boost_raw⟩ := hFB hp01.1 hp01.2 𝒰 h𝒰_up hμp_lo hμp_hi hpinf
  have hB_card : #B ≤ k₀ := hB_card_raw.trans hk₀_raw_le
  have hB_boost : BooleanFunction.pBiasedMeasure p 𝒰 + δ ≤
      BooleanFunction.pBiasedCondMeasure p 𝒰 B := by
    linarith [hδ_le_raw]
  rw [h𝒰_def] at hB_boost
  obtain ⟨B₀, _, hB₀_ne, hB₀_card, hB₀_pf, hB₀_boost⟩ :=
    exists_pseudoforest_booster hpIcc hδ_pos hB_card hB_boost
  have hdense_p : BooleanFunction.pBiasedMeasure p (denseObstructions n k₀) ≤
      A_dense / (n : ℝ) := by
    have h := pBiasedMeasure_denseObstructions_le hk₀_le_n hC_up_pos0.le hn1 hpIcc hp_le_Cup
    rwa [← hA_dense_def] at h
  have hboost_raw : 7 * δ₁ / 4 ≤
      BooleanFunction.pBiasedCondMeasure p (rawNotCol n k) B₀ -
        BooleanFunction.pBiasedMeasure p (rawNotCol n k) := by
    have h2δ₁ : δ / (2 : ℝ) ^ k₀ = 2 * δ₁ := by rw [hδ₁_def]; ring
    linarith
  obtain ⟨m₀, hm₀_def⟩ : ∃ m : ℕ, m = #(Finset.univ \ incVerts B₀) := ⟨_, rfl⟩
  have hinc_le : #(incVerts B₀) ≤ 2 * k₀ :=
    (card_incVerts_le_two_mul B₀).trans (Nat.mul_le_mul_left 2 hB₀_card)
  have hm₀_eq : m₀ = n - #(incVerts B₀) := by
    rw [hm₀_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hDm : D ≤ m₀ := by omega
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_ge_half : (n : ℝ) / 2 ≤ (m₀ : ℝ) := by
    have hnat : n ≤ 2 * m₀ := by omega
    have hr : (n : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hnat
    linarith
  have hm₀_le_n : (m₀ : ℝ) ≤ (n : ℝ) := by
    have hnat : m₀ ≤ n := by omega
    exact_mod_cast hnat
  obtain ⟨h, cList, _, hh_le, hexp⟩ :=
    neighborhood_exposure_bound hk hD1 hB₀_ne hB₀_pf (hm₀_def ▸ hDm) hpIcc
  have hh_2k₀ : h ≤ 2 * k₀ := hh_le.trans (Nat.mul_le_mul_left 2 hB₀_card)
  have herr_in : (h.choose 2 : ℝ) * p < δ₁ / 16 := by
    have hch : (h.choose 2 : ℝ) ≤ (((2 * k₀).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 hh_2k₀
    calc (h.choose 2 : ℝ) * p
        ≤ (((2 * k₀).choose 2 : ℕ) : ℝ) * (C_up / (n : ℝ)) :=
          mul_le_mul hch hp_le_Cup hp_pos.le (by positivity)
      _ < δ₁ / 16 := by
          rw [← mul_div_assoc, div_lt_iff₀ hn_pos]
          have hlt : 16 * (((2 * k₀).choose 2 : ℕ) : ℝ) * C_up / δ₁ < (n : ℝ) := by
            have : 0 ≤ 64 * (k₀ : ℝ) * (D ^ 2 : ℝ) / δ₁ := by positivity
            linarith
          have hmul := (div_lt_iff₀ hδ₁_pos).mp hlt
          linarith
  have herr_mk : (h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (m₀ : ℝ)) <
      3 * δ₁ / 16 := by
    have hhr : (h : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast hh_2k₀
    have ht1 : (h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ)) ≤
        2 * (k₀ : ℝ) * C_up / (D : ℝ) := by
      have hmp : (m₀ : ℝ) * p ≤ C_up := by
        calc (m₀ : ℝ) * p ≤ (n : ℝ) * (C_up / (n : ℝ)) :=
              mul_le_mul hm₀_le_n hp_le_Cup hp_pos.le hn_pos.le
          _ = C_up := mul_div_cancel₀ _ hn_pos.ne'
      calc (h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ))
          ≤ (2 * (k₀ : ℝ)) * (C_up / (D : ℝ)) :=
            mul_le_mul hhr (div_le_div_of_nonneg_right hmp (Nat.cast_nonneg D))
              (by positivity) (by positivity)
        _ = 2 * (k₀ : ℝ) * C_up / (D : ℝ) := by ring
    have ht1_lt : 2 * (k₀ : ℝ) * C_up / (D : ℝ) < δ₁ / 16 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hD1)]
      have hmul := (div_lt_iff₀ hδ₁_pos).mp hD_gt
      linarith
    have ht2 : (h : ℝ) * ((D ^ 2 : ℝ) / (m₀ : ℝ)) ≤
        4 * (k₀ : ℝ) * (D ^ 2 : ℝ) / (n : ℝ) := by
      have hdiv : (D ^ 2 : ℝ) / (m₀ : ℝ) ≤ (D ^ 2 : ℝ) / ((n : ℝ) / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (half_pos hn_pos) hm₀_ge_half
      calc (h : ℝ) * ((D ^ 2 : ℝ) / (m₀ : ℝ))
          ≤ (2 * (k₀ : ℝ)) * ((D ^ 2 : ℝ) / ((n : ℝ) / 2)) :=
            mul_le_mul hhr hdiv (by positivity) (by positivity)
        _ = 4 * (k₀ : ℝ) * (D ^ 2 : ℝ) / (n : ℝ) := by ring
    have ht2_lt : 4 * (k₀ : ℝ) * (D ^ 2 : ℝ) / (n : ℝ) < δ₁ / 8 := by
      rw [div_lt_iff₀ hn_pos]
      have hlt : 64 * (k₀ : ℝ) * (D ^ 2 : ℝ) / δ₁ < (n : ℝ) := by
        have : 0 ≤ 16 * (((2 * k₀).choose 2 : ℕ) : ℝ) * C_up / δ₁ := by positivity
        linarith
      have hmul := (div_lt_iff₀ hδ₁_pos).mp hlt
      have hkD_pos : 0 < (k₀ : ℝ) * (D ^ 2 : ℝ) := by positivity
      linarith
    linarith
  obtain ⟨q', hq'_def⟩ : ∃ x : ℝ, x = R / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq'_pos : 0 < q' := by rw [hq'_def]; positivity
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right hn_pos.le (by exact_mod_cast hn1)
  have hq'_lt1 : q' < 1 := by
    rw [hq'_def, div_lt_one (by positivity)]
    have hR_lt_n : R < (n : ℝ) := by
      have : 0 ≤ 4 * C_up + 4 * (M_max : ℝ) * R := by positivity
      linarith
    exact hR_lt_n.trans_le hn_le_sq
  have hq'_Icc : q' ∈ Set.Icc (0 : ℝ) 1 := ⟨hq'_pos.le, hq'_lt1.le⟩
  have hpow_le : ∀ u : ℕ,
      η₁ * (#(Finset.univ \ incVerts B₀) : ℝ) ≤ (u : ℝ) → (1 - q') ^ (u.choose 2) ≤ η₁ := by
    rw [← hm₀_def]
    intro u hu
    exact one_sub_div_sq_pow_choose_le hn_pos hη₁_pos hq'_pos hq'_lt1 hq'_def hR_def
      hn_η₁ hm₀_ge_half hu
  have hM_le : h * D ≤ M_max := by rw [hM_max_def]; exact Nat.mul_le_mul_right D hh_2k₀
  have hsprinkle := iter_spoils_sprinkle (hm₀_def ▸ hm₀_pos) cList hpIcc hη₁_pos hq'_Icc hpow_le
  have hMη₁_le : ((h * D : ℕ) : ℝ) * η₁ ≤ δ₁ / 8 := by
    have hMr : ((h * D : ℕ) : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM_le
    calc ((h * D : ℕ) : ℝ) * η₁ ≤ (M_max : ℝ) * (δ₁ / (8 * (M_max : ℝ))) := by
          rw [hη₁_def]; exact mul_le_mul_of_nonneg_right hMr (by positivity)
      _ = (δ₁ / 8) * ((M_max : ℝ) / (M_max : ℝ)) := by ring
      _ = δ₁ / 8 := by rw [div_self (Nat.cast_ne_zero.mpr (by omega)), mul_one]
  obtain ⟨p_star, hp_star_def⟩ : ∃ x : ℝ, x = iterProb p q' (h * D) := ⟨_, rfl⟩
  have hp_star_bds := iterProb_bounds hpIcc hq'_Icc (h * D)
  rw [← hp_star_def] at hp_star_bds
  have hjump_ge : δ₁ ≤
      BooleanFunction.pBiasedMeasure p_star (rawNotCol n k) -
        BooleanFunction.pBiasedMeasure p (rawNotCol n k) := by
    dsimp only at hexp
    rw [← hm₀_def] at hexp hsprinkle
    rw [← hp_star_def] at hsprinkle
    have hcomb := hexp.trans (sub_le_iff_le_add.mp hsprinkle)
    linarith only [hδ₁_pos, hboost_raw, herr_in, herr_mk, hcomb, hMη₁_le]
  have hp_star_diff : p_star - p ≤ (M_max : ℝ) * R / (n : ℝ) ^ 2 := by
    have hMr : ((h * D : ℕ) : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM_le
    calc p_star - p ≤ ((h * D : ℕ) : ℝ) * q' := by linarith only [hp_star_bds.2.2]
      _ ≤ (M_max : ℝ) * (R / (n : ℝ) ^ 2) := by
          rw [hq'_def]; exact mul_le_mul_of_nonneg_right hMr (by positivity)
      _ = (M_max : ℝ) * R / (n : ℝ) ^ 2 := by ring
  have hp_star_lt_half : p_star < 1 / 2 := by
    have h1 : (M_max : ℝ) * R / (n : ℝ) ^ 2 ≤ (M_max : ℝ) * R / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos hn_le_sq
    have h2 : (C_up + (M_max : ℝ) * R) / (n : ℝ) < 1 / 4 := by
      rw [div_lt_iff₀ hn_pos]; linarith only [hn_R, hR_pos]
    have h3 : p + (M_max : ℝ) * R / (n : ℝ) ≤ (C_up + (M_max : ℝ) * R) / (n : ℝ) := by
      rw [add_div]; linarith only [hp_le_Cup]
    linarith only [hp_star_diff, h1, h2, h3]
  have hprod_ge : ∀ q ∈ Set.Icc p p_star, 1 / (4 * (n : ℝ)) ≤ q * (1 - q) := by
    intro q hq
    have hq_lo : 1 / (2 * (n : ℝ)) ≤ q := by
      have hid : (1 / 2 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by ring
      linarith only [hq.1, hp_ge_half, hid]
    have hq_hi : 1 / 2 ≤ 1 - q := by linarith only [hq.2, hp_star_lt_half]
    calc 1 / (4 * (n : ℝ))
        = (1 / (2 * (n : ℝ))) * (1 / 2) := by ring
      _ ≤ q * (1 - q) := mul_le_mul hq_lo hq_hi (by norm_num) (by linarith only [hq.1, hp_pos])
  have hparseval := pBiasedMeasure_sub_le_sqrt hp_pos hp_star_bds.2.1
    (hp_star_lt_half.trans (by norm_num)) (by positivity : 0 < 1 / (4 * (n : ℝ)))
    hprod_ge (isUpperSet_rawNotCol n k)
  have hcard_edges : (Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) ≤
      (n : ℝ) ^ 2 / 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag,
      Fintype.card_fin]
    have hnat : 2 * n.choose 2 ≤ n * n := by
      have h1 : n * (n - 1) = 2 * n.choose 2 := (Nat.choose_two_right n).symm ▸
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd).symm
      rw [← h1]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hr : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hnat
    linarith only [hr]
  have hsqrt_le : Real.sqrt
      ((Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) / (1 / (4 * (n : ℝ)))) ≤
      Real.sqrt (2 * (n : ℝ) ^ 3) := by
    refine Real.sqrt_le_sqrt ?_
    calc (Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) / (1 / (4 * (n : ℝ)))
        ≤ ((n : ℝ) ^ 2 / 2) / (1 / (4 * (n : ℝ))) :=
          div_le_div_of_nonneg_right hcard_edges (by positivity)
      _ = 2 * (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']; ring
  have hjump_lt : (p_star - p) * Real.sqrt (2 * (n : ℝ) ^ 3) < δ₁ / 2 := by
    have h1 : (p_star - p) * Real.sqrt (2 * (n : ℝ) ^ 3) ≤
        ((M_max : ℝ) * R / (n : ℝ) ^ 2) * Real.sqrt (2 * (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hp_star_diff (Real.sqrt_nonneg _)
    have hsq_lt : (((M_max : ℝ) * R / (n : ℝ) ^ 2) * Real.sqrt (2 * (n : ℝ) ^ 3)) ^ 2 <
        (δ₁ / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hrew : ((M_max : ℝ) * R / (n : ℝ) ^ 2) ^ 2 * (2 * (n : ℝ) ^ 3) =
          2 * ((M_max : ℝ) * R) ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hrew, div_lt_iff₀ hn_pos]
      have hmul : 8 * ((M_max : ℝ) * R) ^ 2 < (n : ℝ) * δ₁ ^ 2 := by
        have hdiv : 8 * ((M_max : ℝ) * R) ^ 2 / δ₁ ^ 2 =
            8 * ((M_max : ℝ) * R / δ₁) ^ 2 := by ring
        exact (div_lt_iff₀ (pow_pos hδ₁_pos 2)).mp (hdiv.trans_lt hn_slope)
      linarith only [hmul]
    have hlt : ((M_max : ℝ) * R / (n : ℝ) ^ 2) * Real.sqrt (2 * (n : ℝ) ^ 3) < δ₁ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq_lt (by positivity)).2
    linarith only [h1, hlt]
  have hparseval2 : BooleanFunction.pBiasedMeasure p_star (rawNotCol n k) -
      BooleanFunction.pBiasedMeasure p (rawNotCol n k) ≤
      (p_star - p) * Real.sqrt (2 * (n : ℝ) ^ 3) :=
    hparseval.trans (mul_le_mul_of_nonneg_left hsqrt_le (sub_nonneg.mpr hp_star_bds.2.1))
  linarith only [hjump_ge, hparseval2, hjump_lt, hδ₁_pos]

/-- **Achlioptas–Friedgut sharp threshold for `k`-colorability** (`k ≥ 3`), proved in
`PaperLib.SimpleGraph` for direct re-export by `ChromaticAsymptotics`. -/
theorem achlioptasFriedgut_colorability_threshold_aux {k : ℕ} (hk : 3 ≤ k) :
    ∃ d : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop,
        1 ≤ d n ∧ d n ≤ 2 * (k : ℝ) * Real.log (k : ℝ) + 1) ∧
      (∀ {η : ℝ}, 0 < η → η < 1 →
        Filter.Tendsto
          (fun n ↦
            (G(Fin n, Set.projIcc (0 : ℝ) 1 zero_le_one ((d n - η) / (n : ℝ)))).real
              {G : _root_.SimpleGraph (Fin n) | G.Colorable k})
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun n ↦
            (G(Fin n, Set.projIcc (0 : ℝ) 1 zero_le_one ((d n + η) / (n : ℝ)))).real
              {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k})
          Filter.atTop (nhds 1)) := by
  have hk1 : 1 ≤ k := by omega
  let C_up : ℝ := 2 * (k : ℝ) * Real.log (k : ℝ) + 1
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hCup_ge1 : 1 ≤ C_up := by
    dsimp [C_up]
    have : (0 : ℝ) < 2 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    linarith
  let d : ℕ → ℝ := fun n ↦
    max 1 (min C_up ((n : ℝ) * BooleanFunction.criticalProb (rawNotCol n k)))
  refine ⟨d, Eventually.of_forall fun n ↦ ⟨le_max_left _ _, max_le hCup_ge1 (min_le_left _ _)⟩,
    fun {η} hη0 hη1 ↦ ?_⟩
  have hhalf_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev_pc := eventually_thresholdProb_mem_Ioc hk hhalf_Ioo
    (c_lo := 1 - η / 2) (c_hi := 2 * (k : ℝ) * Real.log (k : ℝ) + 1 / 2)
    (by linarith) (by linarith) (by linarith)
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    let ε : ℝ := min (ε₀ / 2) (1 / 8)
    have hε0 : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
    have hε4 : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
    have h1ε_Ioo : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hev_w := achlioptasFriedgut_width_eventually_lt hk hε0 hε4 (half_pos hη0)
    obtain ⟨N, hN⟩ := (eventually_ge_atTop (k + 1) |>.and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C_up + 2)) |>.and
      (hev_pc.and hev_w)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨hnk, hnCup⟩, hpc_bds, hw_lt⟩ := hN n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnt : BooleanFunction.IsNontrivialUpperSet (rawNotCol n k) :=
      isNontrivialUpperSet_rawNotCol hk1 hnk
    rw [← BooleanFunction.criticalProb_def] at hpc_bds
    set p_c := BooleanFunction.criticalProb (rawNotCol n k)
    have hnpc_lo : 1 - η / 2 < (n : ℝ) * p_c := by
      have := (div_lt_iff₀ hn_pos).mp hpc_bds.1; linarith
    have hnpc_hi : (n : ℝ) * p_c ≤ C_up := by
      have h1 := (le_div_iff₀ hn_pos).mp hpc_bds.2
      dsimp [C_up]; linarith
    have hd_le : d n ≤ (n : ℝ) * p_c + η / 2 := by
      dsimp [d]; rw [min_eq_right hnpc_hi]
      exact max_le (by linarith) (by linarith)
    have hp_c_lt_p2 : p_c < BooleanFunction.thresholdProb (1 - ε) (rawNotCol n k) :=
      BooleanFunction.thresholdProb_strictMono_alpha hnt hhalf_Ioo h1ε_Ioo (by linarith)
    have hdn_lt_p1 : (d n - η) / (n : ℝ) < BooleanFunction.thresholdProb ε (rawNotCol n k) := by
      have h1 : (d n - η) / (n : ℝ) ≤ p_c - (η / 2) / (n : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn_pos]; linarith
      linarith
    have hdn_Icc : (d n - η) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hd1 : 1 ≤ d n := le_max_left _ _
      have hdC : d n ≤ C_up := max_le hCup_ge1 (min_le_left _ _)
      exact ⟨div_nonneg (by linarith) hn_pos.le, (div_le_one hn_pos).mpr (by linarith)⟩
    let q_lo : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((d n - η) / (n : ℝ))
    have hq_val : (q_lo : ℝ) = (d n - η) / (n : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hdn_Icc)
    have hmeas_le : BooleanFunction.pBiasedMeasure ((d n - η) / (n : ℝ)) (rawNotCol n k) ≤ ε :=
      (BooleanFunction.le_thresholdProb_iff hnt hε_Ioo hdn_Icc).mp hdn_lt_p1.le
    have hprob_col : 1 - ε ≤
        (G(Fin n, q_lo)).real {G : _root_.SimpleGraph (Fin n) | G.Colorable k} := by
      have hcompl : (G(Fin n, q_lo)).real {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} =
          1 - (G(Fin n, q_lo)).real {G : _root_.SimpleGraph (Fin n) | G.Colorable k} := by
        rw [show {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} =
            {G | G.Colorable k}ᶜ from rfl,
          probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
      have hbr := binomialRandom_real_eq_pBiasedMeasure q_lo
        {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}
      have hraw_eq : {A : Finset (BooleanFunction.GraphEdge (Fin n)) |
          graphOfEdges A ∈ {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}} =
          rawNotCol n k := by ext A; simp [mem_rawNotCol_iff]
      rw [hq_val, hraw_eq] at hbr
      linarith
    have hprob_le1 : (G(Fin n, q_lo)).real {G : _root_.SimpleGraph (Fin n) | G.Colorable k} ≤ 1 :=
      (measureReal_mono (μ := G(Fin n, q_lo)) (Set.subset_univ _)
        (measure_ne_top _ _)).trans_eq probReal_univ
    rw [Real.dist_eq, abs_lt]
    have hε_le : ε ≤ ε₀ / 2 := min_le_left _ _
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    let ε : ℝ := min (ε₀ / 2) (1 / 8)
    have hε0 : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
    have hε4 : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
    have h1ε_Ioo : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hev_w := achlioptasFriedgut_width_eventually_lt hk hε0 hε4 (half_pos hη0)
    obtain ⟨N, hN⟩ := (eventually_ge_atTop (k + 1) |>.and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C_up + 2)) |>.and
      (hev_pc.and hev_w)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨hnk, hnCup⟩, hpc_bds, hw_lt⟩ := hN n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnt : BooleanFunction.IsNontrivialUpperSet (rawNotCol n k) :=
      isNontrivialUpperSet_rawNotCol hk1 hnk
    rw [← BooleanFunction.criticalProb_def] at hpc_bds
    set p_c := BooleanFunction.criticalProb (rawNotCol n k)
    have hnpc_hi : (n : ℝ) * p_c ≤ C_up := by
      have h1 := (le_div_iff₀ hn_pos).mp hpc_bds.2
      dsimp [C_up]; linarith
    have hd_ge : (n : ℝ) * p_c ≤ d n := by
      dsimp [d]; rw [min_eq_right hnpc_hi]; exact le_max_right _ _
    have hp1_lt_pc : BooleanFunction.thresholdProb ε (rawNotCol n k) < p_c :=
      BooleanFunction.thresholdProb_strictMono_alpha hnt hε_Ioo hhalf_Ioo (by linarith)
    have hdn_gt_p2 : BooleanFunction.thresholdProb (1 - ε) (rawNotCol n k) <
        (d n + η) / (n : ℝ) := by
      have h1 : p_c + (η / 2) / (n : ℝ) < (d n + η) / (n : ℝ) := by
        rw [lt_div_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
        linarith
      linarith
    have hdn_Icc : (d n + η) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hd1 : 1 ≤ d n := le_max_left _ _
      have hdC : d n ≤ C_up := max_le hCup_ge1 (min_le_left _ _)
      exact ⟨div_nonneg (by linarith) hn_pos.le, (div_le_one hn_pos).mpr (by linarith)⟩
    let q_hi : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((d n + η) / (n : ℝ))
    have hq_val : (q_hi : ℝ) = (d n + η) / (n : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hdn_Icc)
    have hmeas_ge : 1 - ε ≤ BooleanFunction.pBiasedMeasure ((d n + η) / (n : ℝ)) (rawNotCol n k) :=
      (BooleanFunction.thresholdProb_le_iff hnt h1ε_Ioo hdn_Icc).mp hdn_gt_p2.le
    have hprob_not : 1 - ε ≤
        (G(Fin n, q_hi)).real {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} := by
      have hbr := binomialRandom_real_eq_pBiasedMeasure q_hi
        {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}
      have hraw_eq : {A : Finset (BooleanFunction.GraphEdge (Fin n)) |
          graphOfEdges A ∈ {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}} =
          rawNotCol n k := by ext A; simp [mem_rawNotCol_iff]
      rw [hq_val, hraw_eq] at hbr
      linarith
    have hprob_le1 :
        (G(Fin n, q_hi)).real {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} ≤ 1 :=
      (measureReal_mono (μ := G(Fin n, q_hi)) (Set.subset_univ _)
        (measure_ne_top _ _)).trans_eq probReal_univ
    rw [Real.dist_eq, abs_lt]
    have hε_le : ε ≤ ε₀ / 2 := min_le_left _ _
    constructor <;> linarith

end ColorabilitySharpThreshold

end PaperLib.SimpleGraph
