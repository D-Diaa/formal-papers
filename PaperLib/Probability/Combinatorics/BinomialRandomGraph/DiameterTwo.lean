module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeFiber
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.NeighborhoodFiber
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Data.Sym.Card

/-!
# Diameter-Two Threshold of the Binomial Random Graph `G(n, p)`

This module develops deterministic characterizations and monotonicity of graph diameter `ediam ≤ 2`,
finite-vertex pair-failure probabilities and union bounds, the sharp `c = √2` threshold for diameter
two in `G(n, p)` (Janson–Łuczak–Ruciński, *Random Graphs*, 2000) via the second-moment method on
unordered vertex pairs, and concrete finite witnesses under standard Lean axioms.

## Main declarations

- Deterministic diameter-2 characterizations and monotonicity:
  `SimpleGraph.edist_antitone_graph`, `SimpleGraph.ediam_antitone_graph`,
  `SimpleGraph.isUpperSet_ediam_le`, `SimpleGraph.isLowerSet_lt_ediam`,
  `SimpleGraph.two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty`,
  `SimpleGraph.two_lt_ediam_iff_exists`,
  `SimpleGraph.ediam_le_two_iff_forall_commonNeighbors_nonempty`.
- Exact pair probability and finite-graph bounds:
  `SimpleGraph.binomialRandom_real_two_lt_edist_eq`,
  `SimpleGraph.binomialRandom_real_two_lt_ediam_le`,
  `SimpleGraph.binomialRandom_real_two_lt_ediam_le_exp`,
  `SimpleGraph.binomialRandom_real_ediam_le_one_le`.
- Sharp diameter-2 threshold at `p = c √(log n / n)`:
  `SimpleGraph.tendsto_binomialRandom_real_ediam_le_two`,
  `SimpleGraph.tendsto_binomialRandom_real_ediam_eq_two_of_le`,
  `SimpleGraph.tendsto_binomialRandom_real_ediam_eq_two`,
  `SimpleGraph.tendsto_binomialRandom_real_three_le_ediam_of_le`,
  `SimpleGraph.tendsto_binomialRandom_real_three_le_ediam`.
- Concrete diameter witnesses:
  `SimpleGraph.pathGraph_four_ediam_eq_three`, `SimpleGraph.starGraph_ediam_eq_two`.
-/

public section

namespace SimpleGraph

open Filter MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Deterministic diameter-2 characterization and monotonicity -/

section DeterministicDiameter

/-- Extended graph distance `G.edist u v` is antitone in the spanning-subgraph order on
`SimpleGraph V`. -/
theorem edist_antitone_graph {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) {u v : V} :
    H.edist u v ≤ G.edist u v :=
  G.edist_anti h

/-- Extended graph diameter `G.ediam` is antitone in the spanning-subgraph order on
`SimpleGraph V`. -/
theorem ediam_antitone_graph {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) :
    H.ediam ≤ G.ediam :=
  G.ediam_anti h

/-- For any bound `d : ℕ∞`, `{G : SimpleGraph V | G.ediam ≤ d}` is an upper set. -/
theorem isUpperSet_ediam_le {V : Type*} (d : ℕ∞) :
    IsUpperSet {G : SimpleGraph V | G.ediam ≤ d} :=
  fun _ _ hle hG ↦ (ediam_antitone_graph hle).trans hG

/-- For any bound `d : ℕ∞`, `{G : SimpleGraph V | d < G.ediam}` is a lower set. -/
theorem isLowerSet_lt_ediam {V : Type*} (d : ℕ∞) :
    IsLowerSet {G : SimpleGraph V | d < G.ediam} :=
  fun _ _ hle hG ↦ hG.trans_le (ediam_antitone_graph hle)

/-- For distinct vertices `u ≠ v`, `2 < G.edist u v` iff `u` and `v` are neither adjacent nor
share a common neighbor. -/
theorem two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty {V : Type*} {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) :
    (2 : ℕ∞) < G.edist u v ↔ ¬ G.Adj u v ∧ G.commonNeighbors u v = ∅ := by
  simp [SimpleGraph.two_lt_edist_iff, huv]

/-- A simple graph `G` has `2 < G.ediam` iff there exist distinct non-adjacent vertices `u ≠ v`
with no common neighbors. -/
theorem two_lt_ediam_iff_exists {V : Type*} (G : SimpleGraph V) :
    (2 : ℕ∞) < G.ediam ↔ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.commonNeighbors u v = ∅ := by
  rw [← not_le, ediam_le_iff]
  push Not
  simp [SimpleGraph.two_lt_edist_iff]

/-- A simple graph `G` satisfies `G.ediam ≤ 2` iff every pair of distinct non-adjacent vertices
has a common neighbor. -/
theorem ediam_le_two_iff_forall_commonNeighbors_nonempty {V : Type*} (G : SimpleGraph V) :
    G.ediam ≤ 2 ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → (G.commonNeighbors u v).Nonempty := by
  rw [← not_lt, two_lt_ediam_iff_exists]
  push Not
  simp [Set.nonempty_iff_ne_empty]

end DeterministicDiameter

/-! ### 2. Exact pair probability and finite-graph upper bounds -/

section FiniteBounds

private lemma card_filter_not_isDiag (V : Type*) [Fintype V] [DecidableEq V] :
    #((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)) = (Fintype.card V).choose 2 := by
  rw [← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag))
    (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp), Sym2.card_subtype_not_diag]

private lemma adj_event_eq_preimage_edgeSet_inter {V : Type*} (u v : V) :
    {G : SimpleGraph V | ¬ G.Adj u v} =
      (fun G : SimpleGraph V ↦ G.edgeSet ∩ ({s(u, v)} : Set (Sym2 V))) ⁻¹'
        {S : Set (Sym2 V) | s(u, v) ∉ S} := by
  ext G
  simp

private lemma commonNeighbors_empty_eq_preimage_edgeSet_inter {V : Type*} [Fintype V]
    [DecidableEq V] (u v : V) :
    {G : SimpleGraph V | G.commonNeighbors u v = ∅} =
      (fun G : SimpleGraph V ↦
        G.edgeSet ∩ edgesBetween ({u, v} : Set V) ((Finset.univ \ {u, v} : Finset V) : Set V)) ⁻¹'
        {S : Set (Sym2 V) | ∀ w ∈ (Finset.univ \ {u, v} : Finset V),
          ¬ (s(u, w) ∈ S ∧ s(v, w) ∈ S)} := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, mem_commonNeighbors,
    Set.mem_preimage]
  constructor
  · intro h w _ ⟨⟨huw, _⟩, ⟨hvw, _⟩⟩
    exact h w ⟨huw, hvw⟩
  · intro h w ⟨huw, hvw⟩
    have hw : w ∈ (Finset.univ \ {u, v} : Finset V) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hmem ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact huw.ne rfl
        · exact hvw.ne rfl⟩
    have huE : s(u, w) ∈
        edgesBetween ({u, v} : Set V) ((Finset.univ \ {u, v} : Finset V) : Set V) :=
      ⟨u, Set.mem_insert u _, w, hw, rfl⟩
    have hvE : s(v, w) ∈
        edgesBetween ({u, v} : Set V) ((Finset.univ \ {u, v} : Finset V) : Set V) :=
      ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), w, hw, rfl⟩
    exact h w hw ⟨⟨huw, huE⟩, ⟨hvw, hvE⟩⟩

/-- Exact probability that two distinct vertices `u ≠ v` in `G(V, p)` (`[Fintype V]`) lie at
extended distance `> 2`: `(1 - p) * (1 - p ^ 2) ^ (Fintype.card V - 2)`. -/
theorem binomialRandom_real_two_lt_edist_eq {V : Type*} [Fintype V] (p : unitInterval)
    {u v : V} (huv : u ≠ v) :
    (G(V, p)).real {G : SimpleGraph V | (2 : ℕ∞) < G.edist u v} =
      (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2) := by
  classical
  let E₁ : Set (Sym2 V) := {s(u, v)}
  let E₂ : Set (Sym2 V) :=
    edgesBetween ({u, v} : Set V) ((Finset.univ \ {u, v} : Finset V) : Set V)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro e he ⟨a, _, w, hw, rfl⟩
    simp only [E₁, Set.mem_singleton_iff, Sym2.eq_iff] at he
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hw
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  let S₁ : Set (Set (Sym2 V)) := {S | s(u, v) ∉ S}
  let S₂ : Set (Set (Sym2 V)) :=
    {S | ∀ w ∈ (Finset.univ \ {u, v} : Finset V), ¬ (s(u, w) ∈ S ∧ s(v, w) ∈ S)}
  have hm₁ : MeasurableSet S₁ := measurableSet_notMem s(u, v)
  have hm₂ : MeasurableSet S₂ := by
    have heq : S₂ = ⋂ w ∈ (Finset.univ \ {u, v} : Finset V),
        {S : Set (Sym2 V) | ¬ (s(u, w) ∈ S ∧ s(v, w) ∈ S)} := by
      ext S; simp [S₂]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun w _ ↦
      ((measurableSet_mem s(u, w)).inter (measurableSet_mem s(v, w))).compl
  have hev : {G : SimpleGraph V | (2 : ℕ∞) < G.edist u v} =
      (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' S₁ ∩ (fun G ↦ G.edgeSet ∩ E₂) ⁻¹' S₂ := by
    rw [← adj_event_eq_preimage_edgeSet_inter u v,
      ← commonNeighbors_empty_eq_preimage_edgeSet_inter u v]
    ext G
    simp [two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty huv]
  have hind := indepFun_edgeSet_inter_binomialRandom (V := V) p hdisj
  have hmul : (G(V, p)).real {G : SimpleGraph V | (2 : ℕ∞) < G.edist u v} =
      (G(V, p)).real {G : SimpleGraph V | ¬ G.Adj u v} *
        (G(V, p)).real {G : SimpleGraph V | G.commonNeighbors u v = ∅} := by
    rw [hev, measureReal_def, hind.measure_inter_preimage_eq_mul S₁ S₂ hm₁ hm₂,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      adj_event_eq_preimage_edgeSet_inter, commonNeighbors_empty_eq_preimage_edgeSet_inter]
  have h1 : (G(V, p)).real {G : SimpleGraph V | ¬ G.Adj u v} = 1 - (p : ℝ) := by
    let H : SimpleGraph V := fromEdgeSet ({s(u, v)} : Set (Sym2 V))
    have hH : H.edgeSet = ({s(u, v)} : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet]
      exact Disjoint.sdiff_eq_left
        (Set.disjoint_singleton_left.mpr (by simpa [Sym2.mk_isDiag_iff] using huv))
    have hfin : H.edgeSet.Finite := by rw [hH]; exact Set.finite_singleton _
    have hset : {G : SimpleGraph V | ¬ G.Adj u v} = {G : SimpleGraph V | Disjoint H G} := by
      ext G
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← disjoint_edgeSet, hH,
        Set.disjoint_singleton_left, mem_edgeSet]
    rw [hset, binomialRandom_real_disjoint p hfin, hH, Set.ncard_singleton, pow_one]
  have h2 : (G(V, p)).real {G : SimpleGraph V | G.commonNeighbors u v = ∅} =
      (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2) := by
    have hnc : {G : SimpleGraph V | G.commonNeighbors u v = ∅} =
        {G : SimpleGraph V | (G.commonNeighbors u v).ncard = 0} := by
      ext G
      exact (Set.ncard_eq_zero (Set.toFinite (G.commonNeighbors u v))).symm
    rw [hnc, (hasLaw_ncard_commonNeighbors_binomialRandom p huv).measureReal_eq
      (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
    change Bin(Fintype.card V - 2, p ^ 2).real {0} = _
    rw [binomial_real_singleton]
    simp
  rw [hmul, h1, h2]

/-- Union bound on `2 < G.ediam` in `G(V, p)` over unordered pairs in a finite vertex set `V`. -/
theorem binomialRandom_real_two_lt_ediam_le {V : Type*} [Fintype V] (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | (2 : ℕ∞) < G.ediam} ≤
      ((Fintype.card V).choose 2 : ℝ) * (1 - (p : ℝ)) *
        (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2) := by
  classical
  let s : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)
  have hs_sub : {G : SimpleGraph V | (2 : ℕ∞) < G.ediam} ⊆
      ⋃ e ∈ s, {G : SimpleGraph V | (2 : ℕ∞) < G.edist e.out.1 e.out.2} := by
    intro G hG
    obtain ⟨u, v, huv, hadj, hcn⟩ := (two_lt_ediam_iff_exists G).mp hG
    let e : Sym2 V := s(u, v)
    have he_mem : e ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [e, Sym2.mk_isDiag_iff] using huv⟩
    refine Set.mem_biUnion he_mem ?_
    have heq : s(e.out.1, e.out.2) = e := Quot.out_eq e
    dsimp only [Set.mem_ofPred_eq]
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty huv]
      exact ⟨hadj, hcn⟩
    · rw [h1, h2, edist_comm, two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty huv]
      exact ⟨hadj, hcn⟩
  have hle := (measureReal_mono hs_sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le (μ := G(V, p)) s
      (fun e ↦ {G : SimpleGraph V | (2 : ℕ∞) < G.edist e.out.1 e.out.2}))
  have hterm : ∀ e ∈ s,
      (G(V, p)).real {G : SimpleGraph V | (2 : ℕ∞) < G.edist e.out.1 e.out.2} =
        (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2) := by
    intro e he
    have hne : e.out.1 ≠ e.out.2 := by
      have hdiag : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
      rw [← Quot.out_eq e, Sym2.mk_isDiag_iff] at hdiag
      exact hdiag
    exact binomialRandom_real_two_lt_edist_eq p hne
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_filter_not_isDiag] at hle
  linarith

/-- Exponential union bound on `2 < G.ediam` in `G(V, p)` over a finite vertex type `V`. -/
theorem binomialRandom_real_two_lt_ediam_le_exp {V : Type*} [Fintype V] (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | (2 : ℕ∞) < G.ediam} ≤
      ((Fintype.card V : ℝ) ^ 2) *
        Real.exp (-((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  have h1 := binomialRandom_real_two_lt_ediam_le (V := V) p
  have hch : ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have hnat : (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans
        (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    exact_mod_cast hnat
  have hp1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
  have hp2_nn : 0 ≤ 1 - (p : ℝ) ^ 2 := sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)
  have hexp : (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2) ≤
      Real.exp (-((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
    calc (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2)
        ≤ (Real.exp (-(p : ℝ) ^ 2)) ^ (Fintype.card V - 2) :=
          pow_le_pow_left₀ hp2_nn (Real.one_sub_le_exp_neg ((p : ℝ) ^ 2)) _
      _ = Real.exp (((Fintype.card V - 2 : ℕ) : ℝ) * (-(p : ℝ) ^ 2)) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
          congr 1; ring
  have hprod : ((Fintype.card V).choose 2 : ℝ) * (1 - (p : ℝ)) ≤ (Fintype.card V : ℝ) ^ 2 := by
    calc ((Fintype.card V).choose 2 : ℝ) * (1 - (p : ℝ))
        ≤ ((Fintype.card V).choose 2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)
      _ = ((Fintype.card V).choose 2 : ℝ) := mul_one _
      _ ≤ (Fintype.card V : ℝ) ^ 2 := hch
  calc (G(V, p)).real {G : SimpleGraph V | (2 : ℕ∞) < G.ediam}
      ≤ ((Fintype.card V).choose 2 : ℝ) * (1 - (p : ℝ)) *
          (1 - (p : ℝ) ^ 2) ^ (Fintype.card V - 2) := h1
    _ ≤ (Fintype.card V : ℝ) ^ 2 *
          Real.exp (-((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) :=
        mul_le_mul hprod hexp (pow_nonneg hp2_nn _) (by positivity)

/-- On any finite vertex type `V` with at least `2` vertices,
`(G(V, p)).real {G | G.ediam ≤ 1} ≤ p`. -/
theorem binomialRandom_real_ediam_le_one_le {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | G.ediam ≤ 1} ≤ (p : ℝ) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hsub : {G : SimpleGraph V | G.ediam ≤ 1} ⊆ {G : SimpleGraph V | G.Adj u v} := by
    intro G hG
    have hed : G.edist u v ≤ 1 := edist_le_ediam.trans hG
    rcases edist_le_one_iff_adj_or_eq.mp hed with hadj | rfl
    · exact hadj
    · exact (huv rfl).elim
  let H : SimpleGraph V := fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  have hH : H.edgeSet = ({s(u, v)} : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left
      (Set.disjoint_singleton_left.mpr (by simpa [Sym2.mk_isDiag_iff] using huv))
  have hfin : H.edgeSet.Finite := by rw [hH]; exact Set.finite_singleton _
  have hadj_eq : {G : SimpleGraph V | G.Adj u v} = {G : SimpleGraph V | H ≤ G} := by
    ext G
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, hH,
      Set.singleton_subset_iff, mem_edgeSet]
  calc (G(V, p)).real {G : SimpleGraph V | G.ediam ≤ 1}
      ≤ (G(V, p)).real {G : SimpleGraph V | G.Adj u v} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (G(V, p)).real {G : SimpleGraph V | H ≤ G} := by rw [hadj_eq]
    _ = (p : ℝ) := by rw [binomialRandom_real_le p hfin, hH, Set.ncard_singleton, pow_one]

end FiniteBounds

/-! ### 3. Asymptotic upper threshold (`c > √2`) -/

section UpperThreshold

private lemma tendsto_log_nat_div_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_exp_neg_mul_log_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ Real.exp (-η * Real.log (n : ℝ))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_nat_sub_div_one (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hkn]
  field_simp [hn0]

/-- **Upper threshold for diameter `≤ 2`**: if `c > √2` and eventually
`c * √(log n / n) ≤ p n`, then `P(G(n, p n).ediam ≤ 2) → 1`. -/
theorem tendsto_binomialRandom_real_ediam_le_two {p : ℕ → unitInterval} {c : ℝ}
    (hc : Real.sqrt 2 < c)
    (hp : ∀ᶠ n : ℕ in atTop, c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2})
      atTop (nhds 1) := by
  have hc_pos : 0 < c := (Real.sqrt_nonneg 2).trans_lt hc
  have hc2 : 2 < c ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < c ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hc
  let η : ℝ := (c ^ 2 - 2) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hc2_eq : c ^ 2 = 2 + 2 * η := by dsimp [η]; ring
  have hfrac : (2 + η) / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity), hc2_eq]
    linarith
  have hratio_ev : ∀ᶠ n : ℕ in atTop, (2 + η) / c ^ 2 ≤ ((n - 2 : ℕ) : ℝ) / (n : ℝ) :=
    ((tendsto_nat_sub_div_one 2).eventually (lt_mem_nhds hfrac)).mono fun _ h ↦ h.le
  have hfail : Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.ediam}) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_exp_neg_mul_log_zero hη)
    filter_upwards [hp, hratio_ev, eventually_ge_atTop (2 : ℕ)] with n hpn hrat hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_nn hn_pos.le
    have hsq_p : c ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ) ^ 2 := by
      have h1 : 0 ≤ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
      calc c ^ 2 * (Real.log (n : ℝ) / (n : ℝ))
          = (c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hdiv_nn]
        _ ≤ (p n : ℝ) ^ 2 := pow_le_pow_left₀ h1 hpn 2
    have hexp_ge : (2 + η) * Real.log (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2 := by
      have h1 : (2 + η) ≤ (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * c ^ 2 :=
        (div_le_iff₀ (by positivity)).mp hrat
      calc (2 + η) * Real.log (n : ℝ)
          ≤ ((((n - 2 : ℕ) : ℝ) / (n : ℝ)) * c ^ 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hlog_nn
        _ = ((n - 2 : ℕ) : ℝ) * (c ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) := by ring
        _ ≤ ((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_p (Nat.cast_nonneg _)
    have hbd := binomialRandom_real_two_lt_ediam_le_exp (V := Fin n) (p n)
    simp only [Fintype.card_fin] at hbd
    have hn_sq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
      calc (n : ℝ) ^ 2 = (Real.exp (Real.log (n : ℝ))) ^ 2 := by rw [Real.exp_log hn_pos]
        _ = Real.exp (((2 : ℕ) : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (2 * Real.log (n : ℝ)) := by norm_num
    calc (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.ediam}
        ≤ (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2) := hbd
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-((2 + η) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = Real.exp (2 * Real.log (n : ℝ)) * Real.exp (-((2 + η) * Real.log (n : ℝ))) := by
          rw [hn_sq]
      _ = Real.exp (-η * Real.log (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hcompl : (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2}) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.ediam} := by
    funext n
    have heq : {G : SimpleGraph (Fin n) | G.ediam ≤ 2} =
        {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.ediam}ᶜ := by
      ext G; simp
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  rw [hcompl]
  simpa using tendsto_const_nhds.sub hfail

/-- **Upper threshold for exact diameter `= 2`**: if `c > √2`, eventually
`c * √(log n / n) ≤ p n`, and `p n → 0`, then `P(G(n, p n).ediam = 2) → 1`. -/
theorem tendsto_binomialRandom_real_ediam_eq_two_of_le {p : ℕ → unitInterval} {c : ℝ}
    (hc : Real.sqrt 2 < c)
    (hp : ∀ᶠ n : ℕ in atTop, c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ))
    (hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam = 2})
      atTop (nhds 1) := by
  have hle2 := tendsto_binomialRandom_real_ediam_le_two hc hp
  have hle1 : Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 1}) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hp0
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    exact binomialRandom_real_ediam_le_one_le (V := Fin n) (by simpa using hn2) (p n)
  have heq : ∀ n : ℕ,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam = 2} =
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2} -
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 1} := by
    intro n
    have hset : {G : SimpleGraph (Fin n) | G.ediam = 2} =
        {G : SimpleGraph (Fin n) | G.ediam ≤ 2} \ {G : SimpleGraph (Fin n) | G.ediam ≤ 1} := by
      ext G
      change G.ediam = 2 ↔ G.ediam ≤ 2 ∧ ¬ G.ediam ≤ 1
      constructor
      · intro h; rw [h]; exact ⟨le_rfl, by decide⟩
      · rintro ⟨h2, h1⟩
        exact le_antisymm h2 (Order.add_one_le_of_lt (lt_of_not_ge h1))
    have hsub : {G : SimpleGraph (Fin n) | G.ediam ≤ 1} ⊆
        {G : SimpleGraph (Fin n) | G.ediam ≤ 2} :=
      fun _ h ↦ h.trans (by decide : (1 : ℕ∞) ≤ 2)
    rw [hset, measureReal_sdiff hsub ((Set.toFinite _).measurableSet) (measure_ne_top _ _)]
  simp_rw [heq]
  simpa using hle2.sub hle1

/-- **Upper threshold for exact diameter `= 2`** at `p n = c * √(log n / n)` (`c > √2`). -/
theorem tendsto_binomialRandom_real_ediam_eq_two {p : ℕ → unitInterval} {c : ℝ}
    (hc : Real.sqrt 2 < c)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam = 2})
      atTop (nhds 1) := by
  have hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        atTop (nhds 0) := by
      have h : Tendsto (fun n : ℕ ↦ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
          atTop (nhds (c * Real.sqrt 0)) :=
        tendsto_const_nhds.mul tendsto_log_nat_div_zero.sqrt
      simpa using h
    exact hsqrt.congr' (hp.mono fun _ h ↦ h.symm)
  exact tendsto_binomialRandom_real_ediam_eq_two_of_le hc
    (hp.mono fun _ h ↦ le_of_eq h.symm) hp0

end UpperThreshold

/-! ### 4. Asymptotic lower threshold (`c < √2`) via the second moment -/

section LowerThreshold

private lemma binomialRandom_real_mono_of_isUpperSet_loc {V : Type*} [Countable V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) (hmA : MeasurableSet A)
    {p q : unitInterval} (hpq : p ≤ q) :
    (G(V, p)).real A ≤ (G(V, q)).real A := by
  let φ : (Sym2 V → Bool) → SimpleGraph V := fun ω ↦ fromEdgeSet {e | ω e = true}
  have hmφ : Measurable φ :=
    measurable_fromEdgeSet.comp (trueSetMeasurableEquiv (Sym2 V)).measurable
  have hmonoφ : Monotone φ := fun ω₁ ω₂ hω ↦
    fromEdgeSet_mono fun e he ↦ Bool.le_iff_imp.mp (hω e) he
  have hpush (r : unitInterval) : (bernoulliHomMeasure (Sym2 V) r).map φ = G(V, r) := by
    have hφ : φ = fromEdgeSet ∘ (fun S : Set (Sym2 V) ↦ S ∩ Sym2.diagSetᶜ) ∘
        (fun ω : Sym2 V → Bool ↦ {e : Sym2 V | ω e = true}) := by
      ext ω u v
      simp [φ, fromEdgeSet_adj]
    have hm1 : Measurable (fun ω : Sym2 V → Bool ↦ {e : Sym2 V | ω e = true}) :=
      (trueSetMeasurableEquiv (Sym2 V)).measurable
    have hm2 : Measurable (fun S : Set (Sym2 V) ↦ S ∩ Sym2.diagSetᶜ) :=
      measurable_inter_const _
    rw [hφ, ← Measure.map_map measurable_fromEdgeSet (hm2.comp hm1),
      ← Measure.map_map hm2 hm1, map_trueSet_bernoulliHomMeasure_eq_setBernoulli,
      map_inter_setBernoulli, Set.univ_inter, ← binomialRandomMeasure_def,
      binomialRandomMeasure_eq_binomialRandom]
  rw [← hpush p, ← hpush q, measureReal_def, Measure.map_apply hmφ hmA,
    measureReal_def, Measure.map_apply hmφ hmA, ← measureReal_def, ← measureReal_def]
  have hcnt : Countable (Sym2 V) :=
    Function.Surjective.countable (Quot.exists_rep (α := V × V) (r := Sym2.Rel V))
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq (hA.preimage hmonoφ) (hmA.preimage hmφ)

private lemma hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P) {S : Set α}
    (hS : MeasurableSet S) :
    P.real (X ⁻¹' S) = μ.real S := by
  simp only [measureReal_def, ← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hS]

private lemma exp_neg_mul_le_one_sub {η x : ℝ} (hη : 0 < η) (hx0 : 0 ≤ x)
    (hx1 : x ≤ η / (1 + η)) :
    Real.exp (-(1 + η) * x) ≤ 1 - x := by
  have h1η : 0 < 1 + η := by linarith
  have hx_lt : x < 1 := hx1.trans_lt ((div_lt_one h1η).mpr (by linarith))
  have hsub_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have hmul : x * (1 + η) ≤ η := (le_div_iff₀ h1η).mp hx1
  have hsub_ge : 1 / (1 + η) ≤ 1 - x := by
    rw [div_le_iff₀ h1η]
    linarith
  have hle_exp : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    have hid : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp [hsub_pos.ne']; ring
    rw [← hid]
    exact Real.add_one_le_exp (x / (1 - x))
  have hrecip : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg]
    calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ :=
          inv_anti₀ (div_pos one_pos hsub_pos) hle_exp
      _ = 1 - x := by simp
  have hslope : x / (1 - x) ≤ (1 + η) * x := by
    rw [div_le_iff₀ hsub_pos]
    calc x = (1 + η) * (1 / (1 + η)) * x := by field_simp [h1η.ne']
      _ ≤ (1 + η) * (1 - x) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_ge h1η.le) hx0
      _ = (1 + η) * x * (1 - x) := by ring
  exact (Real.exp_le_exp.mpr (by linarith)).trans hrecip

private lemma setBernoulli_real_pair_not_both {ι : Type*} {u : Set (Sym2 ι)} (p : unitInterval)
    {e₁ e₂ : Sym2 ι} (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ u) (he₂ : e₂ ∈ u) :
    (setBer(u, p)).real {K : Set (Sym2 ι) | ¬ (e₁ ∈ K ∧ e₂ ∈ K)} = 1 - (p : ℝ) ^ 2 := by
  classical
  let B : Finset (Sym2 ι) := {e₁, e₂}
  have hBu : (B : Set (Sym2 ι)) ⊆ u := by
    intro e he
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, B] at he
    rcases he with rfl | rfl <;> assumption
  have heq : {K : Set (Sym2 ι) | ¬ (e₁ ∈ K ∧ e₂ ∈ K)} =
      ({K : Set (Sym2 ι) | (B : Set (Sym2 ι)) ⊆ K})ᶜ := by
    ext K
    simp [B, Set.insert_subset_iff]
  rw [heq, probReal_compl_eq_one_sub (measurableSet_subset_finset B),
    setBernoulli_real_subset_finset p hBu, Finset.card_pair hne]

private lemma setBernoulli_real_triple_not_both {ι : Type*} {u : Set (Sym2 ι)} (p : unitInterval)
    {e₀ e₁ e₂ : Sym2 ι} (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂)
    (he₀ : e₀ ∈ u) (he₁ : e₁ ∈ u) (he₂ : e₂ ∈ u) :
    (setBer(u, p)).real {K : Set (Sym2 ι) | ¬ (e₀ ∈ K ∧ e₁ ∈ K) ∧ ¬ (e₀ ∈ K ∧ e₂ ∈ K)} =
      1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3 := by
  classical
  let S₁ : Set (Set (Sym2 ι)) := {K | Disjoint (({e₀} : Finset (Sym2 ι)) : Set (Sym2 ι)) K}
  let S₂ : Set (Set (Sym2 ι)) := {K | (({e₀} : Finset (Sym2 ι)) : Set (Sym2 ι)) ⊆ K ∧
    Disjoint (({e₁, e₂} : Finset (Sym2 ι)) : Set (Sym2 ι)) K}
  have hm₂ : MeasurableSet S₂ :=
    (measurableSet_subset_finset {e₀}).inter (measurableSet_disjoint_finset {e₁, e₂})
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro K h1 ⟨h2, _⟩
    simp only [S₁, Finset.coe_singleton, Set.disjoint_singleton_left] at h1
    exact h1 (h2 (Finset.mem_singleton_self e₀))
  have heq : {K : Set (Sym2 ι) | ¬ (e₀ ∈ K ∧ e₁ ∈ K) ∧ ¬ (e₀ ∈ K ∧ e₂ ∈ K)} = S₁ ∪ S₂ := by
    ext K
    simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Finset.coe_singleton,
      Finset.coe_insert, Set.disjoint_singleton_left, Set.singleton_subset_iff,
      Set.disjoint_insert_left, not_and]
    tauto
  have h0u : (({e₀} : Finset (Sym2 ι)) : Set (Sym2 ι)) ⊆ u := by simpa using he₀
  have h12u : (({e₁, e₂} : Finset (Sym2 ι)) : Set (Sym2 ι)) ⊆ u := by
    intro e he
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> assumption
  have hdisjBC : Disjoint ({e₀} : Finset (Sym2 ι)) {e₁, e₂} := by simp [h01, h02]
  rw [heq, measureReal_union hdisjS hm₂,
    setBernoulli_real_disjoint_finset p h0u,
    setBernoulli_real_subset_inter_disjoint_finset p h0u h12u hdisjBC,
    Finset.card_singleton, Finset.card_pair h12]
  ring

private lemma disjoint_pair_wedge {V : Type*} {a b c d w : V} (hwa : w ≠ a) (hwb : w ≠ b) :
    Disjoint ({s(a, b)} : Set (Sym2 V)) {s(c, w), s(d, w)} := by
  rw [Set.disjoint_left]
  rintro e he (rfl | h')
  · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hwb h; exact hwa h]
  · simp only [Set.mem_singleton_iff] at he h'
    rw [h'] at he
    rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hwb h; exact hwa h]

private lemma disjoint_wedge_wedge {V : Type*} {a b c d w₁ w₂ : V}
    (hsame : w₁ = w₂ → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (_hw1c : w₁ ≠ c) (_hw1d : w₁ ≠ d) (hw2a : w₂ ≠ a) (hw2b : w₂ ≠ b) :
    Disjoint ({s(a, w₁), s(b, w₁)} : Set (Sym2 V)) {s(c, w₂), s(d, w₂)} := by
  rw [Set.disjoint_left]
  intro e ha hb
  have hex (p q r t : V) (heq : s(p, r) = s(q, t)) (hpr : p = a ∨ p = b) (hqt : q = c ∨ q = d)
      (h1 : r = w₁) (h2 : t = w₂) : False := by
    subst h1; subst h2
    rcases Sym2.eq_iff.mp heq with ⟨hpq, hww⟩ | ⟨hpt, hqr⟩
    · have hs := hsame hww
      rcases hpr with rfl | rfl <;> rcases hqt with rfl | rfl <;> simp_all
    · rcases hpr with rfl | rfl <;> [exact hw2a hpt.symm; exact hw2b hpt.symm]
  rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.mp hb with hb' | hb'
  · exact hex a c w₁ w₂ hb' (Or.inl rfl) (Or.inl rfl) rfl rfl
  · exact hex a d w₁ w₂ (Set.mem_singleton_iff.mp hb') (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact hex b c w₁ w₂ ((Set.mem_singleton_iff.mp ha').symm.trans hb')
      (Or.inr rfl) (Or.inl rfl) rfl rfl
  · exact hex b d w₁ w₂ ((Set.mem_singleton_iff.mp ha').symm.trans (Set.mem_singleton_iff.mp hb'))
      (Or.inr rfl) (Or.inr rfl) rfl rfl

private lemma pair_prob_disjoint_le {n : ℕ} (p : unitInterval) {u v x y : Fin n}
    (huv : u ≠ v) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    (G(Fin n, p)).real ({G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u v} ∩
        {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist x y}) ≤
      (1 - (p : ℝ)) ^ 2 * ((1 - (p : ℝ) ^ 2) ^ 2) ^ (n - 4) := by
  classical
  let Q : Finset (Fin n) := {u, v, x, y}
  have hQ_card : #Q = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hux, huy]),
      Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hxy]
  let R : Finset (Fin n) := Finset.univ \ Q
  have hR_card : #R = n - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hQ_card]
  have hwQ : ∀ w : R, w.1 ≠ u ∧ w.1 ≠ v ∧ w.1 ≠ x ∧ w.1 ≠ y := by
    intro w
    have hw := (Finset.mem_sdiff.mp w.2).2
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  let κ := Bool ⊕ R ⊕ R
  let E : κ → Set (Sym2 (Fin n)) := fun k ↦ match k with
    | Sum.inl false => {s(u, v)}
    | Sum.inl true => {s(x, y)}
    | Sum.inr (Sum.inl w) => {s(u, w.1), s(v, w.1)}
    | Sum.inr (Sum.inr w) => {s(x, w.1), s(y, w.1)}
  let sets : κ → Set (Set (Sym2 (Fin n))) := fun k ↦ match k with
    | Sum.inl false => {K | s(u, v) ∉ K}
    | Sum.inl true => {K | s(x, y) ∉ K}
    | Sum.inr (Sum.inl w) => {K | ¬ (s(u, w.1) ∈ K ∧ s(v, w.1) ∈ K)}
    | Sum.inr (Sum.inr w) => {K | ¬ (s(x, w.1) ∈ K ∧ s(y, w.1) ∈ K)}
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    rcases a with (false | true) | (w₁ | w₁) <;> rcases b with (false | true) | (w₂ | w₂)
    · exact (hab rfl).elim
    · rw [Function.onFun, Set.disjoint_singleton]
      simp [hux, huy, hvx, hvy]
    · exact disjoint_pair_wedge (hwQ w₂).1 (hwQ w₂).2.1
    · exact disjoint_pair_wedge (hwQ w₂).1 (hwQ w₂).2.1
    · rw [Function.onFun, Set.disjoint_singleton]
      simp [hux.symm, huy.symm, hvx.symm, hvy.symm]
    · exact (hab rfl).elim
    · exact disjoint_pair_wedge (hwQ w₂).2.2.1 (hwQ w₂).2.2.2
    · exact disjoint_pair_wedge (hwQ w₂).2.2.1 (hwQ w₂).2.2.2
    · exact (disjoint_pair_wedge (hwQ w₁).1 (hwQ w₁).2.1).symm
    · exact (disjoint_pair_wedge (hwQ w₁).2.2.1 (hwQ w₁).2.2.2).symm
    · exact disjoint_wedge_wedge (fun h ↦ (hab (by congr 2; exact Subtype.ext h)).elim)
        (hwQ w₁).1 (hwQ w₁).2.1 (hwQ w₂).1 (hwQ w₂).2.1
    · exact disjoint_wedge_wedge (fun _ ↦ ⟨hux, huy, hvx, hvy⟩)
        (hwQ w₁).2.2.1 (hwQ w₁).2.2.2 (hwQ w₂).1 (hwQ w₂).2.1
    · exact (disjoint_pair_wedge (hwQ w₁).1 (hwQ w₁).2.1).symm
    · exact (disjoint_pair_wedge (hwQ w₁).2.2.1 (hwQ w₁).2.2.2).symm
    · exact disjoint_wedge_wedge (fun _ ↦ ⟨hux.symm, hvx.symm, huy.symm, hvy.symm⟩)
        (hwQ w₁).1 (hwQ w₁).2.1 (hwQ w₂).2.2.1 (hwQ w₂).2.2.2
    · exact disjoint_wedge_wedge (fun h ↦ (hab (by congr 2; exact Subtype.ext h)).elim)
        (hwQ w₁).2.2.1 (hwQ w₁).2.2.2 (hwQ w₂).2.2.1 (hwQ w₂).2.2.2
  have hsets : ∀ k ∈ (Finset.univ : Finset κ), MeasurableSet (sets k) := by
    intro k _
    rcases k with (false | true) | (w | w)
    · exact measurableSet_notMem s(u, v)
    · exact measurableSet_notMem s(x, y)
    · exact ((measurableSet_mem s(u, w.1)).inter (measurableSet_mem s(v, w.1))).compl
    · exact ((measurableSet_mem s(x, w.1)).inter (measurableSet_mem s(y, w.1))).compl
  have hsub : {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u v} ∩
      {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist x y} ⊆
      ⋂ k ∈ (Finset.univ : Finset κ),
        (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k := by
    rintro G ⟨hG1, hG2⟩
    obtain ⟨hn1, hcn1⟩ := (two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty huv).mp hG1
    obtain ⟨hn2, hcn2⟩ := (two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty hxy).mp hG2
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage]
    rintro ((false | true) | (w | w))
    · simp [sets, E, hn1]
    · simp [sets, E, hn2]
    · simp only [sets, E, Set.mem_ofPred_eq, not_and, Set.mem_inter_iff, mem_edgeSet,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_true]
      intro huw hvw
      have hwmem : w.1 ∈ G.commonNeighbors u v := ⟨huw, hvw⟩
      rwa [hcn1] at hwmem
    · simp only [sets, E, Set.mem_ofPred_eq, not_and, Set.mem_inter_iff, mem_edgeSet,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_true]
      intro hxw hyw
      have hwmem : w.1 ∈ G.commonNeighbors x y := ⟨hxw, hyw⟩
      rwa [hcn2] at hwmem
  have hind := iIndepFun_edgeSet_inter_binomialRandom (V := Fin n) p hdisj
  have hmeas_inter : (G(Fin n, p)).real
      (⋂ k ∈ (Finset.univ : Finset κ),
        (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k) =
      ∏ k : κ, (G(Fin n, p)).real
        ((fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k) := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul Finset.univ hsets, ENNReal.toReal_prod]
    rfl
  have hdiag : ∀ k : κ, E k ⊆ Sym2.diagSetᶜ := by
    rintro ((false | true) | (w | w))
    · exact Set.singleton_subset_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using huv)
    · exact Set.singleton_subset_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using hxy)
    · rintro e (rfl | h')
      · simpa [Sym2.mk_isDiag_iff] using (hwQ w).1.symm
      · rw [Set.mem_singleton_iff.mp h']
        simpa [Sym2.mk_isDiag_iff] using (hwQ w).2.1.symm
    · rintro e (rfl | h')
      · simpa [Sym2.mk_isDiag_iff] using (hwQ w).2.2.1.symm
      · rw [Set.mem_singleton_iff.mp h']
        simpa [Sym2.mk_isDiag_iff] using (hwQ w).2.2.2.symm
  have hlaw (k : κ) : HasLaw (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k)
      setBer(E k, p) G(Fin n, p) := by
    have h := hasLaw_edgeSet_inter_binomialRandom (Fin n) p (E k)
    rwa [Set.inter_eq_right.mpr (hdiag k)] at h
  have hpre (k : κ) :
      (G(Fin n, p)).real ((fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k) =
        (setBer(E k, p)).real (sets k) :=
    hasLaw_measureReal_preimage (hlaw k) (hsets k (Finset.mem_univ k))
  have hterm : ∀ k : κ,
      (G(Fin n, p)).real ((fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k) =
        match k with
        | Sum.inl _ => 1 - (p : ℝ)
        | Sum.inr _ => 1 - (p : ℝ) ^ 2 := by
    intro k
    rw [hpre k]
    rcases k with (false | true) | (w | w)
    · have heq : sets (Sum.inl false) =
          {K : Set (Sym2 (Fin n)) | Disjoint (({s(u, v)} : Finset _) : Set _) K} := by
        ext K; simp [sets]
      rw [heq, setBernoulli_real_disjoint_finset p (by simp [E]), Finset.card_singleton, pow_one]
    · have heq : sets (Sum.inl true) =
          {K : Set (Sym2 (Fin n)) | Disjoint (({s(x, y)} : Finset _) : Set _) K} := by
        ext K; simp [sets]
      rw [heq, setBernoulli_real_disjoint_finset p (by simp [E]), Finset.card_singleton, pow_one]
    · have hne : s(u, w.1) ≠ s(v, w.1) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huv h1; exact (hwQ w).1 h1.symm]
      exact setBernoulli_real_pair_not_both p hne (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have hne : s(x, w.1) ≠ s(y, w.1) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy h1
        · exact (hwQ w).2.2.1 h1.symm
      exact setBernoulli_real_pair_not_both p hne (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hprod : ∏ k : κ, (G(Fin n, p)).real
      ((fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k) =
      (1 - (p : ℝ)) ^ 2 * ((1 - (p : ℝ) ^ 2) ^ 2) ^ (n - 4) := by
    rw [Finset.prod_congr rfl fun k _ ↦ hterm k]
    dsimp only [κ]
    rw [Fintype.prod_sum_type, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Finset.card_univ, Fintype.card_bool, Fintype.card_sum, Fintype.card_coe, hR_card,
      ← two_mul, pow_mul]
  calc (G(Fin n, p)).real ({G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u v} ∩
          {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist x y})
      ≤ (G(Fin n, p)).real (⋂ k ∈ (Finset.univ : Finset κ),
          (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E k) ⁻¹' sets k) :=
        measureReal_mono hsub
    _ = (1 - (p : ℝ)) ^ 2 * ((1 - (p : ℝ) ^ 2) ^ 2) ^ (n - 4) := by rw [hmeas_inter, hprod]

private lemma pair_prob_intersecting_le {n : ℕ} (p : unitInterval) {u v y : Fin n}
    (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y) :
    (G(Fin n, p)).real ({G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u v} ∩
        {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u y}) ≤
      (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ (n - 3) := by
  classical
  let Q : Finset (Fin n) := {u, v, y}
  have hQ_card : #Q = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huy]), Finset.card_pair hvy]
  let R : Finset (Fin n) := Finset.univ \ Q
  have hR_card : #R = n - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hQ_card]
  have hwQ : ∀ w : R, w.1 ≠ u ∧ w.1 ≠ v ∧ w.1 ≠ y := by
    intro w
    have hw := (Finset.mem_sdiff.mp w.2).2
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2⟩
  let E : R → Set (Sym2 (Fin n)) := fun w ↦ {s(u, w.1), s(v, w.1), s(y, w.1)}
  let sets : R → Set (Set (Sym2 (Fin n))) :=
    fun w ↦ {K | ¬ (s(u, w.1) ∈ K ∧ s(v, w.1) ∈ K) ∧ ¬ (s(u, w.1) ∈ K ∧ s(y, w.1) ∈ K)}
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro w₁ w₂ hw
    rw [Function.onFun, Set.disjoint_left]
    intro e h1 h2
    have hmem (w : R) {e' : Sym2 (Fin n)} (he' : e' ∈ E w) :
        e' = s(u, w.1) ∨ e' = s(v, w.1) ∨ e' = s(y, w.1) := by
      simpa [E] using he'
    have hchk (a b : Fin n) (ha : a = u ∨ a = v ∨ a = y) (_hb : b = u ∨ b = v ∨ b = y)
        (heq : s(a, w₁.1) = s(b, w₂.1)) : False := by
      rcases Sym2.eq_iff.mp heq with ⟨_, hbw⟩ | ⟨h12, _⟩
      · exact hw (Subtype.ext hbw)
      · rcases ha with rfl | rfl | rfl <;>
          [exact (hwQ w₂).1 h12.symm; exact (hwQ w₂).2.1 h12.symm; exact (hwQ w₂).2.2 h12.symm]
    rcases hmem w₁ h1 with rfl | rfl | rfl <;> rcases hmem w₂ h2 with hb | hb | hb
    · exact hchk u u (Or.inl rfl) (Or.inl rfl) hb
    · exact hchk u v (Or.inl rfl) (Or.inr (Or.inl rfl)) hb
    · exact hchk u y (Or.inl rfl) (Or.inr (Or.inr rfl)) hb
    · exact hchk v u (Or.inr (Or.inl rfl)) (Or.inl rfl) hb
    · exact hchk v v (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hb
    · exact hchk v y (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hb
    · exact hchk y u (Or.inr (Or.inr rfl)) (Or.inl rfl) hb
    · exact hchk y v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hb
    · exact hchk y y (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) hb
  have hsets : ∀ w ∈ (Finset.univ : Finset R), MeasurableSet (sets w) := fun w _ ↦
    (((measurableSet_mem s(u, w.1)).inter (measurableSet_mem s(v, w.1))).compl).inter
      (((measurableSet_mem s(u, w.1)).inter (measurableSet_mem s(y, w.1))).compl)
  have hsub : {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u v} ∩
      {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u y} ⊆
      ⋂ w ∈ (Finset.univ : Finset R),
        (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E w) ⁻¹' sets w := by
    rintro G ⟨hG1, hG2⟩
    obtain ⟨_, hcn1⟩ := (two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty huv).mp hG1
    obtain ⟨_, hcn2⟩ := (two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty huy).mp hG2
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage]
    intro w
    simp only [sets, E, Set.mem_ofPred_eq, not_and, Set.mem_inter_iff, mem_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_true]
    refine ⟨fun huw hvw ↦ ?_, fun huw hyw ↦ ?_⟩
    · have hm : w.1 ∈ G.commonNeighbors u v := ⟨huw, hvw⟩; rwa [hcn1] at hm
    · have hm : w.1 ∈ G.commonNeighbors u y := ⟨huw, hyw⟩; rwa [hcn2] at hm
  have hind := iIndepFun_edgeSet_inter_binomialRandom (V := Fin n) p hdisj
  have hmeas_inter : (G(Fin n, p)).real
      (⋂ w ∈ (Finset.univ : Finset R),
        (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E w) ⁻¹' sets w) =
      ∏ w : R, (G(Fin n, p)).real
        ((fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E w) ⁻¹' sets w) := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul Finset.univ hsets, ENNReal.toReal_prod]
    rfl
  have hdiag : ∀ w : R, E w ⊆ Sym2.diagSetᶜ := by
    rintro w e (rfl | h')
    · simpa [Sym2.mk_isDiag_iff] using (hwQ w).1.symm
    · rcases Set.mem_insert_iff.mp h' with rfl | h''
      · simpa [Sym2.mk_isDiag_iff] using (hwQ w).2.1.symm
      · rw [Set.mem_singleton_iff.mp h'']
        simpa [Sym2.mk_isDiag_iff] using (hwQ w).2.2.symm
  have hterm : ∀ w : R,
      (G(Fin n, p)).real ((fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E w) ⁻¹' sets w) =
        1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3 := by
    intro w
    have hlaw := hasLaw_edgeSet_inter_binomialRandom (Fin n) p (E w)
    rw [Set.inter_eq_right.mpr (hdiag w)] at hlaw
    rw [hasLaw_measureReal_preimage hlaw (hsets w (Finset.mem_univ _))]
    have h01 : s(u, w.1) ≠ s(v, w.1) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huv h1; exact (hwQ w).1 h1.symm]
    have h02 : s(u, w.1) ≠ s(y, w.1) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huy h1; exact (hwQ w).1 h1.symm]
    have h12 : s(v, w.1) ≠ s(y, w.1) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvy h1
      · exact (hwQ w).2.1 h1.symm
    exact setBernoulli_real_triple_not_both p h01 h02 h12 (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  calc (G(Fin n, p)).real ({G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u v} ∩
          {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.edist u y})
      ≤ (G(Fin n, p)).real (⋂ w ∈ (Finset.univ : Finset R),
          (fun G : SimpleGraph (Fin n) ↦ G.edgeSet ∩ E w) ⁻¹' sets w) :=
        measureReal_mono hsub
    _ = ∏ _ : R, (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) := by
        rw [hmeas_inter, Finset.prod_congr rfl fun w _ ↦ hterm w]
    _ = (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ (n - 3) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hR_card]

private lemma card_intersecting_pairs_le {n : ℕ} (e : Sym2 (Fin n)) :
    #(((Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag)).filter
      fun f ↦ f ≠ e ∧ ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}) ≤
      2 * n := by
  classical
  let T := ((Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag)).filter
    fun f ↦ f ≠ e ∧ ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}
  let img := (({e.out.1, e.out.2} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image
    fun z : Fin n × Fin n ↦ s(z.1, z.2)
  have hsub : T ⊆ img := by
    intro f hf
    have hnd := ((Finset.mem_filter.mp hf).2).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨a, hae, haf⟩ := hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at haf
    rcases haf with rfl | rfl
    · exact Finset.mem_image.mpr ⟨(f.out.1, f.out.2),
        Finset.mem_product.mpr ⟨hae, Finset.mem_univ _⟩, Quot.out_eq f⟩
    · refine Finset.mem_image.mpr ⟨(f.out.2, f.out.1),
        Finset.mem_product.mpr ⟨hae, Finset.mem_univ _⟩, ?_⟩
      dsimp only
      rw [Sym2.eq_swap]
      exact Quot.out_eq f
  calc #T ≤ #img := Finset.card_le_card hsub
    _ ≤ #(({e.out.1, e.out.2} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))) :=
        Finset.card_image_le
    _ ≤ 2 * n := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right n Finset.card_le_two

private lemma intersecting_pair_bounds {n : ℕ} {e f : Sym2 (Fin n)}
    (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) (hne : f ≠ e)
    (hnd : ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}) :
    ∃ u v y : Fin n, u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((e.out.1 = u ∧ e.out.2 = v) ∨ (e.out.1 = v ∧ e.out.2 = u)) ∧
      ((f.out.1 = u ∧ f.out.2 = y) ∨ (f.out.1 = y ∧ f.out.2 = u)) := by
  have hene : e.out.1 ≠ e.out.2 := by
    rw [← Quot.out_eq e, Sym2.mk_isDiag_iff] at he; exact he
  have hfne : f.out.1 ≠ f.out.2 := by
    rw [← Quot.out_eq f, Sym2.mk_isDiag_iff] at hf; exact hf
  have he_mk : s(e.out.1, e.out.2) = e := Quot.out_eq e
  have hf_mk : s(f.out.1, f.out.2) = f := Quot.out_eq f
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨u, hue, huf⟩ := hnd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hue huf
  rcases hue with he1 | he2 <;> rcases huf with hf1 | hf2
  · have hvy : e.out.2 ≠ f.out.2 := fun h ↦ hne <| by
      rw [← hf_mk, ← he_mk, ← hf1, he1, ← h]
    exact ⟨u, e.out.2, f.out.2, he1 ▸ hene, hf1 ▸ hfne, hvy,
      Or.inl ⟨he1.symm, rfl⟩, Or.inl ⟨hf1.symm, rfl⟩⟩
  · have hvy : e.out.2 ≠ f.out.1 := fun h ↦ hne <| by
      rw [← hf_mk, ← he_mk, ← hf2, he1, ← h, Sym2.eq_swap]
    exact ⟨u, e.out.2, f.out.1, he1 ▸ hene, hf2 ▸ hfne.symm, hvy,
      Or.inl ⟨he1.symm, rfl⟩, Or.inr ⟨rfl, hf2.symm⟩⟩
  · have hvy : e.out.1 ≠ f.out.2 := fun h ↦ hne <| by
      rw [← hf_mk, ← he_mk, ← hf1, he2, ← h, Sym2.eq_swap]
    exact ⟨u, e.out.1, f.out.2, he2 ▸ hene.symm, hf1 ▸ hfne, hvy,
      Or.inr ⟨rfl, he2.symm⟩, Or.inl ⟨hf1.symm, rfl⟩⟩
  · have hvy : e.out.1 ≠ f.out.1 := fun h ↦ hne <| by
      rw [← hf_mk, ← he_mk, ← hf2, he2, ← h]
    exact ⟨u, e.out.1, f.out.1, he2 ▸ hene.symm, hf2 ▸ hfne.symm, hvy,
      Or.inr ⟨rfl, he2.symm⟩, Or.inr ⟨rfl, hf2.symm⟩⟩

private lemma choose_two_ge_sq_div_four {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
  have hnat : n ^ 2 ≤ 4 * n.choose 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
    have h2 : n ≤ 2 * (n - 1) := by omega
    nlinarith
  have hreal : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

private lemma tendsto_binomialRandom_real_three_le_ediam_aux {p : ℕ → unitInterval} {c : ℝ}
    (hc0 : 0 < c) (hc : c < Real.sqrt 2)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam})
      atTop (nhds 1) := by
  classical
  have hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        atTop (nhds 0) := by
      have h : Tendsto (fun n : ℕ ↦ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
          atTop (nhds (c * Real.sqrt 0)) :=
        tendsto_const_nhds.mul tendsto_log_nat_div_zero.sqrt
      simpa using h
    exact hsqrt.congr' (hp.mono fun _ h ↦ h.symm)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have hc2_lt : c ^ 2 < 2 := by
    calc c ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hc
      _ = 2 := Real.sq_sqrt (by norm_num)
  let δ : ℝ := (2 - c ^ 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let η : ℝ := min ((2 - c ^ 2) / (4 * c ^ 2)) (1 / (6 * c ^ 2))
  have hη : 0 < η :=
    lt_min (div_pos (by linarith) (by positivity)) (div_pos one_pos (by positivity))
  have hη1 : η * c ^ 2 ≤ (2 - c ^ 2) / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hc2_pos.le).trans_eq (by field_simp [hc2_pos.ne'])
  have hη2 : 3 * η * c ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      hc2_pos.le).trans_eq (by field_simp [hc2_pos.ne']; ring)
  have hexp_mean_gap : δ ≤ 2 - (1 + η) * c ^ 2 := by dsimp [δ]; linarith
  let s (n : ℕ) : Finset (Sym2 (Fin n)) :=
    (Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag)
  let A (n : ℕ) (e : Sym2 (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | (2 : ℕ∞) < G.edist e.out.1 e.out.2}
  let X (n : ℕ) : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ ∑ e ∈ s n, (A n e).indicator (1 : SimpleGraph (Fin n) → ℝ) G
  have hprob_pair : ∀ (n : ℕ) (e : Sym2 (Fin n)), e ∈ s n →
      (G(Fin n, p n)).real (A n e) = (1 - (p n : ℝ)) * (1 - (p n : ℝ) ^ 2) ^ (n - 2) := by
    intro n e he
    have hne : e.out.1 ≠ e.out.2 := by
      have hdiag : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
      rw [← Quot.out_eq e, Sym2.mk_isDiag_iff] at hdiag
      exact hdiag
    simpa [A, Fintype.card_fin] using binomialRandom_real_two_lt_edist_eq (p n) hne
  have hsum_mean : ∀ n : ℕ, ∑ e ∈ s n, (G(Fin n, p n)).real (A n e) =
      ∫ G, X n G ∂G(Fin n, p n) := fun n ↦
    (integral_sum_indicator_one G(Fin n, p n) (s n) (A n)
      fun _ _ ↦ (Set.toFinite _).measurableSet).symm
  have hmean : ∀ n : ℕ, ∫ G, X n G ∂G(Fin n, p n) =
      ((n.choose 2 : ℝ) * ((1 - (p n : ℝ)) * (1 - (p n : ℝ) ^ 2) ^ (n - 2))) := by
    intro n
    rw [← hsum_mean n, Finset.sum_congr rfl fun e he ↦ hprob_pair n e he, Finset.sum_const,
      nsmul_eq_mul, card_filter_not_isDiag, Fintype.card_fin]
  have hp_half : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2 :=
    (hp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hp_sq_η : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ^ 2 ≤ η / (1 + η) := by
    have hpsq : Tendsto (fun n : ℕ ↦ (p n : ℝ) ^ 2) atTop (nhds 0) := by
      simpa using hp0.pow 2
    exact (hpsq.eventually (gt_mem_nhds (div_pos hη (by linarith)))).mono fun _ h ↦ h.le
  have hprod_inter : ∀ᶠ n : ℕ in atTop,
      2 - η ≤ (((n - 3 : ℕ) : ℝ) / (n : ℝ)) * (2 - (p n : ℝ)) := by
    have htend : Tendsto (fun n : ℕ ↦ (((n - 3 : ℕ) : ℝ) / (n : ℝ)) * (2 - (p n : ℝ)))
        atTop (nhds (1 * (2 - 0))) :=
      (tendsto_nat_sub_div_one 3).mul (tendsto_const_nhds.sub hp0)
    rw [sub_zero, one_mul] at htend
    exact (htend.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hX_zero_tend :
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G | X n G = 0}) atTop (nhds 0) := by
    let term1 (n : ℕ) : ℝ := 8 * Real.exp (-δ * Real.log (n : ℝ))
    let term2 (n : ℕ) : ℝ := (1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1
    let term3 (n : ℕ) : ℝ := 128 * Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ))
    have htend_rhs : Tendsto (fun n : ℕ ↦ term1 n + term2 n + term3 n) atTop (nhds 0) := by
      have ht1 : Tendsto term1 atTop (nhds 0) := by
        simpa [term1] using tendsto_const_nhds.mul (tendsto_exp_neg_mul_log_zero hδ)
      have ht2 : Tendsto term2 atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ) ^ 2) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub (hp0.pow 2)
        have h2 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1) atTop
            (nhds (1⁻¹ ^ 4 - 1)) :=
          ((h1.inv₀ one_ne_zero).pow 4).sub tendsto_const_nhds
        simpa [term2] using h2
      have ht3 : Tendsto term3 atTop (nhds 0) := by
        simpa [term3] using tendsto_const_nhds.mul
          (tendsto_exp_neg_mul_log_zero (by norm_num : (0 : ℝ) < 1 / 2))
      simpa using (ht1.add ht2).add ht3
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htend_rhs
    filter_upwards [hp, hp_half, hp_sq_η, hprod_inter, eventually_ge_atTop (4 : ℕ)] with
      n hpn hp12 hpsq hpi hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_nn hn_pos.le
    have hpsq_eq : (p n : ℝ) ^ 2 = c ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [hpn, mul_pow, Real.sq_sqrt hdiv_nn]
    have h1sub_p : (1 / 2 : ℝ) ≤ 1 - (p n : ℝ) := by linarith
    have h1sub_p2_pos : 0 < 1 - (p n : ℝ) ^ 2 := by nlinarith [(p n).2.1]
    have h1sub_p2_exp : Real.exp (-(1 + η) * (p n : ℝ) ^ 2) ≤ 1 - (p n : ℝ) ^ 2 :=
      exp_neg_mul_le_one_sub hη (sq_nonneg _) hpsq
    have hpow_ge : Real.exp (-((1 + η) * c ^ 2 * Real.log (n : ℝ))) ≤
        (1 - (p n : ℝ) ^ 2) ^ (n - 2) := by
      have hsub_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
      have hmul_eq : (n : ℝ) * ((1 + η) * (p n : ℝ) ^ 2) = (1 + η) * c ^ 2 * Real.log (n : ℝ) := by
        rw [hpsq_eq]; field_simp [hn_pos.ne']
      calc Real.exp (-((1 + η) * c ^ 2 * Real.log (n : ℝ)))
          = Real.exp (-((n : ℝ) * ((1 + η) * (p n : ℝ) ^ 2))) := by rw [hmul_eq]
        _ ≤ Real.exp (-(((n - 2 : ℕ) : ℝ) * ((1 + η) * (p n : ℝ) ^ 2))) := by
            refine Real.exp_le_exp.mpr (neg_le_neg ?_)
            exact mul_le_mul_of_nonneg_right hsub_le
              (mul_nonneg (by positivity) (sq_nonneg (p n : ℝ)))
        _ = (Real.exp (-(1 + η) * (p n : ℝ) ^ 2)) ^ (n - 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - (p n : ℝ) ^ 2) ^ (n - 2) := pow_le_pow_left₀ (Real.exp_pos _).le h1sub_p2_exp _
    have hmean_ge : (1 / 8 : ℝ) * Real.exp ((2 - (1 + η) * c ^ 2) * Real.log (n : ℝ)) ≤
        ∫ G, X n G ∂G(Fin n, p n) := by
      rw [hmean n]
      have hn_sq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
        calc (n : ℝ) ^ 2 = (Real.exp (Real.log (n : ℝ))) ^ 2 := by rw [Real.exp_log hn_pos]
          _ = Real.exp (((2 : ℕ) : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ 2).symm
          _ = Real.exp (2 * Real.log (n : ℝ)) := by norm_num
      calc (1 / 8 : ℝ) * Real.exp ((2 - (1 + η) * c ^ 2) * Real.log (n : ℝ))
          = (1 / 8 : ℝ) * (Real.exp (2 * Real.log (n : ℝ)) *
              Real.exp (-((1 + η) * c ^ 2 * Real.log (n : ℝ)))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = ((n : ℝ) ^ 2 / 4) *
              ((1 / 2 : ℝ) * Real.exp (-((1 + η) * c ^ 2 * Real.log (n : ℝ)))) := by
            rw [hn_sq]; ring
        _ ≤ (n.choose 2 : ℝ) * ((1 - (p n : ℝ)) * (1 - (p n : ℝ) ^ 2) ^ (n - 2)) :=
            mul_le_mul (choose_two_ge_sq_div_four hn4)
              (mul_le_mul h1sub_p hpow_ge (Real.exp_pos _).le (by linarith))
              (mul_nonneg (by linarith) (Real.exp_pos _).le) (Nat.cast_nonneg _)
    have hmean_ge_δ : (1 / 8 : ℝ) * Real.exp (δ * Real.log (n : ℝ)) ≤
        ∫ G, X n G ∂G(Fin n, p n) :=
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_mean_gap hlog_nn))
        (by norm_num)).trans hmean_ge
    have hmean_pos : 0 < ∫ G, X n G ∂G(Fin n, p n) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hmean_ge_δ
    have hX_Lp : MemLp (X n) 2 G(Fin n, p n) :=
      memLp_finsetSum (s n) fun _ _ ↦
        (memLp_const (μ := G(Fin n, p n)) (p := 2) (1 : ℝ)).indicator
          ((Set.toFinite _).measurableSet.nullMeasurableSet)
    have hX_nn : (0 : SimpleGraph (Fin n) → ℝ) ≤ᵐ[G(Fin n, p n)] X n :=
      Eventually.of_forall fun G ↦ Finset.sum_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G
    have hcheb := (measureReal_eq_zero_le_variance_div_sq hX_Lp hX_nn hmean_pos).trans
      (div_le_div_of_nonneg_right
        (variance_sum_indicator_one_le (s n) fun _ _ ↦ (Set.toFinite _).measurableSet)
        (sq_nonneg _))
    let cov (e f : Sym2 (Fin n)) : ℝ :=
      (G(Fin n, p n)).real (A n e ∩ A n f) - (G(Fin n, p n)).real (A n e) *
        (G(Fin n, p n)).real (A n f)
    have hsplit_cov :
        ∑ e ∈ s n, ∑ f ∈ s n with f ≠ e, cov e f =
          (∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
              Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}, cov e f) +
          (∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
              ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}, cov e f) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have heq1 : (s n).filter (fun f ↦ f ≠ e ∧ Disjoint ({e.out.1, e.out.2} : Finset (Fin n))
            {f.out.1, f.out.2}) =
          ((s n).filter (· ≠ e)).filter
            (fun f ↦ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}) := by
        ext f; simp [and_assoc]
      have heq2 : (s n).filter (fun f ↦ f ≠ e ∧ ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n))
            {f.out.1, f.out.2}) =
          ((s n).filter (· ≠ e)).filter
            (fun f ↦ ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}) := by
        ext f; simp [and_assoc]
      rw [heq1, heq2, Finset.sum_filter_add_sum_filter_not]
    have hdisj_term : ∀ e ∈ s n, ∀ f ∈ s n,
        Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2} →
          cov e f ≤ ((1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1) *
            ((G(Fin n, p n)).real (A n e) * (G(Fin n, p n)).real (A n f)) := by
      intro e he f hf hdf
      have hene : e.out.1 ≠ e.out.2 := by
        have hdiag : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
        rw [← Quot.out_eq e, Sym2.mk_isDiag_iff] at hdiag; exact hdiag
      have hfne : f.out.1 ≠ f.out.2 := by
        have hdiag : ¬ f.IsDiag := (Finset.mem_filter.mp hf).2
        rw [← Quot.out_eq f, Sym2.mk_isDiag_iff] at hdiag; exact hdiag
      rw [Finset.disjoint_left] at hdf
      have hux : e.out.1 ≠ f.out.1 := fun h ↦ by
        apply hdf (a := e.out.1) (by simp); simp [h]
      have huy : e.out.1 ≠ f.out.2 := fun h ↦ by
        apply hdf (a := e.out.1) (by simp); simp [h]
      have hvx : e.out.2 ≠ f.out.1 := fun h ↦ by
        apply hdf (a := e.out.2) (by simp); simp [h]
      have hvy : e.out.2 ≠ f.out.2 := fun h ↦ by
        apply hdf (a := e.out.2) (by simp); simp [h]
      have hup := pair_prob_disjoint_le (p n) hene hfne hux huy hvx hvy
      have hprod_eq : (1 - (p n : ℝ)) ^ 2 * ((1 - (p n : ℝ) ^ 2) ^ 2) ^ (n - 4) =
          (1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 *
            ((G(Fin n, p n)).real (A n e) * (G(Fin n, p n)).real (A n f)) := by
        rw [hprob_pair n e he, hprob_pair n f hf]
        have hne0 : 1 - (p n : ℝ) ^ 2 ≠ 0 := h1sub_p2_pos.ne'
        have hexp_eq : 2 * (n - 4) + 4 = 2 * (n - 2) := by omega
        calc (1 - (p n : ℝ)) ^ 2 * ((1 - (p n : ℝ) ^ 2) ^ 2) ^ (n - 4)
            = (1 - (p n : ℝ)) ^ 2 * (1 - (p n : ℝ) ^ 2) ^ (2 * (n - 4)) := by rw [← pow_mul]
          _ = (1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 *
                ((1 - (p n : ℝ)) ^ 2 * (1 - (p n : ℝ) ^ 2) ^ (2 * (n - 4) + 4)) := by
              rw [pow_add, inv_pow]; field_simp [hne0]
          _ = (1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 *
                ((1 - (p n : ℝ)) * (1 - (p n : ℝ) ^ 2) ^ (n - 2) *
                  ((1 - (p n : ℝ)) * (1 - (p n : ℝ) ^ 2) ^ (n - 2))) := by
              rw [hexp_eq, two_mul, pow_add]; ring
      dsimp [cov]
      linarith
    have hdisj_sum_le :
        (∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
            Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}, cov e f) ≤
          ((1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1) * (∫ G, X n G ∂G(Fin n, p n)) ^ 2 := by
      have hcoef_nn : 0 ≤ (1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1 := by
        have hle1 : 1 - (p n : ℝ) ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
        have hge1 : 1 ≤ (1 - (p n : ℝ) ^ 2)⁻¹ := (one_le_inv₀ h1sub_p2_pos).mpr hle1
        linarith [one_le_pow₀ hge1 (n := 4)]
      calc ∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
              Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}, cov e f
          ≤ ∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
              Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2},
              ((1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1) *
                ((G(Fin n, p n)).real (A n e) * (G(Fin n, p n)).real (A n f)) := by
            refine Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ ?_
            exact hdisj_term e he f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2.2
        _ ≤ ∑ e ∈ s n, ∑ f ∈ s n,
              ((1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1) *
                ((G(Fin n, p n)).real (A n e) * (G(Fin n, p n)).real (A n f)) := by
            refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦
                mul_nonneg hcoef_nn (mul_nonneg measureReal_nonneg measureReal_nonneg)
        _ = ((1 - (p n : ℝ) ^ 2)⁻¹ ^ 4 - 1) * (∫ G, X n G ∂G(Fin n, p n)) ^ 2 := by
            rw [← hsum_mean n, pow_two (∑ e ∈ s n, _), Finset.sum_mul]
            simp_rw [Finset.mul_sum]
    have hinter_term : ∀ e ∈ s n, ∀ f ∈ s n, f ≠ e →
        ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2} →
          cov e f ≤ Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
      intro e he f hf hne hnd
      obtain ⟨u, v, y, huv, huy, hvy, he_or, hf_or⟩ :=
        intersecting_pair_bounds (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hne hnd
      have hA_eq : A n e = {G | (2 : ℕ∞) < G.edist u v} := by
        dsimp only [A]; rcases he_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [rw [h1, h2]; (rw [h1, h2]; ext G; simp [edist_comm])]
      have hB_eq : A n f = {G | (2 : ℕ∞) < G.edist u y} := by
        dsimp only [A]; rcases hf_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [rw [h1, h2]; (rw [h1, h2]; ext G; simp [edist_comm])]
      have hbase_nn : 0 ≤ 1 - 2 * (p n : ℝ) ^ 2 + (p n : ℝ) ^ 3 := by
        nlinarith [(p n).2.1, hp12]
      have hbase_exp : 1 - 2 * (p n : ℝ) ^ 2 + (p n : ℝ) ^ 3 ≤
          Real.exp (-(2 - (p n : ℝ)) * (p n : ℝ) ^ 2) := by
        have h := Real.one_sub_le_exp_neg ((2 - (p n : ℝ)) * (p n : ℝ) ^ 2)
        have hid : 1 - (2 - (p n : ℝ)) * (p n : ℝ) ^ 2 =
            1 - 2 * (p n : ℝ) ^ 2 + (p n : ℝ) ^ 3 := by ring
        rwa [hid, ← neg_mul] at h
      have hpow_exp : (1 - 2 * (p n : ℝ) ^ 2 + (p n : ℝ) ^ 3) ^ (n - 3) ≤
          Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
        calc (1 - 2 * (p n : ℝ) ^ 2 + (p n : ℝ) ^ 3) ^ (n - 3)
            ≤ (Real.exp (-(2 - (p n : ℝ)) * (p n : ℝ) ^ 2)) ^ (n - 3) :=
              pow_le_pow_left₀ hbase_nn hbase_exp _
          _ = Real.exp (-(((n - 3 : ℕ) : ℝ) * (2 - (p n : ℝ)) * (p n : ℝ) ^ 2)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have heq_mul : ((n - 3 : ℕ) : ℝ) * (2 - (p n : ℝ)) * (p n : ℝ) ^ 2 =
                  ((((n - 3 : ℕ) : ℝ) / (n : ℝ)) * (2 - (p n : ℝ))) * c ^ 2 *
                    Real.log (n : ℝ) := by
                rw [hpsq_eq]; field_simp [hn_pos.ne']
              rw [heq_mul]
              linarith [mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpi hc2_pos.le) hlog_nn]
      have hcov_le : cov e f ≤ (G(Fin n, p n)).real (A n e ∩ A n f) := by
        dsimp [cov]
        linarith [mul_nonneg (measureReal_nonneg (μ := G(Fin n, p n)) (s := A n e))
          (measureReal_nonneg (μ := G(Fin n, p n)) (s := A n f))]
      rw [hA_eq, hB_eq] at hcov_le
      exact hcov_le.trans ((pair_prob_intersecting_le (p n) huv huy hvy).trans hpow_exp)
    have hinter_sum_le :
        (∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
            ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}, cov e f) ≤
          2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
      have hs_card : (#(s n) : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [card_filter_not_isDiag, Fintype.card_fin]
        have hnat : n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ 2).trans
            (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        exact_mod_cast hnat
      calc ∑ e ∈ s n, ∑ f ∈ s n with f ≠ e ∧
              ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}, cov e f
          ≤ ∑ e ∈ s n, ∑ _f ∈ s n with _f ≠ e ∧
              ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {_f.out.1, _f.out.2},
              Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
            refine Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ ?_
            have hf' := Finset.mem_filter.mp hf
            exact hinter_term e he f hf'.1 hf'.2.1 hf'.2.2
        _ = ∑ e ∈ s n, (#((s n).filter fun f ↦ f ≠ e ∧
              ¬ Disjoint ({e.out.1, e.out.2} : Finset (Fin n)) {f.out.1, f.out.2}) : ℝ) *
              Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
            refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _e ∈ s n, (2 * (n : ℝ)) * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by
            refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast card_intersecting_pairs_le e
        _ = (#(s n) : ℝ) * ((2 * (n : ℝ)) * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((2 * (n : ℝ)) * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right hs_card (by positivity)
        _ = 2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))) := by ring
    have ht1_bd : (∫ G, X n G ∂G(Fin n, p n)) / (∫ G, X n G ∂G(Fin n, p n)) ^ 2 ≤ term1 n := by
      rw [sq, div_mul_eq_div_div, div_self hmean_pos.ne']
      calc 1 / ∫ G, X n G ∂G(Fin n, p n)
          ≤ 1 / ((1 / 8 : ℝ) * Real.exp (δ * Real.log (n : ℝ))) :=
            one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hmean_ge_δ
        _ = 8 * Real.exp (-δ * Real.log (n : ℝ)) := by rw [neg_mul, Real.exp_neg]; field_simp
    have ht3_bd : (2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ)))) /
        (∫ G, X n G ∂G(Fin n, p n)) ^ 2 ≤ term3 n := by
      have hden_ge : (1 / 64 : ℝ) * Real.exp ((4 - 2 * (1 + η) * c ^ 2) * Real.log (n : ℝ)) ≤
          (∫ G, X n G ∂G(Fin n, p n)) ^ 2 := by
        calc (1 / 64 : ℝ) * Real.exp ((4 - 2 * (1 + η) * c ^ 2) * Real.log (n : ℝ))
            = ((1 / 8 : ℝ) * Real.exp ((2 - (1 + η) * c ^ 2) * Real.log (n : ℝ))) ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
          _ ≤ (∫ G, X n G ∂G(Fin n, p n)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le) hmean_ge 2
      have hden_pos : (0 : ℝ) < (1 / 64 : ℝ) *
          Real.exp ((4 - 2 * (1 + η) * c ^ 2) * Real.log (n : ℝ)) :=
        mul_pos (by norm_num) (Real.exp_pos _)
      have hn3 : (n : ℝ) ^ 3 = Real.exp (3 * Real.log (n : ℝ)) := by
        calc (n : ℝ) ^ 3 = (Real.exp (Real.log (n : ℝ))) ^ 3 := by rw [Real.exp_log hn_pos]
          _ = Real.exp (((3 : ℕ) : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp (3 * Real.log (n : ℝ)) := by norm_num
      calc (2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ)))) /
              (∫ G, X n G ∂G(Fin n, p n)) ^ 2
          ≤ (2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ)))) /
              ((1 / 64 : ℝ) * Real.exp ((4 - 2 * (1 + η) * c ^ 2) * Real.log (n : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
        _ = 128 * Real.exp ((3 * η * c ^ 2 - 1) * Real.log (n : ℝ)) := by
            rw [hn3, mul_assoc (2 : ℝ), ← Real.exp_add, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
            calc 2 * Real.exp (3 * Real.log (n : ℝ) + -((2 - η) * c ^ 2 * Real.log (n : ℝ))) *
                  ((1 / 64 : ℝ)⁻¹ * Real.exp (-((4 - 2 * (1 + η) * c ^ 2) * Real.log (n : ℝ))))
                = 128 * (Real.exp (3 * Real.log (n : ℝ) + -((2 - η) * c ^ 2 * Real.log (n : ℝ))) *
                    Real.exp (-((4 - 2 * (1 + η) * c ^ 2) * Real.log (n : ℝ)))) := by ring
              _ = 128 * Real.exp ((3 * η * c ^ 2 - 1) * Real.log (n : ℝ)) := by
                  rw [← Real.exp_add]; congr 2; ring
        _ ≤ 128 * Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlog_nn))
              (by norm_num)
    calc (G(Fin n, p n)).real {G | X n G = 0}
        ≤ ((∑ e ∈ s n, (G(Fin n, p n)).real (A n e)) +
            ∑ e ∈ s n, ∑ f ∈ s n with f ≠ e, cov e f) /
            (∫ G, X n G ∂G(Fin n, p n)) ^ 2 := by
          refine hcheb.trans_eq ?_
          congr 2
          refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr (by ext f; simp) fun _ _ ↦ rfl
      _ ≤ ((∫ G, X n G ∂G(Fin n, p n)) +
            (term2 n * (∫ G, X n G ∂G(Fin n, p n)) ^ 2 +
              2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ))))) /
            (∫ G, X n G ∂G(Fin n, p n)) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rw [hsum_mean n, hsplit_cov]
          dsimp only [term2]
          linarith [hdisj_sum_le, hinter_sum_le]
      _ = (∫ G, X n G ∂G(Fin n, p n)) / (∫ G, X n G ∂G(Fin n, p n)) ^ 2 + term2 n +
            (2 * (n : ℝ) ^ 3 * Real.exp (-((2 - η) * c ^ 2 * Real.log (n : ℝ)))) /
              (∫ G, X n G ∂G(Fin n, p n)) ^ 2 := by
          have hm2 : (∫ G, X n G ∂G(Fin n, p n)) ^ 2 ≠ 0 := (sq_pos_of_pos hmean_pos).ne'
          field_simp [hm2]; ring
      _ ≤ term1 n + term2 n + term3 n := add_le_add (add_le_add ht1_bd le_rfl) ht3_bd
  have hle2_tend : Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2}) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hX_zero_tend
    refine measureReal_mono fun G hG ↦ ?_
    simp only [Set.mem_ofPred_eq, X]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hed : ¬ (2 : ℕ∞) < G.edist e.out.1 e.out.2 :=
      not_lt.mpr (edist_le_ediam.trans hG)
    simp [A, hed]
  have hcompl : (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam}) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2} := by
    funext n
    have heq : {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam} =
        {G : SimpleGraph (Fin n) | G.ediam ≤ 2}ᶜ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      exact ⟨fun h ↦ lt_of_lt_of_le (by decide) h, fun h ↦ Order.add_one_le_of_lt h⟩
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  rw [hcompl]
  simpa using tendsto_const_nhds.sub hle2_tend

/-- **Lower threshold for diameter `≥ 3`**: if `c < √2` and eventually
`p n ≤ c * √(log n / n)`, then `P(3 ≤ G(n, p n).ediam) → 1`. -/
theorem tendsto_binomialRandom_real_three_le_ediam_of_le {p : ℕ → unitInterval} {c : ℝ}
    (hc : c < Real.sqrt 2)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam})
      atTop (nhds 1) := by
  let c' : ℝ := max c (1 / 2)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h12_lt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hlt : (1 / 2 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) hlt
  have hc'_lt : c' < Real.sqrt 2 := max_lt hc h12_lt
  let p' : ℕ → unitInterval := fun n ↦
    ⟨min 1 (c' * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))),
      le_min zero_le_one (mul_nonneg hc'_pos.le (Real.sqrt_nonneg _)), min_le_left _ _⟩
  have hp'_ev : ∀ᶠ n : ℕ in atTop,
      (p' n : ℝ) = c' * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    have ht : Tendsto (fun n : ℕ ↦ c' * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        atTop (nhds 0) := by
      have h : Tendsto (fun n : ℕ ↦ c' * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
          atTop (nhds (c' * Real.sqrt 0)) :=
        tendsto_const_nhds.mul tendsto_log_nat_div_zero.sqrt
      simpa using h
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn1
    exact min_eq_right hn1.le
  have haux := tendsto_binomialRandom_real_three_le_ediam_aux hc'_pos hc'_lt hp'_ev
  have hp_le_p' : ∀ᶠ n : ℕ in atTop, p n ≤ p' n := by
    filter_upwards [hp, hp'_ev] with n hpn hpn'
    change (p n : ℝ) ≤ (p' n : ℝ)
    rw [hpn']
    exact hpn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hmono_ev : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p' n)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam} ≤
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam} := by
    filter_upwards [hp_le_p'] with n hle
    have hupper := binomialRandom_real_mono_of_isUpperSet_loc (V := Fin n)
      (isUpperSet_ediam_le 2) ((Set.toFinite _).measurableSet) hle
    have hcompl (q : unitInterval) :
        (G(Fin n, q)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam} =
          1 - (G(Fin n, q)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2} := by
      have heq : {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam} =
          {G : SimpleGraph (Fin n) | G.ediam ≤ 2}ᶜ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
        exact ⟨fun h ↦ lt_of_lt_of_le (by decide) h, fun h ↦ Order.add_one_le_of_lt h⟩
      rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    rw [hcompl (p' n), hcompl (p n)]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' haux tendsto_const_nhds hmono_ev
    (Eventually.of_forall fun n ↦ measureReal_le_one)

/-- **Lower threshold for diameter `≥ 3`** at `p n = c * √(log n / n)` (`c < √2`). -/
theorem tendsto_binomialRandom_real_three_le_ediam {p : ℕ → unitInterval} {c : ℝ}
    (hc : c < Real.sqrt 2)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (3 : ℕ∞) ≤ G.ediam})
      atTop (nhds 1) :=
  tendsto_binomialRandom_real_three_le_ediam_of_le hc (hp.mono fun _ h ↦ le_of_eq h)

end LowerThreshold

/-! ### 5. Concrete diameter witnesses -/

section Witnesses

/-- The 4-vertex path graph `pathGraph 4` has extended diameter `3`. -/
theorem pathGraph_four_ediam_eq_three : (pathGraph 4).ediam = 3 := by
  have hlower : (3 : ℕ∞) ≤ (pathGraph 4).ediam := by
    have hlt : (2 : ℕ∞) < (pathGraph 4).edist 0 3 := by
      rw [two_lt_edist_iff_not_adj_and_commonNeighbors_eq_empty (by decide)]
      refine ⟨by simp [pathGraph_adj], ?_⟩
      ext w
      fin_cases w <;> simp [mem_commonNeighbors, pathGraph_adj]
    exact (Order.add_one_le_of_lt hlt).trans edist_le_ediam
  have hupper : (pathGraph 4).ediam ≤ 3 := by
    rw [ediam_le_iff]
    have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    have ed_le_of_adj {u v : Fin 4} (h : (pathGraph 4).Adj u v) :
        (pathGraph 4).edist u v ≤ 3 :=
      (edist_le h.toWalk).trans (by norm_num)
    have ed_le_two {u v w : Fin 4} (h1 : (pathGraph 4).Adj u v) (h2 : (pathGraph 4).Adj v w) :
        (pathGraph 4).edist u w ≤ 3 :=
      (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by norm_num)
    have ed_03 : (pathGraph 4).edist 0 3 ≤ 3 :=
      (edist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))).trans (by norm_num)
    intro u v
    fin_cases u <;> fin_cases v
    · simp
    · exact ed_le_of_adj h01
    · exact ed_le_two h01 h12
    · exact ed_03
    · rw [edist_comm]; exact ed_le_of_adj h01
    · simp
    · exact ed_le_of_adj h12
    · exact ed_le_two h12 h23
    · rw [edist_comm]; exact ed_le_two h01 h12
    · rw [edist_comm]; exact ed_le_of_adj h12
    · simp
    · exact ed_le_of_adj h23
    · rw [edist_comm]; exact ed_03
    · rw [edist_comm]; exact ed_le_two h12 h23
    · rw [edist_comm]; exact ed_le_of_adj h23
    · simp
  exact le_antisymm hupper hlower

/-- Any star graph `starGraph r` on a finite vertex set with at least `3` vertices has extended
diameter `2`. -/
theorem starGraph_ediam_eq_two {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) (r : V) :
    (starGraph r).ediam = 2 := by
  classical
  have hupper : (starGraph r).ediam ≤ 2 := by
    rw [ediam_le_two_iff_forall_commonNeighbors_nonempty]
    intro u v huv hnadj
    have hur : u ≠ r := fun h ↦ hnadj (by subst h; exact starGraph_center_adj huv)
    have hvr : v ≠ r := fun h ↦ hnadj (by subst h; exact starGraph_center_adj' huv.symm)
    exact ⟨r, starGraph_center_adj' hur.symm, starGraph_center_adj' hvr.symm⟩
  have hcard : 2 ≤ #(Finset.univ.erase r) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ.erase r))
  have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
  have hyr : y ≠ r := (Finset.mem_erase.mp hy).1
  have hnadj : ¬ (starGraph r).Adj x y := by simp [starGraph_adj, hxr, hyr]
  have hlt1 : (1 : ℕ∞) < (starGraph r).edist x y := by
    rw [← not_le, edist_le_one_iff_adj_or_eq]
    exact not_or.mpr ⟨hnadj, hxy⟩
  have hlower : (2 : ℕ∞) ≤ (starGraph r).ediam :=
    (Order.add_one_le_of_lt hlt1).trans edist_le_ediam
  exact le_antisymm hupper hlower

end Witnesses

end SimpleGraph
