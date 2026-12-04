module

public import PaperLib.Probability.Malliavin.Rademacher.SecondOrderPoincare
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphEvenMoments
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphSteinBounds
import Mathlib.Data.Sym.Card

/-!
# Subgraph Count Moments and Rademacher Stein Bounds in Binomial Random Graphs

Real-valued and standardized non-induced subgraph count statistics
`PaperLib.SimpleGraph.copyCountReal` and `PaperLib.SimpleGraph.copyCountNormalized` on Mathlib's
binomial random graph `G(V, p)`, Ruciński's minimum subgraph expectation scaling parameter
`PaperLib.SimpleGraph.subgraphScalingPsi`, the canonical Rademacher edge-sequence encoding
`PaperLib.SimpleGraph.graphOfRademacher` pushing `rademacherSeqLaw` forward to `G(V, p)`, direct
Rademacher Malliavin–Stein `O(((1 - p) Ψ)^{-1/2})` `L²` bounds, Ruciński's uniform even-moment
bound, and uniform and non-uniform Berry–Esseen bounds, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.copyCountReal`, `PaperLib.SimpleGraph.copyCountNormalized`: real-valued and
  standardized non-induced subgraph counts on `G(V, p)`.
* `PaperLib.SimpleGraph.subgraphScalingPsi`: Ruciński's scaling functional
  `Ψ = min_{H ⊆ G₀, e_H ≥ 1} n^{v_H} p^{e_H}`.
* `PaperLib.SimpleGraph.graphOfRademacher`: edge-coordinate Rademacher encoding
  `(ℕ → ℝ) → SimpleGraph V`.

## Main results

* `PaperLib.SimpleGraph.variance_copyCountReal_pos`,
  `PaperLib.SimpleGraph.integral_copyCountNormalized_eq_zero`,
  `PaperLib.SimpleGraph.variance_copyCountNormalized_eq_one`,
  `PaperLib.SimpleGraph.subgraphScalingPsi_pos`,
  `PaperLib.SimpleGraph.subgraphScalingPsi_le_sq_mul`,
  `PaperLib.SimpleGraph.subgraphScalingPsi_top_fin_two`,
  `PaperLib.SimpleGraph.hasLaw_graphOfRademacher`,
  `PaperLib.SimpleGraph.inRademacherSobolev_copyCountNormalized_comp`,
  `PaperLib.SimpleGraph.inRademacherDivDomain_copyCountNormalized_comp`,
  `PaperLib.SimpleGraph.rademacherSecondOrderENN_copyCountNormalized_ne_top`: foundational
  properties, Sobolev/divergence membership, and finiteness of `B₁..B₅`.
* `PaperLib.SimpleGraph.exists_rademacherStein_copyCountNormalized_le` and
  `PaperLib.SimpleGraph.exists_kolmogorov_copyCountNormalized_le`: direct `O(((1 - p) Ψ)^{-1/2})`
  `L²` bounds on `1 - W_p(F)` and `δ(u_F)` and the uniform Kolmogorov Berry–Esseen bound under
  standard Lean axioms.
* `PaperLib.SimpleGraph.exists_integral_copyCountNormalized_pow_even_le` (Ruciński 1988, Theorem 2)
  and `PaperLib.SimpleGraph.exists_nonuniform_copyCountNormalized_le`: Ruciński's even-moment bound
  and its non-uniform Berry–Esseen corollary, proved under standard Lean axioms.
* `PaperLib.SimpleGraph.copyCountNormalized_top_fin_two_moments`,
  `PaperLib.SimpleGraph.not_exists_fourth_moment_copyCountNormalized_le_without_psi`,
  `PaperLib.SimpleGraph.copyCountReal_eq_zero_of_card_lt`: `K_2` base-case and sharpness theorems
  under standard Lean axioms.

## References

* A. Ruciński (1988), "When are small subgraphs of a random graph normally distributed?",
  *Probab. Theory Related Fields* 78, 1–10, doi:10.1007/BF00718031.
* N. Privault and G. Serafin (2020), "Normal approximation for sums of discrete U-statistics —
  application to Kolmogorov bounds in random subgraph counting", *Bernoulli* 26(1), 587–615,
  doi:10.3150/19-BEJ1139.
* A. Röllin (2022), "Kolmogorov bounds for the normal approximation of the number of triangles in
  the Erdős–Rényi random graph", *Probab. Theory Related Fields* 184, 561–593,
  doi:10.1007/s00440-022-01134-1.
* M. Butzek and P. Eichelsbacher (2024), "Non-uniform Berry–Esseen bounds for Gaussian, Poisson
  and Rademacher processes", *Electron. J. Probab.* (2026).
-/

universe u v

public section

noncomputable section

open Filter Finset Function MeasureTheory Measure ProbabilityTheory Set SimpleGraph unitInterval
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.SimpleGraph

/-! ### 1. Finite-Graph Measurability, Subgraph Counts, and Variance Positivity -/

section SubgraphCounts

private lemma measurableSet_singleton_simpleGraph {V : Type*} [Finite V] (G₀ : SimpleGraph V) :
    MeasurableSet ({G₀} : Set (SimpleGraph V)) := by
  classical
  cases nonempty_fintype V
  have heq : ({G₀} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V,
        if G₀.Adj u v then {G : SimpleGraph V | G.Adj u v}
        else {G : SimpleGraph V | ¬ G.Adj u v} := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
    refine forall₂_congr fun u v ↦ ?_
    by_cases h : G₀.Adj u v <;> simp [h]
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  have hm_adj : Measurable (fun G : SimpleGraph V ↦ G.Adj u v) :=
    measurable_iff_adj.mp measurable_id u v
  have hadj : MeasurableSet {G : SimpleGraph V | G.Adj u v} :=
    hm_adj (t := {p : Prop | p}) trivial
  split_ifs <;> [exact hadj; exact hadj.compl]

private lemma measurableSet_all_simpleGraph {V : Type*} [Finite V]
    (s : Set (SimpleGraph V)) : MeasurableSet s := by
  classical
  cases nonempty_fintype V
  have heq : s = ⋃ G ∈ (Finset.univ : Finset (SimpleGraph V)).filter (· ∈ s), ({G} : Set _) := by
    ext G; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun G _ ↦ measurableSet_singleton_simpleGraph G

private lemma measurable_of_fintype_simpleGraph {V α : Type*} [Finite V] [MeasurableSpace α]
    (f : SimpleGraph V → α) : Measurable f :=
  fun _ _ ↦ measurableSet_all_simpleGraph _

private lemma memLp_of_fintype_simpleGraph {V : Type*} [Finite V] (f : SimpleGraph V → ℝ)
    (q : ℝ≥0∞) (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] : MemLp f q μ := by
  classical
  cases nonempty_fintype V
  let B : ℝ := ∑ G : SimpleGraph V, |f G|
  refine MemLp.of_bound (measurable_of_fintype_simpleGraph f).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun G ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun H : SimpleGraph V ↦ |f H|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ G)

private lemma integral_fintype_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (f : SimpleGraph V → ℝ) (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] :
    ∫ G, f G ∂μ = ∑ G ∈ (Finset.univ : Finset (SimpleGraph V)), μ.real {G} * f G := by
  have hfn : f = fun G : SimpleGraph V ↦ ∑ G₀ ∈ (Finset.univ : Finset (SimpleGraph V)),
      ({G₀} : Set (SimpleGraph V)).indicator (fun _ ↦ f G₀) G := by
    ext G
    rw [Finset.sum_eq_single G]
    · simp
    · intro G₀ _ hne; exact Set.indicator_of_notMem hne.symm _
    · intro h; exact absurd (Finset.mem_univ G) h
  conv_lhs => rw [hfn]
  rw [integral_finsetSum _ fun G₀ _ ↦
    (integrable_const (f G₀)).indicator (measurableSet_singleton_simpleGraph G₀)]
  refine Finset.sum_congr rfl fun G₀ _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_singleton_simpleGraph G₀), smul_eq_mul]

/-- Real-valued non-induced subgraph count `G ↦ (G.copyCount G₀ : ℝ)`. -/
def copyCountReal {V W : Type*} [Fintype V] (G₀ : SimpleGraph W) (G : SimpleGraph V) : ℝ :=
  (G.copyCount G₀ : ℝ)

/-- Definitional expansion of `SimpleGraph.copyCountReal`. -/
theorem copyCountReal_def {V W : Type*} [Fintype V] (G₀ : SimpleGraph W) :
    copyCountReal (V := V) G₀ = fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ) := by rfl

/-- Pointwise evaluation of `SimpleGraph.copyCountReal`. -/
@[simp, grind =]
theorem copyCountReal_apply {V W : Type*} [Fintype V] (G₀ : SimpleGraph W) (G : SimpleGraph V) :
    copyCountReal G₀ G = (G.copyCount G₀ : ℝ) := by rfl

/-- `copyCountReal G₀ G` is nonnegative. -/
theorem copyCountReal_nonneg {V W : Type*} [Fintype V] (G₀ : SimpleGraph W) (G : SimpleGraph V) :
    0 ≤ copyCountReal G₀ G := Nat.cast_nonneg _

/-- When `Fintype.card V < Fintype.card W`, `copyCountReal G₀ G = 0` for every graph `G` on `V`. -/
theorem copyCountReal_eq_zero_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    (hlt : Fintype.card V < Fintype.card W) (G₀ : SimpleGraph W) (G : SimpleGraph V) :
    copyCountReal G₀ G = 0 := by
  rw [copyCountReal_apply, Nat.cast_eq_zero, copyCount_eq_zero, Free,
    isContained_iff_exists_le_comap, not_exists]
  rintro f -
  exact absurd (Fintype.card_le_of_embedding f) (not_le.mpr hlt)

/-- Strict positivity of `Var[copyCountReal G₀; G(V, p)]` when `G₀ ≠ ⊥`,
`Fintype.card W ≤ Fintype.card V`, and `0 < (p : ℝ) < 1`. -/
theorem variance_copyCountReal_pos {V : Type*} [Fintype V] {W : Type*} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (hcard : Fintype.card W ≤ Fintype.card V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < Var[copyCountReal G₀; G(V, p)] := by
  classical
  let μ : Measure (SimpleGraph V) := G(V, p)
  have hmem : MemLp (copyCountReal (V := V) G₀) 2 μ := memLp_of_fintype_simpleGraph _ 2 μ
  have hc_bot : copyCountReal G₀ (⊥ : SimpleGraph V) = 0 := by
    rw [copyCountReal_apply, Nat.cast_eq_zero, copyCount_eq_zero]
    exact free_bot hG₀
  have hc_top : 1 ≤ copyCountReal G₀ (⊤ : SimpleGraph V) := by
    rw [copyCountReal_apply]
    suffices 0 < (⊤ : SimpleGraph V).copyCount G₀ by exact_mod_cast this
    rw [copyCount_pos, isContained_iff_exists_le_comap]
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨f, fun _ _ h ↦ f.injective.ne (G₀.ne_of_adj h)⟩
  have hprob_pos : ∀ G : SimpleGraph V, 0 < μ.real {G} := fun G ↦ by
    rw [measureReal_def, binomialRandom_singleton]
    have hp_nn : (0 : ℝ≥0) < toNNReal p := by exact_mod_cast hp0
    have hq_nn : (0 : ℝ≥0) < toNNReal (σ p) := by
      change (0 : ℝ) < (σ p : ℝ)
      simpa using sub_pos.mpr hp1
    refine ENNReal.toReal_pos
      (mul_ne_zero (pow_ne_zero _ (ENNReal.coe_pos.mpr hp_nn).ne')
        (pow_ne_zero _ (ENNReal.coe_pos.mpr hq_nn).ne')) ?_
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  by_contra hnot
  have hvar0 : Var[copyCountReal G₀; μ] = 0 := le_antisymm (not_lt.mp hnot) (variance_nonneg _ μ)
  rw [variance_eq_integral hmem.aemeasurable,
    integral_fintype_simpleGraph _ μ] at hvar0
  let m : ℝ := ∫ x, copyCountReal G₀ x ∂μ
  have hterm0 : ∀ G : SimpleGraph V, μ.real {G} * (copyCountReal G₀ G - m) ^ 2 = 0 := fun G ↦
    le_antisymm
      ((Finset.single_le_sum
        (f := fun H : SimpleGraph V ↦ μ.real {H} * (copyCountReal G₀ H - m) ^ 2)
        (fun H _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (Finset.mem_univ G)).trans_eq hvar0)
      (mul_nonneg measureReal_nonneg (sq_nonneg _))
  have hb := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 ⊥)).resolve_left (hprob_pos ⊥).ne')
  have ht := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 ⊤)).resolve_left (hprob_pos ⊤).ne')
  linarith [hc_bot, hc_top, hb, ht]

/-- Standardized non-induced subgraph count `(W - E[W]) / √Var[W]` on `G(V, p)`. -/
def copyCountNormalized (V : Type*) [Fintype V] {W : Type*} (p : unitInterval)
    (G₀ : SimpleGraph W) (G : SimpleGraph V) : ℝ :=
  (copyCountReal G₀ G - ∫ G', copyCountReal G₀ G' ∂G(V, p)) /
    Real.sqrt (Var[copyCountReal G₀; G(V, p)])

/-- Definitional expansion of `SimpleGraph.copyCountNormalized`. -/
theorem copyCountNormalized_def (V : Type*) [Fintype V] {W : Type*} (p : unitInterval)
    (G₀ : SimpleGraph W) :
    copyCountNormalized V p G₀ = fun G : SimpleGraph V ↦
      (copyCountReal G₀ G - ∫ G', copyCountReal G₀ G' ∂G(V, p)) /
        Real.sqrt (Var[copyCountReal G₀; G(V, p)]) := by rfl

/-- Pointwise evaluation of `SimpleGraph.copyCountNormalized`. -/
@[simp, grind =]
theorem copyCountNormalized_apply (V : Type*) [Fintype V] {W : Type*} (p : unitInterval)
    (G₀ : SimpleGraph W) (G : SimpleGraph V) :
    copyCountNormalized V p G₀ G =
      (copyCountReal G₀ G - ∫ G', copyCountReal G₀ G' ∂G(V, p)) /
        Real.sqrt (Var[copyCountReal G₀; G(V, p)]) := by rfl

/-- Zero expectation of `copyCountNormalized V p G₀` under `G(V, p)` (holding unconditionally
via Lean's `x / 0 = 0` convention when `Var[copyCountReal G₀; G(V, p)] = 0`). -/
theorem integral_copyCountNormalized_eq_zero (V : Type*) [Fintype V] {W : Type*}
    (p : unitInterval) (G₀ : SimpleGraph W) :
    ∫ G, copyCountNormalized V p G₀ G ∂G(V, p) = 0 := by
  have hint : Integrable (copyCountReal (V := V) G₀) G(V, p) :=
    (memLp_of_fintype_simpleGraph _ 1 G(V, p)).integrable le_rfl
  simp only [copyCountNormalized_apply, div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self, zero_mul]

/-- Unit variance of `copyCountNormalized V p G₀` whenever `0 < Var[copyCountReal G₀; G(V, p)]`. -/
theorem variance_copyCountNormalized_eq_one {V : Type*} [Fintype V] {W : Type*}
    {p : unitInterval} {G₀ : SimpleGraph W} (hpos : 0 < Var[copyCountReal G₀; G(V, p)]) :
    Var[copyCountNormalized V p G₀; G(V, p)] = 1 := by
  have hmem : MemLp (copyCountReal (V := V) G₀) 2 G(V, p) :=
    memLp_of_fintype_simpleGraph _ 2 G(V, p)
  have hfn : copyCountNormalized V p G₀ =
      fun G ↦ (Real.sqrt (Var[copyCountReal G₀; G(V, p)]))⁻¹ *
        (copyCountReal G₀ G - ∫ G', copyCountReal G₀ G' ∂G(V, p)) := by
    ext G; simp [copyCountNormalized_apply, div_eq_inv_mul]
  rw [hfn, variance_const_mul, variance_sub_const hmem.aestronglyMeasurable, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

end SubgraphCounts

/-! ### 2. Ruciński's Subgraph Scaling Parameter `Ψ` -/

section ScalingPsi

/-- Ruciński's minimum subgraph expectation scaling parameter
`Ψ(n, p, G₀) = min_{H ⊆ G₀, e_H ≥ 1} n^{v_H} p^{e_H}` for finite pattern graphs `G₀`
(taking value `0` when `G₀ = ⊥`; for infinite `W`, `Set.ncard` assigns `0` to infinite sets). -/
def subgraphScalingPsi {W : Type*} (n : ℕ) (p : ℝ) (G₀ : SimpleGraph W) : ℝ :=
  sInf ((fun H : G₀.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
    {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})

/-- Definitional expansion of `SimpleGraph.subgraphScalingPsi`. -/
theorem subgraphScalingPsi_def {W : Type*} (n : ℕ) (p : ℝ) (G₀ : SimpleGraph W) :
    subgraphScalingPsi n p G₀ =
      sInf ((fun H : G₀.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
        {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}) := by rfl

private lemma top_subgraph_edgeSet_ncard {W : Type*} (G₀ : SimpleGraph W) :
    (⊤ : G₀.Subgraph).edgeSet.ncard = G₀.edgeSet.ncard := by
  simp

private lemma set_subgraph_nonempty_iff {W : Type*} [Finite W] {G₀ : SimpleGraph W} :
    {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}.Nonempty ↔ G₀ ≠ ⊥ := by
  refine ⟨fun ⟨H, hH⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · subst hbot
    have h0 : H.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ H.adj_sub h
    have hle : 1 ≤ H.edgeSet.ncard := hH
    rw [h0, Set.ncard_empty] at hle
    omega
  · obtain ⟨u, v, hadj⟩ : ∃ u v, G₀.Adj u v := by
      by_contra hall
      push Not at hall
      exact hne (by ext a b; simp [hall a b])
    refine ⟨⊤, ?_⟩
    change 1 ≤ (⊤ : G₀.Subgraph).edgeSet.ncard
    rw [top_subgraph_edgeSet_ncard]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), by simpa using hadj⟩

/-- For the edgeless graph `⊥`, `subgraphScalingPsi n p ⊥ = 0`. -/
@[simp]
theorem subgraphScalingPsi_bot {W : Type*} (n : ℕ) (p : ℝ) :
    subgraphScalingPsi n p (⊥ : SimpleGraph W) = 0 := by
  have hempty : {H : (⊥ : SimpleGraph W).Subgraph | 1 ≤ H.edgeSet.ncard} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h0 : H.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ H.adj_sub h
    rw [h0, Set.ncard_empty]
    omega
  rw [subgraphScalingPsi_def, hempty, Set.image_empty, Real.sInf_empty]

/-- Upper bound by any subgraph `H : G₀.Subgraph` with at least one edge. -/
theorem subgraphScalingPsi_le_of_subgraph {W : Type*} [Finite W] (n : ℕ) (p : ℝ)
    {G₀ : SimpleGraph W} (H : G₀.Subgraph) (hH : 1 ≤ H.edgeSet.ncard) :
    subgraphScalingPsi n p G₀ ≤ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard := by
  rw [subgraphScalingPsi_def]
  exact csInf_le (Set.toFinite _).bddBelow ⟨H, hH, rfl⟩

/-- Strict positivity of `subgraphScalingPsi n p G₀` when `G₀ ≠ ⊥`, `1 ≤ n`, and `0 < p`. -/
theorem subgraphScalingPsi_pos {W : Type*} [Finite W] {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    0 < subgraphScalingPsi n p G₀ := by
  obtain ⟨H₀, hH₀⟩ := set_subgraph_nonempty_iff.mpr hG₀
  let T : Set ℝ := (fun H : G₀.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
    {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}
  have hT : T.Finite := Set.toFinite T
  have hne : T.Nonempty := ⟨_, ⟨H₀, hH₀, rfl⟩⟩
  rw [subgraphScalingPsi_def, hT.lt_csInf_iff hne]
  rintro _ ⟨H, _, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact mul_pos (pow_pos hn_pos _) (pow_pos hp _)

/-- Universal single-edge upper bound `subgraphScalingPsi n p G₀ ≤ n^2 * p` when `G₀ ≠ ⊥`. -/
theorem subgraphScalingPsi_le_sq_mul {W : Type*} [Finite W] (n : ℕ) (p : ℝ)
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    subgraphScalingPsi n p G₀ ≤ (n : ℝ) ^ 2 * p := by
  obtain ⟨u, v, hadj⟩ : ∃ u v, G₀.Adj u v := by
    by_contra hall
    push Not at hall
    exact hG₀ (by ext a b; simp [hall a b])
  have huv : u ≠ v := G₀.ne_of_adj hadj
  let H : G₀.Subgraph :=
    { verts := {u, v}
      Adj := fun x y ↦ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      adj_sub := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hadj
        · exact hadj.symm
      edge_vert := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp }
  have hv_card : H.verts.ncard = 2 := Set.ncard_pair huv
  have he_eq : H.edgeSet = {s(u, v)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp [H]
  have he_card : H.edgeSet.ncard = 1 := by rw [he_eq, Set.ncard_singleton]
  have hle := subgraphScalingPsi_le_of_subgraph n p H (by omega)
  rwa [hv_card, he_card, pow_one] at hle

/-- Exact evaluation on `K_2 = (⊤ : SimpleGraph (Fin 2))`:
`subgraphScalingPsi n p (⊤ : SimpleGraph (Fin 2)) = n^2 * p`. -/
theorem subgraphScalingPsi_top_fin_two (n : ℕ) (p : ℝ) :
    subgraphScalingPsi n p (⊤ : SimpleGraph (Fin 2)) = (n : ℝ) ^ 2 * p := by
  have hne_bot : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj := SimpleGraph.ext_iff.mp h
    have h01 := congrFun (congrFun hadj 0) 1
    simp at h01
  refine le_antisymm (subgraphScalingPsi_le_sq_mul n p hne_bot) ?_
  obtain ⟨H₀, hH₀⟩ := set_subgraph_nonempty_iff.mpr hne_bot
  rw [subgraphScalingPsi_def]
  refine le_csInf ⟨_, ⟨H₀, hH₀, rfl⟩⟩ ?_
  rintro _ ⟨H, h1, rfl⟩
  have h1' : 1 ≤ H.edgeSet.ncard := h1
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < H.edgeSet.ncard)
  have he_eq : e = s((0 : Fin 2), 1) := by
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := H.adj_sub he
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  have hadj01 : H.Adj 0 1 := by
    rw [he_eq] at he
    exact he
  have hverts : H.verts = Set.univ := by
    ext x
    fin_cases x
    · simp [H.edge_vert hadj01]
    · simp [H.edge_vert hadj01.symm]
  have hedge : H.edgeSet = {s((0 : Fin 2), 1)} := by
    ext f
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ he_eq ▸ he⟩
    induction f using Sym2.ind with | _ a b =>
    have hab : a ≠ b := H.adj_sub hf
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  have hv_card : H.verts.ncard = 2 := by
    rw [hverts, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have he_card : H.edgeSet.ncard = 1 := by rw [hedge, Set.ncard_singleton]
  dsimp only
  rw [hv_card, he_card, pow_one]

end ScalingPsi

/-! ### 3. Canonical Rademacher Encoding of `G(V, p)` -/

section RademacherEncoding

/-- Canonical edge-coordinate Rademacher encoding `(ℕ → ℝ) → SimpleGraph V` placing an edge `e`
(`¬ e.IsDiag`) whenever `x (φ e) = 1`. -/
def graphOfRademacher {V : Type*} (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (x : ℕ → ℝ) :
    SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, x (φ ⟨e, h⟩) = 1}

/-- Adjacency characterization of `SimpleGraph.graphOfRademacher`. -/
@[simp]
theorem graphOfRademacher_adj {V : Type*} (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (x : ℕ → ℝ)
    (u v : V) :
    (graphOfRademacher φ x).Adj u v ↔
      ∃ h : u ≠ v, x (φ ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩) = 1 := by
  simp only [graphOfRademacher, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
  exact ⟨fun ⟨⟨h, hx⟩, _⟩ ↦ ⟨h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨⟨h, hx⟩, h⟩⟩

/-- Measurability of `SimpleGraph.graphOfRademacher`. -/
theorem measurable_graphOfRademacher {V : Type*} (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) :
    Measurable (graphOfRademacher φ) := by
  rw [measurable_iff_adj]
  intro u v
  by_cases huv : u = v
  · subst huv
    simp only [graphOfRademacher_adj, ne_eq, not_true_eq_false, IsEmpty.exists_iff]
    exact measurable_const
  · have hfn : (fun x : ℕ → ℝ ↦ (graphOfRademacher φ x).Adj u v) =
        fun x ↦ x (φ ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩) = 1 := by
      ext x; simp [huv]
    rw [hfn]
    exact (measurableSet_singleton (1 : ℝ)).mem.comp (measurable_pi_apply _)

/-- Under `rademacherSeqLaw (fun _ ↦ (p : ℝ))`, `graphOfRademacher φ` has exact law `G(V, p)`.
-/
theorem hasLaw_graphOfRademacher {V : Type*} [Finite V]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) :
    HasLaw (graphOfRademacher φ) G(V, p) (rademacherSeqLaw (fun _ ↦ (p : ℝ))) := by
  classical
  cases nonempty_fintype V
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let μ : Measure (ℕ → ℝ) := rademacherSeqLaw p_seq
  have hpIcc : ∀ i, p_seq i ∈ Set.Icc 0 1 := fun _ ↦ ⟨p.2.1, p.2.2⟩
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  refine ⟨(measurable_graphOfRademacher φ).aemeasurable, ?_⟩
  let U : Finset {e : Sym2 V // ¬ e.IsDiag} := Finset.univ
  let S : Finset ℕ := U.map φ
  have hsingle : ∀ G₀ : SimpleGraph V,
      (μ.map (graphOfRademacher φ)) {G₀} = G(V, p) {G₀} := fun G₀ ↦ by
    rw [Measure.map_apply (measurable_graphOfRademacher φ) (measurableSet_singleton_simpleGraph G₀)]
    let t : ℕ → Set ℝ := fun k ↦
      if h : ∃ e : {e : Sym2 V // ¬ e.IsDiag}, φ e = k then
        if h.choose.1 ∈ G₀.edgeSet then {1} else {-1}
      else Set.univ
    have hae_valid : ∀ᵐ x ∂μ, ∀ e : {e : Sym2 V // ¬ e.IsDiag},
        x (φ e) = 1 ∨ x (φ e) = -1 :=
      ae_all_iff.mpr fun e ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc (φ e)
    have hae_eq : (graphOfRademacher φ ⁻¹' {G₀} : Set (ℕ → ℝ)) =ᵐ[μ] Set.pi (S : Set ℕ) t := by
      filter_upwards [hae_valid] with x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, S,
        Finset.mem_map, U, Finset.mem_univ, true_and]
      simp_rw [SimpleGraph.ext_iff, funext_iff]
      refine ⟨fun hG i hi ↦ ?_, fun hpi u v ↦ ?_⟩
      · obtain ⟨e, rfl⟩ := hi
        have hex : ∃ e' : {e : Sym2 V // ¬ e.IsDiag}, φ e' = φ e := ⟨e, rfl⟩
        have hch : hex.choose = e := φ.injective hex.choose_spec
        have ht_eq : t (φ e) = if e.1 ∈ G₀.edgeSet then {1} else {-1} := by
          dsimp only [t]; simp only [hex, ↓reduceDIte, hch]
        rw [ht_eq]
        rcases e with ⟨e_val, he_diag⟩
        induction e_val using Sym2.ind with | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he_diag
        have hadj := eq_iff_iff.mp (hG a b)
        rw [graphOfRademacher_adj] at hadj
        by_cases hmem : s(a, b) ∈ G₀.edgeSet
        · have hGadj : G₀.Adj a b := hmem
          obtain ⟨_, hx1⟩ := hadj.mpr hGadj
          simp [hmem, hx1]
        · have hnGadj : ¬ G₀.Adj a b := hmem
          have hne1 : x (φ ⟨s(a, b), he_diag⟩) ≠ 1 := fun h1 ↦ hnGadj (hadj.mp ⟨hab, h1⟩)
          have hxm1 := (hx ⟨s(a, b), he_diag⟩).resolve_left hne1
          simp [hmem, hxm1]
      · rw [eq_iff_iff, graphOfRademacher_adj]
        by_cases huv : u = v
        · subst huv; simp
        · let e : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩
          have hmem_t := hpi (φ e) ⟨e, rfl⟩
          have hex : ∃ e' : {e : Sym2 V // ¬ e.IsDiag}, φ e' = φ e := ⟨e, rfl⟩
          have hch : hex.choose = e := φ.injective hex.choose_spec
          have ht_eq : t (φ e) = if e.1 ∈ G₀.edgeSet then {1} else {-1} := by
            dsimp only [t]; simp only [hex, ↓reduceDIte, hch]
          rw [ht_eq] at hmem_t
          by_cases hGadj : G₀.Adj u v
          · have he_in : e.1 ∈ G₀.edgeSet := hGadj
            simp only [he_in, ↓reduceIte, Set.mem_singleton_iff] at hmem_t
            exact ⟨fun _ ↦ hGadj, fun _ ↦ ⟨huv, hmem_t⟩⟩
          · have he_nin : e.1 ∉ G₀.edgeSet := hGadj
            simp only [he_nin, ↓reduceIte, Set.mem_singleton_iff] at hmem_t
            exact ⟨fun ⟨_, hx1⟩ ↦ by linarith, fun h ↦ absurd h hGadj⟩
    have ht_meas : ∀ i ∈ S, MeasurableSet (t i) := fun i _ ↦ by
      dsimp only [t]
      split_ifs <;> simp
    have hpi_eq : Measure.infinitePi (fun k ↦ rademacherCoordMeasure (p_seq k)) (Set.pi S t) =
        ∏ i ∈ S, rademacherCoordMeasure (p_seq i) (t i) :=
      Measure.infinitePi_pi
        (hμ := fun i ↦ isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc (hpIcc i))
        _ ht_meas
    rw [measure_congr hae_eq]
    dsimp only [μ]
    rw [rademacherSeqLaw_def, hpi_eq, Finset.prod_map, binomialRandom_singleton]
    have hfactor : ∀ e ∈ U, rademacherCoordMeasure (p : ℝ) (t (φ e)) =
        if e.1 ∈ G₀.edgeSet then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞) := fun e _ ↦ by
      have hp_eq : ENNReal.ofReal (p : ℝ) = (toNNReal p : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
      have hq_eq : ENNReal.ofReal (1 - (p : ℝ)) = (toNNReal (σ p) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl
      have hex : ∃ e' : {e : Sym2 V // ¬ e.IsDiag}, φ e' = φ e := ⟨e, rfl⟩
      have hch : hex.choose = e := φ.injective hex.choose_spec
      have ht_eq : t (φ e) = if e.1 ∈ G₀.edgeSet then {1} else {-1} := by
        dsimp only [t]; simp only [hex, ↓reduceDIte, hch]
      rw [ht_eq]
      split_ifs with hmem
      · rw [rademacherCoordMeasure_apply _ (measurableSet_singleton 1),
          Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)),
          Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ)),
          Pi.one_apply, mul_one, mul_zero, add_zero, hp_eq]
      · rw [rademacherCoordMeasure_apply _ (measurableSet_singleton (-1)),
          Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({(-1 : ℝ)} : Set ℝ)),
          Set.indicator_of_mem (Set.mem_singleton (-1 : ℝ)),
          Pi.one_apply, mul_zero, mul_one, zero_add, hq_eq]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    let A := U.filter (fun e ↦ e.1 ∈ G₀.edgeSet)
    let B := U.filter (fun e ↦ e.1 ∉ G₀.edgeSet)
    have hA_card : #A = G₀.edgeSet.ncard := by
      have hbij : Set.BijOn (Subtype.val : {e : Sym2 V // ¬ e.IsDiag} → Sym2 V)
          (A : Set {e : Sym2 V // ¬ e.IsDiag}) G₀.edgeSet :=
        ⟨fun e he ↦ (Finset.mem_filter.mp he).2,
          fun _ _ _ _ h ↦ Subtype.ext h,
          fun e he ↦ ⟨⟨e, G₀.not_isDiag_of_mem_edgeSet he⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩⟩
      rw [← Set.ncard_coe_finset A, hbij.ncard_eq]
    have hU_card : #U = (Nat.card V).choose 2 := by
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
      exact Sym2.card_subtype_not_diag
    have hB_card : #B = (Nat.card V).choose 2 - G₀.edgeSet.ncard := by
      have hsum : #A + #B = #U :=
        Finset.card_filter_add_card_filter_not (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦
          e.1 ∈ G₀.edgeSet)
      omega
    rw [hA_card, hB_card]
  ext s _
  have hs : s = ⋃ G₀ ∈ (Finset.univ : Finset (SimpleGraph V)).filter (· ∈ s), ({G₀} : Set _) := by
    ext G; simp
  rw [hs, measure_biUnion_finset (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G₀ _ ↦ measurableSet_singleton_simpleGraph G₀),
    measure_biUnion_finset (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G₀ _ ↦ measurableSet_singleton_simpleGraph G₀)]
  exact Finset.sum_congr rfl fun G₀ _ ↦ hsingle G₀

private lemma graphOfRademacher_dependsOn {V : Type*} [Fintype V] [DecidableEq V]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {x y : ℕ → ℝ}
    (hxy : ∀ k ∈ (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ, x k = y k) :
    graphOfRademacher φ x = graphOfRademacher φ y := by
  ext u v
  simp only [graphOfRademacher_adj]
  refine exists_congr fun huv ↦ ?_
  let e : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩
  rw [hxy (φ e) (Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩)]

/-- `copyCountNormalized V p G₀ ∘ graphOfRademacher φ` belongs to `InRademacherSobolev`. -/
theorem inRademacherSobolev_copyCountNormalized_comp {V : Type*} [Fintype V] {W : Type*}
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W) :
    InRademacherSobolev (fun _ ↦ (p : ℝ))
      (fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)) := by
  classical
  let S : Finset ℕ := (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ
  let B : ℝ := ∑ G : SimpleGraph V, |copyCountNormalized V p G₀ G|
  refine inRademacherSobolev_of_dependsOn_finset_of_bdd (fun _ ↦ ⟨p.2.1, p.2.2⟩) (S := S)
    ((measurable_of_fintype_simpleGraph (copyCountNormalized V p G₀)).comp
      (measurable_graphOfRademacher φ)) (B := B)
    (fun x ↦ Finset.single_le_sum (f := fun H : SimpleGraph V ↦ |copyCountNormalized V p G₀ H|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
    fun x y hxy ↦ congrArg (copyCountNormalized V p G₀) (graphOfRademacher_dependsOn φ hxy)

private lemma measurable_rademacherGrad {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ} (hF : Measurable F)
    (k : ℕ) : Measurable (rademacherGrad p k F) := by
  have hup (c : ℝ) : Measurable (fun x : ℕ → ℝ ↦ Function.update x k c) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases h : i = k
      · subst h; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne h]; exact measurable_pi_apply i
  have hfn : rademacherGrad p k F = fun x ↦
      Real.sqrt (p k * (1 - p k)) * (F (Function.update x k 1) - F (Function.update x k (-1))) := by
    ext x
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  rw [hfn]
  exact measurable_const.mul ((hF.comp (hup 1)).sub (hF.comp (hup (-1))))

/-- When `0 < (p : ℝ) < 1`, the Rademacher Stein process associated to
`copyCountNormalized V p G₀ ∘ graphOfRademacher φ` belongs to `InRademacherDivDomain`. -/
theorem inRademacherDivDomain_copyCountNormalized_comp {V : Type*} [Fintype V] {W : Type*}
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) :
    let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
    let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
    InRademacherDivDomain p_seq fun k x ↦
      (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
        |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x| := by
  classical
  dsimp only
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
  have hp : ∀ i, p_seq i ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let S : Finset ℕ := (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ
  have hF_sob := inRademacherSobolev_copyCountNormalized_comp φ p G₀
  have hL_sob := inRademacherSobolev_rademacherPseudoInvOU hp
    ((inRademacherSobolev_iff p_seq F).mp hF_sob).1
  have hL_m := ((inRademacherSobolev_iff p_seq _).mp hL_sob).1
  let B : ℝ := ∑ G : SimpleGraph V, |copyCountNormalized V p G₀ G|
  have hF_bdd : ∀ x, |F x| ≤ B := fun x ↦
    Finset.single_le_sum (f := fun H : SimpleGraph V ↦ |copyCountNormalized V p G₀ H|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  refine inRademacherDivDomain_of_support_subset_finset hp (S := S) (fun k hk ↦ ?_)
    (fun k _ ↦ ?_)
  · ext x
    have heq : F (Function.update x k 1) = F (Function.update x k (-1)) :=
      congrArg (copyCountNormalized V p G₀) (graphOfRademacher_dependsOn φ fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        rw [Function.update_of_ne hjk, Function.update_of_ne hjk])
    change (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
      |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x| = 0
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, heq,
      sub_self, mul_zero, mul_zero, zero_mul]
  · have hgradL_norm : MemLp (fun x ↦ ‖rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x‖) 2
        (rademacherSeqLaw p_seq) := (memLp_rademacherGrad hp k hL_m).norm
    have hgradL : MemLp (fun x ↦ |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x|) 2
        (rademacherSeqLaw p_seq) := by
      simpa only [Real.norm_eq_abs] using hgradL_norm
    let Ck : ℝ := |(Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹| *
      (|Real.sqrt (p_seq k * (1 - p_seq k))| * (2 * B))
    have hF_meas : Measurable F :=
      (measurable_of_fintype_simpleGraph (copyCountNormalized V p G₀)).comp
        (measurable_graphOfRademacher φ)
    have hprod_asm : AEStronglyMeasurable (fun x ↦
        (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
          |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x|)
        (rademacherSeqLaw p_seq) :=
      ((measurable_const.mul (measurable_rademacherGrad hF_meas k)).aestronglyMeasurable).mul
        hgradL.aestronglyMeasurable
    refine MemLp.of_le_mul (c := Ck) hgradL hprod_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 := hF_bdd (Function.update x k 1)
    have h2 := hF_bdd (Function.update x k (-1))
    have hsub : |F (Function.update x k 1) - F (Function.update x k (-1))| ≤ 2 * B :=
      calc |F (Function.update x k 1) - F (Function.update x k (-1))|
          ≤ |F (Function.update x k 1)| + |F (Function.update x k (-1))| := abs_sub _ _
        _ ≤ B + B := add_le_add h1 h2
        _ = 2 * B := by ring
    have hCk : Ck = |(Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹| *
        |Real.sqrt (p_seq k * (1 - p_seq k))| * (2 * B) := by
      dsimp only [Ck]; ring
    change abs ((Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
        abs (rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x)) ≤
      Ck * abs (abs (rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x))
    rw [abs_mul, abs_mul, abs_abs, rademacherGrad_apply, abs_mul, rademacherFlipPos_apply,
      rademacherFlipNeg_apply, ← mul_assoc, hCk]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (abs_nonneg _)

/-- All five second-order Rademacher Poincaré quantities `B₁..B₅` for
`copyCountNormalized V p G₀ ∘ graphOfRademacher φ` are finite (`≠ ⊤`). -/
theorem rademacherSecondOrderENN_copyCountNormalized_ne_top {V : Type*} [Fintype V] {W : Type*}
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) :
    let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
    let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
    rademacherSecondOrderB1ENN p_seq F ≠ ⊤ ∧
      rademacherSecondOrderB2ENN p_seq F ≠ ⊤ ∧
      rademacherSecondOrderB3ENN p_seq F ≠ ⊤ ∧
      rademacherSecondOrderB4ENN p_seq F ≠ ⊤ ∧
      rademacherSecondOrderB5ENN p_seq F ≠ ⊤ := by
  classical
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let μ := rademacherSeqLaw p_seq
  have hp : ∀ i, p_seq i ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
  change rademacherSecondOrderB1ENN p_seq F ≠ ⊤ ∧
    rademacherSecondOrderB2ENN p_seq F ≠ ⊤ ∧
    rademacherSecondOrderB3ENN p_seq F ≠ ⊤ ∧
    rademacherSecondOrderB4ENN p_seq F ≠ ⊤ ∧
    rademacherSecondOrderB5ENN p_seq F ≠ ⊤
  let S : Finset ℕ := (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ
  let B : ℝ := ∑ G : SimpleGraph V, |copyCountNormalized V p G₀ G|
  have hF_bdd : ∀ x, |F x| ≤ B := fun x ↦
    Finset.single_le_sum (f := fun H : SimpleGraph V ↦ |copyCountNormalized V p G₀ H|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  have _hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hgrad_zero {k : ℕ} (hk : k ∉ S) : rademacherGrad p_seq k F = 0 := by
    ext x
    have heq : F (Function.update x k 1) = F (Function.update x k (-1)) :=
      congrArg (copyCountNormalized V p G₀) (graphOfRademacher_dependsOn φ fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        rw [Function.update_of_ne hjk, Function.update_of_ne hjk])
    change rademacherGrad p_seq k F x = 0
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, heq,
      sub_self, mul_zero]
  have hgrad2_zero_right {l k : ℕ} (hk : k ∉ S) : rademacherGrad2 p_seq l k F = 0 := by
    ext x
    change rademacherGrad2 p_seq l k F x = 0
    rw [rademacherGrad2_apply, hgrad_zero hk, rademacherGrad_apply, rademacherFlipPos_apply,
      rademacherFlipNeg_apply]
    simp
  have hgrad2_zero_left {l k : ℕ} (hl : l ∉ S) : rademacherGrad2 p_seq l k F = 0 := by
    ext x
    rw [rademacherGrad2_comm]
    simpa using congrFun (hgrad2_zero_right (l := k) hl) x
  have hgrad_bdd (k : ℕ) (x : ℕ → ℝ) : |rademacherGrad p_seq k F x| ≤ 2 * B := by
    have h1 := hF_bdd (Function.update x k 1)
    have h2 := hF_bdd (Function.update x k (-1))
    have hsc : Real.sqrt (p_seq k * (1 - p_seq k)) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      dsimp only [p_seq]; nlinarith
    rw [rademacherGrad_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      rademacherFlipPos_apply, rademacherFlipNeg_apply]
    calc Real.sqrt (p_seq k * (1 - p_seq k)) *
          |F (Function.update x k 1) - F (Function.update x k (-1))|
        ≤ 1 * (|F (Function.update x k 1)| + |F (Function.update x k (-1))|) :=
          mul_le_mul hsc (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ 2 * B := by linarith
  have hgrad2_bdd (l k : ℕ) (x : ℕ → ℝ) : |rademacherGrad2 p_seq l k F x| ≤ 4 * B := by
    have hsc : Real.sqrt (p_seq l * (1 - p_seq l)) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      dsimp only [p_seq]; nlinarith
    rw [rademacherGrad2_apply, rademacherGrad_apply, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), rademacherFlipPos_apply, rademacherFlipNeg_apply]
    have h1 := hgrad_bdd k (Function.update x l 1)
    have h2 := hgrad_bdd k (Function.update x l (-1))
    calc Real.sqrt (p_seq l * (1 - p_seq l)) *
          |rademacherGrad p_seq k F (Function.update x l 1) -
            rademacherGrad p_seq k F (Function.update x l (-1))|
        ≤ 1 * (|rademacherGrad p_seq k F (Function.update x l 1)| +
            |rademacherGrad p_seq k F (Function.update x l (-1))|) :=
          mul_le_mul hsc (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ 4 * B := by linarith
  have hlint_grad_mul_lt (j k : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad p_seq j F x) ^ 2 *
        (rademacherGrad p_seq k F x) ^ 2) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal ((rademacherGrad p_seq j F x) ^ 2 *
          (rademacherGrad p_seq k F x) ^ 2) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ((2 * B) ^ 2 * (2 * B) ^ 2) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul
              (sq_le_sq.mpr ((hgrad_bdd j x).trans_eq (abs_of_nonneg (by positivity)).symm))
              (sq_le_sq.mpr ((hgrad_bdd k x).trans_eq (abs_of_nonneg (by positivity)).symm))
              (sq_nonneg _) (sq_nonneg _))
      _ < ⊤ := by simp [μ]
  have hlint_grad2_mul_lt (l j k : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p_seq l j F x) ^ 2 *
        (rademacherGrad2 p_seq l k F x) ^ 2) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p_seq l j F x) ^ 2 *
          (rademacherGrad2 p_seq l k F x) ^ 2) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ((4 * B) ^ 2 * (4 * B) ^ 2) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul
              (sq_le_sq.mpr ((hgrad2_bdd l j x).trans_eq (abs_of_nonneg (by positivity)).symm))
              (sq_le_sq.mpr ((hgrad2_bdd l k x).trans_eq (abs_of_nonneg (by positivity)).symm))
              (sq_nonneg _) (sq_nonneg _))
      _ < ⊤ := by simp [μ]
  have hlint_grad4_lt (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad p_seq k F x) ^ 4) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal ((rademacherGrad p_seq k F x) ^ 4) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ((2 * B) ^ 4) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
            calc (rademacherGrad p_seq k F x) ^ 4
                = |rademacherGrad p_seq k F x| ^ 4 := by
                  rw [← abs_pow, abs_of_nonneg (by positivity)]
              _ ≤ (2 * B) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hgrad_bdd k x) 4)
      _ < ⊤ := by simp [μ]
  have hlint_grad24_lt (l k : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p_seq l k F x) ^ 4) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p_seq l k F x) ^ 4) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ((4 * B) ^ 4) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
            calc (rademacherGrad2 p_seq l k F x) ^ 4
                = |rademacherGrad2 p_seq l k F x| ^ 4 := by
                  rw [← abs_pow, abs_of_nonneg (by positivity)]
              _ ≤ (4 * B) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hgrad2_bdd l k x) 4)
      _ < ⊤ := by simp [μ]
  have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hpq_inv_lt : (ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ))))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hpq_pos)
  have hpq2_inv_lt :
      (ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) * ((p : ℝ) * (1 - (p : ℝ)))))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (mul_pos hpq_pos hpq_pos))
  have hrpow0 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 :=
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rademacherSecondOrderB1ENN_def, tsum_eq_sum (s := S) fun j hj ↦ by
      simp only [hgrad_zero hj, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, ENNReal.ofReal_zero, lintegral_const, hrpow0, tsum_zero]]
    refine (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_).ne
    rw [tsum_eq_sum (s := S) fun k hk ↦ by
      simp only [hgrad_zero hk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, ENNReal.ofReal_zero, lintegral_const, zero_mul, hrpow0, tsum_zero]]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    rw [tsum_eq_sum (s := S) fun l hl ↦ by
      simp only [hgrad2_zero_left hl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, ENNReal.ofReal_zero, lintegral_const, hrpow0,
        mul_zero]]
    exact ENNReal.sum_lt_top.mpr fun l _ ↦ ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hlint_grad_mul_lt j k).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hlint_grad2_mul_lt l j k).ne)
  · rw [rademacherSecondOrderB2ENN_def, tsum_eq_sum (s := S) fun j hj ↦ by
      simp only [hgrad2_zero_right hj, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, ENNReal.ofReal_zero, lintegral_const, mul_zero,
        tsum_zero]]
    refine (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_).ne
    rw [tsum_eq_sum (s := S) fun k hk ↦ by
      simp only [hgrad2_zero_right hk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, ENNReal.ofReal_zero, lintegral_const, zero_mul,
        tsum_zero]]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    rw [tsum_eq_sum (s := S) fun l hl ↦ by
      simp only [hgrad2_zero_left hl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, ENNReal.ofReal_zero, lintegral_const, mul_zero]]
    exact ENNReal.sum_lt_top.mpr fun l _ ↦ ENNReal.mul_lt_top hpq_inv_lt (hlint_grad2_mul_lt l j k)
  · rw [rademacherSecondOrderB3ENN_def, tsum_eq_sum (s := S) fun k hk ↦ by
      simp only [hgrad_zero hk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ENNReal.ofReal_zero, lintegral_const, zero_mul, mul_zero]]
    exact (ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top hpq_inv_lt (hlint_grad4_lt k)).ne
  · rw [rademacherSecondOrderB4ENN_def, tsum_eq_sum (s := S) fun k hk ↦ by
      simp only [hgrad_zero hk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ENNReal.ofReal_zero, lintegral_const, zero_mul, hrpow0, mul_zero, tsum_zero]]
    refine (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_).ne
    rw [tsum_eq_sum (s := S) fun l hl ↦ by
      simp only [hgrad2_zero_left hl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_const, zero_mul, hrpow0,
        mul_zero]]
    exact ENNReal.sum_lt_top.mpr fun l _ ↦ ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hpq_inv_lt
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hlint_grad4_lt k).ne))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hlint_grad24_lt l k).ne)
  · rw [rademacherSecondOrderB5ENN_def, tsum_eq_sum (s := S) fun k hk ↦ by
      simp only [hgrad2_zero_right hk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_const, zero_mul, mul_zero,
        tsum_zero]]
    refine (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_).ne
    rw [tsum_eq_sum (s := S) fun l hl ↦ by
      simp only [hgrad2_zero_left hl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_const, zero_mul, mul_zero]]
    exact ENNReal.sum_lt_top.mpr fun l _ ↦ ENNReal.mul_lt_top hpq2_inv_lt (hlint_grad24_lt l k)

end RademacherEncoding

/-! ### 4. Ruciński Moment Bound, Direct Rademacher Stein Bounds, and Berry–Esseen Corollaries -/

section SubgraphCorollaries

private lemma exists_edge_embedding (V : Type u) [Finite V] :
    Nonempty ({e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) := by
  classical
  cases nonempty_fintype V
  exact ⟨(Fintype.equivFin _).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩⟩

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hvar := ProbabilityTheory.variance_nonneg (fun x ↦ |g x|) μ
  rw [ProbabilityTheory.variance_eq_sub (by simpa only [Real.norm_eq_abs] using hg.norm)] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma hasRademacherDiv_congr_ae {p : ℕ → ℝ}
    {S : Finset ℕ} {u₁ u₂ : ℕ → (ℕ → ℝ) → ℝ} (hs1 : ∀ k ∉ S, u₁ k = 0)
    (hs2 : ∀ k ∉ S, u₂ k = 0) (hae : ∀ k ∈ S, u₁ k =ᵐ[rademacherSeqLaw p] u₂ k)
    {K : (ℕ → ℝ) → ℝ} (hdiv : HasRademacherDiv p u₂ K) :
    HasRademacherDiv p u₁ K := by
  let μ := rademacherSeqLaw p
  have hae_all (k : ℕ) : u₁ k =ᵐ[μ] u₂ k :=
    if hk : k ∈ S then hae k hk else by rw [hs1 k hk, hs2 k hk]
  rw [hasRademacherDiv_iff] at hdiv ⊢
  refine ⟨fun k ↦ (hdiv.1 k).ae_eq (hae_all k).symm,
    hdiv.2.1.congr fun k ↦ integral_congr_ae ((hae_all k).symm.mono fun x hx ↦ by dsimp; rw [hx]),
    hdiv.2.2.1, fun G hG ↦ ?_⟩
  rw [← hdiv.2.2.2 G hG]
  refine integral_congr_ae ?_
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun k hk ↦ hae k hk] with x hx
  rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hs1 k hk],
    tsum_eq_sum (s := S) fun k hk ↦ by simp [hs2 k hk]]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hx k hk]

private lemma copyCountNormalized_comp_ae_eq_subgraphWalshNormalized
    {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) :
    (fun x : ℕ → ℝ ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)) =ᵐ[
        rademacherSeqLaw (fun _ ↦ (p : ℝ))]
      PaperLib.SimpleGraph.subgraphWalshNormalized φ p G₀ := by
  classical
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall : ∀ᵐ x ∂μ, ∀ e : {e : Sym2 V // ¬ e.IsDiag}, x (φ e) = 1 ∨ x (φ e) = -1 :=
    ae_all_iff.mpr fun e ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc (φ e)
  have haut_pos : 0 < (Nat.card (G₀ ≃g G₀) : ℝ) :=
    Nat.cast_pos.mpr
      (Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, Finite.of_injective _ DFunLike.coe_injective⟩)
  have hint_eq : ∫ G', copyCountReal G₀ G' ∂G(V, p) =
      (Nat.card (G₀ ≃g G₀) : ℝ)⁻¹ *
        ((Fintype.card (W ↪ V) : ℝ) * (p : ℝ) ^ G₀.edgeSet.ncard) := by
    simp only [copyCountReal_def, PaperLib.SimpleGraph.integral_copyCount_binomialRandom G₀ p,
      Fintype.card_embedding_eq]
    field_simp [haut_pos.ne']
  filter_upwards [hall] with x hx
  have hprod_eq (f : W ↪ V) :
      (∏ k ∈ PaperLib.SimpleGraph.edgeCoords φ G₀ f,
          PaperLib.Probability.radZeroOne (fun _ ↦ (p : ℝ)) k x) =
        if G₀.map f ≤ graphOfRademacher φ x then (1 : ℝ) else 0 := by
    have hx_f : ∀ k ∈ PaperLib.SimpleGraph.edgeCoords φ G₀ f, x k = 1 ∨ x k = -1 := by
      intro k hk
      obtain ⟨e, _, hnd, rfl⟩ := PaperLib.SimpleGraph.mem_edgeCoords.mp hk
      exact hx ⟨Sym2.map f e, hnd⟩
    rw [← PaperLib.Probability.rademacherZeroOneProd_apply,
      PaperLib.Probability.rademacherZeroOneProd_eq_prodInd hp _ hx_f,
      PaperLib.Probability.rademacherProdInd_apply]
    have hiff : G₀.map f ≤ graphOfRademacher φ x ↔
        ∀ k ∈ PaperLib.SimpleGraph.edgeCoords φ G₀ f, x k = 1 := by
      rw [SimpleGraph.map_le_iff_le_comap, SimpleGraph.le_iff_adj]
      constructor
      · intro h k hk
        obtain ⟨e, he, _, rfl⟩ := PaperLib.SimpleGraph.mem_edgeCoords.mp hk
        induction e using Sym2.ind with | _ w₁ w₂ =>
        exact ((graphOfRademacher_adj φ x (f w₁) (f w₂)).mp
          (h w₁ w₂ (G₀.mem_edgeSet.mp he))).2
      · intro h w₁ w₂ hadj
        rw [SimpleGraph.comap_adj, graphOfRademacher_adj]
        have hne : f w₁ ≠ f w₂ := f.injective.ne (G₀.ne_of_adj hadj)
        refine ⟨hne, h (φ ⟨s(f w₁, f w₂), by simpa [Sym2.mk_isDiag_iff] using hne⟩) ?_⟩
        exact PaperLib.SimpleGraph.mem_edgeCoords.mpr
          ⟨s(w₁, w₂), hadj, by simpa [Sym2.mk_isDiag_iff] using hne, rfl⟩
    by_cases hle : G₀.map f ≤ graphOfRademacher φ x
    · rw [ite_eq_left (hiff.mp hle), ite_eq_left hle]
    · rw [ite_eq_right (mt hiff.mpr hle), ite_eq_right hle]
  have hsum_eq : copyCountReal G₀ (graphOfRademacher φ x) =
      (Nat.card (G₀ ≃g G₀) : ℝ)⁻¹ *
        ∑ f : W ↪ V, ∏ k ∈ PaperLib.SimpleGraph.edgeCoords φ G₀ f,
          PaperLib.Probability.radZeroOne (fun _ ↦ (p : ℝ)) k x := by
    have hmul := PaperLib.SimpleGraph.copyCount_mul_card_aut_eq_sum_ite (graphOfRademacher φ x) G₀
    have hsum_ite : (∑ f : W ↪ V, if G₀.map f ≤ graphOfRademacher φ x then (1 : ℝ) else 0) =
        ∑ f : W ↪ V, ∏ k ∈ PaperLib.SimpleGraph.edgeCoords φ G₀ f,
          PaperLib.Probability.radZeroOne (fun _ ↦ (p : ℝ)) k x :=
      Finset.sum_congr rfl fun f _ ↦ (hprod_eq f).symm
    rw [copyCountReal_apply, ← hsum_ite, ← hmul]
    field_simp [haut_pos.ne']
  rw [copyCountNormalized_apply, PaperLib.SimpleGraph.subgraphWalshNormalized_apply,
    hsum_eq, hint_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [copyCountReal_def]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **Ruciński's Uniform Subgraph Even-Moment Bound (under standard Lean axioms)**:
for every finite pattern graph `G₀ : SimpleGraph W` with at least one edge (`G₀ ≠ ⊥`), every moment
order `k : ℕ`, and every threshold `c₀ > 0`, there exists `M > 0` such that for all finite vertex
types `V` with `Fintype.card W ≤ Fintype.card V` and all `p ∈ (0, 1)` satisfying
`c₀ ≤ (1 - p) * subgraphScalingPsi (Fintype.card V) p G₀`,
`∫ G, (copyCountNormalized V p G₀ G) ^ (2 * k) ∂G(V, p) ≤ M`.
Reference: Ruciński (1988), *Probab. Theory Related Fields* 78, 1–10, Theorem 2. -/
theorem exists_integral_copyCountNormalized_pow_even_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ M > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
        c₀ ≤ (1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀ →
        ∫ G, (copyCountNormalized V p G₀ G) ^ (2 * k) ∂G(V, p) ≤ M := by
  obtain ⟨M, hM_pos, hbound⟩ :=
    PaperLib.SimpleGraph.exists_integral_subgraphWalshNormalized_pow_even_le.{u, v} hG₀ k hc₀
  refine ⟨M, hM_pos, fun V _ hcard p hp0 hp1 hpsi ↦ ?_⟩
  obtain ⟨φ⟩ := exists_edge_embedding V
  have hlaw := hasLaw_graphOfRademacher φ p
  have hmap : ∫ G, (copyCountNormalized V p G₀ G) ^ (2 * k) ∂G(V, p) =
      ∫ x, (copyCountNormalized V p G₀ (graphOfRademacher φ x)) ^ (2 * k)
        ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) := by
    rw [← hlaw.map_eq, integral_map (measurable_graphOfRademacher φ).aemeasurable
      (measurable_of_fintype_simpleGraph
        (fun G : SimpleGraph V ↦ (copyCountNormalized V p G₀ G) ^ (2 * k))).aestronglyMeasurable]
  have hae := copyCountNormalized_comp_ae_eq_subgraphWalshNormalized φ hp0 hp1 G₀
  rw [hmap, integral_congr_ae (hae.mono fun x hx ↦ congrArg (· ^ (2 * k)) hx)]
  exact hbound V hcard φ p hp0 hp1 (by rwa [← subgraphScalingPsi_def])

/-- **Direct Rademacher Malliavin–Stein `L²` Bounds for Subgraph Counts
(under standard Lean axioms)**:
for every finite pattern graph `G₀ : SimpleGraph W` with at least one edge (`G₀ ≠ ⊥`), there exists
`C > 0` depending only on `G₀` such that for all finite vertex types `V` with
`Fintype.card W ≤ Fintype.card V`, all edge encodings `φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ`, and
all `p ∈ (0, 1)`, the Rademacher encoding `F = copyCountNormalized V p G₀ ∘ graphOfRademacher φ`
satisfies `1 - W_p(F) ∈ L²(μ_p)`, `u_F ∈ Dom(δ)`, and both `‖1 - W_p(F)‖_{L²}` and
`‖δ(u_F)‖_{L²}` are at most `C / √((1 - p) * subgraphScalingPsi (Fintype.card V) p G₀)`. -/
theorem exists_rademacherStein_copyCountNormalized_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    ∃ C > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval),
        0 < (p : ℝ) → (p : ℝ) < 1 →
        let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
        let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
        let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
          (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
            |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x|
        MemLp (fun x ↦ 1 - rademacherSteinWeight p_seq F x) 2 (rademacherSeqLaw p_seq) ∧
          InRademacherDivDomain p_seq u ∧
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p_seq F x) ^ 2
            ∂(rademacherSeqLaw p_seq)) ≤
            C / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) ∧
          Real.sqrt (∫ x, (rademacherDiv p_seq u x) ^ 2 ∂(rademacherSeqLaw p_seq)) ≤
            C / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) := by
  classical
  obtain ⟨C, hC_pos, hStein⟩ :=
    PaperLib.SimpleGraph.exists_rademacherStein_subgraphWalshNormalized_le.{u, v} hG₀
  refine ⟨C, hC_pos, ?_⟩
  intro V _ hcard φ p hp0 hp1
  dsimp only
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let μ := rademacherSeqLaw p_seq
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hp : ∀ _ : ℕ, p_seq 0 ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
  let F_w : (ℕ → ℝ) → ℝ := PaperLib.SimpleGraph.subgraphWalshNormalized φ p G₀
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
      |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x|
  let u_w : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F_w x *
      |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F_w) x|
  obtain ⟨h1Ww_mem, hdom_w, h1Ww_le, hdivw_le⟩ := hStein V hcard φ p hp0 hp1
  dsimp only at h1Ww_mem hdom_w h1Ww_le hdivw_le
  rw [← subgraphScalingPsi_def (Fintype.card V) (p : ℝ) G₀] at h1Ww_le hdivw_le
  have hFG : F =ᵐ[μ] F_w := copyCountNormalized_comp_ae_eq_subgraphWalshNormalized φ hp0 hp1 G₀
  have hF_sob := inRademacherSobolev_copyCountNormalized_comp φ p G₀
  have hF_mean : ∫ x, F x ∂μ = 0 :=
    (integral_congr_ae hFG).trans
      (PaperLib.SimpleGraph.integral_subgraphWalshNormalized_eq_zero φ hp0 hp1 G₀)
  have h1W_ae : (fun x ↦ 1 - rademacherSteinWeight p_seq F x) =ᵐ[μ]
      fun x ↦ 1 - rademacherSteinWeight p_seq F_w x :=
    (PaperLib.Probability.rademacherSteinWeight_congr_ae_of_integral_eq_zero hp hFG hF_sob
      hF_mean).mono fun x hx ↦ by dsimp only; rw [hx]
  have h1W_mem : MemLp (fun x ↦ 1 - rademacherSteinWeight p_seq F x) 2 μ :=
    h1Ww_mem.ae_eq h1W_ae.symm
  have h1W_int : ∫ x, (1 - rademacherSteinWeight p_seq F x) ^ 2 ∂μ =
      ∫ x, (1 - rademacherSteinWeight p_seq F_w x) ^ 2 ∂μ :=
    integral_congr_ae (h1W_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)
  have hL_ae : rademacherPseudoInvOU p_seq F =ᵐ[μ] rademacherPseudoInvOU p_seq F_w :=
    PaperLib.Probability.rademacherPseudoInvOU_congr_ae_of_integral_eq_zero hp hFG
      ((inRademacherSobolev_iff p_seq F).mp hF_sob).1 hF_mean
  let S : Finset ℕ := (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ
  have hu_supp : ∀ k ∉ S, u k = 0 := fun k hk ↦ by
    ext x
    have heq : F (Function.update x k 1) = F (Function.update x k (-1)) :=
      congrArg (copyCountNormalized V p G₀) (graphOfRademacher_dependsOn φ fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        rw [Function.update_of_ne hjk, Function.update_of_ne hjk])
    change (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
      |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x| = 0
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, heq,
      sub_self, mul_zero, mul_zero, zero_mul]
  let c_norm : ℝ := ((Nat.card (G₀ ≃g G₀) : ℝ) *
    Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹
  have huw_supp : ∀ k ∉ S, u_w k = 0 := fun k hk ↦ by
    ext x; dsimp only [u_w, F_w, p_seq]
    rw [PaperLib.SimpleGraph.rademacherGrad_subgraphWalshNormalized_eq φ hp0 hp1 G₀ c_norm rfl k x,
      Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun h ↦ hk (by
        obtain ⟨e, _, hn, rfl⟩ := PaperLib.SimpleGraph.mem_edgeCoords.mp h
        exact Finset.mem_map.mpr ⟨⟨Sym2.map f e, hn⟩, Finset.mem_univ _, rfl⟩),
      mul_zero, mul_zero, zero_mul]
    rfl
  have hgradF_ae := ae_all_iff.mpr fun k ↦ rademacherGrad_ae_eq hp k hFG
  have hgradL_ae := ae_all_iff.mpr fun k ↦ rademacherGrad_ae_eq hp k hL_ae
  have hu_ae : ∀ k ∈ S, u k =ᵐ[μ] u_w k := fun k _ ↦ by
    filter_upwards [hgradF_ae, hgradL_ae] with x h1 h2
    dsimp only [u, u_w]
    rw [h1 k, h2 k]
  have hdiv_u : HasRademacherDiv p_seq u (rademacherDiv p_seq u_w) :=
    hasRademacherDiv_congr_ae hu_supp huw_supp hu_ae hdom_w.hasRademacherDiv
  have hdiv_int : ∫ x, (rademacherDiv p_seq u x) ^ 2 ∂μ =
      ∫ x, (rademacherDiv p_seq u_w x) ^ 2 ∂μ :=
    integral_congr_ae ((hdiv_u.rademacherDiv_ae_eq hpIcc).mono fun x hx ↦ by dsimp only; rw [hx])
  exact ⟨h1W_mem, inRademacherDivDomain_copyCountNormalized_comp φ hp0 hp1 G₀,
    h1W_int ▸ h1Ww_le, hdiv_int ▸ hdivw_le⟩

/-- **Uniform Kolmogorov Berry–Esseen Bound for Subgraph Counts in `G(V, p)`
(under standard Lean axioms)**:
for every `G₀ : SimpleGraph W` with `G₀ ≠ ⊥`, there exists `C > 0` depending only on `G₀` such that
for all finite `V` with `Fintype.card W ≤ Fintype.card V`, all `p ∈ (0, 1)`, and all `z : ℝ`,
`|(G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} - Φ(z)| ≤ C / √((1 - p) * Ψ)`. -/
theorem exists_kolmogorov_copyCountNormalized_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    ∃ C > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 → ∀ (z : ℝ),
        |(G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} - cdf (gaussianReal 0 1) z| ≤
          C / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) := by
  obtain ⟨C₀, hC₀_pos, hStein⟩ := exists_rademacherStein_copyCountNormalized_le.{u, v} hG₀
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro V _ hcard p hp0 hp1 z
  obtain ⟨φ⟩ := exists_edge_embedding V
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
  have hp : ∀ k, p_seq k ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hlaw := hasLaw_graphOfRademacher φ p
  have hF_sob := inRademacherSobolev_copyCountNormalized_comp φ p G₀
  have hmean : ∫ x, F x ∂(rademacherSeqLaw p_seq) = 0 := by
    change ∫ x, copyCountNormalized V p G₀ (graphOfRademacher φ x)
      ∂(rademacherSeqLaw p_seq) = 0
    rw [← integral_map (measurable_graphOfRademacher φ).aemeasurable
      (measurable_of_fintype_simpleGraph (copyCountNormalized V p G₀)).aestronglyMeasurable,
      hlaw.map_eq]
    exact integral_copyCountNormalized_eq_zero V p G₀
  obtain ⟨h1W_mem, hdom, h1W_le, hdiv_le⟩ := hStein V hcard φ p hp0 hp1
  dsimp only at h1W_mem hdom h1W_le hdiv_le
  have hunif := abs_measureReal_le_sub_cdf_le_rademacher_uniform hp hF_sob hmean
    hdom.hasRademacherDiv z
  have hprob : (G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} =
      (rademacherSeqLaw p_seq).real {x | F x ≤ z} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_graphOfRademacher φ) (measurableSet_all_simpleGraph _)]
    rfl
  have h1 := (integral_abs_le_sqrt_integral_sq h1W_mem).trans h1W_le
  have h2 := (integral_abs_le_sqrt_integral_sq
    ((hasRademacherDiv_iff _ _ _).mp hdom.hasRademacherDiv).2.2.1).trans hdiv_le
  rw [hprob]
  calc |(rademacherSeqLaw p_seq).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z|
      ≤ (∫ x, |1 - rademacherSteinWeight p_seq F x| ∂(rademacherSeqLaw p_seq)) +
          2 * ∫ x, |rademacherDiv p_seq _ x| ∂(rademacherSeqLaw p_seq) := hunif
    _ ≤ C₀ / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) +
          2 * (C₀ / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = (3 * C₀) / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) := by
        ring

/-- **Non-Uniform Berry–Esseen Bound for Subgraph Counts in `G(V, p)`
(under standard Lean axioms)**:
for every `G₀ : SimpleGraph W` with `G₀ ≠ ⊥`, every `k : ℕ`, and every `c₀ > 0`, there exists
`C > 0` depending only on `(G₀, k, c₀)` such that whenever `Fintype.card W ≤ Fintype.card V`,
`0 < p < 1`, and `c₀ ≤ (1 - p) * Ψ`, for all `z : ℝ`,
`|(G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} - Φ(z)| ≤
  (C / (1 + |z|) ^ k) / √((1 - p) * Ψ)`. -/
theorem exists_nonuniform_copyCountNormalized_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
        c₀ ≤ (1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀ → ∀ (z : ℝ),
        |(G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} - cdf (gaussianReal 0 1) z| ≤
          (C / (1 + |z|) ^ k) /
            Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) := by
  obtain ⟨M, _, hRuc⟩ := exists_integral_copyCountNormalized_pow_even_le.{u, v} hG₀ k hc₀
  obtain ⟨C₀, hC₀_pos, hStein⟩ := exists_rademacherStein_copyCountNormalized_le.{u, v} hG₀
  let C_mom : ℝ := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M)
  have hCm_nn : 0 ≤ C_mom := le_trans (steinIndicatorDerivMomentConst_nonneg k M) (le_max_left _ _)
  refine ⟨(2 * C_mom + 1) * C₀, by positivity, ?_⟩
  intro V _ hcard p hp0 hp1 hpsi z
  obtain ⟨φ⟩ := exists_edge_embedding V
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let F : (ℕ → ℝ) → ℝ := fun x ↦ copyCountNormalized V p G₀ (graphOfRademacher φ x)
  have hp : ∀ j, p_seq j ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hlaw := hasLaw_graphOfRademacher φ p
  have hF_sob := inRademacherSobolev_copyCountNormalized_comp φ p G₀
  have hmean : ∫ x, F x ∂(rademacherSeqLaw p_seq) = 0 := by
    change ∫ x, copyCountNormalized V p G₀ (graphOfRademacher φ x)
      ∂(rademacherSeqLaw p_seq) = 0
    rw [← integral_map (measurable_graphOfRademacher φ).aemeasurable
      (measurable_of_fintype_simpleGraph (copyCountNormalized V p G₀)).aestronglyMeasurable,
      hlaw.map_eq]
    exact integral_copyCountNormalized_eq_zero V p G₀
  obtain ⟨h1W_mem, hdom, h1W_le, hdiv_le⟩ := hStein V hcard φ p hp0 hp1
  dsimp only at h1W_mem hdom h1W_le hdiv_le
  have hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p_seq) := by
    have hmem : MemLp (fun G : SimpleGraph V ↦ (copyCountNormalized V p G₀ G) ^ (2 * k)) 1
        G(V, p) := memLp_of_fintype_simpleGraph _ 1 G(V, p)
    rw [← hlaw.map_eq] at hmem
    exact (integrable_map_measure hmem.aestronglyMeasurable
      (measurable_graphOfRademacher φ).aemeasurable).mp (hmem.integrable le_rfl)
  have hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p_seq) ≤ M := by
    have heq : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p_seq) =
        ∫ G, (copyCountNormalized V p G₀ G) ^ (2 * k) ∂G(V, p) := by
      change ∫ x, (fun G ↦ (copyCountNormalized V p G₀ G) ^ (2 * k)) (graphOfRademacher φ x)
        ∂(rademacherSeqLaw p_seq) = _
      rw [← integral_map (measurable_graphOfRademacher φ).aemeasurable
        (measurable_of_fintype_simpleGraph
          (fun G : SimpleGraph V ↦ (copyCountNormalized V p G₀ G) ^ (2 * k))).aestronglyMeasurable,
        hlaw.map_eq]
    rw [heq]
    exact hRuc V hcard p hp0 hp1 hpsi
  have hnu := abs_measureReal_le_sub_cdf_le_rademacher_of_integral_pow_le hp hF_sob hmean
    h1W_mem hdom.hasRademacherDiv hint hM z
  have hprob : (G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} =
      (rademacherSeqLaw p_seq).real {x | F x ≤ z} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_graphOfRademacher φ) (measurableSet_all_simpleGraph _)]
    rfl
  have hd_le : steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k ≤
      C_mom / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf_le : steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k ≤
      C_mom / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hc_le : 2 * C_mom ≤ 2 * C_mom + 1 := by linarith
  rw [hprob]
  calc |(rademacherSeqLaw p_seq).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z|
      ≤ (C_mom / (1 + |z|) ^ k) *
          (C₀ / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀)) +
        (C_mom / (1 + |z|) ^ k) *
          (C₀ / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀)) :=
        hnu.trans (add_le_add (mul_le_mul hd_le h1W_le (by positivity) (by positivity))
          (mul_le_mul hf_le hdiv_le (by positivity) (by positivity)))
    _ = ((2 * C_mom) / (1 + |z|) ^ k) *
          (C₀ / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀)) := by
        ring
    _ ≤ (((2 * C_mom + 1) / (1 + |z|) ^ k) *
          (C₀ / Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀))) := by
        gcongr
    _ = (((2 * C_mom + 1) * C₀) / (1 + |z|) ^ k) /
          Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) := by ring

end SubgraphCorollaries

/-! ### 5. Unmarked Base-Case and Sharpness Theorems (Standard Lean Axioms) -/

section BaseCasesAndSharpness

private lemma subgraphs_fin_two_eq (G : SimpleGraph (Fin 2)) :
    G = ⊥ ∨ G = ⊤ := by
  by_cases h : G.Adj 0 1
  · right
    ext a b
    fin_cases a <;> fin_cases b
    · simp
    · simp [h]
    · simp [h.symm]
    · simp
  · left
    ext a b
    fin_cases a <;> fin_cases b
    · simp
    · simp [h]
    · simp only [bot_adj, iff_false]
      exact fun h10 ↦ h h10.symm
    · simp

private lemma copyCount_top_fin_two_bot :
    copyCountReal (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) = 0 := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj := SimpleGraph.ext_iff.mp h
    have h01 := congrFun (congrFun hadj 0) 1
    simp at h01
  simp only [copyCountReal_apply, Nat.cast_eq_zero, copyCount_eq_zero]
  exact free_bot hne

private lemma copyCount_top_self (n : ℕ) :
    copyCountReal (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin n)) = 1 := by
  classical
  rw [copyCountReal_apply]
  suffices (⊤ : SimpleGraph (Fin n)).copyCount (⊤ : SimpleGraph (Fin n)) = 1 by
    exact_mod_cast this
  rw [copyCount]
  convert Finset.card_singleton (⊤ : (⊤ : SimpleGraph (Fin n)).Subgraph)
  ext G'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Subgraph.topIso.symm⟩⟩
  have hverts : G'.verts = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hlt : Fintype.card G'.verts < Fintype.card (Fin n) :=
      Fintype.card_lt_of_injective_of_notMem (Subtype.val : G'.verts → Fin n)
        Subtype.val_injective (by simpa using hx)
    have heq := Fintype.card_congr e.toEquiv
    omega
  ext u v
  · simp [hverts]
  · simp only [Subgraph.top_adj, top_adj]
    refine ⟨fun huv ↦ G'.adj_sub huv, fun huv ↦ ?_⟩
    have hu : u ∈ G'.verts := hverts ▸ Set.mem_univ u
    have hv : v ∈ G'.verts := hverts ▸ Set.mem_univ v
    have hne_uv : (⟨u, hu⟩ : G'.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
      e.symm.injective.ne hne_uv
    simpa [Subgraph.coe_adj] using e.symm.map_adj_iff.mp hadj

private lemma sum_simpleGraph_fin_two (g : SimpleGraph (Fin 2) → ℝ) :
    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin 2))), g G = g ⊥ + g ⊤ := by
  classical
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := fun h ↦ by
    have hadj := SimpleGraph.ext_iff.mp h
    have h01 := congrFun (congrFun hadj 0) 1
    simp at h01
  have huniv : (Finset.univ : Finset (SimpleGraph (Fin 2))) = {⊥, ⊤} := by
    ext G
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact subgraphs_fin_two_eq G
  rw [huniv, Finset.sum_pair hne]

/-- **Unconditional `K_2` Base Case on `Fin 2` (under standard Lean axioms)**:
for every `p ∈ (0, 1)`, `copyCountReal (⊤ : SimpleGraph (Fin 2))` on `G(Fin 2, p)` has expectation
`p`, variance `p(1 - p)`, fourth standardized moment `((1 - p)^3 + p^3) / (p(1 - p))`, and
`subgraphScalingPsi 2 p K_2 = 4 p`. -/
theorem copyCountNormalized_top_fin_two_moments {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∫ G, copyCountReal (⊤ : SimpleGraph (Fin 2)) G ∂G(Fin 2, p) = (p : ℝ) ∧
      Var[copyCountReal (⊤ : SimpleGraph (Fin 2)); G(Fin 2, p)] = (p : ℝ) * (1 - (p : ℝ)) ∧
      subgraphScalingPsi 2 (p : ℝ) (⊤ : SimpleGraph (Fin 2)) = 4 * (p : ℝ) ∧
      ∫ G, (copyCountNormalized (Fin 2) p (⊤ : SimpleGraph (Fin 2)) G) ^ 4 ∂G(Fin 2, p) =
        ((1 - (p : ℝ)) ^ 3 + (p : ℝ) ^ 3) / ((p : ℝ) * (1 - (p : ℝ))) := by
  let K2 : SimpleGraph (Fin 2) := ⊤
  have hcard2 : (Nat.card (Fin 2)).choose 2 = 1 := by simp
  have htop_edge : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    have heq : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s((0 : Fin 2), 1)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
    rw [heq, Set.ncard_singleton]
  have hbot_prob : (G(Fin 2, p)).real {(⊥ : SimpleGraph (Fin 2))} = 1 - (p : ℝ) := by
    rw [measureReal_def, binomialRandom_singleton, hcard2]
    simp
  have htop_prob : (G(Fin 2, p)).real {(⊤ : SimpleGraph (Fin 2))} = (p : ℝ) := by
    rw [measureReal_def, binomialRandom_singleton, hcard2, htop_edge]
    simp
  have hmean : ∫ G, copyCountReal K2 G ∂G(Fin 2, p) = (p : ℝ) := by
    rw [integral_fintype_simpleGraph, sum_simpleGraph_fin_two]
    dsimp only [K2]
    rw [copyCount_top_fin_two_bot, copyCount_top_self 2, hbot_prob, htop_prob]
    ring
  have hvar : Var[copyCountReal K2; G(Fin 2, p)] = (p : ℝ) * (1 - (p : ℝ)) := by
    have hmem : MemLp (copyCountReal (V := Fin 2) K2) 2 G(Fin 2, p) :=
      memLp_of_fintype_simpleGraph _ 2 G(Fin 2, p)
    rw [variance_eq_integral hmem.aemeasurable, integral_fintype_simpleGraph,
      sum_simpleGraph_fin_two, hmean]
    dsimp only [K2]
    rw [copyCount_top_fin_two_bot, copyCount_top_self 2, hbot_prob, htop_prob]
    ring
  have hpsi : subgraphScalingPsi 2 (p : ℝ) K2 = 4 * (p : ℝ) := by
    rw [subgraphScalingPsi_top_fin_two 2 (p : ℝ)]; norm_num
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hm4 : ∫ G, (copyCountNormalized (Fin 2) p K2 G) ^ 4 ∂G(Fin 2, p) =
      ((1 - (p : ℝ)) ^ 3 + (p : ℝ) ^ 3) / ((p : ℝ) * (1 - (p : ℝ))) := by
    rw [integral_fintype_simpleGraph, sum_simpleGraph_fin_two]
    dsimp only [K2] at hmean hvar ⊢
    simp only [copyCountNormalized_apply, hmean, hvar, copyCount_top_fin_two_bot,
      copyCount_top_self 2, hbot_prob, htop_prob, div_pow]
    have hsq4 : (Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) ^ 4 = ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
      calc (Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) ^ 4
          = ((Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) ^ 2) ^ 2 := by ring
        _ = ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by rw [Real.sq_sqrt hpq.le]
    rw [hsq4]
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    ring
  exact ⟨hmean, hvar, hpsi, hm4⟩

/- Multi-edge `K_3` sanity witness on `Fin 3` (under standard Lean axioms):
for every `p ∈ (0, 1)`, `K_3 = (⊤ : SimpleGraph (Fin 3))` has `3` edges, expectation `p ^ 3`,
variance `p ^ 3 * (1 - p ^ 3)`, unit-variance standardized count, and strictly positive scaling
parameter `subgraphScalingPsi 3 p K_3 > 0`. -/
example {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ ∧
      (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 ∧
      ∫ G, copyCountReal (⊤ : SimpleGraph (Fin 3)) G ∂G(Fin 3, p) = (p : ℝ) ^ 3 ∧
      Var[copyCountReal (⊤ : SimpleGraph (Fin 3)); G(Fin 3, p)] =
        (p : ℝ) ^ 3 * (1 - (p : ℝ) ^ 3) ∧
      Var[copyCountNormalized (Fin 3) p (⊤ : SimpleGraph (Fin 3)); G(Fin 3, p)] = 1 ∧
      0 < subgraphScalingPsi 3 (p : ℝ) (⊤ : SimpleGraph (Fin 3)) := by
  classical
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hne : K3 ≠ ⊥ := fun h ↦ by
    have h01 := congrFun (congrFun (SimpleGraph.ext_iff.mp h) 0) 1
    simp [K3] at h01
  have htop_edge : K3.edgeSet.ncard = 3 := by
    have heq : K3.edgeSet = Subtype.val '' (Set.univ : Set {e : Sym2 (Fin 3) // ¬ e.IsDiag}) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp [K3, Sym2.mk_isDiag_iff]
    rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag]
    simp
  have hcopy_ne (G : SimpleGraph (Fin 3)) (hG : G ≠ K3) : copyCountReal K3 G = 0 := by
    rw [copyCountReal_apply, Nat.cast_eq_zero, copyCount_eq_zero, Free,
      isContained_iff_exists_le_comap, not_exists]
    rintro f hle
    apply hG
    ext u v
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · exact G.ne_of_adj hadj
    · have hsurj : Function.Surjective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩ |>.2
      obtain ⟨a, rfl⟩ := hsurj u
      obtain ⟨b, rfl⟩ := hsurj v
      exact hle (f.injective.ne_iff.mp (by simpa [K3] using hadj))
  have hcopy_eq (G : SimpleGraph (Fin 3)) :
      copyCountReal K3 G = ({K3} : Set (SimpleGraph (Fin 3))).indicator (fun _ ↦ (1 : ℝ)) G := by
    by_cases hG : G = K3
    · subst hG; dsimp only [K3]
      rw [copyCount_top_self 3, Set.indicator_of_mem (Set.mem_singleton _)]
    · rw [hcopy_ne G hG, Set.indicator_of_notMem (by simpa using hG)]
  have hcard3 : (Nat.card (Fin 3)).choose 2 = 3 := by simp
  have hprob : (G(Fin 3, p)).real {K3} = (p : ℝ) ^ 3 := by
    rw [measureReal_def, binomialRandom_singleton, hcard3, htop_edge]
    simp
  have hmean : ∫ G, copyCountReal K3 G ∂G(Fin 3, p) = (p : ℝ) ^ 3 := by
    rw [show copyCountReal (V := Fin 3) K3 =
        ({K3} : Set (SimpleGraph (Fin 3))).indicator (fun _ ↦ (1 : ℝ)) from funext hcopy_eq,
      integral_indicator_const _ (measurableSet_singleton_simpleGraph K3), smul_eq_mul, mul_one,
      hprob]
  have hvar : Var[copyCountReal K3; G(Fin 3, p)] = (p : ℝ) ^ 3 * (1 - (p : ℝ) ^ 3) := by
    have hmem : MemLp (copyCountReal (V := Fin 3) K3) 2 G(Fin 3, p) :=
      memLp_of_fintype_simpleGraph _ 2 G(Fin 3, p)
    have hsq_eq : (fun G : SimpleGraph (Fin 3) ↦ copyCountReal K3 G ^ 2) = copyCountReal K3 := by
      ext G; rw [hcopy_eq G]; by_cases hG : G = K3 <;> simp [Set.indicator, hG]
    rw [variance_eq_sub hmem, Pi.pow_def, hsq_eq, hmean]
    ring
  exact ⟨hne, htop_edge, hmean, hvar,
    variance_copyCountNormalized_eq_one (variance_copyCountReal_pos hne le_rfl hp0 hp1),
    subgraphScalingPsi_pos (by norm_num) hp0 hne⟩

/-- **Sharpness Refutation of Ruciński's Even-Moment Bound without `c₀ ≤ (1 - p) * Ψ`
(under standard Lean axioms)**:
on `V = Fin 2` and `G₀ = K_2`, as `p → 0⁺`, `∫ (copyCountNormalized (Fin 2) p K_2) ^ 4` diverges to
`+∞`, so no uniform fourth-moment bound `M` holds across `0 < p < 1` when `(1 - p) * Ψ → 0`. -/
theorem not_exists_fourth_moment_copyCountNormalized_le_without_psi :
    ¬ ∃ M > 0, ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∫ G, (copyCountNormalized (Fin 2) p (⊤ : SimpleGraph (Fin 2)) G) ^ 4 ∂G(Fin 2, p) ≤ M := by
  rintro ⟨M, hM_pos, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M + 2)
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < N := by linarith
    exact_mod_cast this.le
  let p_val : ℝ := 1 / (N : ℝ)
  have hp0 : 0 < p_val := by positivity
  have hp1 : p_val < 1 := by
    dsimp only [p_val]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  let p : unitInterval := ⟨p_val, hp0.le, hp1.le⟩
  have h4 := (copyCountNormalized_top_fin_two_moments (p := p) hp0 hp1).2.2.2
  have hle := hbound p hp0 hp1
  rw [h4] at hle
  change ((1 - p_val) ^ 3 + p_val ^ 3) / (p_val * (1 - p_val)) ≤ M at hle
  have hpq_pos : 0 < p_val * (1 - p_val) := mul_pos hp0 (sub_pos.mpr hp1)
  have hnum_ge : 1 / 4 ≤ (1 - p_val) ^ 3 + p_val ^ 3 := by
    have : (1 - p_val) ^ 3 + p_val ^ 3 - 1 / 4 = 3 / 4 * (2 * p_val - 1) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * p_val - 1)]
  have hden_le : p_val * (1 - p_val) ≤ p_val := by nlinarith
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hgt : M < ((1 - p_val) ^ 3 + p_val ^ 3) / (p_val * (1 - p_val)) := by
    calc M < ((N : ℝ) - 2) / 4 := by linarith
      _ < (N : ℝ) / 4 := by linarith
      _ = (1 / 4) / p_val := by dsimp only [p_val]; field_simp [hN_ne]
      _ ≤ ((1 - p_val) ^ 3 + p_val ^ 3) / (p_val * (1 - p_val)) :=
          div_le_div₀ (by positivity) hnum_ge hpq_pos hden_le
  linarith

end BaseCasesAndSharpness

end PaperLib.SimpleGraph

end
