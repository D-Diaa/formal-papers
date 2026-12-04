/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovianEvolvingGraph.StationaryFlooding
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import TauCeti.Probability.Kernel.Invariance

/-!
# Edge-Markovian Evolving Graph Kernels, Detailed Balance, and Binomial Stationarity

This module constructs the edge-Markovian evolving graph Markov kernel on `SimpleGraph V` for any
finite vertex type `V`, parameterized by edge birth rate `p : unitInterval` and edge death rate
`q : unitInterval`:

1. **Two-state edge birth-death weights and stationary density (`SimpleGraph.edgeStationaryProb`,
   `SimpleGraph.twoStateEdgeWeight`)**: absent edges appear with probability `p`, present edges
   disappear with probability `q`, and when `0 < p + q` the unique stationary edge density is
   `p̂ = p / (p + q)`.
2. **Graph-level Markov kernel (`SimpleGraph.edgeMarkovianKernel`)**: independent product of the
   two-state birth-death transition weights over all off-diagonal unordered vertex pairs
   `OffDiagSym2 V`.
3. **Detailed balance, binomial stationarity, and ergodic uniqueness**:
   `edgeMarkovianKernel V p q` satisfies detailed balance (`Kernel.IsReversible`) and stationarity
   (`Kernel.Invariant`) with respect to the binomial random graph `G(V, edgeStationaryProb p q)`
   for all `p, q ∈ [0, 1]`. When `0 < p < 1` and `0 < q < 1`, every graph pair has strictly
   positive 1-step transition mass, making `edgeMarkovianKernel V p q` irreducible and aperiodic
   with unique stationary distribution `G(V, edgeStationaryProb p q)`. At `q = σ p`,
   `edgeMarkovianKernel V p (σ p)` specializes identically to dynamic i.i.d. `G(V, p)` sampling.

## Main declarations

* `SimpleGraph.OffDiagSym2`, `SimpleGraph.graphBoolEquiv`.
* `SimpleGraph.edgeStationaryProb`, `SimpleGraph.coe_edgeStationaryProb_of_pos`,
  `SimpleGraph.edgeStationaryProb_symm`.
* `SimpleGraph.twoStateEdgeWeight`, `SimpleGraph.edgeMarkovianWeight`,
  `SimpleGraph.edgeMarkovianPMF`, `SimpleGraph.edgeMarkovianKernel`.
* `SimpleGraph.isReversible_edgeMarkovianKernel`,
  `SimpleGraph.invariant_edgeMarkovianKernel`,
  `SimpleGraph.edgeMarkovianKernel_symm_apply`,
  `SimpleGraph.isIrreducible_edgeMarkovianKernel`,
  `SimpleGraph.isAperiodic_edgeMarkovianKernel`,
  `SimpleGraph.eq_binomialRandom_of_invariant_edgeMarkovianKernel`.
* `SimpleGraph.edgeMarkovianKernel_nontrivial_witness`: concrete `[Nontrivial]` positive witness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped BigOperators ENNReal NNReal

namespace SimpleGraph

section EdgeMarkovianKernel

/-- Off-diagonal unordered vertex pairs `{e : Sym2 V // ¬ e.IsDiag}`. -/
abbrev OffDiagSym2 (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- Edge-indicator representation of `G : SimpleGraph V` on `OffDiagSym2 V`. -/
noncomputable def graphToBool {V : Type*} (G : SimpleGraph V) (e : OffDiagSym2 V) : Bool :=
  by classical exact decide (e.1 ∈ G.edgeSet)

/-- Reconstruction of a `SimpleGraph V` from its off-diagonal `Bool` indicator function. -/
def boolToGraph {V : Type*} (f : OffDiagSym2 V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}

/-- Canonical bijection `SimpleGraph V ≃ (OffDiagSym2 V → Bool)`. -/
noncomputable def graphBoolEquiv (V : Type*) : SimpleGraph V ≃ (OffDiagSym2 V → Bool) where
  toFun := graphToBool
  invFun := boolToGraph
  left_inv G := by
    have heq : {e : Sym2 V | ∃ h : ¬ e.IsDiag, graphToBool G ⟨e, h⟩ = true} = G.edgeSet := by
      ext e
      simp only [Set.mem_ofPred_eq, graphToBool]
      classical
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨G.not_isDiag_of_mem_edgeSet he, he⟩⟩
    rw [boolToGraph, heq, fromEdgeSet_edgeSet]
  right_inv f := by
    funext ⟨e, he⟩
    simp only [graphToBool, boolToGraph, edgeSet_fromEdgeSet]
    classical
    cases hf : f ⟨e, he⟩ <;> simp [he, hf]

/-- Stationary edge density `p̂ = p / (p + q)` in `[0, 1]` for birth rate `p` and death rate `q`
(`0` in the degenerate absorbing case `p = q = 0`). -/
noncomputable def edgeStationaryProb (p q : unitInterval) : unitInterval :=
  if h : (p : ℝ) + (q : ℝ) = 0 then 0
  else ⟨(p : ℝ) / ((p : ℝ) + (q : ℝ)), by
    have hpos : 0 < (p : ℝ) + (q : ℝ) :=
      lt_of_le_of_ne (add_nonneg p.2.1 q.2.1) (Ne.symm h)
    exact ⟨div_nonneg p.2.1 hpos.le, div_le_one_of_le₀ (by linarith [q.2.1]) hpos.le⟩⟩

/-- Definitional unfolding of `SimpleGraph.edgeStationaryProb`. -/
theorem edgeStationaryProb_def (p q : unitInterval) :
    edgeStationaryProb p q =
      if h : (p : ℝ) + (q : ℝ) = 0 then 0
      else ⟨(p : ℝ) / ((p : ℝ) + (q : ℝ)),
        ⟨div_nonneg p.2.1
            (lt_of_le_of_ne (add_nonneg p.2.1 q.2.1) (Ne.symm h)).le,
          div_le_one_of_le₀ (by linarith [q.2.1])
            (lt_of_le_of_ne (add_nonneg p.2.1 q.2.1) (Ne.symm h)).le⟩⟩ := rfl

/-- When `0 < p + q`, `(edgeStationaryProb p q : ℝ) = p / (p + q)`. -/
theorem coe_edgeStationaryProb_of_pos {p q : unitInterval} (h : 0 < (p : ℝ) + (q : ℝ)) :
    (edgeStationaryProb p q : ℝ) = (p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
  simp [edgeStationaryProb_def, h.ne']

/-- When `0 < p + q`, `(σ (edgeStationaryProb p q) : ℝ) = q / (p + q)`. -/
theorem coe_symm_edgeStationaryProb_of_pos {p q : unitInterval} (h : 0 < (p : ℝ) + (q : ℝ)) :
    (σ (edgeStationaryProb p q) : ℝ) = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
  rw [coe_symm_eq, coe_edgeStationaryProb_of_pos h]
  field_simp [h.ne']
  ring

/-- At `q = σ p` (`q = 1 - p`), `edgeStationaryProb p (σ p) = p`. -/
@[simp]
theorem edgeStationaryProb_symm (p : unitInterval) :
    edgeStationaryProb p (σ p) = p := by
  ext
  have hsum : (p : ℝ) + (σ p : ℝ) = 1 := by rw [coe_symm_eq]; ring
  rw [coe_edgeStationaryProb_of_pos (by linarith), hsum, div_one]

/-- Two-state edge birth-death transition weight in `ℝ≥0∞`:
absent (`false`) flips to `true` with weight `p` and stays `false` with `1 - p`;
present (`true`) flips to `false` with weight `q` and stays `true` with `1 - q`. -/
noncomputable def twoStateEdgeWeight (p q : unitInterval) : Bool → Bool → ℝ≥0∞
  | false, false => (toNNReal (σ p) : ℝ≥0∞)
  | false, true => (toNNReal p : ℝ≥0∞)
  | true, false => (toNNReal q : ℝ≥0∞)
  | true, true => (toNNReal (σ q) : ℝ≥0∞)

/-- Row-sum normalization `twoStateEdgeWeight p q b false + twoStateEdgeWeight p q b true = 1`. -/
@[simp]
theorem twoStateEdgeWeight_row_sum (p q : unitInterval) (b : Bool) :
    twoStateEdgeWeight p q b false + twoStateEdgeWeight p q b true = 1 := by
  cases b <;>
    { simp only [twoStateEdgeWeight, ← ENNReal.coe_add, ENNReal.coe_eq_one]
      ext
      simp only [NNReal.coe_add, NNReal.coe_one, coe_toNNReal, coe_symm_eq]
      ring }

/-- Single-edge stationary weight `π₁ b` (`p̂` at `true`, `1 - p̂` at `false`). -/
noncomputable def singleEdgeStatWeight (r : unitInterval) (b : Bool) : ℝ≥0∞ :=
  if b then (toNNReal r : ℝ≥0∞) else (toNNReal (σ r) : ℝ≥0∞)

/-- Two-state detailed balance identity with respect to `edgeStationaryProb p q`. -/
theorem singleEdgeStatWeight_mul_twoStateEdgeWeight (p q : unitInterval) (x y : Bool) :
    singleEdgeStatWeight (edgeStationaryProb p q) x * twoStateEdgeWeight p q x y =
      singleEdgeStatWeight (edgeStationaryProb p q) y * twoStateEdgeWeight p q y x := by
  cases x <;> cases y
  · rfl
  · simp only [singleEdgeStatWeight, twoStateEdgeWeight, Bool.false_eq_true, ↓reduceIte,
      ← ENNReal.coe_mul]
    congr 1
    ext
    simp only [NNReal.coe_mul, coe_toNNReal]
    by_cases h0 : (p : ℝ) + (q : ℝ) = 0
    · have hp0 : (p : ℝ) = 0 := by linarith [p.2.1, q.2.1]
      have hq0 : (q : ℝ) = 0 := by linarith [p.2.1, q.2.1]
      simp [edgeStationaryProb_def, hp0, hq0]
    · have hpos : 0 < (p : ℝ) + (q : ℝ) :=
        lt_of_le_of_ne (add_nonneg p.2.1 q.2.1) (Ne.symm h0)
      rw [coe_edgeStationaryProb_of_pos hpos, coe_symm_edgeStationaryProb_of_pos hpos]
      ring
  · simp only [singleEdgeStatWeight, twoStateEdgeWeight, Bool.false_eq_true, ↓reduceIte,
      ← ENNReal.coe_mul]
    congr 1
    ext
    simp only [NNReal.coe_mul, coe_toNNReal]
    by_cases h0 : (p : ℝ) + (q : ℝ) = 0
    · have hp0 : (p : ℝ) = 0 := by linarith [p.2.1, q.2.1]
      have hq0 : (q : ℝ) = 0 := by linarith [p.2.1, q.2.1]
      simp [edgeStationaryProb_def, hp0, hq0]
    · have hpos : 0 < (p : ℝ) + (q : ℝ) :=
        lt_of_le_of_ne (add_nonneg p.2.1 q.2.1) (Ne.symm h0)
      rw [coe_edgeStationaryProb_of_pos hpos, coe_symm_edgeStationaryProb_of_pos hpos]
      ring
  · rfl

/-- Full finset of all off-diagonal unordered vertex pairs on a finite vertex type `V`. -/
noncomputable def offDiagFinset (V : Type*) [Fintype V] : Finset (OffDiagSym2 V) :=
  by classical exact Finset.univ

/-- Graph-to-graph transition weight of the edge-Markovian process on `SimpleGraph V`. -/
noncomputable def edgeMarkovianWeight (V : Type*) [Fintype V] (p q : unitInterval)
    (G H : SimpleGraph V) : ℝ≥0∞ :=
  ∏ e ∈ offDiagFinset V, twoStateEdgeWeight p q (graphToBool G e) (graphToBool H e)

/-- Definitional unfolding of `SimpleGraph.edgeMarkovianWeight`. -/
theorem edgeMarkovianWeight_def (V : Type*) [Fintype V] (p q : unitInterval)
    (G H : SimpleGraph V) :
    edgeMarkovianWeight V p q G H =
      ∏ e ∈ offDiagFinset V,
        twoStateEdgeWeight p q (graphToBool G e) (graphToBool H e) := rfl

private lemma sum_prod_graphToBool {V : Type*} [Fintype V] (M : OffDiagSym2 V → Bool → ℝ≥0∞) :
    ∑' H : SimpleGraph V, (∏ e ∈ offDiagFinset V, M e (graphToBool H e)) =
      ∏ e ∈ offDiagFinset V, (M e false + M e true) := by
  classical
  let _ : Fintype (SimpleGraph V) :=
    Fintype.ofEquiv (OffDiagSym2 V → Bool) (graphBoolEquiv V).symm
  rw [tsum_fintype, ← Equiv.sum_comp (graphBoolEquiv V).symm
    (fun H : SimpleGraph V ↦ ∏ e ∈ offDiagFinset V, M e (graphToBool H e))]
  have hcongr : ∀ f : OffDiagSym2 V → Bool,
      (∏ e ∈ offDiagFinset V, M e (graphToBool ((graphBoolEquiv V).symm f) e)) =
        ∏ e : OffDiagSym2 V, M e (f e) := by
    intro f
    have hright : graphToBool ((graphBoolEquiv V).symm f) = f := (graphBoolEquiv V).right_inv f
    rw [hright]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext e
    simp [offDiagFinset]
  simp_rw [hcongr]
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr ?_ fun e _ ↦ by simp [add_comm]
  ext e
  simp [offDiagFinset]

/-- Every row of `edgeMarkovianWeight V p q` sums to `1`. -/
theorem tsum_edgeMarkovianWeight (V : Type*) [Fintype V] (p q : unitInterval)
    (G : SimpleGraph V) :
    ∑' H : SimpleGraph V, edgeMarkovianWeight V p q G H = 1 := by
  simp_rw [edgeMarkovianWeight_def]
  rw [sum_prod_graphToBool]
  simp

/-- Row transition `PMF` of the edge-Markovian process from `G : SimpleGraph V`. -/
noncomputable def edgeMarkovianPMF (V : Type*) [Fintype V] (p q : unitInterval)
    (G : SimpleGraph V) : PMF (SimpleGraph V) :=
  ⟨edgeMarkovianWeight V p q G,
    CompleteLattice.summable.hasSum_iff.mpr (tsum_edgeMarkovianWeight V p q G)⟩

/-- **Edge-Markovian transition kernel** on `SimpleGraph V` for birth rate `p` and death rate
`q`. -/
noncomputable def edgeMarkovianKernel (V : Type*) [Fintype V] (p q : unitInterval) :
    Kernel (SimpleGraph V) (SimpleGraph V) :=
  Kernel.ofPMF (edgeMarkovianPMF V p q)

/-- Definitional unfolding of `SimpleGraph.edgeMarkovianKernel`. -/
theorem edgeMarkovianKernel_def (V : Type*) [Fintype V] (p q : unitInterval) :
    edgeMarkovianKernel V p q = Kernel.ofPMF (edgeMarkovianPMF V p q) := rfl

/-- `edgeMarkovianKernel V p q` is a Markov kernel. -/
instance instIsMarkovKernelEdgeMarkovian (V : Type*) [Fintype V] (p q : unitInterval) :
    IsMarkovKernel (edgeMarkovianKernel V p q) := by
  rw [edgeMarkovianKernel_def]
  infer_instance

/-- Singleton transition mass `(edgeMarkovianKernel V p q) G {H}` equals
`edgeMarkovianWeight V p q G H`. -/
@[simp]
theorem edgeMarkovianKernel_apply_singleton {V : Type*} [Fintype V] (p q : unitInterval)
    (G H : SimpleGraph V) :
    edgeMarkovianKernel V p q G {H} = edgeMarkovianWeight V p q G H := by
  rw [edgeMarkovianKernel_def, Kernel.ofPMF_apply_singleton]
  rfl

private lemma binomialRandom_singleton_eq_prod {V : Type*} [Fintype V] (r : unitInterval)
    (G : SimpleGraph V) :
    G(V, r) {G} = ∏ e ∈ offDiagFinset V, singleEdgeStatWeight r (graphToBool G e) := by
  classical
  let T : Finset (OffDiagSym2 V) := (offDiagFinset V).filter fun e ↦ graphToBool G e = true
  let F : Finset (OffDiagSym2 V) := (offDiagFinset V).filter fun e ↦ graphToBool G e = false
  have hpart : offDiagFinset V = T ∪ F := by
    ext e; cases h : graphToBool G e <;> simp [T, F, h]
  have hdisj : Disjoint T F := Finset.disjoint_left.mpr fun e hT hF ↦ by
    have h1 := (Finset.mem_filter.mp hT).2
    have h2 := (Finset.mem_filter.mp hF).2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hprodT :
      ∏ e ∈ T, singleEdgeStatWeight r (graphToBool G e) = (toNNReal r : ℝ≥0∞) ^ T.card := by
    calc ∏ e ∈ T, singleEdgeStatWeight r (graphToBool G e)
        = ∏ _e ∈ T, (toNNReal r : ℝ≥0∞) := Finset.prod_congr rfl fun e he ↦ by
          simp [(Finset.mem_filter.mp he).2, singleEdgeStatWeight]
      _ = (toNNReal r : ℝ≥0∞) ^ T.card := by simp
  have hprodF : ∏ e ∈ F, singleEdgeStatWeight r (graphToBool G e) =
      (toNNReal (σ r) : ℝ≥0∞) ^ F.card := by
    calc ∏ e ∈ F, singleEdgeStatWeight r (graphToBool G e)
        = ∏ _e ∈ F, (toNNReal (σ r) : ℝ≥0∞) := Finset.prod_congr rfl fun e he ↦ by
          simp [(Finset.mem_filter.mp he).2, singleEdgeStatWeight]
      _ = (toNNReal (σ r) : ℝ≥0∞) ^ F.card := by simp
  have hcard_all : (offDiagFinset V).card = (Fintype.card V).choose 2 := by
    have heq : (offDiagFinset V).card = Fintype.card (OffDiagSym2 V) := by
      simp [offDiagFinset]
    rw [heq]
    have hdiag_compl : Fintype.card (OffDiagSym2 V) =
        Fintype.card (Sym2.diagSetᶜ : Set (Sym2 V)) :=
      Fintype.card_congr (Equiv.ofBijective (fun x ↦ ⟨x.1, x.2⟩) ⟨fun a b h ↦ Subtype.ext
        (congrArg Subtype.val h), fun y ↦ ⟨⟨y.1, y.2⟩, rfl⟩⟩)
    rw [hdiag_compl, Sym2.card_diagSet_compl]
  have hcardT : T.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e _ ↦ e.1)
      (fun e he ↦ by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        simpa [graphToBool] using h)
      (fun a b _ _ hab ↦ Subtype.ext hab)
      (fun e he ↦ ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, by
        simp [T, offDiagFinset, graphToBool, he], rfl⟩)
  have hcardF : F.card = (Nat.card V).choose 2 - G.edgeSet.ncard := by
    have hsum : T.card + F.card = (offDiagFinset V).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    rw [Nat.card_eq_fintype_card, ← hcard_all, ← hcardT]
    omega
  rw [binomialRandom_singleton, hpart, Finset.prod_union hdisj, hprodT, hprodF, hcardT, hcardF]

/-- **Detailed balance of `edgeMarkovianKernel`**: `edgeMarkovianKernel V p q` is reversible with
respect to the binomial random graph `G(V, edgeStationaryProb p q)` for all `p, q ∈ [0, 1]`. -/
theorem isReversible_edgeMarkovianKernel (V : Type*) [Fintype V] (p q : unitInterval) :
    (edgeMarkovianKernel V p q).IsReversible G(V, edgeStationaryProb p q) := by
  rw [Kernel.isReversible_iff_singleton]
  intro G H
  rw [binomialRandom_singleton_eq_prod, binomialRandom_singleton_eq_prod,
    edgeMarkovianKernel_apply_singleton, edgeMarkovianKernel_apply_singleton,
    edgeMarkovianWeight_def, edgeMarkovianWeight_def, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ singleEdgeStatWeight_mul_twoStateEdgeWeight p q _ _

/-- **Binomial stationarity of `edgeMarkovianKernel`**: the binomial random graph
`G(V, edgeStationaryProb p q)` is invariant under `edgeMarkovianKernel V p q` for all
`p, q ∈ [0, 1]`. -/
theorem invariant_edgeMarkovianKernel (V : Type*) [Fintype V] (p q : unitInterval) :
    (edgeMarkovianKernel V p q).Invariant G(V, edgeStationaryProb p q) :=
  (isReversible_edgeMarkovianKernel V p q).invariant

/-- Dynamic Erdős–Rényi specialization: when `q = σ p` (`q = 1 - p`), every state transitions in
one step directly to `G(V, p)`. -/
@[simp]
theorem edgeMarkovianKernel_symm_apply {V : Type*} [Fintype V] (p : unitInterval)
    (G : SimpleGraph V) :
    edgeMarkovianKernel V p (σ p) G = G(V, p) := by
  refine Measure.ext_iff_singleton.mpr fun H ↦ ?_
  rw [edgeMarkovianKernel_apply_singleton, binomialRandom_singleton_eq_prod,
    edgeMarkovianWeight_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases graphToBool G e <;> cases graphToBool H e <;>
    simp [twoStateEdgeWeight, singleEdgeStatWeight]

/-- Strict positivity of every 1-step graph-to-graph transition probability when `0 < p < 1` and
`0 < q < 1`. -/
theorem edgeMarkovianKernel_apply_singleton_pos {V : Type*} [Fintype V] {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (G H : SimpleGraph V) :
    0 < edgeMarkovianKernel V p q G {H} := by
  rw [edgeMarkovianKernel_apply_singleton, edgeMarkovianWeight_def]
  suffices hne : (∏ e ∈ offDiagFinset V,
      twoStateEdgeWeight p q (graphToBool G e) (graphToBool H e)) ≠ 0 from pos_iff_ne_zero.mpr hne
  rw [Finset.prod_ne_zero_iff]
  intro e _
  cases graphToBool G e <;> cases graphToBool H e <;>
    simp only [twoStateEdgeWeight, ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_inj,
      NNReal.coe_zero, coe_toNNReal, coe_symm_eq] <;>
    linarith

/-- Irreducibility of `edgeMarkovianKernel V p q` when `0 < p < 1` and `0 < q < 1`. -/
theorem isIrreducible_edgeMarkovianKernel {V : Type*} [Fintype V] {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Kernel.IsIrreducible Measure.count (edgeMarkovianKernel V p q) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro G H
  exact Kernel.reaches_of_pos (edgeMarkovianKernel_apply_singleton_pos hp0 hp1 hq0 hq1 G H)

/-- Aperiodicity of `edgeMarkovianKernel V p q` when `0 < p < 1` and `0 < q < 1`. -/
theorem isAperiodic_edgeMarkovianKernel {V : Type*} [Fintype V] {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (edgeMarkovianKernel V p q).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro G
  refine Nat.dvd_one.mp (Kernel.period_dvd_of_mem_returnLengths ?_)
  rw [Kernel.mem_returnLengths, pow_one]
  exact ⟨Nat.one_pos, edgeMarkovianKernel_apply_singleton_pos hp0 hp1 hq0 hq1 G G⟩

/-- **Unique stationarity of `G(V, edgeStationaryProb p q)`**: when `0 < p < 1` and `0 < q < 1`,
`G(V, edgeStationaryProb p q)` is the unique invariant probability measure of
`edgeMarkovianKernel V p q`. -/
theorem eq_binomialRandom_of_invariant_edgeMarkovianKernel {V : Type*} [Fintype V]
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hμ : (edgeMarkovianKernel V p q).Invariant μ) :
    μ = G(V, edgeStationaryProb p q) := by
  let _ := isIrreducible_edgeMarkovianKernel (V := V) hp0 hp1 hq0 hq1
  exact eq_of_invariant_of_isIrreducible_of_isAperiodic
    (isAperiodic_edgeMarkovianKernel hp0 hp1 hq0 hq1) hμ
    (invariant_edgeMarkovianKernel V p q)

/-- Concrete `[Nontrivial]` witness: on any nontrivial finite vertex type `V`, the symmetric
edge-Markovian kernel at `p = q = 1 / 2` has distinct edgeless and complete graph states (`⊥ ≠ ⊤`)
and unique stationary distribution `G(V, 1 / 2)`. -/
theorem edgeMarkovianKernel_nontrivial_witness {V : Type*} [Fintype V] [Nontrivial V] :
    (⊥ : SimpleGraph V) ≠ (⊤ : SimpleGraph V) ∧
      ∃ p : unitInterval, (p : ℝ) = 1 / 2 ∧
        (edgeMarkovianKernel V p p).Invariant G(V, p) ∧
        ∀ μ : Measure (SimpleGraph V), IsProbabilityMeasure μ →
          (edgeMarkovianKernel V p p).Invariant μ → μ = G(V, p) := by
  refine ⟨bot_ne_top, ?_⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp_lt1 : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hp_eq : edgeStationaryProb p p = p := by
    ext
    rw [coe_edgeStationaryProb_of_pos (add_pos hp_pos hp_pos)]
    change (1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2
    norm_num
  refine ⟨p, rfl, ?_, fun μ hprob hμ ↦ ?_⟩
  · have hinv := invariant_edgeMarkovianKernel V p p
    rwa [hp_eq] at hinv
  · rw [← hp_eq]
    exact @eq_binomialRandom_of_invariant_edgeMarkovianKernel V _ p p
      hp_pos hp_lt1 hp_pos hp_lt1 μ hprob hμ

end EdgeMarkovianKernel

end SimpleGraph
