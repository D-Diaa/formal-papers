module

public import PaperLib.Probability.Combinatorics.StochasticBlockModel.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.ConditionalProbability

/-!
# Motif Expectations and Cross-Moments in Symmetric Stochastic Block Models

This module develops reusable moment and cross-moment formulas for subgraph motif statistics in
symmetric stochastic block models (`PaperLib.SimpleGraph.sbmMeasure`):

1. **Quasi-centered edge variables and variance parameters**:
   `PaperLib.SimpleGraph.sbmCenteredEdge` ($Y_e(G) = \mathbf{1}_{e \in E(G)} - q$),
   between-community variance `PaperLib.SimpleGraph.sbmBetweenVar` ($\bar q = q(1 - q)$), and
   within-community variance `PaperLib.SimpleGraph.sbmWithinVar`
   ($\bar p = \bar q + (p - q)(1 - 2q) = p(1 - p) + (p - q)^2$), together with positivity,
   monotonicity, and the universal upper bound $\bar p \le 2\max(\bar q, p - q)$ for $q \le p$.
2. **Inhomogeneous and SBM product expectations**: exact expectation of
   $\bigl(\prod_{e \in A} Y_e\bigr)\bigl(\prod_{e \in B} Y_e^2\bigr)$ for disjoint non-diagonal
   edge finsets $A, B$ under `SimpleGraph.inhomogeneousRandomMeasure` and conditional SBM laws
   given latent labels $z$.
3. **Subgraph motif polynomials and cross-moments**: `PaperLib.SimpleGraph.sbmMotifProd`
   ($P_{H, \pi}$) and `PaperLib.SimpleGraph.sbmMotifSum` ($\sum_{\pi \in S} P_{H, \pi}$), exact
   first moments under $\mathbb{P}_{ij}$ and $\mathbb{P}_{\not ij}$ for connected motifs $H$, and
   exact cross-moment expansion of $P_{H, \pi_1} P_{H, \pi_2}$ over symmetric-difference and
   intersection edges.

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.sbmCenteredEdge`, `PaperLib.SimpleGraph.sbmBetweenVar`,
  `PaperLib.SimpleGraph.sbmWithinVar`, `PaperLib.SimpleGraph.sbmSameLabel`,
  `PaperLib.SimpleGraph.sbmMappedEdges`, `PaperLib.SimpleGraph.sbmMotifProd`,
  `PaperLib.SimpleGraph.sbmMotifSum`:
  quasi-centered edge variables, between- and within-community variance parameters, shared-label
  pair predicate, mapped motif edge finset, motif product polynomial, and motif sum.

## Main results

- `PaperLib.SimpleGraph.sbmCenteredEdge_def`, `PaperLib.SimpleGraph.sbmCenteredEdge_of_mem`,
  `PaperLib.SimpleGraph.sbmCenteredEdge_of_notMem`,
  `PaperLib.SimpleGraph.abs_sbmCenteredEdge_le_one`,
  `PaperLib.SimpleGraph.sbmBetweenVar_def`, `PaperLib.SimpleGraph.sbmBetweenVar_nonneg`,
  `PaperLib.SimpleGraph.sbmBetweenVar_pos`, `PaperLib.SimpleGraph.sbmWithinVar_def`,
  `PaperLib.SimpleGraph.sbmWithinVar_eq_mul_add`, `PaperLib.SimpleGraph.sbmWithinVar_nonneg`,
  `PaperLib.SimpleGraph.sq_sub_le_sbmWithinVar`,
  `PaperLib.SimpleGraph.sbmWithinVar_pos_of_ne`,
  `PaperLib.SimpleGraph.sbmBetweenVar_le_sbmWithinVar`,
  `PaperLib.SimpleGraph.sbmBetweenVar_lt_sbmWithinVar`,
  `PaperLib.SimpleGraph.sbmWithinVar_le_two_max`.
- `PaperLib.SimpleGraph.integral_prod_ite_inhomogeneousRandomMeasure`,
  `PaperLib.SimpleGraph.integral_prod_sbmCenteredEdge_inhomogeneous`,
  `PaperLib.SimpleGraph.sbmSameLabel_mk`,
  `PaperLib.SimpleGraph.instDecidablePredSbmSameLabel`,
  `PaperLib.SimpleGraph.integral_prod_sbmCenteredEdge_cond_label`.
- `PaperLib.SimpleGraph.sbmMappedEdges_def`, `PaperLib.SimpleGraph.mem_sbmMappedEdges_iff`,
  `PaperLib.SimpleGraph.card_sbmMappedEdges`,
  `PaperLib.SimpleGraph.not_isDiag_of_mem_sbmMappedEdges`,
  `PaperLib.SimpleGraph.mem_sbmMappedEdges_block_props`,
  `PaperLib.SimpleGraph.sbmMotifProd_def`, `PaperLib.SimpleGraph.sbmMotifSum_def`,
  `PaperLib.SimpleGraph.sbmMotifProd_eq_prod_mappedEdges`,
  `PaperLib.SimpleGraph.sbmMotifProd_mul_sbmMotifProd`,
  `PaperLib.SimpleGraph.card_symmDiff_add_two_mul_card_inter_sbmMappedEdges`,
  `PaperLib.SimpleGraph.forall_sbmSameLabel_iff_const_of_connected`,
  `PaperLib.SimpleGraph.integral_sbmMotifProd_cond_label`,
  `PaperLib.SimpleGraph.integral_sbmMotifProd_cond_same`,
  `PaperLib.SimpleGraph.integral_sbmMotifProd_cond_ne`,
  `PaperLib.SimpleGraph.integral_sbmMotifSum_cond_same`,
  `PaperLib.SimpleGraph.integral_sbmMotifSum_cond_ne`,
  `PaperLib.SimpleGraph.integral_sbmMotifProd_mul_cond_label`.

## References

- E. Abbe, *Community Detection and Stochastic Block Models*, Foundations and Trends in
  Communications and Information Theory 14 (2018), Now Publishers,
  doi:10.1561/9781680834772.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000,
  doi:10.1002/0471722154.
- P. J. Bickel, A. Chen, and E. Levina, *The method of moments and degree distributions for
  network models*, The Annals of Statistics 39 (2011), 2280–2301, doi:10.1214/11-aos904.
- A. Decelle, F. Krzakala, C. Moore, and L. Zdeborová, *Asymptotic analysis of the stochastic
  block model for modular networks and its algorithmic applications*, Physical Review E 84 (2011),
  066106, doi:10.1103/physreve.84.066106.
- E. Mossel, J. Neeman, and A. Sly, *Reconstruction and estimation in the planted partition model*,
  Probability Theory and Related Fields 162 (2014), 431–461, doi:10.1007/s00440-014-0576-6.
- P. Erdős and A. Rényi, *On the evolution of random graphs*, in *The Structure and Dynamics of
  Networks*, Princeton University Press, 2011, 38–82, doi:10.1515/9781400841356.38.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory symmDiff

/-! ### 1. Quasi-centered SBM edge variables and variance parameters -/

section CenteredEdgeAndVariance

/-- Quasi-centered adjacency entry `Y_e(G) = 1_{e ∈ E(G)} - q` at baseline probability `q`. -/
@[expose]
noncomputable def sbmCenteredEdge {V : Type*} (q : unitInterval) (e : Sym2 V)
    (G : SimpleGraph V) : ℝ :=
  G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e - (q : ℝ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmCenteredEdge`. -/
theorem sbmCenteredEdge_def {V : Type*} (q : unitInterval) (e : Sym2 V) (G : SimpleGraph V) :
    sbmCenteredEdge q e G = G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e - (q : ℝ) := rfl

/-- Value of `sbmCenteredEdge q e G` on a present edge `e ∈ G.edgeSet`. -/
@[simp]
theorem sbmCenteredEdge_of_mem {V : Type*} (q : unitInterval) {e : Sym2 V} {G : SimpleGraph V}
    (he : e ∈ G.edgeSet) :
    sbmCenteredEdge q e G = 1 - (q : ℝ) := by
  simp [sbmCenteredEdge_def, he]

/-- Value of `sbmCenteredEdge q e G` on an absent edge `e ∉ G.edgeSet`. -/
@[simp]
theorem sbmCenteredEdge_of_notMem {V : Type*} (q : unitInterval) {e : Sym2 V} {G : SimpleGraph V}
    (he : e ∉ G.edgeSet) :
    sbmCenteredEdge q e G = -(q : ℝ) := by
  simp [sbmCenteredEdge_def, he]

/-- Every quasi-centered edge variable satisfies `|Y_e(G)| ≤ 1`. -/
theorem abs_sbmCenteredEdge_le_one {V : Type*} (q : unitInterval) (e : Sym2 V)
    (G : SimpleGraph V) :
    |sbmCenteredEdge q e G| ≤ 1 := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  by_cases he : e ∈ G.edgeSet
  · rw [sbmCenteredEdge_of_mem q he, abs_of_nonneg (by linarith)]
    linarith
  · rw [sbmCenteredEdge_of_notMem q he, abs_neg, abs_of_nonneg hq0]
    exact hq1

/-- Between-community Bernoulli variance `q̄ = q(1 - q)` of `sbmCenteredEdge`. -/
@[expose]
def sbmBetweenVar (q : unitInterval) : ℝ :=
  (q : ℝ) * (1 - (q : ℝ))

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmBetweenVar`. -/
theorem sbmBetweenVar_def (q : unitInterval) :
    sbmBetweenVar q = (q : ℝ) * (1 - (q : ℝ)) := rfl

/-- Between-community variance `q̄ = q(1 - q)` is nonnegative. -/
theorem sbmBetweenVar_nonneg (q : unitInterval) : 0 ≤ sbmBetweenVar q :=
  mul_nonneg q.2.1 (sub_nonneg.mpr q.2.2)

/-- Between-community variance `q̄ = q(1 - q)` is strictly positive when `0 < q < 1`. -/
theorem sbmBetweenVar_pos {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    0 < sbmBetweenVar q :=
  mul_pos hq0 (sub_pos.mpr hq1)

/-- Within-community second moment `p̄ = q̄ + (p - q)(1 - 2q)` of `sbmCenteredEdge`. -/
@[expose]
def sbmWithinVar (p q : unitInterval) : ℝ :=
  sbmBetweenVar q + ((p : ℝ) - (q : ℝ)) * (1 - 2 * (q : ℝ))

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmWithinVar`. -/
theorem sbmWithinVar_def (p q : unitInterval) :
    sbmWithinVar p q = sbmBetweenVar q + ((p : ℝ) - (q : ℝ)) * (1 - 2 * (q : ℝ)) := rfl

/-- Exact decomposition `p̄ = p(1 - p) + (p - q)^2`. -/
theorem sbmWithinVar_eq_mul_add (p q : unitInterval) :
    sbmWithinVar p q = (p : ℝ) * (1 - (p : ℝ)) + ((p : ℝ) - (q : ℝ)) ^ 2 := by
  rw [sbmWithinVar_def, sbmBetweenVar_def]
  ring

/-- Within-community second moment `p̄` is nonnegative. -/
theorem sbmWithinVar_nonneg (p q : unitInterval) : 0 ≤ sbmWithinVar p q := by
  rw [sbmWithinVar_eq_mul_add]
  exact add_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (sq_nonneg _)

/-- Signal-squared lower bound `(p - q)^2 ≤ p̄`. -/
theorem sq_sub_le_sbmWithinVar (p q : unitInterval) :
    ((p : ℝ) - (q : ℝ)) ^ 2 ≤ sbmWithinVar p q := by
  rw [sbmWithinVar_eq_mul_add]
  linarith [mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]

/-- Within-community second moment `p̄` is strictly positive whenever `p ≠ q`. -/
theorem sbmWithinVar_pos_of_ne {p q : unitInterval} (hpq : p ≠ q) :
    0 < sbmWithinVar p q := by
  have hne : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hpq)
  have hsq : 0 < ((p : ℝ) - (q : ℝ)) ^ 2 := sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le hsq (sq_sub_le_sbmWithinVar p q)

/-- Monotonicity `q̄ ≤ p̄` when `q ≤ p` and `q ≤ 1 / 2`. -/
theorem sbmBetweenVar_le_sbmWithinVar {p q : unitInterval}
    (hqp : (q : ℝ) ≤ (p : ℝ)) (hq : (q : ℝ) ≤ 1 / 2) :
    sbmBetweenVar q ≤ sbmWithinVar p q := by
  rw [sbmWithinVar_def]
  linarith [mul_nonneg (sub_nonneg.mpr hqp) (show 0 ≤ 1 - 2 * (q : ℝ) by linarith)]

/-- Strict inequality `q̄ < p̄` when `q < p` and `q < 1 / 2`. -/
theorem sbmBetweenVar_lt_sbmWithinVar {p q : unitInterval}
    (hqp : (q : ℝ) < (p : ℝ)) (hq : (q : ℝ) < 1 / 2) :
    sbmBetweenVar q < sbmWithinVar p q := by
  rw [sbmWithinVar_def]
  linarith [mul_pos (sub_pos.mpr hqp) (show 0 < 1 - 2 * (q : ℝ) by linarith)]

/-- Universal upper bound `p̄ ≤ 2 * max q̄ (p - q)` whenever `q ≤ p`. -/
theorem sbmWithinVar_le_two_max {p q : unitInterval} (hqp : (q : ℝ) ≤ (p : ℝ)) :
    sbmWithinVar p q ≤ 2 * max (sbmBetweenVar q) ((p : ℝ) - (q : ℝ)) := by
  rw [sbmWithinVar_def]
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have h1 : sbmBetweenVar q ≤ max (sbmBetweenVar q) ((p : ℝ) - (q : ℝ)) := le_max_left _ _
  have h2 : (p : ℝ) - (q : ℝ) ≤ max (sbmBetweenVar q) ((p : ℝ) - (q : ℝ)) := le_max_right _ _
  by_cases hhalf : (q : ℝ) ≤ 1 / 2
  · have hmul : ((p : ℝ) - (q : ℝ)) * (1 - 2 * (q : ℝ)) ≤ (p : ℝ) - (q : ℝ) := by
      nlinarith
    linarith
  · push Not at hhalf
    have hmul : ((p : ℝ) - (q : ℝ)) * (1 - 2 * (q : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqp) (by linarith)
    linarith [le_trans (sbmBetweenVar_nonneg q) h1]

end CenteredEdgeAndVariance

/-! ### 2. Inhomogeneous and SBM product expectations of quasi-centered edges -/

section ProductExpectations

private lemma filter_nonDiag_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [Fintype G.edgeSet] :
    (nonDiagSym2Finset V).filter (· ∈ G.edgeSet) = G.edgeFinset := by
  ext e
  simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

private noncomputable def graphEquivNonDiagPowerset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V).powerset where
  toFun G :=
    let _ := Classical.decPred (· ∈ G.edgeSet)
    ⟨G.edgeFinset, Finset.mem_powerset.mpr fun e he ↦
      mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))⟩
  invFun E := fromEdgeSet (E.1 : Set (Sym2 V))
  left_inv G := by classical simp
  right_inv E := Subtype.ext <| by
    classical
    ext e
    simp only [mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, by
      simpa using mem_nonDiagSym2Finset_iff.mp (Finset.mem_powerset.mp E.2 he)⟩⟩

/-- Exact expectation of an edge-factored observable under `inhomogeneousRandomMeasure V ρ`. -/
theorem integral_prod_ite_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] (ρ : Sym2 V → unitInterval)
    (a b : Sym2 V → ℝ) :
    ∫ G, (∏ e ∈ nonDiagSym2Finset V,
        @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e))
      ∂(inhomogeneousRandomMeasure V ρ) =
      ∏ e ∈ nonDiagSym2Finset V, ((ρ e : ℝ) * a e + (1 - (ρ e : ℝ)) * b e) := by
  classical
  rw [integral_inhomogeneousRandomMeasure]
  have hterm : ∀ G : SimpleGraph V,
      inhomogeneousWeight ρ G *
        (∏ e ∈ nonDiagSym2Finset V,
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
        ∏ e ∈ nonDiagSym2Finset V,
          if e ∈ G.edgeSet then (ρ e : ℝ) * a e else (1 - (ρ e : ℝ)) * b e := by
    intro G
    rw [inhomogeneousWeight_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ G.edgeSet <;> simp [he]
  simp_rw [hterm]
  rw [Finset.prod_add]
  refine (Fintype.sum_equiv (graphEquivNonDiagPowerset V) _
    (fun E : (nonDiagSym2Finset V).powerset ↦
      (∏ e ∈ E.1, (ρ e : ℝ) * a e) *
        ∏ e ∈ nonDiagSym2Finset V \ E.1, (1 - (ρ e : ℝ)) * b e) fun G ↦ ?_).trans ?_
  · have h1 : (nonDiagSym2Finset V).filter (· ∈ G.edgeSet) =
        (graphEquivNonDiagPowerset V G).1 := by
      rw [filter_nonDiag_mem_edgeSet]; ext e; simp [graphEquivNonDiagPowerset]
    have h2 : (nonDiagSym2Finset V).filter (· ∉ G.edgeSet) =
        nonDiagSym2Finset V \ (graphEquivNonDiagPowerset V G).1 := by
      ext e; simp [graphEquivNonDiagPowerset]
    rw [Finset.prod_ite, h1, h2]
  · exact Finset.sum_coe_sort (nonDiagSym2Finset V).powerset
      (fun t ↦ (∏ e ∈ t, (ρ e : ℝ) * a e) *
        ∏ e ∈ nonDiagSym2Finset V \ t, (1 - (ρ e : ℝ)) * b e)

/-- Exact mixed linear-quadratic expectation of quasi-centered edge variables over disjoint
non-diagonal edge finsets `A` and `B` under `inhomogeneousRandomMeasure V ρ`. -/
theorem integral_prod_sbmCenteredEdge_inhomogeneous
    {V : Type*} [Fintype V] (ρ : Sym2 V → unitInterval) (q : unitInterval)
    {A B : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hdisj : Disjoint A B) :
    ∫ G, (∏ e ∈ A, sbmCenteredEdge q e G) * (∏ e ∈ B, (sbmCenteredEdge q e G) ^ 2)
      ∂(inhomogeneousRandomMeasure V ρ) =
      (∏ e ∈ A, ((ρ e : ℝ) - (q : ℝ))) *
        (∏ e ∈ B, ((ρ e : ℝ) * (1 - (q : ℝ)) ^ 2 + (1 - (ρ e : ℝ)) * (q : ℝ) ^ 2)) := by
  classical
  let a : Sym2 V → ℝ := fun e ↦
    if e ∈ A then 1 - (q : ℝ) else if e ∈ B then (1 - (q : ℝ)) ^ 2 else 1
  let b : Sym2 V → ℝ := fun e ↦
    if e ∈ A then -(q : ℝ) else if e ∈ B then (q : ℝ) ^ 2 else 1
  have hsubA : A ⊆ nonDiagSym2Finset V := fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hA e he)
  have hsubB : B ⊆ nonDiagSym2Finset V := fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hB e he)
  have hsubAB : A ∪ B ⊆ nonDiagSym2Finset V := Finset.union_subset hsubA hsubB
  have hfn : ∀ G : SimpleGraph V,
      (∏ e ∈ A, sbmCenteredEdge q e G) * (∏ e ∈ B, (sbmCenteredEdge q e G) ^ 2) =
        ∏ e ∈ nonDiagSym2Finset V,
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e) := by
    intro G
    rw [← Finset.prod_subset hsubAB (fun e _ heAB ↦ by
      have hnA : e ∉ A := fun h ↦ heAB (Finset.mem_union_left B h)
      have hnB : e ∉ B := fun h ↦ heAB (Finset.mem_union_right A h)
      by_cases heG : e ∈ G.edgeSet <;> simp [a, b, hnA, hnB, heG])]
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun e heA ↦ ?_
      by_cases heG : e ∈ G.edgeSet <;> simp [a, b, heA, heG]
    · refine Finset.prod_congr rfl fun e heB ↦ ?_
      have hnA : e ∉ A := Finset.disjoint_right.mp hdisj heB
      by_cases heG : e ∈ G.edgeSet <;> simp [a, b, hnA, heB, heG]
  simp_rw [hfn, integral_prod_ite_inhomogeneousRandomMeasure]
  rw [← Finset.prod_subset hsubAB (fun e _ heAB ↦ by
    have hnA : e ∉ A := fun h ↦ heAB (Finset.mem_union_left B h)
    have hnB : e ∉ B := fun h ↦ heAB (Finset.mem_union_right A h)
    simp [a, b, hnA, hnB])]
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun e heA ↦ ?_
    dsimp only [a, b]
    split_ifs
    ring
  · refine Finset.prod_congr rfl fun e heB ↦ ?_
    have hnA : e ∉ A := Finset.disjoint_right.mp hdisj heB
    dsimp only [a, b]
    split_ifs
    ring

/-- Predicate asserting that the two endpoints of an unordered pair `e : Sym2 V` share the same
community label under `z : V → κ`. -/
@[expose]
def sbmSameLabel {V κ : Type*} (z : V → κ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ z u = z v, fun _ _ ↦ propext eq_comm⟩

/-- Evaluation of `sbmSameLabel z` on an unordered pair `s(u, v)`. -/
@[simp]
theorem sbmSameLabel_mk {V κ : Type*} (z : V → κ) (u v : V) :
    sbmSameLabel z s(u, v) ↔ z u = z v := Iff.rfl

instance instDecidablePredSbmSameLabel {V κ : Type*} [DecidableEq κ] (z : V → κ) :
    DecidablePred (sbmSameLabel z) :=
  fun e ↦ Sym2.recOnSubsingleton e fun u v ↦
    decidable_of_iff (z u = z v) (sbmSameLabel_mk z u v).symm

/-- Conditional mixed linear-quadratic expectation of quasi-centered edge variables given the
latent community assignment `z : V → κ`. -/
theorem integral_prod_sbmCenteredEdge_cond_label
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p q : unitInterval) (z : V → κ)
    {A B : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hdisj : Disjoint A B) :
    ∫ x, (∏ e ∈ A, sbmCenteredEdge q e x.2) * (∏ e ∈ B, (sbmCenteredEdge q e x.2) ^ 2)
      ∂((sbmMeasure V κ p q)[|{x | x.1 = z}]) =
      (((p : ℝ) - (q : ℝ)) ^ A.card *
        if ∀ e ∈ A, sbmSameLabel z e then 1 else 0) *
        (sbmWithinVar p q ^ (B.filter (sbmSameLabel z)).card *
          sbmBetweenVar q ^ (B.filter (fun e ↦ ¬ sbmSameLabel z e)).card) := by
  have hS : ({z} : Finset (V → κ)).Nonempty := Finset.singleton_nonempty z
  have hset : {x : (V → κ) × SimpleGraph V | x.1 = z} = {x | x.1 ∈ ({z} : Finset (V → κ))} := by
    ext x; simp
  rw [hset, integral_sbmMeasure_cond_fst p q hS]
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
  rw [integral_prod_sbmCenteredEdge_inhomogeneous (sbmEdgeProb p q z) q hA hB hdisj]
  congr 1
  · by_cases hall : ∀ e ∈ A, sbmSameLabel z e
    · split_ifs
      rw [mul_one, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
      have huv : z u = z v := (sbmSameLabel_mk z u v).mp (hall s(u, v) he)
      rw [sbmEdgeProb_same p q huv]
    · split_ifs
      rw [mul_zero]
      push Not at hall
      obtain ⟨e, heA, hne⟩ := hall
      refine Finset.prod_eq_zero heA ?_
      induction e using Sym2.ind with | _ u v =>
      have huv : z u ≠ z v := fun h ↦ hne ((sbmSameLabel_mk z u v).mpr h)
      rw [sbmEdgeProb_diff p q huv, sub_self]
  · have hpart := Finset.prod_filter_mul_prod_filter_not B (sbmSameLabel z)
      (fun e ↦ (sbmEdgeProb p q z e : ℝ) * (1 - (q : ℝ)) ^ 2 +
        (1 - (sbmEdgeProb p q z e : ℝ)) * (q : ℝ) ^ 2)
    rw [← hpart]
    congr 1
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hs : sbmSameLabel z e := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ u v =>
      have huv : z u = z v := (sbmSameLabel_mk z u v).mp hs
      rw [sbmEdgeProb_same p q huv, sbmWithinVar_def, sbmBetweenVar_def]
      ring
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hs : ¬ sbmSameLabel z e := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ u v =>
      have huv : z u ≠ z v := fun h ↦ hs ((sbmSameLabel_mk z u v).mpr h)
      rw [sbmEdgeProb_diff p q huv, sbmBetweenVar_def]
      ring

end ProductExpectations

/-! ### 3. Subgraph motif polynomials, conditional means, and cross-moments -/

section MotifMoments

/-- Image of the edge finset of a motif `H : SimpleGraph W` under a vertex map `π : W → V`. -/
@[expose]
def sbmMappedEdges {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (π : W → V) : Finset (Sym2 V) :=
  H.edgeFinset.image (Sym2.map π)

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmMappedEdges`. -/
theorem sbmMappedEdges_def {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (π : W → V) :
    sbmMappedEdges H π = H.edgeFinset.image (Sym2.map π) := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.sbmMappedEdges`. -/
theorem mem_sbmMappedEdges_iff {W V : Type*} [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {π : W → V} {e : Sym2 V} :
    e ∈ sbmMappedEdges H π ↔ ∃ e₀ ∈ H.edgeFinset, Sym2.map π e₀ = e := by
  simp [sbmMappedEdges_def]

/-- Cardinality of `sbmMappedEdges H π` when `π` is injective. -/
theorem card_sbmMappedEdges {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] {π : W → V} (hπ : Function.Injective π) :
    (sbmMappedEdges H π).card = H.edgeFinset.card :=
  Finset.card_image_of_injective _ (Sym2.map.injective hπ)

/-- Every edge in `sbmMappedEdges H π` is non-diagonal when `π` is injective. -/
theorem not_isDiag_of_mem_sbmMappedEdges {W V : Type*} [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {π : W → V} (hπ : Function.Injective π) {e : Sym2 V}
    (he : e ∈ sbmMappedEdges H π) :
    ¬ e.IsDiag := by
  rw [sbmMappedEdges_def, Finset.mem_image] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  induction e₀ using Sym2.ind with | _ u v =>
  have huv : u ≠ v := H.ne_of_adj (mem_edgeFinset.mp he₀)
  simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using hπ.ne huv

/-- Edges in `sbmMappedEdges H π` avoid `s(i, j)` and stay inside `{i, j} ∪ J` whenever
`¬ H.Adj v₁ v₂`, `π v₁ = i`, `π v₂ = j`, and `π` maps `W \ {v₁, v₂}` into `J`. -/
theorem mem_sbmMappedEdges_block_props {W V : Type*} [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v₁ v₂ : W} (hadj : ¬ H.Adj v₁ v₂)
    {i j : V} {J : Finset V} {π : W → V} (hπ : Function.Injective π)
    (h1 : π v₁ = i) (h2 : π v₂ = j) (hJ : ∀ w : W, w ≠ v₁ → w ≠ v₂ → π w ∈ J)
    {e : Sym2 V} (he : e ∈ sbmMappedEdges H π) :
    ¬ e.IsDiag ∧ e ≠ s(i, j) ∧ ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J := by
  classical
  refine ⟨not_isDiag_of_mem_sbmMappedEdges hπ he, ?_, ?_⟩
  · intro heq
    rw [sbmMappedEdges_def, Finset.mem_image] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    induction e₀ using Sym2.ind with | _ u v =>
    have hadj_uv : H.Adj u v := mem_edgeFinset.mp he₀
    rw [Sym2.map_mk, ← h1, ← h2, Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hadj (hπ hu ▸ hπ hv ▸ hadj_uv)
    · exact hadj (hπ hu ▸ hπ hv ▸ hadj_uv.symm)
  · intro u hu
    rw [sbmMappedEdges_def, Finset.mem_image] at he
    obtain ⟨e₀, _, rfl⟩ := he
    induction e₀ using Sym2.ind with | _ a b =>
    rw [Sym2.map_mk, Sym2.mem_iff] at hu
    have hmap : ∀ w : W, π w = i ∨ π w = j ∨ π w ∈ J := fun w ↦ by
      by_cases hw1 : w = v₁
      · exact Or.inl (hw1 ▸ h1)
      · by_cases hw2 : w = v₂
        · exact Or.inr (Or.inl (hw2 ▸ h2))
        · exact Or.inr (Or.inr (hJ w hw1 hw2))
    rcases hu with rfl | rfl
    · exact hmap a
    · exact hmap b

/-- Single-embedding motif polynomial `P_{H, π}(G) = ∏_{e ∈ E(H)} Y_{π(e)}(G)`. -/
@[expose]
noncomputable def sbmMotifProd {W V : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) (π : W → V)
    (G : SimpleGraph V) : ℝ :=
  ∏ e ∈ H.edgeFinset, sbmCenteredEdge q (Sym2.map π e) G

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmMotifProd`. -/
theorem sbmMotifProd_def {W V : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) (π : W → V)
    (G : SimpleGraph V) :
    sbmMotifProd H q π G = ∏ e ∈ H.edgeFinset, sbmCenteredEdge q (Sym2.map π e) G := rfl

/-- Motif count polynomial `∑_{π ∈ S} P_{H, π}(G)` summed over a finset `S` of vertex maps. -/
@[expose]
noncomputable def sbmMotifSum {W V : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) (S : Finset (W → V))
    (G : SimpleGraph V) : ℝ :=
  ∑ π ∈ S, sbmMotifProd H q π G

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmMotifSum`. -/
theorem sbmMotifSum_def {W V : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) (S : Finset (W → V))
    (G : SimpleGraph V) :
    sbmMotifSum H q S G = ∑ π ∈ S, sbmMotifProd H q π G := rfl

/-- Rewriting `sbmMotifProd` over `sbmMappedEdges H π` when `π` is injective. -/
theorem sbmMotifProd_eq_prod_mappedEdges {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) {π : W → V}
    (hπ : Function.Injective π) (G : SimpleGraph V) :
    sbmMotifProd H q π G = ∏ e ∈ sbmMappedEdges H π, sbmCenteredEdge q e G := by
  rw [sbmMotifProd_def, sbmMappedEdges_def,
    Finset.prod_image (fun _ _ _ _ h ↦ Sym2.map.injective hπ h)]

/-- Decomposition of `P_{H, π₁}(G) * P_{H, π₂}(G)` into symmetric-difference and intersection
edges of `sbmMappedEdges H π₁` and `sbmMappedEdges H π₂`. -/
theorem sbmMotifProd_mul_sbmMotifProd {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) {π₁ π₂ : W → V}
    (hπ₁ : Function.Injective π₁) (hπ₂ : Function.Injective π₂) (G : SimpleGraph V) :
    sbmMotifProd H q π₁ G * sbmMotifProd H q π₂ G =
      (∏ e ∈ sbmMappedEdges H π₁ ∆ sbmMappedEdges H π₂, sbmCenteredEdge q e G) *
        (∏ e ∈ sbmMappedEdges H π₁ ∩ sbmMappedEdges H π₂, (sbmCenteredEdge q e G) ^ 2) := by
  classical
  rw [sbmMotifProd_eq_prod_mappedEdges H q hπ₁ G, sbmMotifProd_eq_prod_mappedEdges H q hπ₂ G]
  set E₁ := sbmMappedEdges H π₁
  set E₂ := sbmMappedEdges H π₂
  have h1 : E₁ = (E₁ \ E₂) ∪ (E₁ ∩ E₂) := (Finset.sdiff_union_inter E₁ E₂).symm
  have h2 : E₂ = (E₂ \ E₁) ∪ (E₁ ∩ E₂) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter E₂ E₁).symm
  have hd1 : Disjoint (E₁ \ E₂) (E₁ ∩ E₂) :=
    Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
  have hd2 : Disjoint (E₂ \ E₁) (E₁ ∩ E₂) :=
    Finset.sdiff_disjoint.mono_right Finset.inter_subset_left
  have hds : Disjoint (E₁ \ E₂) (E₂ \ E₁) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
  conv_lhs =>
    arg 1
    rw [h1, Finset.prod_union hd1]
  conv_lhs =>
    arg 2
    rw [h2, Finset.prod_union hd2]
  rw [Finset.symmDiff_def, Finset.prod_union hds, Finset.prod_pow]
  ring

/-- Edge-sum identity `|E_Δ| + 2 |E_∩| = 2 |E(H)|` for two injective embeddings of `H`. -/
theorem card_symmDiff_add_two_mul_card_inter_sbmMappedEdges
    {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] {π₁ π₂ : W → V}
    (hπ₁ : Function.Injective π₁) (hπ₂ : Function.Injective π₂) :
    (sbmMappedEdges H π₁ ∆ sbmMappedEdges H π₂).card +
        2 * (sbmMappedEdges H π₁ ∩ sbmMappedEdges H π₂).card =
      2 * H.edgeFinset.card := by
  classical
  set E₁ := sbmMappedEdges H π₁
  set E₂ := sbmMappedEdges H π₂
  have hds : Disjoint (E₁ \ E₂) (E₂ \ E₁) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
  have h1 : (E₁ \ E₂).card + (E₁ ∩ E₂).card = H.edgeFinset.card :=
    (Finset.card_sdiff_add_card_inter E₁ E₂).trans (card_sbmMappedEdges H hπ₁)
  have h2 : (E₂ \ E₁).card + (E₂ ∩ E₁).card = H.edgeFinset.card :=
    (Finset.card_sdiff_add_card_inter E₂ E₁).trans (card_sbmMappedEdges H hπ₂)
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hds]
  rw [Finset.inter_comm E₂ E₁] at h2
  omega

/-- Conditional expectation of `sbmMotifProd H q π` given latent labels `z : V → κ`. -/
theorem integral_sbmMotifProd_cond_label
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p q : unitInterval) (z : V → κ)
    {π : W → V} (hπ : Function.Injective π) :
    ∫ x, sbmMotifProd H q π x.2 ∂((sbmMeasure V κ p q)[|{x | x.1 = z}]) =
      ((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card *
        if ∀ e ∈ H.edgeFinset, sbmSameLabel z (Sym2.map π e) then 1 else 0 := by
  classical
  have hfn : ∀ x : (V → κ) × SimpleGraph V,
      sbmMotifProd H q π x.2 =
        (∏ e ∈ sbmMappedEdges H π, sbmCenteredEdge q e x.2) *
          (∏ e ∈ (∅ : Finset (Sym2 V)), (sbmCenteredEdge q e x.2) ^ 2) := fun x ↦ by
    rw [sbmMotifProd_eq_prod_mappedEdges H q hπ x.2, Finset.prod_empty, mul_one]
  simp_rw [hfn]
  rw [integral_prod_sbmCenteredEdge_cond_label p q z
    (fun e he ↦ not_isDiag_of_mem_sbmMappedEdges hπ he)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (Finset.disjoint_empty_right _)]
  simp only [card_sbmMappedEdges H hπ, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one]
  congr 1
  have hiff : (∀ e ∈ sbmMappedEdges H π, sbmSameLabel z e) ↔
      (∀ e ∈ H.edgeFinset, sbmSameLabel z (Sym2.map π e)) := by
    simp [sbmMappedEdges_def]
  simp only [propext hiff]
  split_ifs <;> rfl

/-- Along a connected motif `H`, `z ∘ π` agrees across all edges of `H` iff `z ∘ π` is constant. -/
theorem forall_sbmSameLabel_iff_const_of_connected
    {W V κ : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.Connected) (z : V → κ) (π : W → V) :
    (∀ e ∈ H.edgeFinset, sbmSameLabel z (Sym2.map π e)) ↔
      ∀ u v : W, z (π u) = z (π v) := by
  constructor
  · intro hall u v
    obtain ⟨w⟩ := hH u v
    induction w with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have he : s(a, b) ∈ H.edgeFinset := mem_edgeFinset.mpr hadj
      exact ((sbmSameLabel_mk z (π a) (π b)).mp (hall s(a, b) he)).trans ih
  · intro hconst e he
    induction e using Sym2.ind with | _ u v =>
    exact (sbmSameLabel_mk z (π u) (π v)).mpr (hconst u v)

/-- Conditional expectation of a single connected motif `P_{H, π}` under `ℙ_{\not ij}` vanishes
whenever `π v₁ = i` and `π v₂ = j` with `i ≠ j`. -/
theorem integral_sbmMotifProd_cond_ne
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected) (hk : 2 ≤ Fintype.card κ)
    (p q : unitInterval) {v₁ v₂ : W} {i j : V} (hij : i ≠ j)
    {π : W → V} (hπ : Function.Injective π) (h1 : π v₁ = i) (h2 : π v₂ = j) :
    ∫ x, sbmMotifProd H q π x.2 ∂((sbmMeasure V κ p q)[|{x | x.1 i ≠ x.1 j}]) = 0 := by
  classical
  rw [integral_sbmMeasure_cond_ne hk p q hij]
  suffices hsum : ∑ z ∈ Finset.univ.filter (fun z : V → κ ↦ z i ≠ z j),
      ∫ G, sbmMotifProd H q π G ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hzne : z i ≠ z j := (Finset.mem_filter.mp hz).2
  have hcond := integral_sbmMotifProd_cond_label H p q z hπ
  have hS : ({z} : Finset (V → κ)).Nonempty := Finset.singleton_nonempty z
  have hset : {x : (V → κ) × SimpleGraph V | x.1 = z} = {x | x.1 ∈ ({z} : Finset (V → κ))} := by
    ext x; simp
  rw [hset, integral_sbmMeasure_cond_fst p q hS] at hcond
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
    Finset.sum_singleton] at hcond
  rw [hcond]
  have hnot : ¬ ∀ e ∈ H.edgeFinset, sbmSameLabel z (Sym2.map π e) := by
    rw [forall_sbmSameLabel_iff_const_of_connected hH z π]
    intro hconst
    exact hzne (h1 ▸ h2 ▸ hconst v₁ v₂)
  split_ifs
  rw [mul_zero]

/-- Conditional expectation of a motif sum `∑_{π ∈ S} P_{H, π}` under `ℙ_{\not ij}` vanishes
when every `π ∈ S` is injective with `π v₁ = i` and `π v₂ = j` (`i ≠ j`). -/
theorem integral_sbmMotifSum_cond_ne
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected) (hk : 2 ≤ Fintype.card κ)
    (p q : unitInterval) {v₁ v₂ : W} {i j : V} (hij : i ≠ j)
    {S : Finset (W → V)}
    (hS : ∀ π ∈ S, Function.Injective π ∧ π v₁ = i ∧ π v₂ = j) :
    ∫ x, sbmMotifSum H q S x.2 ∂((sbmMeasure V κ p q)[|{x | x.1 i ≠ x.1 j}]) = 0 := by
  simp_rw [sbmMotifSum_def]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun π hπS ↦ ?_
  obtain ⟨hinj, h1, h2⟩ := hS π hπS
  exact integral_sbmMotifProd_cond_ne hH hk p q hij hinj h1 h2

private noncomputable def samePairEquivRest
    {V κ : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    {z : V → κ // z i = z j} ≃ (({v : V | v ≠ j} : Set V) → κ) where
  toFun z u := z.1 u.1
  invFun f := ⟨fun v ↦ if hv : v = j then f ⟨i, hij⟩ else f ⟨v, hv⟩, by
    simp [hij]⟩
  left_inv z := Subtype.ext <| funext fun v ↦ by
    by_cases hv : v = j
    · subst hv; simp [z.2]
    · simp [hv]
  right_inv f := funext fun ⟨v, hv⟩ ↦ by
    have hv' : v ≠ j := hv
    simp [hv']

private noncomputable def constMotifEquivRest
    {W V κ : Type*} [Fintype W] [DecidableEq V]
    (v₁ : W) (π : W → V) :
    {z : V → κ // ∀ u v : W, z (π u) = z (π v)} ≃
      (({v : V | v = π v₁ ∨ v ∉ Set.range π} : Set V) → κ) where
  toFun z u := z.1 u.1
  invFun f := ⟨fun v ↦
      if hv : ∃ w : W, π w = v then f ⟨π v₁, Or.inl rfl⟩ else f ⟨v, Or.inr hv⟩,
    fun u v ↦ by simp⟩
  left_inv z := Subtype.ext <| funext fun v ↦ by
    by_cases hv : ∃ w : W, π w = v
    · obtain ⟨w, rfl⟩ := hv
      simp [z.2 v₁ w]
    · simp [hv]
  right_inv f := funext fun ⟨v, hv⟩ ↦ by
    rcases hv with rfl | hnot
    · simp
    · have hnot' : ¬ ∃ w : W, π w = v := hnot
      simp [hnot']

/-- Exact conditional expectation of a single connected motif `P_{H, π}` under `ℙ_{ij}` when `π`
is injective with `π v₁ = i` and `π v₂ = j` (`v₁ ≠ v₂`). -/
theorem integral_sbmMotifProd_cond_same
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected)
    (p q : unitInterval) {v₁ v₂ : W} (hv₁₂ : v₁ ≠ v₂) {i j : V}
    {π : W → V} (hπ : Function.Injective π) (h1 : π v₁ = i) (h2 : π v₂ = j) :
    ∫ x, sbmMotifProd H q π x.2 ∂((sbmMeasure V κ p q)[|{x | x.1 i = x.1 j}]) =
      ((Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card W - 2) *
        ((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card := by
  classical
  have hij : i ≠ j := h1 ▸ h2 ▸ hπ.ne hv₁₂
  rw [integral_sbmMeasure_cond_same p q i j]
  let Zsame : Finset (V → κ) := Finset.univ.filter (fun z : V → κ ↦ z i = z j)
  let Zconst : Finset (V → κ) := Zsame.filter (fun z : V → κ ↦ ∀ u v : W, z (π u) = z (π v))
  have hterm : ∀ z ∈ Zsame,
      ∫ G, sbmMotifProd H q π G ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) =
        ((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card *
          if ∀ u v : W, z (π u) = z (π v) then 1 else 0 := fun z _ ↦ by
    have hcond := integral_sbmMotifProd_cond_label H p q z hπ
    have hS : ({z} : Finset (V → κ)).Nonempty := Finset.singleton_nonempty z
    have hset : {x : (V → κ) × SimpleGraph V | x.1 = z} =
        {x | x.1 ∈ ({z} : Finset (V → κ))} := by ext x; simp
    rw [hset, integral_sbmMeasure_cond_fst p q hS] at hcond
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
      Finset.sum_singleton] at hcond
    simp only [hcond, forall_sbmSameLabel_iff_const_of_connected hH z π]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_ind : (∑ z ∈ Zsame, if ∀ u v : W, z (π u) = z (π v) then (1 : ℝ) else 0) =
      (Zconst.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [Zconst]
  rw [hsum_ind, smul_eq_mul]
  have hcard_same : Zsame.card = Fintype.card κ ^ (Fintype.card V - 1) := by
    have heq : Zsame.card = Fintype.card {z : V → κ // z i = z j} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
        fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩,
        fun z ↦ Subtype.ext rfl, fun z ↦ Subtype.ext rfl⟩
    rw [heq, Fintype.card_congr (samePairEquivRest (κ := κ) hij), Fintype.card_fun]
    congr 1
    have hset : ({v : V | v ≠ j} : Set V).toFinset = Finset.univ.erase j := by
      ext v; simp
    rw [← Set.toFinset_card, hset, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  have hcard_const : Zconst.card = Fintype.card κ ^ (Fintype.card V + 1 - Fintype.card W) := by
    have heq : Zconst.card = Fintype.card {z : V → κ // ∀ u v : W, z (π u) = z (π v)} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
        fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, z.2⟩⟩,
        fun z ↦ Subtype.ext rfl, fun z ↦ Subtype.ext rfl⟩
      rw [← h1, ← h2]
      exact z.2 v₁ v₂
    rw [heq, Fintype.card_congr (constMotifEquivRest (κ := κ) v₁ π), Fintype.card_fun]
    congr 1
    have hset : ({v : V | v = π v₁ ∨ v ∉ Set.range π} : Set V).toFinset =
        insert (π v₁) (Finset.univ \ Finset.univ.image π) := by
      ext v; simp
    have hnot : π v₁ ∉ Finset.univ \ Finset.univ.image π := by simp
    have hsub : Finset.univ.image π ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
    have hle : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective π hπ
    rw [← Set.toFinset_card, hset, Finset.card_insert_of_notMem hnot,
      Finset.card_sdiff_of_subset hsub, Finset.card_univ,
      Finset.card_image_of_injective _ hπ, Finset.card_univ]
    omega
  have hW2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨v₁, v₂, hv₁₂⟩
  have hWV : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective π hπ
  have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hcard_same, hcard_const, Nat.cast_pow, Nat.cast_pow, inv_pow]
  have hexp :
      Fintype.card V - 1 = (Fintype.card V + 1 - Fintype.card W) + (Fintype.card W - 2) := by
    omega
  rw [hexp, pow_add, mul_inv]
  calc
    ((Fintype.card κ : ℝ) ^ (Fintype.card V + 1 - Fintype.card W))⁻¹ *
        ((Fintype.card κ : ℝ) ^ (Fintype.card W - 2))⁻¹ *
        (((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card *
          (Fintype.card κ : ℝ) ^ (Fintype.card V + 1 - Fintype.card W))
      = (((Fintype.card κ : ℝ) ^ (Fintype.card W - 2))⁻¹ *
          ((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card) *
          (((Fintype.card κ : ℝ) ^ (Fintype.card V + 1 - Fintype.card W))⁻¹ *
            (Fintype.card κ : ℝ) ^ (Fintype.card V + 1 - Fintype.card W)) := by ring
    _ = ((Fintype.card κ : ℝ) ^ (Fintype.card W - 2))⁻¹ *
          ((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card := by
        rw [inv_mul_cancel₀ (pow_ne_zero _ hk_ne), mul_one]

/-- Exact conditional expectation of a motif sum `∑_{π ∈ S} P_{H, π}` under `ℙ_{ij}` when every
`π ∈ S` is injective with `π v₁ = i` and `π v₂ = j` (`v₁ ≠ v₂`). -/
theorem integral_sbmMotifSum_cond_same
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected)
    (p q : unitInterval) {v₁ v₂ : W} (hv₁₂ : v₁ ≠ v₂) {i j : V}
    {S : Finset (W → V)}
    (hS : ∀ π ∈ S, Function.Injective π ∧ π v₁ = i ∧ π v₂ = j) :
    ∫ x, sbmMotifSum H q S x.2 ∂((sbmMeasure V κ p q)[|{x | x.1 i = x.1 j}]) =
      (S.card : ℝ) * (((Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card W - 2) *
        ((p : ℝ) - (q : ℝ)) ^ H.edgeFinset.card) := by
  simp_rw [sbmMotifSum_def]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  rw [Finset.sum_congr rfl fun π hπS ↦ ?_, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hinj, h1, h2⟩ := hS π hπS
  exact integral_sbmMotifProd_cond_same hH p q hv₁₂ hinj h1 h2

/-- Conditional cross-moment `𝔼[P_{H, π₁} P_{H, π₂} | z]` given latent labels `z : V → κ`. -/
theorem integral_sbmMotifProd_mul_cond_label
    {W V κ : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p q : unitInterval) (z : V → κ)
    {π₁ π₂ : W → V} (hπ₁ : Function.Injective π₁) (hπ₂ : Function.Injective π₂) :
    ∫ x, sbmMotifProd H q π₁ x.2 * sbmMotifProd H q π₂ x.2
      ∂((sbmMeasure V κ p q)[|{x | x.1 = z}]) =
      (((p : ℝ) - (q : ℝ)) ^ (sbmMappedEdges H π₁ ∆ sbmMappedEdges H π₂).card *
        if ∀ e ∈ sbmMappedEdges H π₁ ∆ sbmMappedEdges H π₂, sbmSameLabel z e then 1 else 0) *
        (sbmWithinVar p q ^ ((sbmMappedEdges H π₁ ∩ sbmMappedEdges H π₂).filter
            (sbmSameLabel z)).card *
          sbmBetweenVar q ^ ((sbmMappedEdges H π₁ ∩ sbmMappedEdges H π₂).filter
            (fun e ↦ ¬ sbmSameLabel z e)).card) := by
  classical
  set E₁ := sbmMappedEdges H π₁
  set E₂ := sbmMappedEdges H π₂
  have hfn : ∀ x : (V → κ) × SimpleGraph V,
      sbmMotifProd H q π₁ x.2 * sbmMotifProd H q π₂ x.2 =
        (∏ e ∈ E₁ ∆ E₂, sbmCenteredEdge q e x.2) *
          (∏ e ∈ E₁ ∩ E₂, (sbmCenteredEdge q e x.2) ^ 2) := fun x ↦
    sbmMotifProd_mul_sbmMotifProd H q hπ₁ hπ₂ x.2
  simp_rw [hfn]
  have hA : ∀ e ∈ E₁ ∆ E₂, ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
    · exact not_isDiag_of_mem_sbmMappedEdges hπ₁ he1
    · exact not_isDiag_of_mem_sbmMappedEdges hπ₂ he2
  have hB : ∀ e ∈ E₁ ∩ E₂, ¬ e.IsDiag := fun e he ↦
    not_isDiag_of_mem_sbmMappedEdges hπ₁ (Finset.mem_of_mem_inter_left he)
  have hdisj : Disjoint (E₁ ∆ E₂) (E₁ ∩ E₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_symmDiff] at he1
    rw [Finset.mem_inter] at he2
    rcases he1 with ⟨_, hnot2⟩ | ⟨_, hnot1⟩
    · exact hnot2 he2.2
    · exact hnot1 he2.1
  exact integral_prod_sbmCenteredEdge_cond_label p q z hA hB hdisj

end MotifMoments

end PaperLib.SimpleGraph
