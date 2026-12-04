module

public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import PaperLib.Probability.MarkovChain.BlockChernoff
public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# The Landau–Odlyzko Graph Random-Walk Eigenvalue Bound

Canonical-path Poincaré inequality and the Landau–Odlyzko spectral bound for the simple random
walk on a connected finite simple graph $G = (V, E)$ with $|V| \ge 2$, proved under standard Lean
axioms:

1. **Simple random walk matrix and degree stationary law**: nonnegativity of
   `SimpleGraph.walkMatrix` ($P(u, v) = \mathbf{1}_{u \sim v} / \deg_G(u)$, from
   `PaperLib.Combinatorics.SpectralGraph.MetropolisWalk`) and `SimpleGraph.degProb`
   ($\pi(v) = \deg_G(v) / (2 |E|)$), with row-stochasticity, detailed balance, stationarity,
   irreducibility, and bridges to `SimpleGraph.srwKernel` and `SimpleGraph.degreeMeasure`.
2. **Shortest-path Poincaré inequality**: $\mathrm{Var}_\pi(f) \le |E|\,\mathrm{diam}(G)\,
   \mathcal{E}_{P,\pi}(f)$ and $(|E|\,\mathrm{diam}(G))^{-1} \le
   \gamma(\kappa_{\mathrm{srw}}, \pi)$.
3. **Landau–Odlyzko spectral bounds**: $\lambda_2(P) \le 1 - 2 / (|V|\,d_{\max}\,\mathrm{diam}) \le
   1 - 1 / (|V|\,d_{\max}\,(1 + \mathrm{diam})) < 1 - 1 / |V|^3$, plus lazy-chain bounds on
   `Matrix.secondEigenvalueAbs`.
4. **Sharpness witnesses**: bipartite $K_2$ ($\lambda_*(P) = 1$, $\lambda_2(P) = -1$) and
   non-bipartite $K_3$ ($\lambda_2(P) = -1 / 2$, $\lambda_*(P) = 1 / 2$).

## Main declarations

* `SimpleGraph.walkMatrix_nonneg`, `SimpleGraph.degProb`,
  `SimpleGraph.isStochasticMatrix_walkMatrix`,
  `SimpleGraph.isProbDist_degProb`, `SimpleGraph.isReversibleMeasure_walkMatrix_degProb`,
  `SimpleGraph.isStationaryMeasure_walkMatrix_degProb`, `SimpleGraph.isIrreducible_walkMatrix`,
  `SimpleGraph.isPrimitive_lazyChain_walkMatrix`, `SimpleGraph.isReversible_srwKernel_degProb`.
* `SimpleGraph.l2Inner_sub_sq_le_card_edgeFinset_mul_diam`,
  `SimpleGraph.stationaryVar_le_card_edgeFinset_mul_diam_mul_dirichletEnergy`,
  `SimpleGraph.inv_card_edgeFinset_mul_diam_le_spectralGap_srwKernel`,
  `SimpleGraph.two_div_card_mul_maxDegree_mul_diam_le_spectralGap_srwKernel`.
* `Matrix.secondEigenvalue_le_one_sub_of_l2Inner_poincare`,
  `SimpleGraph.secondEigenvalue_walkMatrix_le_one_sub_inv_edges_diam`,
  `SimpleGraph.secondEigenvalue_walkMatrix_le_one_sub_two_div`,
  `SimpleGraph.secondEigenvalue_walkMatrix_le_one_sub_one_div`,
  `SimpleGraph.secondEigenvalue_walkMatrix_lt_one_sub_inv_card_cube`,
  `SimpleGraph.secondEigenvalueAbs_lazyChain_walkMatrix_le_one_sub_two_mul`,
  `SimpleGraph.secondEigenvalueAbs_lazyChain_walkMatrix_lt_one_sub_inv_two_card_cube`.
* `SimpleGraph.witness_complete_fin_two`, `SimpleGraph.witness_complete_fin_three`.

## Formalization notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace SimpleGraph

/-! ### 1. Simple random walk transition matrix and stationary degree distribution -/

section WalkMatrixDefs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every entry of `G.walkMatrix` is nonnegative. -/
lemma walkMatrix_nonneg (u v : V) : 0 ≤ G.walkMatrix u v := by
  rw [walkMatrix_apply, adjMatrix_apply]; split_ifs <;> positivity
end WalkMatrixDefs

section DegProbDefs
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Stationary degree-proportional probability vector
$\pi_G(v) = \deg_G(v) / (2\,|E(G)|)$ on a finite simple graph $G$. -/
noncomputable def degProb : V → ℝ :=
  fun v ↦ (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ))

lemma degProb_def : G.degProb = fun v ↦ (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by rfl

@[simp, grind =]
lemma degProb_apply (v : V) : G.degProb v = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rfl

/-- Every entry of `G.degProb` is nonnegative. -/
lemma degProb_nonneg (v : V) : 0 ≤ G.degProb v := by rw [degProb_apply]; positivity
end DegProbDefs

section QuiverPathHelper
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def walkToQuiverPath :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V G.walkMatrix.toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V G.walkMatrix.toQuiver _
  | u, _, .cons hadj w =>
    have hpos : 0 < G.walkMatrix u _ := by
      rw [G.walkMatrix_apply_of_adj hadj]; exact inv_pos.mpr (Nat.cast_pos.mpr hadj.degree_pos_left)
    @Quiver.Path.comp V G.walkMatrix.toQuiver u _ _
      (@Quiver.Hom.toPath V G.walkMatrix.toQuiver u _ (PLift.up hpos)) (walkToQuiverPath w)

private lemma walkToQuiverPath_length :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V G.walkMatrix.toQuiver _ _ (walkToQuiverPath w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    change @Quiver.Path.length V G.walkMatrix.toQuiver _ _
      (@Quiver.Path.comp V G.walkMatrix.toQuiver _ _ _
        (@Quiver.Hom.toPath V G.walkMatrix.toQuiver _ _ _) (walkToQuiverPath w)) = w.length + 1
    rw [@Quiver.Path.length_comp V G.walkMatrix.toQuiver,
      @Quiver.Path.length_toPath V G.walkMatrix.toQuiver, walkToQuiverPath_length w, add_comm]
end QuiverPathHelper

section WalkProperties
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma degree_pos_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hconn.preconnected.degree_pos_of_nontrivial v

/-- `G.walkMatrix` is row-stochastic whenever every vertex of $G$ has positive degree. -/
theorem isStochasticMatrix_walkMatrix (hdeg : ∀ v, 0 < G.degree v) :
    IsStochasticMatrix G.walkMatrix := by
  refine ⟨G.walkMatrix_nonneg, fun u ↦ ?_⟩
  have hsum : ∑ v : V, G.walkMatrix u v = ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)) fun v _ hv ↦ by
      rw [G.mem_neighborFinset] at hv; exact G.walkMatrix_apply_of_not_adj hv]
    exact Finset.sum_congr rfl fun v hv ↦
      G.walkMatrix_apply_of_adj ((G.mem_neighborFinset u v).mp hv)
  rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg u).ne')]

/-- On a connected finite simple graph with $|V| \ge 2$, `G.walkMatrix` is row-stochastic. -/
theorem isStochasticMatrix_walkMatrix_of_connected (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : IsStochasticMatrix G.walkMatrix :=
  isStochasticMatrix_walkMatrix (degree_pos_of_connected hconn hcard)

private lemma edgeFinset_card_pos_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.edgeFinset.card := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hle : G.degree v₀ ≤ ∑ v : V, G.degree v :=
    Finset.single_le_sum (f := fun v ↦ G.degree v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
  have hsum := lt_of_lt_of_le (degree_pos_of_connected hconn hcard v₀) hle
  rw [G.sum_degrees_eq_twice_card_edges] at hsum; omega

/-- Whenever $G$ has at least one edge, `G.degProb` is a finite probability distribution. -/
theorem isProbDist_degProb (hpos : 0 < G.edgeFinset.card) : IsProbDist G.degProb := by
  refine ⟨G.degProb_nonneg, ?_⟩
  simp only [degProb_apply, ← Finset.sum_div]
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum, div_self (by positivity)]

/-- On a connected finite simple graph with $|V| \ge 2$, `G.degProb` is a finite probability
distribution. -/
theorem isProbDist_degProb_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    IsProbDist G.degProb :=
  isProbDist_degProb (edgeFinset_card_pos_of_connected hconn hcard)

private lemma degProb_pos_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degProb v := by
  have := edgeFinset_card_pos_of_connected hconn hcard
  have := degree_pos_of_connected hconn hcard v
  rw [degProb_apply]; positivity

/-- Edge flux formula: $\pi_G(u)\,P_G(u, v) = (2\,|E(G)|)^{-1}\,\mathbf{1}_{u \sim v}$. -/
theorem degProb_mul_walkMatrix (u v : V) :
    G.degProb u * G.walkMatrix u v =
      if G.Adj u v then (2 * (G.edgeFinset.card : ℝ))⁻¹ else 0 := by
  by_cases huv : G.Adj u v
  · have hdu : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr huv.degree_pos_left.ne'
    rw [degProb_apply, G.walkMatrix_apply_of_adj huv]; simp only [huv, ↓reduceIte]; field_simp [hdu]
  · rw [G.walkMatrix_apply_of_not_adj huv, mul_zero]; simp [huv]

/-- Detailed balance for the simple random walk: `G.walkMatrix` is reversible with respect to
`G.degProb`. -/
theorem isReversibleMeasure_walkMatrix_degProb :
    IsReversibleMeasure G.walkMatrix G.degProb := fun u v ↦ by
  rw [degProb_mul_walkMatrix, degProb_mul_walkMatrix]
  by_cases huv : G.Adj u v
  · simp [huv, huv.symm]
  · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
    simp [huv, hvu]

/-- Stationarity of `G.degProb` under `G.walkMatrix` when every vertex has positive degree. -/
theorem isStationaryMeasure_walkMatrix_degProb (hdeg : ∀ v, 0 < G.degree v) :
    IsStationaryMeasure G.walkMatrix G.degProb :=
  (isReversibleMeasure_walkMatrix_degProb (G := G)).isStationaryMeasure
    (isStochasticMatrix_walkMatrix hdeg)

/-- On a connected finite simple graph with $|V| \ge 2$, `G.degProb` is stationary for
`G.walkMatrix`. -/
theorem isStationaryMeasure_walkMatrix_degProb_of_connected (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : IsStationaryMeasure G.walkMatrix G.degProb :=
  isStationaryMeasure_walkMatrix_degProb (degree_pos_of_connected hconn hcard)

/-- On a connected finite simple graph with $|V| \ge 2$, `G.walkMatrix` is irreducible. -/
theorem isIrreducible_walkMatrix (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.IsIrreducible := by
  refine ⟨G.walkMatrix_nonneg, fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).mp (degree_pos_of_connected hconn hcard u)
    refine ⟨walkToQuiverPath (Walk.cons hw (Walk.cons hw.symm Walk.nil)), ?_⟩
    rw [walkToQuiverPath_length]; simp
  · obtain ⟨w⟩ := hconn u v
    refine ⟨walkToQuiverPath w, ?_⟩
    rw [walkToQuiverPath_length]
    exact Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)

/-- On a connected finite simple graph with $|V| \ge 2$, the lazy simple random walk
`G.walkMatrix.lazyChain` is primitive. -/
theorem isPrimitive_lazyChain_walkMatrix [DecidableEq V] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : G.walkMatrix.lazyChain.IsPrimitive :=
  Matrix.isPrimitive_lazyChain_of_isIrreducible (isIrreducible_walkMatrix hconn hcard)
end WalkProperties

/-! ### 2. Bridges to `SimpleGraph.srwKernel` and `SimpleGraph.degreeMeasure` -/

section KernelBridge
variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Real singleton transition probabilities of `G.srwKernel` agree with `G.walkMatrix`. -/
theorem srwKernel_real_singleton_eq_walkMatrix (hdeg : ∀ v, 0 < G.degree v) (u v : V) :
    (G.srwKernel hdeg u).real {v} = G.walkMatrix u v := by
  rw [Measure.real_def, srwKernel_apply_singleton]
  by_cases huv : G.Adj u v
  · rw [srwPMF_apply_of_adj G hdeg huv, G.walkMatrix_apply_of_adj huv, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  · rw [srwPMF_apply_of_not_adj G hdeg huv, G.walkMatrix_apply_of_not_adj huv, ENNReal.toReal_zero]

/-- Coerced `Kernel.toMatrix` entries of `G.srwKernel` agree with `G.walkMatrix`. -/
theorem toMatrix_srwKernel_eq_walkMatrix (hdeg : ∀ v, 0 < G.degree v) (u v : V) :
    ((G.srwKernel hdeg).toMatrix u v : ℝ) = G.walkMatrix u v := by
  rw [Kernel.toMatrix_apply, ← srwKernel_real_singleton_eq_walkMatrix hdeg u v, Measure.real_def]
  rfl

/-- The Markov step operator of `G.srwKernel` coincides with multiplication by `G.walkMatrix`. -/
theorem markovStepOp_srwKernel_eq_mulVec (hdeg : ∀ v, 0 < G.degree v) (f : V → ℝ) :
    markovStepOp (G.srwKernel hdeg) f = G.walkMatrix *ᵥ f := by
  ext u; rw [Kernel.markovStepOp_eq_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [srwKernel_real_singleton_eq_walkMatrix]

private lemma toMeasure_toPMF_degProb_real_singleton (hprob : IsProbDist G.degProb) (v : V) :
    (hprob.toPMF.toMeasure).real {v} = G.degProb v := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    hprob.toReal_toPMF_apply]

/-- `G.srwKernel` is reversible with respect to the probability measure induced by `G.degProb`. -/
theorem isReversible_srwKernel_degProb (hdeg : ∀ v, 0 < G.degree v)
    (hprob : IsProbDist G.degProb) : (G.srwKernel hdeg).IsReversible hprob.toPMF.toMeasure := by
  rw [Kernel.isReversible_iff_singleton]; intro u v
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    srwKernel_apply_singleton, srwKernel_apply_singleton,
    IsProbDist.toPMF_apply, IsProbDist.toPMF_apply]
  have hconv (x y : V) : ENNReal.ofReal (G.walkMatrix x y) = G.srwPMF hdeg x y := by
    by_cases hxy : G.Adj x y
    · rw [srwPMF_apply_of_adj G hdeg hxy, G.walkMatrix_apply_of_adj hxy,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (hdeg x))]; simp
    · rw [srwPMF_apply_of_not_adj G hdeg hxy, G.walkMatrix_apply_of_not_adj hxy,
        ENNReal.ofReal_zero]
  rw [← hconv u v, ← hconv v u, ← ENNReal.ofReal_mul (G.degProb_nonneg u),
    ← ENNReal.ofReal_mul (G.degProb_nonneg v), G.isReversibleMeasure_walkMatrix_degProb u v]

/-- The probability measure induced by `G.degProb` is invariant under `G.srwKernel`. -/
theorem invariant_srwKernel_degProb (hdeg : ∀ v, 0 < G.degree v)
    (hprob : IsProbDist G.degProb) : (G.srwKernel hdeg).Invariant hprob.toPMF.toMeasure :=
  (isReversible_srwKernel_degProb hdeg hprob).invariant

/-- The probability measure induced by `G.degProb` equals `G.degreeMeasure` normalized by
$(2\,|E(G)|)^{-1}$. -/
theorem degProb_toMeasure_eq_smul_degreeMeasure (hprob : IsProbDist G.degProb) :
    hprob.toPMF.toMeasure =
      ENNReal.ofReal (2 * (G.edgeFinset.card : ℝ))⁻¹ • G.degreeMeasure := by
  apply Measure.ext_of_singleton; intro v
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v), hprob.toPMF_apply,
    degProb_apply, div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity),
    smul_apply, smul_eq_mul, degreeMeasure_singleton, ENNReal.ofReal_natCast]
end KernelBridge

/-! ### 3. Diameter, degree bounds, and canonical-path Poincaré inequality -/

section EdgeSqDiff
variable {V : Type*}

private def edgeSqDiff (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun u v ↦ by ring⟩

@[simp]
private lemma edgeSqDiff_mk (f : V → ℝ) (u v : V) : edgeSqDiff f s(u, v) = (f u - f v) ^ 2 := rfl

private lemma edgeSqDiff_nonneg (f : V → ℝ) (e : Sym2 V) : 0 ≤ edgeSqDiff f e := by
  induction e using Sym2.ind with | _ u v => simp [sq_nonneg]

private lemma walk_sq_sub_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (f : V → ℝ) :
    (f u - f v) ^ 2 ≤ (p.length : ℝ) * (p.edges.map (edgeSqDiff f)).sum := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    simp only [Walk.length_cons, Walk.edges_cons, List.map_cons, List.sum_cons, edgeSqDiff_mk,
      Nat.cast_add, Nat.cast_one]
    have hS_nn : 0 ≤ (q.edges.map (edgeSqDiff f)).sum := List.sum_nonneg fun _ hx ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; exact edgeSqDiff_nonneg f e
    rcases Nat.eq_zero_or_pos q.length with hq0 | hq_pos
    · obtain rfl := Walk.eq_of_length_eq_zero hq0; rw [hq0]; simpa using hS_nn
    · have hn : (0 : ℝ) < q.length := Nat.cast_pos.mpr hq_pos
      have h1 : 2 * ((q.length : ℝ) * (f u - f w)) * (f w - f v) ≤
          ((q.length : ℝ) * (f u - f w)) ^ 2 + (f w - f v) ^ 2 := by
        nlinarith [sq_nonneg ((q.length : ℝ) * (f u - f w) - (f w - f v))]
      have hcross : 2 * (f u - f w) * (f w - f v) ≤
          (q.length : ℝ) * (f u - f w) ^ 2 + (q.edges.map (edgeSqDiff f)).sum :=
        le_of_mul_le_mul_left (by nlinarith) hn
      rw [show f u - f v = (f u - f w) + (f w - f v) by ring]; nlinarith
end EdgeSqDiff

section DiamAndPoincare
variable {V : Type*} [Fintype V]

private lemma diam_pos_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < G.diam := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Nat.pos_of_ne_zero (connected_iff_diam_ne_zero.mp hconn)

private lemma diam_lt_card_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam < Fintype.card V := by
  have := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  rw [← huv, ← hp_len]; exact hp_path.length_lt

private lemma maxDegree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : 0 < G.maxDegree := by
  obtain ⟨v₀⟩ := hconn.nonempty
  exact lt_of_lt_of_le (degree_pos_of_connected hconn hcard v₀) (G.degree_le_maxDegree v₀)

private lemma two_mul_card_edgeFinset_le_card_mul_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] : 2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact (Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])

private lemma sq_sub_le_diam_mul_sum_edgeSqDiff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (f : V → ℝ) (u v : V) :
    (f u - f v) ^ 2 ≤ (G.diam : ℝ) * ∑ e ∈ G.edgeFinset, edgeSqDiff f e := by
  classical
  have := hconn.nonempty
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hlen_le : (p.length : ℝ) ≤ (G.diam : ℝ) := by
    exact_mod_cast hp_len ▸ G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn)
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun e he ↦ by
    rw [List.mem_toFinset] at he; exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hsum_le : (p.edges.map (edgeSqDiff f)).sum ≤ ∑ e ∈ G.edgeFinset, edgeSqDiff f e := by
    rw [← List.sum_toFinset _ hp_path.isTrail.edges_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ edgeSqDiff_nonneg f e
  have hS_nn : 0 ≤ ∑ e ∈ G.edgeFinset, edgeSqDiff f e :=
    Finset.sum_nonneg fun e _ ↦ edgeSqDiff_nonneg f e
  exact ((walk_sq_sub_le p f).trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hlen_le hS_nn)

private lemma sum_adj_sq_sub_eq_two_mul_sum_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : V → ℝ) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
      2 * ∑ e ∈ G.edgeFinset, edgeSqDiff f e := by
  classical
  have hdart_lhs : ∑ d : G.Dart, edgeSqDiff f d.edge =
      ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) := by
    have hbij : ∑ d : G.Dart, edgeSqDiff f d.edge =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), edgeSqDiff f s(p.1, p.2) :=
      Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd)) (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun d _ ↦ by simp [d.adj]) (fun _ _ ↦ by simp) (fun _ _ ↦ by ext <;> rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hdart_rhs : ∑ d : G.Dart, edgeSqDiff f d.edge =
      2 * ∑ e ∈ G.edgeFinset, edgeSqDiff f e := by
    have hmaps : ∀ d ∈ (Finset.univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
      fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), G.mem_edgeFinset.mp he⟩
      have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; exact dart_edge_eq_iff d d₀
      rw [hfib, Finset.sum_pair d₀.symm_ne.symm]
      change edgeSqDiff f s(u, v) + edgeSqDiff f s(v, u) = 2 * edgeSqDiff f s(u, v)
      simp only [edgeSqDiff_mk]; ring
  exact hdart_lhs.symm.trans hdart_rhs

private lemma l2Inner_sub_l2Inner_mulVec_walkMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, 0 < G.degree v) (f : V → ℝ) :
    l2Inner G.degProb f f - l2Inner G.degProb (G.walkMatrix *ᵥ f) f =
      (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ e ∈ G.edgeFinset, edgeSqDiff f e := by
  have hP := isStochasticMatrix_walkMatrix hdeg
  have hstat := isStationaryMeasure_walkMatrix_degProb hdeg
  have ht1 : (∑ u : V, ∑ v : V, G.degProb u * G.walkMatrix u v * f u ^ 2) =
      l2Inner G.degProb f f := by
    rw [l2Inner_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show (∑ v : V, G.degProb u * G.walkMatrix u v * f u ^ 2) =
        G.degProb u * f u ^ 2 * ∑ v : V, G.walkMatrix u v by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hP.row_sum u, mul_one]; ring
  have ht2 : (∑ u : V, ∑ v : V, G.degProb u * G.walkMatrix u v * f v ^ 2) =
      l2Inner G.degProb f f := by
    rw [Finset.sum_comm, l2Inner_def]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv := congrFun ((isStationaryMeasure_iff G.walkMatrix G.degProb).mp hstat) v
    simp only [Matrix.vecMul, dotProduct] at hv
    rw [show (∑ u : V, G.degProb u * G.walkMatrix u v * f v ^ 2) =
        (∑ u : V, G.degProb u * G.walkMatrix u v) * f v ^ 2 by rw [Finset.sum_mul], hv]; ring
  have ht3 : (∑ u : V, ∑ v : V, G.degProb u * G.walkMatrix u v * (f u * f v)) =
      l2Inner G.degProb (G.walkMatrix *ᵥ f) f := by
    rw [l2Inner_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdir : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      G.degProb u * G.walkMatrix u v * (f u - f v) ^ 2 =
      l2Inner G.degProb f f - l2Inner G.degProb (G.walkMatrix *ᵥ f) f := by
    simp_rw [show ∀ u v : V, G.degProb u * G.walkMatrix u v * (f u - f v) ^ 2 =
        G.degProb u * G.walkMatrix u v * f u ^ 2 + G.degProb u * G.walkMatrix u v * f v ^ 2 -
          2 * (G.degProb u * G.walkMatrix u v * (f u * f v)) from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ht1, ht2, ht3]; ring
  have hflux : ∑ u : V, ∑ v : V, G.degProb u * G.walkMatrix u v * (f u - f v) ^ 2 =
      (2 * (G.edgeFinset.card : ℝ))⁻¹ *
        ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.degProb_mul_walkMatrix]; split_ifs <;> ring
  rw [← hdir, hflux, sum_adj_sq_sub_eq_two_mul_sum_edgeFinset]; ring

private lemma l2Inner_sub_sq_eq_half_sum_sq_sub {π : V → ℝ} (hsum : ∑ v : V, π v = 1)
    (f : V → ℝ) :
    l2Inner π f f - (l2Inner π f (fun _ ↦ 1)) ^ 2 =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, π u * π v * (f u - f v) ^ 2 := by
  have ht1 : (∑ u : V, ∑ v : V, π u * π v * f u ^ 2) = l2Inner π f f := by
    rw [l2Inner_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show (∑ v : V, π u * π v * f u ^ 2) = (π u * f u ^ 2) * ∑ v : V, π v by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, mul_one]; ring
  have ht2 : (∑ u : V, ∑ v : V, π u * π v * f v ^ 2) = l2Inner π f f := by
    rw [Finset.sum_comm, ← ht1]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht3 : (∑ u : V, ∑ v : V, π u * π v * (f u * f v)) = (l2Inner π f (fun _ ↦ 1)) ^ 2 := by
    rw [sq, l2Inner_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  simp_rw [show ∀ u v : V, π u * π v * (f u - f v) ^ 2 =
      π u * π v * f u ^ 2 + π u * π v * f v ^ 2 - 2 * (π u * π v * (f u * f v)) from
      fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ht1, ht2, ht3]; ring

/-- **Canonical-path Poincaré variance inequality** for the simple random walk on a connected
finite simple graph $G$ with $|V| \ge 2$:
$\mathrm{Var}_{\pi_G}(f) \le |E(G)|\,\mathrm{diam}(G)\,\mathcal{E}_{P_G,\pi_G}(f)$. -/
theorem l2Inner_sub_sq_le_card_edgeFinset_mul_diam {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (f : V → ℝ) :
    l2Inner G.degProb f f - (l2Inner G.degProb f (fun _ ↦ 1)) ^ 2 ≤
      (G.edgeFinset.card : ℝ) * (G.diam : ℝ) *
        (l2Inner G.degProb f f - l2Inner G.degProb (G.walkMatrix *ᵥ f) f) := by
  have hprob := isProbDist_degProb_of_connected hconn hcard
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hconn hcard)
  rw [l2Inner_sub_sq_eq_half_sum_sq_sub hprob.sum_eq_one,
    l2Inner_sub_l2Inner_mulVec_walkMatrix (degree_pos_of_connected hconn hcard)]
  have hsum_le : ∑ u : V, ∑ v : V, G.degProb u * G.degProb v * (f u - f v) ^ 2 ≤
      ∑ u : V, ∑ v : V, G.degProb u * G.degProb v *
        ((G.diam : ℝ) * ∑ e ∈ G.edgeFinset, edgeSqDiff f e) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (sq_sub_le_diam_mul_sum_edgeSqDiff hconn f u v)
        (mul_nonneg (hprob.nonneg u) (hprob.nonneg v))
  have hconst : ∑ u : V, ∑ v : V, G.degProb u * G.degProb v *
      ((G.diam : ℝ) * ∑ e ∈ G.edgeFinset, edgeSqDiff f e) =
      (G.diam : ℝ) * ∑ e ∈ G.edgeFinset, edgeSqDiff f e := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hprob.sum_eq_one, mul_one, hprob.sum_eq_one,
      one_mul]
  rw [hconst] at hsum_le
  exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
    (by field_simp [hm_pos.ne'])

/-- **Mean-zero Poincaré inequality** for `G.walkMatrix` and `G.degProb`:
if $\langle f, \mathbf{1}\rangle_{\pi_G} = 0$, then
$\langle f, f \rangle_{\pi_G} \le |E(G)|\,\mathrm{diam}(G)\,\bigl(\langle f, f \rangle_{\pi_G} -
\langle P_G f, f \rangle_{\pi_G}\bigr)$. -/
theorem l2Inner_le_card_edgeFinset_mul_diam_of_mean_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {f : V → ℝ}
    (hf : l2Inner G.degProb f (fun _ ↦ 1) = 0) :
    l2Inner G.degProb f f ≤
      (G.edgeFinset.card : ℝ) * (G.diam : ℝ) *
        (l2Inner G.degProb f f - l2Inner G.degProb (G.walkMatrix *ᵥ f) f) := by
  have h := l2Inner_sub_sq_le_card_edgeFinset_mul_diam hconn hcard f; rw [hf] at h; linarith

section KernelPoincare
variable [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma stationaryVar_toPMF_degProb {G : SimpleGraph V} [DecidableRel G.Adj]
    (hprob : IsProbDist G.degProb) (f : V → ℝ) :
    Kernel.stationaryVar hprob.toPMF.toMeasure f =
      l2Inner G.degProb f f - (l2Inner G.degProb f (fun _ ↦ 1)) ^ 2 := by
  rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_def, Kernel.stationaryMean_def,
    l2Inner_def, l2Inner_def]
  simp_rw [toMeasure_toPMF_degProb_real_singleton hprob]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dirichletEnergy_srwKernel_toPMF_degProb {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, 0 < G.degree v) (hprob : IsProbDist G.degProb) (f : V → ℝ) :
    (G.srwKernel hdeg).dirichletEnergy hprob.toPMF.toMeasure f =
      l2Inner G.degProb f f - l2Inner G.degProb (G.walkMatrix *ᵥ f) f := by
  rw [Kernel.dirichletEnergy_def, Kernel.dirichletForm_def, Kernel.stationaryInner_def,
    l2Inner_def, l2Inner_def, ← Finset.sum_sub_distrib, markovStepOp_srwKernel_eq_mulVec]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [toMeasure_toPMF_degProb_real_singleton hprob v]; ring

/-- **Kernel Poincaré variance inequality**: for every connected finite simple graph $G$ with
$|V| \ge 2$ and every $f : V \to \mathbb{R}$,
$\mathrm{Var}_{\pi_G}(f) \le |E(G)|\,\mathrm{diam}(G)\,\mathcal{E}_{P_{\mathrm{srw}}, \pi_G}(f)$. -/
theorem stationaryVar_le_card_edgeFinset_mul_diam_mul_dirichletEnergy {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (f : V → ℝ) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ @Preconnected.degree_pos_of_nontrivial V
      (Fintype.one_lt_card_iff_nontrivial.mp hcard) G hconn.preconnected v _
    let π := (isProbDist_degProb_of_connected hconn hcard).toPMF.toMeasure
    Kernel.stationaryVar π f ≤
      (G.edgeFinset.card : ℝ) * (G.diam : ℝ) * (G.srwKernel hdeg).dirichletEnergy π f := by
  intro hdeg π
  rw [stationaryVar_toPMF_degProb, dirichletEnergy_srwKernel_toPMF_degProb]
  exact l2Inner_sub_sq_le_card_edgeFinset_mul_diam hconn hcard f

/-- The reciprocal $(|E(G)|\,\mathrm{diam}(G))^{-1}$ is a Poincaré constant for `G.srwKernel`. -/
theorem isPoincareConstant_srwKernel_inv_edges_diam {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ @Preconnected.degree_pos_of_nontrivial V
      (Fintype.one_lt_card_iff_nontrivial.mp hcard) G hconn.preconnected v _
    let π := (isProbDist_degProb_of_connected hconn hcard).toPMF.toMeasure
    (G.srwKernel hdeg).IsPoincareConstant π (1 / ((G.edgeFinset.card : ℝ) * (G.diam : ℝ))) := by
  intro hdeg π; rw [Kernel.isPoincareConstant_iff]; intro f
  have hmD : (0 : ℝ) < (G.edgeFinset.card : ℝ) * (G.diam : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hconn hcard))
      (Nat.cast_pos.mpr (diam_pos_of_connected hconn hcard))
  rw [one_div_mul_eq_div, div_le_iff₀ hmD, mul_comm]
  exact stationaryVar_le_card_edgeFinset_mul_diam_mul_dirichletEnergy hconn hcard f

/-- Lower bound on `ProbabilityTheory.Kernel.spectralGap` for `G.srwKernel`:
$(|E(G)|\,\mathrm{diam}(G))^{-1} \le \gamma(\kappa_{\mathrm{srw}}, \pi_G)$. -/
theorem inv_card_edgeFinset_mul_diam_le_spectralGap_srwKernel {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ @Preconnected.degree_pos_of_nontrivial V
      (Fintype.one_lt_card_iff_nontrivial.mp hcard) G hconn.preconnected v _
    let π := (isProbDist_degProb_of_connected hconn hcard).toPMF.toMeasure
    1 / ((G.edgeFinset.card : ℝ) * (G.diam : ℝ)) ≤ (G.srwKernel hdeg).spectralGap π := by
  intro hdeg π; classical
  have hprob := isProbDist_degProb_of_connected hconn hcard
  have hinv := invariant_srwKernel_degProb hdeg hprob
  have hex : ∃ f : V → ℝ, 0 < Kernel.stationaryVar π f := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    refine ⟨Set.indicator {u} 1, ?_⟩
    rw [Kernel.stationaryVar_indicator]
    have hpu : 0 < π.real {u} := by
      rw [toMeasure_toPMF_degProb_real_singleton]; exact degProb_pos_of_connected hconn hcard u
    have hpv : 0 < π.real {v} := by
      rw [toMeasure_toPMF_degProb_real_singleton]; exact degProb_pos_of_connected hconn hcard v
    have hle : π.real {u} + π.real {v} ≤ 1 := by
      rw [toMeasure_toPMF_degProb_real_singleton, toMeasure_toPMF_degProb_real_singleton,
        ← hprob.sum_eq_one, ← Finset.sum_pair huv]
      exact Finset.sum_le_univ_sum_of_nonneg G.degProb_nonneg
    exact mul_pos hpu (by linarith)
  rw [hinv.le_spectralGap_iff_isPoincareConstant hex]
  exact isPoincareConstant_srwKernel_inv_edges_diam hconn hcard

/-- Landau–Odlyzko lower bound on `ProbabilityTheory.Kernel.spectralGap` for `G.srwKernel`:
$2 / (|V|\,d_{\max}(G)\,\mathrm{diam}(G)) \le \gamma(\kappa_{\mathrm{srw}}, \pi_G)$. -/
theorem two_div_card_mul_maxDegree_mul_diam_le_spectralGap_srwKernel {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ @Preconnected.degree_pos_of_nontrivial V
      (Fintype.one_lt_card_iff_nontrivial.mp hcard) G hconn.preconnected v _
    let π := (isProbDist_degProb_of_connected hconn hcard).toPMF.toMeasure
    2 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (G.diam : ℝ)) ≤
      (G.srwKernel hdeg).spectralGap π := by
  intro hdeg π
  have h1 := inv_card_edgeFinset_mul_diam_le_spectralGap_srwKernel hconn hcard
  have hm : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hconn hcard)
  have hd : (0 : ℝ) < G.diam := Nat.cast_pos.mpr (diam_pos_of_connected hconn hcard)
  have hn : (0 : ℝ) < Fintype.card V := by have := hconn.nonempty; positivity
  have hΔ : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (maxDegree_pos_of_connected hconn hcard)
  have hdeg_le : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
    exact_mod_cast G.two_mul_card_edgeFinset_le_card_mul_maxDegree
  have hdiv : 2 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (G.diam : ℝ)) ≤
      1 / ((G.edgeFinset.card : ℝ) * (G.diam : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact hdiv.trans h1
end KernelPoincare
end DiamAndPoincare
end SimpleGraph

/-! ### 4. From Poincaré inequalities to the Landau–Odlyzko eigenvalue bounds -/

namespace Matrix

/-- General spectral bridge: if $(P, \pi)$ is reversible, row-stochastic, $\pi > 0$ is a
probability distribution on a nontrivial finite space, and $\gamma$ is a Poincaré constant on
$\mathbf{1}^{\perp_\pi}$, then $\lambda_2(P) \le 1 - \gamma$. -/
theorem secondEigenvalue_le_one_sub_of_l2Inner_poincare {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    {γ : ℝ} (hpoinc : ∀ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 →
      γ * l2Inner π f f ≤ l2Inner π f f - l2Inner π (P *ᵥ f) f) :
    P.secondEigenvalue ≤ 1 - γ := by
  rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  set u : EuclideanSpace ℝ S := (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)
  set r : ℝ := meanZeroEigenvalues hP hrev hπ j
  let f : S → ℝ := fun x ↦ u x / √(π x)
  have hmul (x : S) : √(π x) * f x = u x := mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hu0 : u = 0 := by ext x; rw [← hmul x, congrFun hf0 x, Pi.zero_apply, mul_zero]; rfl
    have hnorm : ‖u‖ = 1 := (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
    simp [hu0] at hnorm
  have hf_mean : l2Inner π f (fun _ ↦ 1) = 0 := by
    refine (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mp ?_
    rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) = u by ext x; exact hmul x]
    exact (meanZeroEigenvectorBasis hP hrev hπ j).2
  have hf_eig : P *ᵥ f = r • f := by
    rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j
  have hf_pos : 0 < l2Inner π f f := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne; rw [l2Inner_def]
    exact lt_of_lt_of_le (mul_pos (hπ x₀) (mul_self_pos.mpr hx₀))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ x).le (mul_self_nonneg (f x)))
        (Finset.mem_univ x₀))
  have hstep := hpoinc f hf_mean
  rw [hf_eig, l2Inner_smul_left] at hstep
  have hmul_le : γ * l2Inner π f f ≤ (1 - r) * l2Inner π f f := by linarith
  exact le_tsub_of_add_le_left (by linarith [le_of_mul_le_mul_right hmul_le hf_pos])
end Matrix

namespace SimpleGraph

section LandauOdlyzkoBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge-count Landau–Odlyzko bound: for a connected finite simple graph $G$ with $|V| \ge 2$,
$\lambda_2(P_G) \le 1 - 1 / (|E(G)|\,\mathrm{diam}(G))$. -/
theorem secondEigenvalue_walkMatrix_le_one_sub_inv_edges_diam {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.secondEigenvalue ≤ 1 - 1 / ((G.edgeFinset.card : ℝ) * (G.diam : ℝ)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmD : (0 : ℝ) < (G.edgeFinset.card : ℝ) * (G.diam : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hconn hcard))
      (Nat.cast_pos.mpr (diam_pos_of_connected hconn hcard))
  refine Matrix.secondEigenvalue_le_one_sub_of_l2Inner_poincare
    (isStochasticMatrix_walkMatrix_of_connected hconn hcard)
    G.isReversibleMeasure_walkMatrix_degProb
    (isProbDist_degProb_of_connected hconn hcard) (degProb_pos_of_connected hconn hcard)
    fun f hf ↦ ?_
  rw [one_div_mul_eq_div, div_le_iff₀ hmD, mul_comm]
  exact l2Inner_le_card_edgeFinset_mul_diam_of_mean_zero hconn hcard hf

/-- **Landau–Odlyzko eigenvalue bound**: for a connected finite simple graph $G$ with $|V| \ge 2$,
$\lambda_2(P_G) \le 1 - 2 / (|V|\,d_{\max}(G)\,\mathrm{diam}(G))$. -/
theorem secondEigenvalue_walkMatrix_le_one_sub_two_div {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.secondEigenvalue ≤
      1 - 2 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (G.diam : ℝ)) := by
  have h1 := secondEigenvalue_walkMatrix_le_one_sub_inv_edges_diam hconn hcard
  have hm : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hconn hcard)
  have hd : (0 : ℝ) < G.diam := Nat.cast_pos.mpr (diam_pos_of_connected hconn hcard)
  have hn : (0 : ℝ) < Fintype.card V := by have := hconn.nonempty; positivity
  have hΔ : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (maxDegree_pos_of_connected hconn hcard)
  have hdeg_le : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
    exact_mod_cast G.two_mul_card_edgeFinset_le_card_mul_maxDegree
  have hdiv : 2 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (G.diam : ℝ)) ≤
      1 / ((G.edgeFinset.card : ℝ) * (G.diam : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- **Landau–Odlyzko $(1 + \mathrm{diam})$ bound**: for a connected finite simple graph $G$ with
$|V| \ge 2$, $\lambda_2(P_G) \le 1 - 1 / (|V|\,d_{\max}(G)\,(1 + \mathrm{diam}(G)))$. -/
theorem secondEigenvalue_walkMatrix_le_one_sub_one_div {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.secondEigenvalue ≤
      1 - 1 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ))) := by
  have h1 := secondEigenvalue_walkMatrix_le_one_sub_two_div hconn hcard
  have hd_ge : (1 : ℝ) ≤ G.diam := by exact_mod_cast diam_pos_of_connected hconn hcard
  have hn : (0 : ℝ) < Fintype.card V := by have := hconn.nonempty; positivity
  have hΔ : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (maxDegree_pos_of_connected hconn hcard)
  have hdiv : 1 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ))) ≤
      2 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (G.diam : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hn hΔ]
  linarith

/-- **Landau–Odlyzko cubic bound**: for every connected finite simple graph $G$ with $|V| \ge 2$,
$\lambda_2(P_G) < 1 - 1 / |V|^3$. -/
theorem secondEigenvalue_walkMatrix_lt_one_sub_inv_card_cube {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.secondEigenvalue < 1 - 1 / (Fintype.card V : ℝ) ^ 3 := by
  have h1 := secondEigenvalue_walkMatrix_le_one_sub_one_div hconn hcard
  have := hconn.nonempty
  have hn_ge : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (maxDegree_pos_of_connected hconn hcard)
  have hΔ_le : (G.maxDegree : ℝ) + 1 ≤ Fintype.card V := by
    exact_mod_cast G.maxDegree_lt_card_verts
  have hD_le : 1 + (G.diam : ℝ) ≤ Fintype.card V := by
    have := diam_lt_card_of_connected hconn
    exact_mod_cast (by omega : 1 + G.diam ≤ Fintype.card V)
  have hprod_lt : (Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ)) <
      (Fintype.card V : ℝ) ^ 3 := by
    have h2 : (Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ)) ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hD_le
        (by positivity) (by nlinarith)
    have hsq : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    nlinarith [show (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) ^ 3 - (Fintype.card V : ℝ) ^ 2 by ring]
  have hdiv := one_div_lt_one_div_of_lt (by positivity) hprod_lt
  linarith

/-- **Lazy SRW spectral radius bound** in $(|V|\,d_{\max}(G)\,(1 + \mathrm{diam}(G)))$ form:
$\lambda_*(P_{G,\mathrm{lazy}}) \le 1 - 1 / (2\,|V|\,d_{\max}(G)\,(1 + \mathrm{diam}(G)))$. -/
theorem secondEigenvalueAbs_lazyChain_walkMatrix_le_one_sub_two_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.lazyChain.secondEigenvalueAbs ≤
      1 - 1 / (2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ))) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlazy := Matrix.secondEigenvalueAbs_lazyChain
    (isStochasticMatrix_walkMatrix_of_connected hconn hcard)
    G.isReversibleMeasure_walkMatrix_degProb
    (isProbDist_degProb_of_connected hconn hcard) (degProb_pos_of_connected hconn hcard)
  have hbd := secondEigenvalue_walkMatrix_le_one_sub_one_div hconn hcard
  have hhalf : 1 / (2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ))) =
      (1 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) * (1 + (G.diam : ℝ)))) / 2 := by field_simp
  rw [hlazy]; linarith

/-- **Lazy SRW cubic spectral radius bound**:
$\lambda_*(P_{G,\mathrm{lazy}}) < 1 - 1 / (2\,|V|^3)$. -/
theorem secondEigenvalueAbs_lazyChain_walkMatrix_lt_one_sub_inv_two_card_cube {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.walkMatrix.lazyChain.secondEigenvalueAbs < 1 - 1 / (2 * (Fintype.card V : ℝ) ^ 3) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlazy := Matrix.secondEigenvalueAbs_lazyChain
    (isStochasticMatrix_walkMatrix_of_connected hconn hcard)
    G.isReversibleMeasure_walkMatrix_degProb
    (isProbDist_degProb_of_connected hconn hcard) (degProb_pos_of_connected hconn hcard)
  have hbd := secondEigenvalue_walkMatrix_lt_one_sub_inv_card_cube hconn hcard
  have hhalf : 1 / (2 * (Fintype.card V : ℝ) ^ 3) = (1 / (Fintype.card V : ℝ) ^ 3) / 2 := by
    field_simp
  rw [hlazy]; linarith
end LandauOdlyzkoBounds

/-! ### 5. Sharpness and positive witnesses: bipartite $K_2$ and non-bipartite $K_3$ -/

section Witnesses

/-- On the two-vertex complete graph $K_2$, `walkMatrix` equals `Matrix.swapMatrixFinTwo`. -/
theorem walkMatrix_top_fin_two_eq_swapMatrixFinTwo :
    (⊤ : SimpleGraph (Fin 2)).walkMatrix = swapMatrixFinTwo := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [swapMatrixFinTwo_apply]
  · have hdeg : (⊤ : SimpleGraph (Fin 2)).degree i = 1 := by simp [complete_graph_degree]
    simp [swapMatrixFinTwo_apply, hij, hdeg]

/-- **Bipartite sharpness witness on $K_2$** (`⊤ : SimpleGraph (Fin 2)`):
`secondEigenvalueAbs = 1`, `secondEigenvalue = -1 ≤ 1 - 1 / 4 < 1 - 1 / 8`, and
`lazyChain.secondEigenvalueAbs = 0`. -/
theorem witness_complete_fin_two :
    (⊤ : SimpleGraph (Fin 2)).walkMatrix.secondEigenvalueAbs = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).walkMatrix.secondEigenvalue = -1 ∧
      (⊤ : SimpleGraph (Fin 2)).walkMatrix.secondEigenvalue ≤
        1 - 1 / ((Fintype.card (Fin 2) : ℝ) * ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) *
          (1 + ((⊤ : SimpleGraph (Fin 2)).diam : ℝ))) ∧
      (⊤ : SimpleGraph (Fin 2)).walkMatrix.secondEigenvalue <
        1 - 1 / (Fintype.card (Fin 2) : ℝ) ^ 3 ∧
      (⊤ : SimpleGraph (Fin 2)).walkMatrix.lazyChain.secondEigenvalueAbs = 0 ∧
      (1 - 1 / ((Fintype.card (Fin 2) : ℝ) * ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) *
        (1 + ((⊤ : SimpleGraph (Fin 2)).diam : ℝ))) = 1 - 1 / 4) ∧
      (1 - 1 / (Fintype.card (Fin 2) : ℝ) ^ 3 = 1 - 1 / 8) ∧
      (-1 : ℝ) ≤ 1 - 1 / 4 ∧ (1 - 1 / 4 : ℝ) < 1 - 1 / 8 := by
  have hmax : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by simp [maxDegree_top]
  have hdiam : (⊤ : SimpleGraph (Fin 2)).diam = 1 := by simp [diam_top]
  have h1 := secondEigenvalue_walkMatrix_le_one_sub_one_div (G := (⊤ : SimpleGraph (Fin 2)))
    connected_top (by simp)
  have h2 := secondEigenvalue_walkMatrix_lt_one_sub_inv_card_cube
    (G := (⊤ : SimpleGraph (Fin 2))) connected_top (by simp)
  rw [walkMatrix_top_fin_two_eq_swapMatrixFinTwo] at h1 h2 ⊢
  refine ⟨Matrix.secondEigenvalueAbs_swapMatrixFinTwo, Matrix.secondEigenvalue_swapMatrixFinTwo,
    h1, h2, Matrix.secondEigenvalueAbs_lazyChain_swapMatrixFinTwo, ?_, ?_, by norm_num, by norm_num⟩
    <;> simp [hmax, hdiam] <;> norm_num

private lemma walkMatrix_top_fin_three_apply (i j : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).walkMatrix i j = if i ≠ j then (1 / 2 : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · have hdeg : (⊤ : SimpleGraph (Fin 3)).degree i = 2 := by simp [complete_graph_degree]
    simp [hij, hdeg]

private lemma charpoly_walkMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).walkMatrix.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 / 2 : ℝ)) ^ 2 := by
  open Polynomial in
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, walkMatrix_top_fin_three_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ h01, Matrix.diagonal_apply_ne _ h02,
    Matrix.diagonal_apply_ne _ h01.symm, Matrix.diagonal_apply_ne _ h12,
    Matrix.diagonal_apply_ne _ h02.symm, Matrix.diagonal_apply_ne _ h12.symm,
    ne_eq, h01, h02, h12, h01.symm, h02.symm, h12.symm, not_true_eq_false, not_false_eq_true,
    ↓reduceIte, map_zero, sub_zero, zero_sub]
  set a : ℝ[X] := C (1 / 2 : ℝ)
  rw [show C (1 : ℝ) = a + a by rw [← map_add]; norm_num [a],
    show C (-1 / 2 : ℝ) = -a by rw [← map_neg]; norm_num [a]]; ring

private lemma charpoly_map_complex_walkMatrix_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).walkMatrix.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (-1 / 2 : ℂ)) ^ 2 := by
  rw [show ((⊤ : SimpleGraph (Fin 3)).walkMatrix.map Complex.ofReal).charpoly =
      (⊤ : SimpleGraph (Fin 3)).walkMatrix.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map _ Complex.ofRealHom, charpoly_walkMatrix_top_fin_three]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

private lemma rootMultiplicity_one_sub_sq {K : Type*} [Field K] {r : K} (hne : r ≠ 1) :
    ((Polynomial.X - Polynomial.C (1 : K)) * (Polynomial.X - Polynomial.C r) ^ 2).rootMultiplicity
      1 = 1 := by
  open Polynomial in
  classical
  have hnz : (X - C (1 : K)) * (X - C r) ^ 2 ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero 2 (X_sub_C_ne_zero _))
  have hnz2 : (X - C r) * (X - C r) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  rw [sq, rootMultiplicity_mul (by rw [← sq]; exact hnz), rootMultiplicity_mul hnz2,
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]; simp [hne.symm]

/-- On $K_3$ (`⊤ : SimpleGraph (Fin 3)`), `secondEigenvalue = -1 / 2`. -/
theorem secondEigenvalue_walkMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).walkMatrix.secondEigenvalue = -1 / 2 := by
  open Polynomial in
  have hcp := charpoly_walkMatrix_top_fin_three
  have hne : (-1 / 2 : ℝ) ≠ 1 := by norm_num
  have hset : {r : ℝ | (r ≠ 1 ∧ (⊤ : SimpleGraph (Fin 3)).walkMatrix.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ (⊤ : SimpleGraph (Fin 3)).walkMatrix.charpoly.rootMultiplicity 1)} =
      {-1 / 2} := by
    ext r; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ hr ▸ Or.inl ⟨hne, by rw [hcp]; simp⟩⟩
    rintro (⟨hr1, hroot⟩ | ⟨rfl, hm⟩)
    · rw [hcp, IsRoot.def] at hroot
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff,
        sub_eq_zero] at hroot
      exact hroot.resolve_left hr1
    · rw [hcp, rootMultiplicity_one_sub_sq hne] at hm; omega
  rw [Matrix.secondEigenvalue_def, hset, csSup_singleton]

/-- On $K_3$ (`⊤ : SimpleGraph (Fin 3)`), `secondEigenvalueAbs = 1 / 2`. -/
theorem secondEigenvalueAbs_walkMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).walkMatrix.secondEigenvalueAbs = 1 / 2 := by
  open Polynomial in
  have hcp := charpoly_map_complex_walkMatrix_top_fin_three
  have hne : (-1 / 2 : ℂ) ≠ 1 := by norm_num
  have hset : {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ ((⊤ : SimpleGraph (Fin 3)).walkMatrix.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ ((⊤ : SimpleGraph (Fin 3)).walkMatrix.map
          Complex.ofReal).charpoly.rootMultiplicity 1)) ∧ r = ‖μ‖} = {1 / 2} := by
    ext r; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ hr ▸ ⟨-1 / 2, Or.inl ⟨hne, by rw [hcp]; simp⟩, by norm_num⟩⟩
    rintro ⟨μ, (⟨hμ1, hroot⟩ | ⟨rfl, hm⟩), rfl⟩
    · rw [hcp, IsRoot.def] at hroot
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff,
        sub_eq_zero] at hroot
      rw [hroot.resolve_left hμ1]; norm_num
    · rw [hcp, rootMultiplicity_one_sub_sq hne] at hm; omega
  rw [Matrix.secondEigenvalueAbs_def, hset, csSup_singleton]

/-- **Non-bipartite positive witness on $K_3$** (`⊤ : SimpleGraph (Fin 3)`):
`secondEigenvalue = -1 / 2` and `secondEigenvalueAbs = 1 / 2`, both satisfying
`≤ 1 - 1 / 12 < 1 - 1 / 27`, and `lazyChain.secondEigenvalueAbs = 1 / 4`. -/
theorem witness_complete_fin_three :
    (⊤ : SimpleGraph (Fin 3)).walkMatrix.secondEigenvalue = -1 / 2 ∧
      (⊤ : SimpleGraph (Fin 3)).walkMatrix.secondEigenvalueAbs = 1 / 2 ∧
      (⊤ : SimpleGraph (Fin 3)).walkMatrix.lazyChain.secondEigenvalueAbs = 1 / 4 ∧
      (1 - 1 / ((Fintype.card (Fin 3) : ℝ) * ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) *
        (1 + ((⊤ : SimpleGraph (Fin 3)).diam : ℝ))) = 1 - 1 / 12) ∧
      (1 - 1 / (Fintype.card (Fin 3) : ℝ) ^ 3 = 1 - 1 / 27) ∧
      (-1 / 2 : ℝ) ≤ 1 - 1 / 12 ∧ (1 / 2 : ℝ) ≤ 1 - 1 / 12 ∧
      (1 - 1 / 12 : ℝ) < 1 - 1 / 27 := by
  have hlazy := Matrix.secondEigenvalueAbs_lazyChain
    (isStochasticMatrix_walkMatrix_of_connected (G := (⊤ : SimpleGraph (Fin 3)))
      connected_top (by simp))
    (⊤ : SimpleGraph (Fin 3)).isReversibleMeasure_walkMatrix_degProb
    (isProbDist_degProb_of_connected (G := (⊤ : SimpleGraph (Fin 3))) connected_top (by simp))
    (degProb_pos_of_connected (G := (⊤ : SimpleGraph (Fin 3))) connected_top (by simp))
  rw [secondEigenvalue_walkMatrix_top_fin_three] at hlazy
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by simp [maxDegree_top]
  have hdiam : (⊤ : SimpleGraph (Fin 3)).diam = 1 := by simp [diam_top]
  refine ⟨secondEigenvalue_walkMatrix_top_fin_three, secondEigenvalueAbs_walkMatrix_top_fin_three,
    by linarith, ?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
    simp [hmax, hdiam] <;> norm_num
end Witnesses
end SimpleGraph
