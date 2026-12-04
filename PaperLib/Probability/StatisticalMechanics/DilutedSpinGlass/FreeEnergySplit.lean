module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.HighTempExpansion
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Data.Sym.Card
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Binomial Random Graph Edge Factorization and Quenched Free Energy Split

Boolean edge-indicator encoding `graphEquivBool` for `SimpleGraph.binomialRandom` on finite
vertex sets `V`, product Bernoulli factorization, expected edge count, and the high-temperature
quenched free energy split for the diluted Edwards–Anderson model under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.nonDiagPairs`: off-diagonal unordered vertex pairs `{u, v}` with
  `u ≠ v`.
- `PaperLib.ProbabilityTheory.graphEquivBool`: canonical equivalence between `SimpleGraph V` and
  Boolean edge indicators on `nonDiagPairs (V := V)`.

## Main results

- `PaperLib.ProbabilityTheory.card_nonDiagPairs`,
  `PaperLib.ProbabilityTheory.sum_nonDiagPairs_edgeSpinProd`: cardinality $\binom{|V|}{2}$ and
  two-body spin sum identity.
- `PaperLib.ProbabilityTheory.binomialRandom_eq_map_graphEquivBool`,
  `PaperLib.ProbabilityTheory.measurePreserving_graphEquivBool`,
  `PaperLib.ProbabilityTheory.integral_prod_binomialRandom`,
  `PaperLib.ProbabilityTheory.integral_edgeSet_ncard_binomialRandom`: Bernoulli product law,
  product expectation factorization, and expected edge count.
- `PaperLib.ProbabilityTheory.eaQuenchedFreeEnergy_eq_phiRS0_add`: high-temperature quenched free
  energy decomposition $f_{\mathrm{EA}}(\beta, d) = \Phi_{\mathrm{RS}, 0}(\beta, d) +
  \limsup_{n \to \infty} \frac{1}{n} \mathbb{E}_{G, J}[\ln \widetilde{Z}_{G, J, \beta}]$ for
  $d > 0$.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Off-diagonal unordered pairs and two-body spin sums -/

section NonDiagPairs

/-- Finite set of unordered off-diagonal vertex pairs `{u, v}` with `u ≠ v`. -/
def nonDiagPairs {V : Type*} [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (¬ ·.IsDiag)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nonDiagPairs`. -/
theorem nonDiagPairs_def {V : Type*} [Fintype V] [DecidableEq V] :
    nonDiagPairs (V := V) = Finset.univ.filter (¬ ·.IsDiag) := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.nonDiagPairs`. -/
@[simp, grind =]
theorem mem_nonDiagPairs_iff {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ nonDiagPairs (V := V) ↔ ¬ e.IsDiag := by
  simp [nonDiagPairs_def]

/-- Cardinality of `PaperLib.ProbabilityTheory.nonDiagPairs` equals `(|V|).choose 2`. -/
@[simp]
theorem card_nonDiagPairs {V : Type*} [Fintype V] [DecidableEq V] :
    (nonDiagPairs (V := V)).card = (Fintype.card V).choose 2 := by
  rw [nonDiagPairs_def, ← Sym2.card_subtype_not_diag (α := V), Fintype.card_subtype]

/-- Two-body spin sum identity over unordered off-diagonal pairs:
$\sum_{e \in \binom{V}{2}} \rho_e = \frac{1}{2}\bigl((\sum_{u \in V} s(\rho_u))^2 - |V|\bigr)$. -/
theorem sum_nonDiagPairs_edgeSpinProd {V : Type*} [Fintype V] [DecidableEq V] (ρ : V → Bool) :
    (∑ e ∈ nonDiagPairs (V := V), edgeSpinProd ρ e) =
      (1 / 2 : ℝ) * ((∑ u : V, isingSpin (ρ u)) ^ 2 - (Fintype.card V : ℝ)) := by
  have hsq : (∑ u : V, isingSpin (ρ u)) ^ 2 =
      ∑ p : V × V, isingSpin (ρ p.1) * isingSpin (ρ p.2) := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
  have hsplit : (∑ p : V × V, isingSpin (ρ p.1) * isingSpin (ρ p.2)) =
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 = p.2),
        isingSpin (ρ p.1) * isingSpin (ρ p.2)) +
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2),
        isingSpin (ρ p.1) * isingSpin (ρ p.2)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : V × V ↦ p.1 = p.2)
      (fun p : V × V ↦ isingSpin (ρ p.1) * isingSpin (ρ p.2))).symm
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 = p.2),
      isingSpin (ρ p.1) * isingSpin (ρ p.2)) = (Fintype.card V : ℝ) := by
    have hbij : (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 = p.2),
        isingSpin (ρ p.1) * isingSpin (ρ p.2)) = ∑ _u : V, (1 : ℝ) :=
      Finset.sum_bij' (fun p _ ↦ p.1) (fun u _ ↦ (u, u))
        (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2) (fun _ _ ↦ rfl)
        (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, ← sq, isingSpin_sq])
    rw [hbij]; simp
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2),
      isingSpin (ρ p.1) * isingSpin (ρ p.2)) =
      2 * ∑ e ∈ nonDiagPairs (V := V), edgeSpinProd ρ e := by
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2),
        s(p.1, p.2) ∈ nonDiagPairs (V := V) := fun p hp ↦
      mem_nonDiagPairs_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp hp).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using mem_nonDiagPairs_iff.mp he
    have hfib : (Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2)).filter
        (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff, Sym2.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
        fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab, hab.symm]⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab (Prod.ext_iff.mp h).1)]
    simp [edgeSpinProd_mk, mul_comm, two_mul]
  linarith

end NonDiagPairs

/-! ### 2. Edge-indicator equivalence and binomial random graph factorization -/

section BinomialRandomGraphFactorization

private lemma measurableSingletonClass_simpleGraph (V : Type*) [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    rw [← SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image, Set.image_singleton]
    exact MeasurableSet.singleton _

/-- Canonical equivalence between finite simple graphs on `V` and Boolean edge indicators on
`nonDiagPairs (V := V)`. -/
def graphEquivBool (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagPairs (V := V) → Bool) where
  toFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  invFun x :=
    SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : e ∈ nonDiagPairs (V := V), x ⟨e, h⟩ = true}
  left_inv G := by
    dsimp only
    have hset : {e : Sym2 V | ∃ h : e ∈ nonDiagPairs (V := V),
        @decide (e ∈ G.edgeSet) (Classical.propDecidable _) = true} = G.edgeSet := by
      ext e; simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
      refine ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨mem_nonDiagPairs_iff.mpr ?_, he⟩⟩
      rw [← Sym2.mem_diagSet]; exact SimpleGraph.edgeSet_subset_compl_diagSet G he
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv x := by
    dsimp only; ext e
    have he_not_diag : e.1 ∉ Sym2.diagSet := by
      rw [Sym2.mem_diagSet]; exact mem_nonDiagPairs_iff.mp e.2
    have hmem : e.1 ∈ (SimpleGraph.fromEdgeSet
        {e' : Sym2 V | ∃ h : e' ∈ nonDiagPairs (V := V), x ⟨e', h⟩ = true}).edgeSet ↔
        x e = true := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
      simp only [Set.mem_ofPred_eq, he_not_diag, not_false_eq_true, and_true]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨e.2, hx⟩⟩
    cases hx : x e
    · rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), hmem, hx]
      exact Bool.false_ne_true
    · rw [@decide_eq_true_iff _ (Classical.propDecidable _), hmem, hx]

/-- Evaluation of `PaperLib.ProbabilityTheory.graphEquivBool`. -/
@[simp]
theorem graphEquivBool_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : nonDiagPairs (V := V)) :
    graphEquivBool V G e = @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _) := by rfl

/-- Boolean `true` characterization for `PaperLib.ProbabilityTheory.graphEquivBool`. -/
theorem graphEquivBool_apply_eq_true {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : nonDiagPairs (V := V)) :
    graphEquivBool V G e = true ↔ e.1 ∈ G.edgeSet := by
  simp [decide_eq_true_eq]

/-- Edge-set membership characterization for `(graphEquivBool V).symm`. -/
theorem mem_edgeSet_graphEquivBool_symm {V : Type*} [Fintype V] [DecidableEq V]
    (x : nonDiagPairs (V := V) → Bool) {e : Sym2 V} :
    e ∈ ((graphEquivBool V).symm x).edgeSet ↔
      ∃ h : e ∈ nonDiagPairs (V := V), x ⟨e, h⟩ = true := by
  have hsymm : (graphEquivBool V).symm x = SimpleGraph.fromEdgeSet
      {e' : Sym2 V | ∃ h : e' ∈ nonDiagPairs (V := V), x ⟨e', h⟩ = true} := by rfl
  rw [hsymm, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun ⟨h, hx⟩ ↦ ⟨⟨h, hx⟩, ?_⟩⟩
  rw [Sym2.mem_diagSet]; exact mem_nonDiagPairs_iff.mp h

private lemma edgeSet_ncard_eq_edgeFinset_card {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun x ↦ ⟨x.1, SimpleGraph.mem_edgeFinset.mpr x.2⟩,
      fun x ↦ ⟨x.1, SimpleGraph.mem_edgeFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma edgeSet_ncard_eq_card_filter_graphEquivBool {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.edgeSet.ncard =
      (Finset.univ.filter fun e : nonDiagPairs (V := V) ↦ graphEquivBool V G e = true).card := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeSet_ncard_eq_edgeFinset_card G]
  symm
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ?_)
  · rw [SimpleGraph.mem_edgeFinset]
    exact (graphEquivBool_apply_eq_true G e).mp (Finset.mem_filter.mp he).2
  · have he_edge : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    have he_nd : e ∈ nonDiagPairs (V := V) := mem_nonDiagPairs_iff.mpr (by
      rw [← Sym2.mem_diagSet]; exact SimpleGraph.edgeSet_subset_compl_diagSet G he_edge)
    exact ⟨⟨e, he_nd⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (graphEquivBool_apply_eq_true G ⟨e, he_nd⟩).mpr he_edge⟩, rfl⟩

/-- Identification of `SimpleGraph.binomialRandom V p` with the pushforward along
`(graphEquivBool V).symm` of the product Bernoulli measure on `nonDiagPairs (V := V) → Bool`. -/
theorem binomialRandom_eq_map_graphEquivBool {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    SimpleGraph.binomialRandom V p =
      (Measure.pi fun _ : nonDiagPairs (V := V) ↦ Ber((true : Bool), false, p)).map
        (graphEquivBool V).symm := by
  let _ := measurableSingletonClass_simpleGraph V
  let _ : Countable (SimpleGraph V) := (graphEquivBool V).injective.countable
  refine Measure.ext_iff_singleton.mpr fun G ↦ ?_
  rw [SimpleGraph.binomialRandom_singleton p G, Nat.card_eq_fintype_card,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton G),
    show (graphEquivBool V).symm ⁻¹' {G} = {graphEquivBool V G} from
      Set.ext fun x ↦ (graphEquivBool V).symm_apply_eq,
    Measure.pi_singleton, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : nonDiagPairs (V := V) ↦ graphEquivBool V G e = true)
      (fun e : nonDiagPairs (V := V) ↦ Ber((true : Bool), false, p) {graphEquivBool V G e})]
  have hF_card : (Finset.univ.filter (fun e : nonDiagPairs (V := V) ↦
      ¬ (graphEquivBool V G e = true))).card = (Fintype.card V).choose 2 - G.edgeSet.ncard := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (nonDiagPairs (V := V))))
      (p := fun e ↦ graphEquivBool V G e = true)
    rw [Finset.card_univ, Fintype.card_coe, card_nonDiagPairs,
      ← edgeSet_ncard_eq_card_filter_graphEquivBool G] at hsum
    omega
  have hT : (∏ e ∈ Finset.univ.filter (fun e : nonDiagPairs (V := V) ↦
      graphEquivBool V G e = true), Ber((true : Bool), false, p) {graphEquivBool V G e}) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ G.edgeSet.ncard := by
    rw [Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
      Finset.prod_const, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl (by simp), edgeSet_ncard_eq_card_filter_graphEquivBool G]
  have hF : (∏ e ∈ Finset.univ.filter (fun e : nonDiagPairs (V := V) ↦
      ¬ (graphEquivBool V G e = true)), Ber((true : Bool), false, p) {graphEquivBool V G e}) =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^
        ((Fintype.card V).choose 2 - G.edgeSet.ncard) := by
    rw [Finset.prod_congr rfl fun e he ↦ by
        rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2],
      Finset.prod_const, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) rfl, hF_card]
  rw [hT, hF]

/-- Measure-preserving identification between `SimpleGraph.binomialRandom V p` and the product
Bernoulli measure on `nonDiagPairs (V := V) → Bool`. -/
theorem measurePreserving_graphEquivBool {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    MeasurePreserving (graphEquivBool V) (SimpleGraph.binomialRandom V p)
      (Measure.pi fun _ : nonDiagPairs (V := V) ↦ Ber((true : Bool), false, p)) := by
  let _ := measurableSingletonClass_simpleGraph V
  let _ : Countable (SimpleGraph V) := (graphEquivBool V).injective.countable
  refine ⟨measurable_of_countable (graphEquivBool V), ?_⟩
  rw [binomialRandom_eq_map_graphEquivBool p,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    show (graphEquivBool V) ∘ (graphEquivBool V).symm = id from
      funext (graphEquivBool V).apply_symm_apply, Measure.map_id]

/-- Exact product factorization of expectations of edge-indicator products under `G(V, p)`. -/
theorem integral_prod_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (w : Sym2 V → Bool → ℝ) :
    ∫ G : SimpleGraph V,
        (∏ e ∈ nonDiagPairs (V := V), w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)))
        ∂SimpleGraph.binomialRandom V p =
      ∏ e ∈ nonDiagPairs (V := V), ((p : ℝ) * w e true + (1 - (p : ℝ)) * w e false) := by
  let _ := measurableSingletonClass_simpleGraph V
  let _ : Countable (SimpleGraph V) := (graphEquivBool V).injective.countable
  rw [binomialRandom_eq_map_graphEquivBool p, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hint : (fun x : nonDiagPairs (V := V) → Bool ↦ ∏ e ∈ nonDiagPairs (V := V),
        w e (@decide (e ∈ ((graphEquivBool V).symm x).edgeSet) (Classical.propDecidable _))) =
      fun x : nonDiagPairs (V := V) → Bool ↦ ∏ e : nonDiagPairs (V := V), w e.1 (x e) := by
    ext x
    rw [← Finset.prod_coe_sort (nonDiagPairs (V := V)) (fun e ↦
      w e (@decide (e ∈ ((graphEquivBool V).symm x).edgeSet) (Classical.propDecidable _)))]
    exact Finset.prod_congr rfl fun e _ ↦ by
      rw [← graphEquivBool_apply ((graphEquivBool V).symm x) e, (graphEquivBool V).apply_symm_apply]
  rw [hint, integral_fintype_prod_eq_prod
      (f := fun (e : nonDiagPairs (V := V)) (z : Bool) ↦ w e.1 z),
    ← Finset.prod_coe_sort (nonDiagPairs (V := V))
      (fun e ↦ (p : ℝ) * w e true + (1 - (p : ℝ)) * w e false)]
  exact Finset.prod_congr rfl fun e _ ↦ by
    rw [integral_bernoulliMeasure (true : Bool) false p (fun z ↦ w e.1 z), smul_eq_mul, smul_eq_mul]

/-- Expected edge count of `SimpleGraph.binomialRandom V p` equals `(|V|).choose 2 * p`. -/
theorem integral_edgeSet_ncard_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    ∫ G : SimpleGraph V, (G.edgeSet.ncard : ℝ) ∂SimpleGraph.binomialRandom V p =
      ((Fintype.card V).choose 2 : ℝ) * (p : ℝ) := by
  classical
  let _ := measurableSingletonClass_simpleGraph V
  let _ : Countable (SimpleGraph V) := (graphEquivBool V).injective.countable
  rw [binomialRandom_eq_map_graphEquivBool p, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hcard : ∀ x : nonDiagPairs (V := V) → Bool,
      (((graphEquivBool V).symm x).edgeSet.ncard : ℝ) =
        ∑ e : nonDiagPairs (V := V), if x e then (1 : ℝ) else 0 := fun x ↦ by
    rw [edgeSet_ncard_eq_card_filter_graphEquivBool ((graphEquivBool V).symm x)]
    simp_rw [(graphEquivBool V).apply_symm_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> norm_num
  simp_rw [hcard]
  rw [integral_finsetSum Finset.univ fun e _ ↦ Integrable.of_finite]
  have hcoord : ∀ e : nonDiagPairs (V := V),
      ∫ x : nonDiagPairs (V := V) → Bool, (fun z : Bool ↦ if z then (1 : ℝ) else 0) (x e)
        ∂Measure.pi (fun _ : nonDiagPairs (V := V) ↦ Ber((true : Bool), false, p)) = (p : ℝ) :=
    fun e ↦ by
      rw [integral_comp_eval (μ := fun _ : nonDiagPairs (V := V) ↦ Ber((true : Bool), false, p))
          (f := fun z : Bool ↦ if z then (1 : ℝ) else 0)
          (measurable_of_countable _).aestronglyMeasurable,
        integral_bernoulliMeasure (true : Bool) false p (fun z ↦ if z then (1 : ℝ) else 0)]
      simp
  rw [Finset.sum_congr rfl fun e _ ↦ hcoord e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_coe, card_nonDiagPairs]

end BinomialRandomGraphFactorization

/-! ### 3. Quenched free energy splitting for the diluted Edwards–Anderson model -/

section QuenchedFreeEnergySplit

private lemma nat_cast_choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ m =>
    have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (k + k + 1) * (k + k) = 2 * ((k + k + 1) * k) by ring,
          Nat.mul_div_right _ zero_lt_two]
      · rw [show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
          Nat.mul_div_right _ zero_lt_two]
    have h2r : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast h2
    have hm : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [← hm] at h2r; linarith

private lemma integral_log_spinGlassNormPartition_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (β : ℝ) :
    -(G.edgeSet.ncard : ℝ) * (∫ x : ℝ, |β| * |x| ∂gaussianReal 0 1) ≤
      ∫ J : Sym2 V → ℝ, Real.log (spinGlassNormPartition G J β)
        ∂treeSpinGlassMeasure V (gaussianReal 0 1) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let μ := treeSpinGlassMeasure V (gaussianReal 0 1)
  have hmp (e : Sym2 V) : MeasurePreserving (fun J : Sym2 V → ℝ ↦ J e) μ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Sym2 V ↦ gaussianReal 0 1) e
  have hint_eval (e : Sym2 V) : Integrable (fun J : Sym2 V → ℝ ↦ |β| * |J e|) μ := by
    have h1 : Integrable (fun x : ℝ ↦ |β| * |x|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
    simpa [Function.comp_def] using (hmp e).integrable_comp_of_integrable h1
  have hint_sum : Integrable (fun J : Sym2 V → ℝ ↦ -(∑ e ∈ G.edgeFinset, |β| * |J e|)) μ :=
    (integrable_finsetSum G.edgeFinset fun e _ ↦ hint_eval e).neg
  have hpt : ∀ J : Sym2 V → ℝ,
      -(∑ e ∈ G.edgeFinset, |β| * |J e|) ≤ Real.log (spinGlassNormPartition G J β) := fun J ↦ by
    have h1 := Real.log_le_log (Finset.prod_pos fun e _ ↦ Real.exp_pos _)
      (prod_exp_neg_abs_le_spinGlassNormPartition G J β)
    rw [Real.log_prod (fun e _ ↦ (Real.exp_pos _).ne')] at h1
    simpa only [Real.log_exp, Finset.sum_neg_distrib, abs_mul] using h1
  have hmono : ∫ J : Sym2 V → ℝ, -(∑ e ∈ G.edgeFinset, |β| * |J e|) ∂μ ≤
      ∫ J : Sym2 V → ℝ, Real.log (spinGlassNormPartition G J β) ∂μ :=
    integral_mono hint_sum (integrable_log_spinGlassNormPartition G β) hpt
  have hterm : ∀ e ∈ G.edgeFinset,
      ∫ J : Sym2 V → ℝ, |β| * |J e| ∂μ = ∫ x : ℝ, |β| * |x| ∂gaussianReal 0 1 := fun e _ ↦ by
    have hmap : (∫ x : ℝ, |β| * |x| ∂(μ.map fun J : Sym2 V → ℝ ↦ J e)) =
        ∫ J : Sym2 V → ℝ, |β| * |J e| ∂μ :=
      integral_map (measurable_pi_apply e).aemeasurable (by fun_prop)
    rw [(hmp e).map_eq] at hmap; exact hmap.symm
  rw [integral_neg, integral_finsetSum G.edgeFinset fun e _ ↦ hint_eval e,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hmono
  rw [edgeSet_ncard_eq_edgeFinset_card G]
  linarith

private lemma ea_norm_partition_lower_bound (β : ℝ) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    -((∫ x : ℝ, |β| * |x| ∂gaussianReal 0 1) * (d / 2)) ≤
      (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
        Real.log (spinGlassNormPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) := by
  let C : ℝ := ∫ x : ℝ, |β| * |x| ∂gaussianReal 0 1
  have hC : 0 ≤ C := integral_nonneg fun x ↦ by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero, zero_mul]; nlinarith
  · classical
    let _ := measurableSingletonClass_simpleGraph (Fin n)
    let _ : Finite (SimpleGraph (Fin n)) := Finite.of_equiv _ (graphEquivBool (Fin n)).symm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : ∫ G : SimpleGraph (Fin n), (-(G.edgeSet.ncard : ℝ) * C)
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) ≤
        ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
          Real.log (spinGlassNormPartition G J β)
            ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
          ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) :=
      integral_mono Integrable.of_finite Integrable.of_finite
        fun G ↦ integral_log_spinGlassNormPartition_lower_bound G β
    have h2 : ∫ G : SimpleGraph (Fin n), (-(G.edgeSet.ncard : ℝ) * C)
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) =
        -(((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C) := by
      simp_rw [neg_mul]
      rw [integral_neg, integral_mul_const,
        integral_edgeSet_ncard_binomialRandom (eaEdgeProb d n), Fintype.card_fin]
    have hprob_le : (eaEdgeProb d n : ℝ) ≤ d / (n : ℝ) := by
      rw [eaEdgeProb_coe]; exact max_le (div_nonneg hd.le hn_pos.le) (min_le_left _ _)
    have hprod_le : (1 / (n : ℝ)) * ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) ≤ d / 2 := by
      have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [nat_cast_choose_two]; nlinarith
      calc (1 / (n : ℝ)) * ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ))
          ≤ (1 / (n : ℝ)) * (((n : ℝ) ^ 2 / 2) * (d / (n : ℝ))) := mul_le_mul_of_nonneg_left
            (mul_le_mul hch hprob_le (unitInterval.nonneg _) (by positivity)) (by positivity)
        _ = d / 2 := by field_simp [hn_pos.ne']
    have hbound : (1 / (n : ℝ)) * (((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C) ≤
        C * (d / 2) := by
      calc (1 / (n : ℝ)) * (((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C)
          = ((1 / (n : ℝ)) * ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ))) * C := by ring
        _ ≤ (d / 2) * C := mul_le_mul_of_nonneg_right hprod_le hC
        _ = C * (d / 2) := mul_comm _ _
    have hmul : -((1 / (n : ℝ)) * (((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C)) ≤
        (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
          Real.log (spinGlassNormPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
          ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) := by
      rw [h2] at h1
      have hsc := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
      simpa only [mul_neg] using hsc
    linarith

/-- Quenched free energy splitting for the diluted Edwards–Anderson model at edge density `d > 0`:
$f_{\mathrm{EA}}(\beta, d) = \Phi_{\mathrm{RS}, 0}(\beta, d) +
\limsup_{n \to \infty} \frac{1}{n} \mathbb{E}_{G, J}[\ln \widetilde{Z}_{G, J, \beta}]$. -/
theorem eaQuenchedFreeEnergy_eq_phiRS0_add (β : ℝ) {d : ℝ} (hd : 0 < d) :
    eaQuenchedFreeEnergy β d = phiRS0 β d + Filter.limsup (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
        Real.log (spinGlassNormPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)) Filter.atTop := by
  let u : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2 +
    ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * eaLogCoshMean β)
  let v : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
    Real.log (spinGlassNormPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
    ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)
  have hsplit : ∀ n : ℕ, (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
      Real.log (spinGlassIndPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
      ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) = u n + v n := fun n ↦ by
    classical
    let _ := measurableSingletonClass_simpleGraph (Fin n)
    let _ : Finite (SimpleGraph (Fin n)) := Finite.of_equiv _ (graphEquivBool (Fin n)).symm
    have hpt : ∀ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
        Real.log (spinGlassIndPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)) =
        (n : ℝ) * Real.log 2 + (G.edgeSet.ncard : ℝ) * eaLogCoshMean β +
        ∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassNormPartition G J β)
          ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1) := fun G ↦ by
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      rw [integral_log_spinGlassIndPartition_eq G β, Fintype.card_fin,
        edgeSet_ncard_eq_edgeFinset_card G]
    simp_rw [hpt]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_edgeSet_ncard_binomialRandom (eaEdgeProb d n), Fintype.card_fin]
    dsimp only [u, v]; ring
  have hu_tendsto : Tendsto u Filter.atTop (𝓝 (phiRS0 β d)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge d
    have hcongr : ∀ᶠ n : ℕ in Filter.atTop, u n =
        Real.log 2 + (1 - (n : ℝ)⁻¹) * ((d / 2) * eaLogCoshMean β) := by
      refine Filter.eventually_atTop.mpr ⟨max 1 N, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left 1 N).trans hn)
      have hdn : d ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
      have hprob : (eaEdgeProb d n : ℝ) = d / (n : ℝ) := by
        rw [eaEdgeProb_coe, min_eq_left ((div_le_one hn_pos).mpr hdn),
          max_eq_right (div_nonneg hd.le hn_pos.le)]
      dsimp only [u]; rw [hprob, nat_cast_choose_two]; field_simp [hn_pos.ne']
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦
        Real.log 2 + (1 - (n : ℝ)⁻¹) * ((d / 2) * eaLogCoshMean β))
        Filter.atTop (𝓝 (phiRS0 β d)) := by
      rw [phiRS0_def]
      simpa only [sub_zero, one_mul] using (tendsto_const_nhds (x := Real.log 2)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
          (tendsto_const_nhds (x := (d / 2) * eaLogCoshMean β)))
    exact hlim.congr' (hcongr.mono fun n hn ↦ hn.symm)
  have hv_le : Filter.atTop.IsBoundedUnder (· ≤ ·) v :=
    Filter.isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (integral_nonpos fun G ↦ integral_log_spinGlassNormPartition_nonpos G β))
  have hv_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) v :=
    Filter.isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n ↦ ea_norm_partition_lower_bound β hd n)
  have hle : Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤
      phiRS0 β d + Filter.limsup v Filter.atTop := by
    have hadd := limsup_add_le (f := Filter.atTop) (u := u) (v := v) hu_tendsto.isBoundedUnder_ge
      hu_tendsto.isBoundedUnder_le hv_ge.isCoboundedUnder_le hv_le
    rwa [hu_tendsto.limsup_eq] at hadd
  have hge : phiRS0 β d + Filter.limsup v Filter.atTop ≤
      Filter.limsup (fun n ↦ u n + v n) Filter.atTop := by
    have hadd := le_limsup_add (f := Filter.atTop) (u := v) (v := u) hv_le
      hv_ge.isCoboundedUnder_le hu_tendsto.isBoundedUnder_le hu_tendsto.isBoundedUnder_ge
    rw [hu_tendsto.liminf_eq, add_comm (Filter.limsup v Filter.atTop) (phiRS0 β d),
      show v + u = fun n ↦ u n + v n from funext fun n ↦ add_comm (v n) (u n)] at hadd
    exact hadd
  rw [eaQuenchedFreeEnergy_def, funext hsplit]
  exact le_antisymm hle hge

end QuenchedFreeEnergySplit

end PaperLib.ProbabilityTheory
