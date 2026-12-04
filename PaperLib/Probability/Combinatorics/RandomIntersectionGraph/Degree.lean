module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic

import PaperLib.Probability.Independence.BorelCantelli
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Random Intersection Graphs: Degree Moments, Stark's Binomial Law, and Covariance

This module establishes the degree distribution, conditional independence, and edge covariance
theory for random intersection graphs $G(V, W, p)$ built on
`PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic`:

1. **Conditional edge probability and expected degree**:
   `PaperLib.ProbabilityTheory.condEdgeProb` ($1 - (1 - p)^k$) as a `unitInterval`-valued
   parameter, and exact expectation $(|V| - 1)(1 - (1 - p^2)^{|W|})$ of
   `PaperLib.SimpleGraph.vertexDegree` under `PaperLib.ProbabilityTheory.bipartiteBernoulliMeasure`
   and `PaperLib.ProbabilityTheory.randomIntersectionGraphMeasure`.
2. **Stark's conditional binomial degree theorem**:
   Conditioned on vertex $v$ drawing feature subset $S \subseteq W$ (under non-null probability),
   the incident edge indicators `(randomIntersectionGraph ω).Adj v u` over $u \neq v$ are mutually
   independent `Ber(1, 0, condEdgeProb S.card p)` random variables under Mathlib's
   `ProbabilityTheory.cond`, so `vertexDegree (randomIntersectionGraph ·) v` follows
   `Bin(Fintype.card V - 1, condEdgeProb S.card p)`.
3. **Unconditional mixed-binomial degree law and boundary binomial regimes**:
   `PaperLib.ProbabilityTheory.mixedBinomialDegreePMF`, the exact mixed-binomial degree mass
   formula for $G(V, W, p)$, the closed-form isolated-vertex probability
   $(1 - p + p(1 - p)^{|V|-1})^{|W|}$, and exact agreement with a single binomial law when
   $|V| \le 2$, $|W| = 0$, $p = 0$, or $p = 1$.
4. **Incident-edge covariance and non-binomial witness**:
   Exact covariance $(1 - 2 p^2 + p^3)^{|W|} - (1 - p^2)^{2|W|} > 0$ for distinct incident edges
   when $W \neq \emptyset$ and $p \in (0, 1)$, together with the explicit `(Fin 3, Fin 1, 1/2)`
   witness showing `P(deg 0 = 0) = 5 / 8 ≠ 9 / 16` and covariance `1 / 16 > 0`.

## Main declarations

- `PaperLib.ProbabilityTheory.condEdgeProb`,
  `PaperLib.ProbabilityTheory.integral_vertexDegree_bipartiteBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.integral_vertexDegree_randomIntersectionGraphMeasure`.
- `PaperLib.ProbabilityTheory.iIndepFun_incidentEdgeIndicator_cond_featureFinset`,
  `PaperLib.ProbabilityTheory.hasLaw_incidentEdgeIndicator_cond_featureFinset`,
  `PaperLib.ProbabilityTheory.hasLaw_vertexDegree_cond_featureFinset`.
- `PaperLib.ProbabilityTheory.mixedBinomialDegreePMF`,
  `PaperLib.ProbabilityTheory.mixedBinomialDegreePMF_eq_sum`,
  `PaperLib.ProbabilityTheory.randomIntersectionGraphMeasure_real_vertexDegree_eq_mixedBinomial`,
  `PaperLib.ProbabilityTheory.mixedBinomialDegreePMF_zero`.
- `PaperLib.ProbabilityTheory.covariance_incidentEdgeIndicator_eq`,
  `PaperLib.ProbabilityTheory.covariance_incidentEdgeIndicator_pos`,
- `PaperLib.ProbabilityTheory.randomIntersectionGraphMeasure_finThree_finOne_half_vertexDegree_zero`
- `PaperLib.ProbabilityTheory.covariance_finThree_finOne_half_incidentEdgeIndicator`.
-/

public section

namespace PaperLib.ProbabilityTheory

open MeasureTheory _root_.SimpleGraph _root_.ProbabilityTheory PaperLib.SimpleGraph
open scoped ENNReal unitInterval _root_.ProbabilityTheory

/-! ### 1. Conditional edge probability and expected vertex degree -/

section ConditionalProbAndMean

/-- Conditional edge probability `1 - (1 - p) ^ k` in `unitInterval` given `k` features. -/
@[expose] def condEdgeProb (k : ℕ) (p : unitInterval) : unitInterval :=
  ⟨inclusionExclusionProb k (p : ℝ), inclusionExclusionProb_mem_Icc ⟨p.2.1, p.2.2⟩⟩

theorem condEdgeProb_def (k : ℕ) (p : unitInterval) :
    condEdgeProb k p =
      ⟨inclusionExclusionProb k (p : ℝ), inclusionExclusionProb_mem_Icc ⟨p.2.1, p.2.2⟩⟩ := rfl

@[simp, grind =] theorem coe_condEdgeProb (k : ℕ) (p : unitInterval) :
    (condEdgeProb k p : ℝ) = inclusionExclusionProb k (p : ℝ) := rfl

@[simp, grind =] theorem condEdgeProb_zero_left (p : unitInterval) :
    condEdgeProb 0 p = 0 := Subtype.ext (by simp)

@[simp, grind =] theorem condEdgeProb_zero_right (k : ℕ) :
    condEdgeProb k 0 = 0 := Subtype.ext (by simp)

@[simp, grind =] theorem condEdgeProb_one_left (p : unitInterval) :
    condEdgeProb 1 p = p := Subtype.ext (by simp)

@[simp, grind =] theorem condEdgeProb_succ_one_right (k : ℕ) :
    condEdgeProb (k + 1) 1 = 1 := Subtype.ext (by simp)

/-- At `p = 1`, `condEdgeProb k 1 = 1` whenever `k ≠ 0`. -/
theorem condEdgeProb_one_right {k : ℕ} (hk : k ≠ 0) : condEdgeProb k 1 = 1 :=
  Subtype.ext (by simp [inclusionExclusionProb_one_right hk])

private theorem measurableSet_randomIntersectionGraph_adj {V W : Type*} [Countable W] (v u : V) :
    MeasurableSet {ω : V × W → Bool | (randomIntersectionGraph ω).Adj v u} :=
  (measurableSet_setOfPred.2 (measurable_iff_adj.1 measurable_id v u)).preimage
    measurable_randomIntersectionGraph

/-- Expected vertex degree under `bipartiteBernoulliMeasure V W p` equals
`(|V| - 1) * (1 - (1 - p^2)^|W|)`. -/
theorem integral_vertexDegree_bipartiteBernoulliMeasure {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (v : V) :
    ∫ ω, (vertexDegree (randomIntersectionGraph ω) v : ℝ) ∂(bipartiteBernoulliMeasure V W p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * inclusionExclusionProb (Fintype.card W) ((p : ℝ) ^ 2) := by
  classical
  let A : V → Set (V × W → Bool) := fun u ↦ {ω | (randomIntersectionGraph ω).Adj v u}
  let μ := bipartiteBernoulliMeasure V W p
  have hcast : (fun ω : V × W → Bool ↦ (vertexDegree (randomIntersectionGraph ω) v : ℝ)) =
      fun ω ↦ ∑ u : V, (A u).indicator (1 : (V × W → Bool) → ℝ) ω := by
    ext ω
    rw [vertexDegree_eq_sum_indicator, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : (randomIntersectionGraph ω).Adj v u
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ A u from h)]; simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉ A u from h)]; simp
  have hint : ∀ u ∈ (Finset.univ : Finset V),
      Integrable (fun ω ↦ (A u).indicator (1 : (V × W → Bool) → ℝ) ω) μ := fun u _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_randomIntersectionGraph_adj v u)
  rw [hcast, integral_finsetSum _ hint]
  have hind : ∀ u : V,
      ∫ ω, (A u).indicator (1 : (V × W → Bool) → ℝ) ω ∂μ = μ.real (A u) := fun u ↦
    integral_indicator_one (measurableSet_randomIntersectionGraph_adj v u)
  simp_rw [hind, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hself : A v = ∅ := by ext ω; simp [A]
  have hoff : ∀ u ∈ Finset.univ.erase v,
      μ.real (A u) = inclusionExclusionProb (Fintype.card W) ((p : ℝ) ^ 2) := fun u hu ↦
    bipartiteBernoulliMeasure_real_adj p (Finset.ne_of_mem_erase hu).symm
  rw [hself, measureReal_empty, zero_add, Finset.sum_congr rfl hoff, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, nsmul_eq_mul]

/-- Expected vertex degree under `randomIntersectionGraphMeasure V W p` equals
`(|V| - 1) * (1 - (1 - p^2)^|W|)`. -/
theorem integral_vertexDegree_randomIntersectionGraphMeasure {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (v : V) :
    ∫ G : SimpleGraph V, (vertexDegree G v : ℝ) ∂(randomIntersectionGraphMeasure V W p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * inclusionExclusionProb (Fintype.card W) ((p : ℝ) ^ 2) := by
  have hm : AEStronglyMeasurable (fun G : SimpleGraph V ↦ (vertexDegree G v : ℝ))
      (randomIntersectionGraphMeasure V W p) :=
    (Measurable.of_discrete.comp (measurable_vertexDegree v)).aestronglyMeasurable
  rw [randomIntersectionGraphMeasure_def,
    integral_map measurable_randomIntersectionGraph.aemeasurable
      (by simpa [randomIntersectionGraphMeasure_def] using hm)]
  exact integral_vertexDegree_bipartiteBernoulliMeasure p v

end ConditionalProbAndMean

/-! ### 2. Stark's conditional binomial degree theorem -/

section StarkConditionalBinomial

private theorem cond_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₂] {A : Set α}
    (hA : MeasurableSet A) : (μ₁.prod μ₂)[|A ×ˢ Set.univ] = (μ₁[|A]).prod μ₂ := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [cond_apply (hA.prod MeasurableSet.univ), Set.prod_inter_prod, Set.univ_inter,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, cond_apply hA, measure_univ, mul_one,
    mul_assoc]

private lemma measurableSet_featureFinset_eq {V W : Type*} [Fintype W] (v : V) (S : Finset W) :
    MeasurableSet {ω : V × W → Bool | featureFinset ω v = S} :=
  (measurable_featureFinset v) (measurableSet_singleton S)

private theorem map_domRestrict_cond_featureFinset {V W : Type*} [Fintype W]
    (p : unitInterval) (v : V) (S : Finset W)
    (hS : bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} ≠ 0) :
    let T : Set (V × W) := {e | e.1 = v}
    ((bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]).map
        (Tᶜ : Set (V × W)).domRestrict =
      bernoulliProdMeasure (fun _ : (Tᶜ : Set (V × W)) ↦ p) := by
  intro T
  let μ := bipartiteBernoulliMeasure V W p
  let μ₁ := bernoulliProdMeasure (fun _ : T ↦ p)
  let μ₂ := bernoulliProdMeasure (fun _ : (Tᶜ : Set (V × W)) ↦ p)
  let φ := splitSetMeasurableEquiv T
  let A : Set (T → Bool) := {η | ∀ w : W, η ⟨(v, w), rfl⟩ = true ↔ w ∈ S}
  have hA_meas : MeasurableSet A := by
    classical
    have hA_eq : A = ⋂ w : W, (fun η : T → Bool ↦ η ⟨(v, w), rfl⟩) ⁻¹' {decide (w ∈ S)} := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, A]
      exact forall_congr' fun w ↦ by cases η ⟨(v, w), rfl⟩ <;> simp
    rw [hA_eq]
    exact MeasurableSet.iInter fun w ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply (⟨(v, w), rfl⟩ : T))
  have hpre : {ω : V × W → Bool | featureFinset ω v = S} = φ ⁻¹' (A ×ˢ Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A,
      splitSetMeasurableEquiv_apply, Set.domRestrict_apply, Finset.ext_iff, mem_featureFinset, φ]
  have hmp : MeasurePreserving φ μ (μ₁.prod μ₂) := by
    have hμ : μ = bernoulliProdMeasure (fun _ : V × W ↦ p) := by
      rw [show μ = bipartiteBernoulliMeasure V W p from rfl, bipartiteBernoulliMeasure_def,
        bernoulliHomMeasure_def]
    rw [hμ]
    exact measurePreserving_splitSetMeasurableEquiv (fun _ : V × W ↦ p) T
  have hscale : ∀ B, MeasurableSet B → μ (φ ⁻¹' B) = 1 * (μ₁.prod μ₂) B := fun B hB ↦ by
    rw [one_mul]; exact hmp.measure_preimage hB.nullMeasurableSet
  have hmapφ : (μ[|{ω | featureFinset ω v = S}]).map φ = (μ₁[|A]).prod μ₂ := by
    rw [hpre, map_cond_preimage φ.measurable one_ne_zero ENNReal.one_ne_top hscale
      (hA_meas.prod MeasurableSet.univ), cond_prod_fst μ₁ μ₂ hA_meas]
  have hμ₁A : μ₁ A ≠ 0 := by
    have hEq : μ {ω | featureFinset ω v = S} = μ₁ A := by
      rw [hpre, hmp.measure_preimage (hA_meas.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, measure_univ, mul_one]
    exact hEq ▸ hS
  have hprob : IsProbabilityMeasure (μ₁[|A]) := cond_isProbabilityMeasure hμ₁A
  have hcomp : (Tᶜ : Set (V × W)).domRestrict = Prod.snd ∘ φ := by ext ω x; simp [φ]
  rw [hcomp, ← Measure.map_map measurable_snd φ.measurable, hmapφ, Measure.map_snd_prod,
    measure_univ, one_smul]

private theorem iIndepFun_and_hasLaw_indicator_cond_featureFinset {V W : Type*} [Fintype W]
    (p : unitInterval) (v : V) (S : Finset W)
    (hS : bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} ≠ 0) :
    let P := (bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]
    let J : {u : V // u ≠ v} → (V × W → Bool) → ℕ := fun u ↦
      ({ω : V × W → Bool | (randomIntersectionGraph ω).Adj v u.1}.indicator (fun _ ↦ 1))
    iIndepFun J P ∧
      ∀ u : {u : V // u ≠ v}, HasLaw (J u) Ber((1 : ℕ), 0, condEdgeProb S.card p) P := by
  intro P J
  let T : Set (V × W) := {e | e.1 = v}
  let Tc : Set (V × W) := Tᶜ
  let μ₂ := bernoulliProdMeasure (fun _ : Tc ↦ p)
  let g : (V × W → Bool) → Tc → Bool := Tc.domRestrict
  have hg_meas : Measurable g := Measurable.of_eval fun x ↦ measurable_pi_apply (x : V × W)
  have hmapg : P.map g = μ₂ := map_domRestrict_cond_featureFinset p v S hS
  have hprobP : IsProbabilityMeasure P := cond_isProbabilityMeasure hS
  let Y : {u : V // u ≠ v} → (Tc → Bool) → ℕ := fun u z ↦
    ({z' | ∃ w ∈ S, z' ⟨(u.1, w), u.2⟩ = true}.indicator (fun _ ↦ 1)) z
  have hs_meas : ∀ u : {u : V // u ≠ v},
      MeasurableSet {z : Tc → Bool | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true} := by
    intro u
    rw [show {z : Tc → Bool | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true} =
        ⋃ w ∈ S, {z | z ⟨(u.1, w), u.2⟩ = true} from by ext z; simp]
    exact MeasurableSet.biUnion (Finset.countable_toSet S) fun w _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply (⟨(u.1, w), u.2⟩ : Tc))
  have hY_indep : iIndepFun Y μ₂ := by
    let Z : ∀ k : Tc, (Tc → Bool) → Bool := fun k z ↦ z k
    let B : {u : V // u ≠ v} → Set Tc := fun u ↦ {k | k.1.1 = u.1}
    have hB : Pairwise fun u₁ u₂ ↦ Disjoint (B u₁) (B u₂) := fun u₁ u₂ hu ↦
      Set.disjoint_left.2 fun k hk₁ hk₂ ↦ hu (Subtype.ext (hk₁.symm.trans hk₂))
    refine iIndepFun_of_measurable_blockSigma (iIndepFun_eval_bernoulliProdMeasure _)
      (fun k ↦ measurable_pi_apply k) hB fun u ↦ ?_
    let m := TauCeti.Probability.blockSigma Z (B u)
    have hset : MeasurableSet[m] {z : Tc → Bool | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true} := by
      rw [show {z : Tc → Bool | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true} =
          ⋃ w ∈ S, (Z ⟨(u.1, w), u.2⟩) ⁻¹' {true} from by ext z; simp [Z]]
      exact MeasurableSet.biUnion (Finset.countable_toSet S) fun w _ ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (show (⟨(u.1, w), u.2⟩ : Tc) ∈ B u from rfl)) (measurableSet_singleton true)
    exact measurable_const.indicator hset
  have hY_law : ∀ u : {u : V // u ≠ v}, HasLaw (Y u) Ber((1 : ℕ), 0, condEdgeProb S.card p) μ₂ := by
    intro u
    let A : W → Set (Tc → Bool) := fun w ↦ {z : Tc → Bool | z ⟨(u.1, w), u.2⟩ = true}
    have hA_meas : ∀ w : W, MeasurableSet (A w) := fun w ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply (⟨(u.1, w), u.2⟩ : Tc))
    have hA_ind : iIndepSet A μ₂ := by
      have hinj : Function.Injective (fun w : W ↦ (⟨(u.1, w), u.2⟩ : Tc)) :=
        fun _ _ h ↦ congrArg (fun k : Tc ↦ k.1.2) h
      have hcoord := (iIndepFun_eval_bernoulliProdMeasure (fun _ : Tc ↦ p)).precomp hinj
      rw [iIndepSet_iff_meas_biInter hA_meas]
      intro t
      have hpre : ∀ w, A w = (fun z : Tc → Bool ↦ z ⟨(u.1, w), u.2⟩) ⁻¹' {true} := fun _ ↦ rfl
      simp_rw [hpre]
      exact hcoord.measure_inter_preimage_eq_mul t fun _ _ ↦ measurableSet_singleton true
    have hreal : μ₂.real {z | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true} = (condEdgeProb S.card p : ℝ) := by
      rw [show {z : Tc → Bool | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true} =
          ⋃ w ∈ S, A w from by ext z; simp [A],
        hA_ind.measureReal_biUnion_eq_one_sub_prod (fun w _ ↦ hA_meas w)]
      have hterm : ∀ w ∈ S, 1 - μ₂.real (A w) = 1 - (p : ℝ) := fun w _ ↦ by
        simp [A, μ₂, bernoulliProdMeasure_real_eval_true]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, coe_condEdgeProb,
        inclusionExclusionProb_def]
    have hbase :=
      hasLaw_indicator_one_bernoulliMeasure (P := μ₂) (M := ℕ) (hs_meas u).nullMeasurableSet
    rwa [show (⟨μ₂.real {z | ∃ w ∈ S, z ⟨(u.1, w), u.2⟩ = true}, by simp⟩ : unitInterval) =
        condEdgeProb S.card p from Subtype.ext hreal] at hbase
  let X₀ : {u : V // u ≠ v} → (V × W → Bool) → ℕ := fun u ω ↦ Y u (g ω)
  have hX₀_indep : iIndepFun X₀ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hs
    have hY_meas : ∀ u, Measurable (Y u) := fun u ↦ measurable_const.indicator (hs_meas u)
    have hm : MeasurableSet (⋂ u ∈ s, Y u ⁻¹' sets u) :=
      MeasurableSet.biInter (Finset.countable_toSet s) fun u hu ↦ hY_meas u (hs u hu)
    have hinter : (⋂ u ∈ s, X₀ u ⁻¹' sets u) = g ⁻¹' (⋂ u ∈ s, Y u ⁻¹' sets u) := by
      ext ω; simp [X₀]
    have hpre : ∀ u ∈ s, X₀ u ⁻¹' sets u = g ⁻¹' (Y u ⁻¹' sets u) := fun _ _ ↦ rfl
    rw [hinter, ← Measure.map_apply hg_meas hm, hmapg, hY_indep.measure_inter_preimage_eq_mul s hs]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [hpre u hu, ← Measure.map_apply hg_meas (hY_meas u (hs u hu)), hmapg]
  have hX₀_law : ∀ u : {u : V // u ≠ v},
      HasLaw (X₀ u) Ber((1 : ℕ), 0, condEdgeProb S.card p) P := fun u ↦
    (hY_law u).comp ⟨hg_meas.aemeasurable, hmapg⟩
  have hae : ∀ u : {u : V // u ≠ v}, J u =ᵐ[P] X₀ u := by
    intro u
    filter_upwards [ae_cond_mem (measurableSet_featureFinset_eq v S)] with ω hω
    have hmem : ∀ w : W, ω (v, w) = true ↔ w ∈ S := fun w ↦ by
      rw [← mem_featureFinset, Set.mem_ofPred_eq.mp hω]
    by_cases hadj : (randomIntersectionGraph ω).Adj v u.1
    · have hex : ∃ w ∈ S, g ω ⟨(u.1, w), u.2⟩ = true := by
        rcases (randomIntersectionGraph_adj ω v u.1).1 hadj with ⟨_, w, hwv, hwu⟩
        exact ⟨w, (hmem w).1 hwv, by simpa [g] using hwu⟩
      dsimp only [J, X₀, Y]
      rw [Set.indicator_of_mem (show ω ∈ {ω' | (randomIntersectionGraph ω').Adj v u.1} from hadj),
        Set.indicator_of_mem (show g ω ∈ {z' | ∃ w ∈ S, z' ⟨(u.1, w), u.2⟩ = true} from hex)]
    · have hnex : ¬ ∃ w ∈ S, g ω ⟨(u.1, w), u.2⟩ = true := by
        rintro ⟨w, hwS, hwu⟩
        exact hadj ((randomIntersectionGraph_adj ω v u.1).2 ⟨u.2.symm, w, (hmem w).2 hwS, hwu⟩)
      dsimp only [J, X₀, Y]
      rw [Set.indicator_of_notMem
          (show ω ∉ {ω' | (randomIntersectionGraph ω').Adj v u.1} from hadj),
        Set.indicator_of_notMem (show g ω ∉ {z' | ∃ w ∈ S, z' ⟨(u.1, w), u.2⟩ = true} from hnex)]
  exact ⟨hX₀_indep.congr (fun u ↦ (hae u).symm), fun u ↦ (hX₀_law u).congr (hae u)⟩

/-- **Stark's conditional independence of incident edges**: conditioned on `featureFinset ω v = S`
having positive probability, the incident edge indicators `u ↦ (if Adj v u then 1 else 0)` over
`u ≠ v` are mutually independent under `ProbabilityTheory.cond`. -/
theorem iIndepFun_incidentEdgeIndicator_cond_featureFinset {V W : Type*} [Fintype W]
    [DecidableEq V] (p : unitInterval) (v : V) (S : Finset W)
    (hS : bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} ≠ 0) :
    iIndepFun (fun (u : {u : V // u ≠ v}) (ω : V × W → Bool) ↦
        if (randomIntersectionGraph ω).Adj v u.1 then (1 : ℕ) else 0)
      ((bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]) := by
  have h := (iIndepFun_and_hasLaw_indicator_cond_featureFinset p v S hS).1
  refine h.congr fun u ↦ ae_of_all _ fun ω ↦ ?_
  dsimp only
  by_cases hadj : (randomIntersectionGraph ω).Adj v u.1
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | (randomIntersectionGraph ω').Adj v u.1} from hadj)]
    simp only [hadj, ↓reduceIte]
  · rw [Set.indicator_of_notMem
      (show ω ∉ {ω' | (randomIntersectionGraph ω').Adj v u.1} from hadj)]
    simp only [hadj, ↓reduceIte]

/-- **Stark's conditional Bernoulli edge law**: conditioned on `featureFinset ω v = S` having
positive probability, each incident edge indicator `u ≠ v` follows
`Ber(1, 0, condEdgeProb S.card p)`. -/
theorem hasLaw_incidentEdgeIndicator_cond_featureFinset {V W : Type*} [Fintype W] [DecidableEq V]
    (p : unitInterval) (v : V) (S : Finset W)
    (hS : bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} ≠ 0)
    (u : {u : V // u ≠ v}) :
    HasLaw (fun ω : V × W → Bool ↦
        if (randomIntersectionGraph ω).Adj v u.1 then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, condEdgeProb S.card p)
      ((bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]) := by
  have h := (iIndepFun_and_hasLaw_indicator_cond_featureFinset p v S hS).2 u
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  by_cases hadj : (randomIntersectionGraph ω).Adj v u.1
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | (randomIntersectionGraph ω').Adj v u.1} from hadj)]
    simp only [hadj, ↓reduceIte]
  · rw [Set.indicator_of_notMem
      (show ω ∉ {ω' | (randomIntersectionGraph ω').Adj v u.1} from hadj)]
    simp only [hadj, ↓reduceIte]

/-- **Stark's conditional binomial degree theorem**: conditioned on `featureFinset ω v = S` having
positive probability, `vertexDegree (randomIntersectionGraph ω) v` follows
`Bin(Fintype.card V - 1, condEdgeProb S.card p)`. -/
theorem hasLaw_vertexDegree_cond_featureFinset {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (v : V) (S : Finset W)
    (hS : bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} ≠ 0) :
    HasLaw (fun ω : V × W → Bool ↦ vertexDegree (randomIntersectionGraph ω) v)
      Bin(Fintype.card V - 1, condEdgeProb S.card p)
      ((bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]) := by
  classical
  have hind := iIndepFun_incidentEdgeIndicator_cond_featureFinset p v S hS
  have hX := hasLaw_incidentEdgeIndicator_cond_featureFinset p v S hS
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hX
  have hcard : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard] at hsum
  exact hsum.congr (ae_of_all _ fun ω ↦ vertexDegree_eq_sum_ite (randomIntersectionGraph ω) v)

end StarkConditionalBinomial

/-! ### 3. Unconditional mixed-binomial degree PMF and boundary regimes -/

section MixedBinomialDegree

/-- Mixed-binomial probability that a vertex has degree `d` in $G(V, W, p)$ with $|V| = n$ and
$|W| = m$: $\sum_{k=0}^m \mathrm{Bin}(m, p)(\{k\}) \cdot \mathrm{Bin}(n - 1, 1 - (1 - p)^k)(\{d\})$.
-/
@[expose] noncomputable def mixedBinomialDegreePMF (n m d : ℕ) (p : unitInterval) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), Bin(m, p).real {k} * Bin(n - 1, condEdgeProb k p).real {d}

theorem mixedBinomialDegreePMF_def (n m d : ℕ) (p : unitInterval) :
    mixedBinomialDegreePMF n m d p =
      ∑ k ∈ Finset.range (m + 1), Bin(m, p).real {k} * Bin(n - 1, condEdgeProb k p).real {d} :=
  rfl

/-- Explicit expanded binomial formula for `mixedBinomialDegreePMF`. -/
theorem mixedBinomialDegreePMF_eq_sum (n m d : ℕ) (p : unitInterval) :
    mixedBinomialDegreePMF n m d p =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          (((n - 1).choose d : ℝ) * (1 - (1 - (p : ℝ)) ^ k) ^ d *
            (1 - (p : ℝ)) ^ (k * (n - 1 - d))) := by
  rw [mixedBinomialDegreePMF_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomial_real_singleton, binomial_real_singleton, coe_condEdgeProb,
    inclusionExclusionProb_def, sub_sub_cancel, ← pow_mul]

private theorem sum_featureFinset_real_eq_sum_binomial {V W : Type*} [Fintype W]
    (p : unitInterval) (v : V) (f : ℕ → ℝ) :
    ∑ S : Finset W,
        (bipartiteBernoulliMeasure V W p).real {ω | featureFinset ω v = S} * f S.card =
      ∑ k ∈ Finset.range (Fintype.card W + 1), Bin(Fintype.card W, p).real {k} * f k := by
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset W)),
      S.card ∈ Finset.range (Fintype.card W + 1) := fun S _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset W)).filter (fun S ↦ S.card = k) =
      Finset.powersetCard k Finset.univ := by ext S; simp
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset W)).filter (fun S ↦ S.card = k),
      (bipartiteBernoulliMeasure V W p).real {ω | featureFinset ω v = S} * f S.card =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) * f k := fun S hS ↦ by
    have hSk : S.card = k := (Finset.mem_filter.1 hS).2
    rw [bipartiteBernoulliMeasure_real_featureFinset_eq, hSk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfilt, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul, binomial_real_singleton]
  ring

private theorem measureReal_eq_sum_cond_featureFinset {V W : Type*} [Fintype W]
    (p : unitInterval) (v : V) (E : Set (V × W → Bool)) :
    (bipartiteBernoulliMeasure V W p).real E =
      ∑ S : Finset W, (bipartiteBernoulliMeasure V W p).real {ω | featureFinset ω v = S} *
        ((bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]).real E := by
  let μ := bipartiteBernoulliMeasure V W p
  have hsum := sum_meas_smul_cond_fiber (measurable_featureFinset v) μ
  have heval := congrArg (fun m : Measure (V × W → Bool) ↦ (m E).toReal) hsum
  simp only [sum_apply, smul_apply, smul_eq_mul] at heval
  rw [ENNReal.toReal_sum fun S _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    at heval
  rw [measureReal_def, ← heval]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rfl

/-- Unconditional vertex-degree distribution of `randomIntersectionGraphMeasure V W p` equals
`mixedBinomialDegreePMF (Fintype.card V) (Fintype.card W) d p`. -/
theorem randomIntersectionGraphMeasure_real_vertexDegree_eq_mixedBinomial
    {V W : Type*} [Fintype V] [Fintype W] (p : unitInterval) (v : V) (d : ℕ) :
    (randomIntersectionGraphMeasure V W p).real {G | vertexDegree G v = d} =
      mixedBinomialDegreePMF (Fintype.card V) (Fintype.card W) d p := by
  have hdeg_meas : MeasurableSet {G : SimpleGraph V | vertexDegree G v = d} :=
    (measurable_vertexDegree v) (measurableSet_singleton d)
  rw [randomIntersectionGraphMeasure_real_apply p hdeg_meas]
  change (bipartiteBernoulliMeasure V W p).real
      {ω | vertexDegree (randomIntersectionGraph ω) v = d} = _
  rw [measureReal_eq_sum_cond_featureFinset p v]
  have hterm : ∀ S : Finset W,
      (bipartiteBernoulliMeasure V W p).real {ω | featureFinset ω v = S} *
          ((bipartiteBernoulliMeasure V W p)[|{ω | featureFinset ω v = S}]).real
            {ω | vertexDegree (randomIntersectionGraph ω) v = d} =
        (bipartiteBernoulliMeasure V W p).real {ω | featureFinset ω v = S} *
          Bin(Fintype.card V - 1, condEdgeProb S.card p).real {d} := by
    intro S
    by_cases hS : bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} = 0
    · simp [measureReal_def, hS]
    · congr 1
      exact (hasLaw_vertexDegree_cond_featureFinset p v S hS).measureReal_eq
        (measurableSet_singleton d)
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S,
    sum_featureFinset_real_eq_sum_binomial p v fun k ↦
      Bin(Fintype.card V - 1, condEdgeProb k p).real {d},
    mixedBinomialDegreePMF_def]

/-- Closed-form isolated-vertex probability `mixedBinomialDegreePMF n m 0 p =
(1 - p + p * (1 - p)^(n - 1))^m`. -/
theorem mixedBinomialDegreePMF_zero (n m : ℕ) (p : unitInterval) :
    mixedBinomialDegreePMF n m 0 p =
      (1 - (p : ℝ) + (p : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) ^ m := by
  rw [mixedBinomialDegreePMF_def]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      Bin(m, p).real {k} * Bin(n - 1, condEdgeProb k p).real {0} =
        ((p : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          (m.choose k : ℝ) := fun k _ ↦ by
    rw [binomial_real_singleton, binomial_real_zero, coe_condEdgeProb, inclusionExclusionProb_def,
      sub_sub_cancel, ← pow_mul, mul_comm k (n - 1), pow_mul, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← add_pow ((p : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) (1 - (p : ℝ)) m]
  congr 1; ring

/-- Isolated-vertex probability in `randomIntersectionGraphMeasure V W p`. -/
theorem randomIntersectionGraphMeasure_real_vertexDegree_zero
    {V W : Type*} [Fintype V] [Fintype W] (p : unitInterval) (v : V) :
    (randomIntersectionGraphMeasure V W p).real {G | vertexDegree G v = 0} =
      (1 - (p : ℝ) + (p : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1)) ^ Fintype.card W := by
  rw [randomIntersectionGraphMeasure_real_vertexDegree_eq_mixedBinomial,
    mixedBinomialDegreePMF_zero]

/-- When `Fintype.card V ≤ 2`, the vertex degree in `randomIntersectionGraphMeasure V W p` is
exact binomial `Bin(Fintype.card V - 1, q)` for `(q : ℝ) = 1 - (1 - p^2)^|W|`. -/
theorem randomIntersectionGraphMeasure_real_vertexDegree_eq_binomial_of_card_le_two
    {V W : Type*} [Fintype V] [Fintype W] (hV : Fintype.card V ≤ 2) (p : unitInterval) (v : V)
    (d : ℕ) {q : unitInterval}
    (hq : (q : ℝ) = inclusionExclusionProb (Fintype.card W) ((p : ℝ) ^ 2)) :
    (randomIntersectionGraphMeasure V W p).real {G | vertexDegree G v = d} =
      Bin(Fintype.card V - 1, q).real {d} := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hcase : Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases hcase with h1 | h2
  · rw [randomIntersectionGraphMeasure_real_vertexDegree_eq_mixedBinomial, h1,
      mixedBinomialDegreePMF_def]
    simp_rw [Nat.sub_self, binomial_zero]
    by_cases hd : d = 0
    · subst hd
      have hs : ∀ k ∈ Finset.range (Fintype.card W + 1),
          Bin(Fintype.card W, p).real {k} * (Measure.dirac (0 : ℕ)).real {0} =
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) *
              ((Fintype.card W).choose k : ℝ) := fun k _ ↦ by
        simp [binomial_real_singleton]; ring
      rw [Finset.sum_congr rfl hs, ← add_pow (p : ℝ) (1 - (p : ℝ)) (Fintype.card W)]
      have hsum1 : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
      rw [hsum1, one_pow, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
    · have h0 : (Measure.dirac (0 : ℕ)).real {d} = 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton d)]
        simp [Ne.symm hd]
      simp_rw [h0, mul_zero, Finset.sum_const_zero]
  · rw [randomIntersectionGraphMeasure_real_vertexDegree_eq_mixedBinomial, h2,
      show 2 - 1 = 1 from rfl]
    match d with
    | 0 =>
      rw [mixedBinomialDegreePMF_zero, binomial_real_zero, hq, inclusionExclusionProb_def,
        sub_sub_cancel]
      simp only [pow_one]
      congr 1; ring
    | 1 =>
      rw [mixedBinomialDegreePMF_eq_sum, binomial_real_singleton, hq, inclusionExclusionProb_def]
      simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
        pow_one]
      have hsplit : ∀ k ∈ Finset.range (Fintype.card W + 1),
          (Fintype.card W).choose k * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) *
            (1 - (1 - (p : ℝ)) ^ k) =
          (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) * ((Fintype.card W).choose k : ℝ) -
            ((p : ℝ) * (1 - (p : ℝ))) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) *
              ((Fintype.card W).choose k : ℝ) := fun k _ ↦ by rw [mul_pow]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
        ← add_pow (p : ℝ) (1 - (p : ℝ)) (Fintype.card W),
        ← add_pow ((p : ℝ) * (1 - (p : ℝ))) (1 - (p : ℝ)) (Fintype.card W)]
      have h1' : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
      have h2' : (p : ℝ) * (1 - (p : ℝ)) + (1 - (p : ℝ)) = 1 - (p : ℝ) ^ 2 := by ring
      rw [h1', one_pow, h2']
    | d + 2 =>
      rw [mixedBinomialDegreePMF_eq_sum, binomial_real_singleton]
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 2)]

/-- When `Fintype.card W = 0`, the degree distribution agrees with `Bin(Fintype.card V - 1, 0)`. -/
theorem randomIntersectionGraphMeasure_real_vertexDegree_of_card_feature_eq_zero
    {V W : Type*} [Fintype V] [Fintype W] (hW : Fintype.card W = 0) (p : unitInterval)
    (v : V) (d : ℕ) :
    (randomIntersectionGraphMeasure V W p).real {G | vertexDegree G v = d} =
      Bin(Fintype.card V - 1, 0).real {d} := by
  let _ : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
  have hdeg_meas : MeasurableSet {G : SimpleGraph V | vertexDegree G v = d} :=
    (measurable_vertexDegree v) (measurableSet_singleton d)
  rw [randomIntersectionGraphMeasure_of_isEmpty, measureReal_def, Measure.dirac_apply' _ hdeg_meas,
    binomial_real_singleton]
  by_cases hd : d = 0
  · subst hd
    rw [Set.indicator_of_mem (by simp)]
    simp
  · rw [Set.indicator_of_notMem (by simp [Ne.symm hd])]
    simp [hd]

/-- At `p = 0`, the vertex degree distribution agrees with `Bin(Fintype.card V - 1, 0)`. -/
theorem randomIntersectionGraphMeasure_zero_real_vertexDegree
    {V W : Type*} [Fintype V] [Countable W] (v : V) (d : ℕ) :
    (randomIntersectionGraphMeasure V W 0).real {G | vertexDegree G v = d} =
      Bin(Fintype.card V - 1, 0).real {d} := by
  have hdeg_meas : MeasurableSet {G : SimpleGraph V | vertexDegree G v = d} :=
    (measurable_vertexDegree v) (measurableSet_singleton d)
  rw [randomIntersectionGraphMeasure_zero, measureReal_def, Measure.dirac_apply' _ hdeg_meas,
    binomial_real_singleton]
  by_cases hd : d = 0
  · subst hd
    rw [Set.indicator_of_mem (by simp)]
    simp
  · rw [Set.indicator_of_notMem (by simp [Ne.symm hd])]
    simp [hd]

/-- At `p = 1` with `[Nonempty W]`, the vertex degree distribution agrees with
`Bin(Fintype.card V - 1, 1)`. -/
theorem randomIntersectionGraphMeasure_one_real_vertexDegree
    {V W : Type*} [Fintype V] [Countable W] [Nonempty W] (v : V) (d : ℕ) :
    (randomIntersectionGraphMeasure V W 1).real {G | vertexDegree G v = d} =
      Bin(Fintype.card V - 1, 1).real {d} := by
  classical
  have hdeg_meas : MeasurableSet {G : SimpleGraph V | vertexDegree G v = d} :=
    (measurable_vertexDegree v) (measurableSet_singleton d)
  rw [randomIntersectionGraphMeasure_one_of_nonempty, measureReal_def,
    Measure.dirac_apply' _ hdeg_meas, binomial_real_singleton]
  have hdeg : vertexDegree (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
    have hs : (⊤ : SimpleGraph V).neighborSet v = (Finset.univ.erase v : Set V) := by
      ext u; simp [ne_comm]
    rw [vertexDegree_def, hs, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  rcases lt_trichotomy d (Fintype.card V - 1) with hlt | rfl | hgt
  · have hne : Fintype.card V - 1 ≠ d := hlt.ne'
    have hsub : Fintype.card V - 1 - d ≠ 0 := by omega
    rw [Set.indicator_of_notMem (by simp [hdeg, hne])]
    simp [hsub]
  · rw [Set.indicator_of_mem (by simp [hdeg])]
    simp
  · have hne : Fintype.card V - 1 ≠ d := hgt.ne
    rw [Set.indicator_of_notMem (by simp [hdeg, hne])]
    simp [Nat.choose_eq_zero_of_lt hgt]

end MixedBinomialDegree

/-! ### 4. Incident-edge covariance and non-binomial witness -/

section EdgeCovarianceAndWitness

private theorem memLp_two_indicator_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 μ := by
  refine MemLp.of_bound ((aestronglyMeasurable_const).indicator hs) 1 (ae_of_all _ fun ω ↦ ?_)
  by_cases h : ω ∈ s <;> simp [h]

/-- Exact covariance of two distinct incident-edge indicators `{v ~ u₁}` and `{v ~ u₂}` under
`bipartiteBernoulliMeasure V W p`: `(1 - 2 p^2 + p^3)^|W| - (1 - p^2)^(2 |W|)`. -/
theorem covariance_incidentEdgeIndicator_eq {V W : Type*} [Fintype W] (p : unitInterval)
    {v u₁ u₂ : V} (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v) (hu₁₂ : u₁ ≠ u₂) :
    cov[{ω : V × W → Bool | (randomIntersectionGraph ω).Adj v u₁}.indicator (fun _ ↦ (1 : ℝ)),
        {ω : V × W → Bool | (randomIntersectionGraph ω).Adj v u₂}.indicator (fun _ ↦ (1 : ℝ));
        bipartiteBernoulliMeasure V W p] =
      (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ Fintype.card W -
        (1 - (p : ℝ) ^ 2) ^ (2 * Fintype.card W) := by
  let μ := bipartiteBernoulliMeasure V W p
  let A₁ : Set (V × W → Bool) := {ω | (randomIntersectionGraph ω).Adj v u₁}
  let A₂ : Set (V × W → Bool) := {ω | (randomIntersectionGraph ω).Adj v u₂}
  let X₁ : (V × W → Bool) → ℝ := A₁.indicator 1
  let X₂ : (V × W → Bool) → ℝ := A₂.indicator 1
  have hA₁ : MeasurableSet A₁ := measurableSet_randomIntersectionGraph_adj v u₁
  have hA₂ : MeasurableSet A₂ := measurableSet_randomIntersectionGraph_adj v u₂
  have hmul : X₁ * X₂ = (A₁ ∩ A₂).indicator (1 : (V × W → Bool) → ℝ) := by
    ext ω; simp only [Pi.mul_apply, X₁, X₂]
    by_cases h1 : ω ∈ A₁ <;> by_cases h2 : ω ∈ A₂ <;> simp [h1, h2]
  have hE1 : μ[X₁] = 1 - (1 - (p : ℝ) ^ 2) ^ Fintype.card W := by
    change ∫ ω, A₁.indicator 1 ω ∂μ = _
    rw [integral_indicator_one hA₁, bipartiteBernoulliMeasure_real_adj p hu₁.symm,
      inclusionExclusionProb_def]
  have hE2 : μ[X₂] = 1 - (1 - (p : ℝ) ^ 2) ^ Fintype.card W := by
    change ∫ ω, A₂.indicator 1 ω ∂μ = _
    rw [integral_indicator_one hA₂, bipartiteBernoulliMeasure_real_adj p hu₂.symm,
      inclusionExclusionProb_def]
  have hcond_inter : ∀ S : Finset W, μ {ω | featureFinset ω v = S} ≠ 0 →
      (μ[|{ω | featureFinset ω v = S}]).real (A₁ ∩ A₂) =
        (1 - (1 - (p : ℝ)) ^ S.card) ^ 2 := by
    intro S hS
    classical
    let P := μ[|{ω | featureFinset ω v = S}]
    let J : {u : V // u ≠ v} → (V × W → Bool) → ℕ := fun u ω ↦
      if (randomIntersectionGraph ω).Adj v u.1 then 1 else 0
    have hind := iIndepFun_incidentEdgeIndicator_cond_featureFinset p v S hS
    have hL₁ := hasLaw_incidentEdgeIndicator_cond_featureFinset p v S hS ⟨u₁, hu₁⟩
    have hL₂ := hasLaw_incidentEdgeIndicator_cond_featureFinset p v S hS ⟨u₂, hu₂⟩
    have hne_sub : (⟨u₁, hu₁⟩ : {u : V // u ≠ v}) ≠ ⟨u₂, hu₂⟩ := fun h ↦
      hu₁₂ (congrArg Subtype.val h)
    have hind₂ : J ⟨u₁, hu₁⟩ ⟂ᵢ[P] J ⟨u₂, hu₂⟩ := hind.indepFun hne_sub
    have hp1 : A₁ = {ω | J ⟨u₁, hu₁⟩ ω = 1} := by ext ω; simp [A₁, J]
    have hp2 : A₂ = {ω | J ⟨u₂, hu₂⟩ ω = 1} := by ext ω; simp [A₂, J]
    have hP1 : P.real A₁ = 1 - (1 - (p : ℝ)) ^ S.card := by
      rw [hp1, hL₁.measureReal_eq (measurableSet_singleton 1)]
      change Ber((1 : ℕ), 0, condEdgeProb S.card p).real {1} = _
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by simp),
        coe_condEdgeProb, inclusionExclusionProb_def]
    have hP2 : P.real A₂ = 1 - (1 - (p : ℝ)) ^ S.card := by
      rw [hp2, hL₂.measureReal_eq (measurableSet_singleton 1)]
      change Ber((1 : ℕ), 0, condEdgeProb S.card p).real {1} = _
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by simp),
        coe_condEdgeProb, inclusionExclusionProb_def]
    have hp1' : A₁ = J ⟨u₁, hu₁⟩ ⁻¹' {1} := hp1
    have hp2' : A₂ = J ⟨u₂, hu₂⟩ ⁻¹' {1} := hp2
    rw [measureReal_def, hp1', hp2',
      hind₂.measure_inter_preimage_eq_mul {1} {1} (measurableSet_singleton 1)
        (measurableSet_singleton 1), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← hp1', ← hp2', hP1, hP2, sq]
  have hE12 : μ[X₁ * X₂] =
      1 - 2 * (1 - (p : ℝ) ^ 2) ^ Fintype.card W +
        (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ Fintype.card W := by
    rw [hmul]
    change ∫ ω, (A₁ ∩ A₂).indicator 1 ω ∂μ = _
    rw [integral_indicator_one (hA₁.inter hA₂),
      measureReal_eq_sum_cond_featureFinset p v (A₁ ∩ A₂)]
    have hterm : ∀ S : Finset W,
        μ.real {ω | featureFinset ω v = S} * (μ[|{ω | featureFinset ω v = S}]).real (A₁ ∩ A₂) =
          μ.real {ω | featureFinset ω v = S} * (1 - (1 - (p : ℝ)) ^ S.card) ^ 2 := by
      intro S
      by_cases hS : μ {ω | featureFinset ω v = S} = 0
      · simp [μ, measureReal_def, hS]
      · rw [hcond_inter S hS]
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S,
      sum_featureFinset_real_eq_sum_binomial p v fun k ↦ (1 - (1 - (p : ℝ)) ^ k) ^ 2]
    have hbin : ∀ k ∈ Finset.range (Fintype.card W + 1),
        Bin(Fintype.card W, p).real {k} * (1 - (1 - (p : ℝ)) ^ k) ^ 2 =
          (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) * ((Fintype.card W).choose k : ℝ) -
            2 * (((p : ℝ) * (1 - (p : ℝ))) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) *
              ((Fintype.card W).choose k : ℝ)) +
            ((p : ℝ) * (1 - (p : ℝ)) ^ 2) ^ k * (1 - (p : ℝ)) ^ (Fintype.card W - k) *
              ((Fintype.card W).choose k : ℝ) := fun k _ ↦ by
      rw [binomial_real_singleton, mul_pow, mul_pow, ← pow_mul]; ring
    rw [Finset.sum_congr rfl hbin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← add_pow (p : ℝ) (1 - (p : ℝ)) (Fintype.card W),
      ← add_pow ((p : ℝ) * (1 - (p : ℝ))) (1 - (p : ℝ)) (Fintype.card W),
      ← add_pow ((p : ℝ) * (1 - (p : ℝ)) ^ 2) (1 - (p : ℝ)) (Fintype.card W)]
    have ha1 : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
    have ha2 : (p : ℝ) * (1 - (p : ℝ)) + (1 - (p : ℝ)) = 1 - (p : ℝ) ^ 2 := by ring
    have ha3 : (p : ℝ) * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) =
        1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3 := by ring
    rw [ha1, one_pow, ha2, ha3]
  change cov[X₁, X₂; μ] = _
  rw [covariance_eq_sub (memLp_two_indicator_one hA₁) (memLp_two_indicator_one hA₂), hE12, hE1, hE2,
    show 2 * Fintype.card W = Fintype.card W * 2 from mul_comm _ _, pow_mul]
  ring

/-- Strictly positive covariance of two distinct incident-edge indicators whenever `W` is
nonempty and `p ∈ (0, 1)`. -/
theorem covariance_incidentEdgeIndicator_pos {V W : Type*} [Finite W] [Nonempty W]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {v u₁ u₂ : V} (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v) (hu₁₂ : u₁ ≠ u₂) :
    0 < cov[{ω : V × W → Bool | (randomIntersectionGraph ω).Adj v u₁}.indicator (fun _ ↦ (1 : ℝ)),
        {ω : V × W → Bool | (randomIntersectionGraph ω).Adj v u₂}.indicator (fun _ ↦ (1 : ℝ));
        bipartiteBernoulliMeasure V W p] := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [covariance_incidentEdgeIndicator_eq p hu₁ hu₂ hu₁₂]
  have hlt : (1 - (p : ℝ) ^ 2) ^ 2 < 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3 := by
    have hdiff : (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) - (1 - (p : ℝ) ^ 2) ^ 2 =
        (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by ring
    nlinarith [pow_pos hp0 3, sub_pos.2 hp1]
  have hpow : (1 - (p : ℝ) ^ 2) ^ (2 * Fintype.card W) <
      (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ Fintype.card W := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ hlt (sq_nonneg _) (Fintype.card_ne_zero (α := W))
  linarith

/-- Non-binomial isolated-vertex probability witness on `Fin 3`, `Fin 1`, `p = 1/2`:
the probability that vertex `0` is isolated is `5 / 8` (whereas `Bin(2, 1/4)({0}) = 9 / 16`). -/
theorem randomIntersectionGraphMeasure_finThree_finOne_half_vertexDegree_zero :
    (randomIntersectionGraphMeasure (Fin 3) (Fin 1) ⟨1 / 2, by norm_num⟩).real
        {G | vertexDegree G 0 = 0} = 5 / 8 := by
  rw [randomIntersectionGraphMeasure_real_vertexDegree_zero]
  norm_num

/-- Explicit separation of the `Fin 3`, `Fin 1`, `p = 1/2` degree distribution from the marginal
binomial law `Bin(2, 1/4)`. -/
theorem randomIntersectionGraphMeasure_finThree_finOne_half_vertexDegree_zero_ne :
    (randomIntersectionGraphMeasure (Fin 3) (Fin 1) ⟨1 / 2, by norm_num⟩).real
        {G | vertexDegree G 0 = 0} ≠
      Bin(2, ⟨1 / 4, by norm_num⟩).real {0} := by
  rw [randomIntersectionGraphMeasure_finThree_finOne_half_vertexDegree_zero, binomial_real_zero]
  norm_num

/-- Explicit positive covariance `1 / 16 > 0` of incident edge indicators `{0 ~ 1}` and `{0 ~ 2}`
on `Fin 3`, `Fin 1`, `p = 1/2`. -/
theorem covariance_finThree_finOne_half_incidentEdgeIndicator :
    cov[fun ω : Fin 3 × Fin 1 → Bool ↦ if (randomIntersectionGraph ω).Adj 0 1 then (1 : ℝ) else 0,
        fun ω : Fin 3 × Fin 1 → Bool ↦ if (randomIntersectionGraph ω).Adj 0 2 then (1 : ℝ) else 0;
        bipartiteBernoulliMeasure (Fin 3) (Fin 1) ⟨1 / 2, by norm_num⟩] = 1 / 16 ∧
      0 < cov[fun ω : Fin 3 × Fin 1 → Bool ↦
          if (randomIntersectionGraph ω).Adj 0 1 then (1 : ℝ) else 0,
        fun ω : Fin 3 × Fin 1 → Bool ↦
          if (randomIntersectionGraph ω).Adj 0 2 then (1 : ℝ) else 0;
        bipartiteBernoulliMeasure (Fin 3) (Fin 1) ⟨1 / 2, by norm_num⟩] := by
  have hi₁ : (fun ω : Fin 3 × Fin 1 → Bool ↦
        if (randomIntersectionGraph ω).Adj 0 1 then (1 : ℝ) else 0) =
      {ω : Fin 3 × Fin 1 → Bool | (randomIntersectionGraph ω).Adj 0 1}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : (randomIntersectionGraph ω).Adj 0 1
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | (randomIntersectionGraph ω').Adj 0 1} from h)]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | (randomIntersectionGraph ω').Adj 0 1} from h)]
      simp only [h, ↓reduceIte]
  have hi₂ : (fun ω : Fin 3 × Fin 1 → Bool ↦
        if (randomIntersectionGraph ω).Adj 0 2 then (1 : ℝ) else 0) =
      {ω : Fin 3 × Fin 1 → Bool | (randomIntersectionGraph ω).Adj 0 2}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : (randomIntersectionGraph ω).Adj 0 2
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | (randomIntersectionGraph ω').Adj 0 2} from h)]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | (randomIntersectionGraph ω').Adj 0 2} from h)]
      simp only [h, ↓reduceIte]
  rw [hi₁, hi₂, covariance_incidentEdgeIndicator_eq _ (by decide) (by decide) (by decide)]
  norm_num

end EdgeCovarianceAndWitness

end PaperLib.ProbabilityTheory
