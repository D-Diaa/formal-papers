module

public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.Probability.EmpiricalProcess.LocalGlivenkoCantelli.Measure

/-!
# Relative Entropy, Likelihood Ratios, and Product Tensorization on Bernoulli Profiles

Measure-theoretic absolute continuity, finite-coordinate likelihood ratios, Radon–Nikodym
derivatives, and exact Kullback–Leibler and Jeffreys divergence tensorizations for infinite
product Bernoulli laws $\mu(p)$ (`PaperLib.ProbabilityTheory.bernoulliProductMeasure`) and
$n$-sample laws $\mu_n(p)$ (`PaperLib.ProbabilityTheory.bernoulliSampleMeasure`), together with
closed-form relative entropy identities and universal upper bounds on the step and
single-coordinate bump profiles of
`PaperLib.Probability.EmpiricalProcess.LocalGlivenkoCantelli.Basic`.

## Main declarations

- `PaperLib.ProbabilityTheory.bernoulliMeasure_ac_iff`,
  `PaperLib.ProbabilityTheory.bernoulliProductLikRatio`,
  `PaperLib.ProbabilityTheory.bernoulliProductLikRatio_def`,
  `PaperLib.ProbabilityTheory.bernoulliProductLikRatio_apply`,
  `PaperLib.ProbabilityTheory.bernoulliProductLikRatio_empty`,
  `PaperLib.ProbabilityTheory.measurable_bernoulliProductLikRatio`,
  `PaperLib.ProbabilityTheory.bernoulliProductMeasure_eq_withDensity_of_eq_notMem`,
  `PaperLib.ProbabilityTheory.bernoulliProductMeasure_ac_of_eq_notMem`,
  `PaperLib.ProbabilityTheory.rnDeriv_bernoulliProductMeasure_of_eq_notMem`: single-coordinate
  absolute continuity characterization, finite-coordinate likelihood ratio, `withDensity`
  decomposition, and Radon–Nikodym derivative under finite modification.
- `PaperLib.ProbabilityTheory.klDiv_bernoulliProductMeasure_of_eq_notMem`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_of_eq_notMem`,
  `PaperLib.ProbabilityTheory.jeffreysDiv_bernoulliProductMeasure_of_eq_notMem`,
  `PaperLib.ProbabilityTheory.jeffreysDiv_bernoulliSampleMeasure_of_eq_notMem`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliProductMeasure_of_eq_ge`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_of_eq_ge`: exact relative entropy and
  Jeffreys divergence tensorizations across finite sets, prefixes, and $n$-sample products.
- `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_lgcBumpProfile_step`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_step_lgcBumpProfile`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_lgcBumpProfile_eq`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_lgcBumpProfile_le`,
  `PaperLib.ProbabilityTheory.klDiv_bernoulliSampleMeasure_lgcBumpProfile_step_pos_lt_top`: exact
  bump/step KL identities, universal `binaryJeffreys` upper bound, and concrete positive finite
  witness.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Coordinate Likelihood Ratio and Radon–Nikodym Derivative -/

section LikelihoodRatioAndRadonNikodym

private lemma bernoulliMeasure_true_singleton_eq_zero_iff (q : unitInterval) :
    bernoulliMeasure true false q {true} = 0 ↔ q = 0 := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem q MeasurableSet.of_discrete rfl (by decide),
    ENNReal.coe_eq_zero]
  exact ⟨fun h ↦ Subtype.ext (congrArg NNReal.toReal h), fun h ↦ by subst h; rfl⟩

private lemma bernoulliMeasure_false_singleton_eq_zero_iff (q : unitInterval) :
    bernoulliMeasure true false q {false} = 0 ↔ q = 1 := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem q MeasurableSet.of_discrete (by decide) rfl,
    ENNReal.coe_eq_zero]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; simp⟩
  have hval : 1 - (q : ℝ) = 0 := congrArg NNReal.toReal h
  change (q : ℝ) = 1
  linarith

private lemma bernoulliMeasure_singleton_ne_top (q : unitInterval) (b : Bool) :
    bernoulliMeasure true false q {b} ≠ ∞ :=
  measure_ne_top (bernoulliMeasure true false q) {b}

/-- Exact boundary characterization of single-coordinate Bernoulli absolute continuity:
$\mathrm{Bern}(q_1) \ll \mathrm{Bern}(q_2) \iff (q_2 = 0 \implies q_1 = 0) \land
(q_2 = 1 \implies q_1 = 1)$. -/
theorem bernoulliMeasure_ac_iff {q₁ q₂ : unitInterval} :
    bernoulliMeasure true false q₁ ≪ bernoulliMeasure true false q₂ ↔
      (q₂ = 0 → q₁ = 0) ∧ (q₂ = 1 → q₁ = 1) := by
  refine ⟨fun hac ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩, fun ⟨h0, h1⟩ E hE ↦ ?_⟩
  · exact (bernoulliMeasure_true_singleton_eq_zero_iff q₁).mp
      (hac ((bernoulliMeasure_true_singleton_eq_zero_iff q₂).mpr h0))
  · exact (bernoulliMeasure_false_singleton_eq_zero_iff q₁).mp
      (hac ((bernoulliMeasure_false_singleton_eq_zero_iff q₂).mpr h1))
  · by_cases ht : true ∈ E <;> by_cases hf : false ∈ E
    · rw [bernoulliMeasure_apply_of_mem_of_mem q₂ MeasurableSet.of_discrete ht hf] at hE
      exact absurd hE one_ne_zero
    · have hq₂ : q₂ = 0 := (bernoulliMeasure_true_singleton_eq_zero_iff q₂).mp
        (nonpos_iff_eq_zero.mp (hE ▸ measure_mono (Set.singleton_subset_iff.mpr ht)))
      rw [h0 hq₂, bernoulliMeasure_apply_of_mem_of_notMem 0 MeasurableSet.of_discrete ht hf]
      simp
    · have hq₂ : q₂ = 1 := (bernoulliMeasure_false_singleton_eq_zero_iff q₂).mp
        (nonpos_iff_eq_zero.mp (hE ▸ measure_mono (Set.singleton_subset_iff.mpr hf)))
      rw [h1 hq₂, bernoulliMeasure_apply_of_notMem_of_mem 1 MeasurableSet.of_discrete ht hf]
      simp
    · exact bernoulliMeasure_apply_of_notMem_of_notMem q₁ MeasurableSet.of_discrete ht hf

/-- Finite-coordinate likelihood ratio
$\prod_{j \in s} \mathrm{Bern}(p_{1,j})(\{x_j\}) / \mathrm{Bern}(p_{2,j})(\{x_j\})$ on
$\mathbb{N} \to \mathrm{Bool}$, using extended-nonnegative division `0 / 0 = 0` when both factors
vanish. -/
def bernoulliProductLikRatio (p₁ p₂ : ℕ → unitInterval) (s : Finset ℕ)
    (x : ℕ → Bool) : ℝ≥0∞ :=
  ∏ j ∈ s,
    bernoulliMeasure true false (p₁ j) {x j} / bernoulliMeasure true false (p₂ j) {x j}

lemma bernoulliProductLikRatio_def (p₁ p₂ : ℕ → unitInterval) (s : Finset ℕ) :
    bernoulliProductLikRatio p₁ p₂ s = fun x ↦
      ∏ j ∈ s,
        bernoulliMeasure true false (p₁ j) {x j} /
          bernoulliMeasure true false (p₂ j) {x j} := by rfl

@[grind =] theorem bernoulliProductLikRatio_apply (p₁ p₂ : ℕ → unitInterval)
    (s : Finset ℕ) (x : ℕ → Bool) :
    bernoulliProductLikRatio p₁ p₂ s x =
      ∏ j ∈ s,
        bernoulliMeasure true false (p₁ j) {x j} /
          bernoulliMeasure true false (p₂ j) {x j} := by rfl

@[simp, grind =] theorem bernoulliProductLikRatio_empty (p₁ p₂ : ℕ → unitInterval)
    (x : ℕ → Bool) : bernoulliProductLikRatio p₁ p₂ ∅ x = 1 := by
  simp [bernoulliProductLikRatio_apply]

/-- `bernoulliProductLikRatio p₁ p₂ s` is measurable on $\mathbb{N} \to \mathrm{Bool}$. -/
theorem measurable_bernoulliProductLikRatio (p₁ p₂ : ℕ → unitInterval) (s : Finset ℕ) :
    Measurable (bernoulliProductLikRatio p₁ p₂ s) :=
  Finset.measurable_prod s fun j _ ↦
    (measurable_of_countable fun b : Bool ↦
      bernoulliMeasure true false (p₁ j) {b} / bernoulliMeasure true false (p₂ j) {b}).comp
      (measurable_pi_apply j)

private noncomputable def piSplitFinsetBool (s : Finset ℕ) :
    (ℕ → Bool) ≃ᵐ (s → Bool) × ({j : ℕ // j ∉ s} → Bool) := by
  classical
  exact
    { toFun := fun x ↦ (fun j ↦ x j.1, fun j ↦ x j.1)
      invFun := fun y j ↦ if hj : j ∈ s then y.1 ⟨j, hj⟩ else y.2 ⟨j, hj⟩
      left_inv := fun x ↦ by funext j; by_cases hj : j ∈ s <;> simp [hj]
      right_inv := fun y ↦ by ext j <;> simp [j.2]
      measurable_toFun :=
        (Measurable.of_eval fun j : s ↦ measurable_pi_apply j.1).prodMk
          (Measurable.of_eval fun j : {j : ℕ // j ∉ s} ↦ measurable_pi_apply j.1)
      measurable_invFun := Measurable.of_eval fun j ↦ by
        by_cases hj : j ∈ s
        · convert (measurable_pi_apply (⟨j, hj⟩ : s)).comp measurable_fst using 1
          funext y; exact dite_eq_left hj
        · convert (measurable_pi_apply
            (⟨j, hj⟩ : {k : ℕ // k ∉ s})).comp measurable_snd using 1
          funext y; exact dite_eq_right hj }

private lemma map_bernoulliProductMeasure_piSplitFinsetBool (p : ℕ → unitInterval)
    (s : Finset ℕ) :
    (bernoulliProductMeasure p).map (piSplitFinsetBool s) =
      (Measure.pi fun j : s ↦ bernoulliMeasure true false (p j.1)).prod
        (Measure.infinitePi fun j : {j : ℕ // j ∉ s} ↦
          bernoulliMeasure true false (p j.1)) := by
  classical
  let e := piSplitFinsetBool s
  rw [bernoulliProductMeasure_def, MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine (Measure.eq_infinitePi
    (μ := fun j ↦ bernoulliMeasure true false (p j)) fun t E hE ↦ ?_).symm
  rw [Measure.map_apply e.symm.measurable
    (MeasurableSet.pi (Finset.countable_toSet t) fun j _ ↦ hE j)]
  let E₁ : s → Set Bool := fun j ↦ if j.1 ∈ t then E j.1 else Set.univ
  let emb : ↥(t \ s) ↪ {j : ℕ // j ∉ s} :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ _ hxy ↦
      Subtype.ext (by simpa using congrArg (fun z : {j : ℕ // j ∉ s} ↦ z.1) hxy)⟩
  let t₂ : Finset {j : ℕ // j ∉ s} := (t \ s).attach.map emb
  have hpre : e.symm ⁻¹' ((t : Set ℕ).pi E) =
      ((Set.univ : Set s).pi E₁) ×ˢ ((t₂ : Set {j : ℕ // j ∉ s}).pi fun j ↦ E j.1) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      forall_true_left, E₁, t₂, emb, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun k ⟨⟨m, hm⟩, hmk⟩ ↦ ?_⟩,
      fun ⟨ha, hb⟩ j hjt ↦ ?_⟩
    · split_ifs with hjt
      · simpa [e, piSplitFinsetBool, j.2] using h j.1 hjt
      · exact Set.mem_univ _
    · rcases Finset.mem_sdiff.mp hm with ⟨hmt, hms⟩
      have hmk' : k = ⟨m, hms⟩ := hmk.symm; subst hmk'
      simpa [e, piSplitFinsetBool, hms] using h m hmt
    · by_cases hjs : j ∈ s
      · simpa [e, piSplitFinsetBool, hjs, hjt] using ha ⟨j, hjs⟩
      · simpa [e, piSplitFinsetBool, hjs] using
          hb ⟨j, hjs⟩ ⟨⟨j, Finset.mem_sdiff.mpr ⟨hjt, hjs⟩⟩, rfl⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ fun j _ ↦ hE j.1]
  have hμs : ∏ j : s, bernoulliMeasure true false (p j.1) (E₁ j) =
      ∏ j ∈ t ∩ s, bernoulliMeasure true false (p j) (E j) := by
    have h1 : ∏ j : s, bernoulliMeasure true false (p j.1) (E₁ j) =
        ∏ j ∈ s, if j ∈ t then bernoulliMeasure true false (p j) (E j) else 1 := by
      rw [← Finset.prod_coe_sort s]
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [E₁]; split_ifs <;> simp
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext j; simp [Finset.mem_inter, and_comm]
  have hμc : ∏ j ∈ t₂, bernoulliMeasure true false (p j.1) (E j.1) =
      ∏ j ∈ t \ s, bernoulliMeasure true false (p j) (E j) := by
    simp only [t₂, emb, Finset.prod_map]
    exact Finset.prod_attach (t \ s) fun j ↦ bernoulliMeasure true false (p j) (E j)
  rw [hμs, hμc, Finset.prod_inter_mul_prod_sdiff]

private lemma pi_bernoulliMeasure_eq_withDensity (p₁ p₂ : ℕ → unitInterval) (s : Finset ℕ)
    (h_ac : ∀ j ∈ s,
      bernoulliMeasure true false (p₁ j) ≪ bernoulliMeasure true false (p₂ j)) :
    (Measure.pi fun j : s ↦ bernoulliMeasure true false (p₁ j.1)) =
      (Measure.pi fun j : s ↦ bernoulliMeasure true false (p₂ j.1)).withDensity
        (fun y : s → Bool ↦ ∏ j : s,
          bernoulliMeasure true false (p₁ j.1) {y j} /
            bernoulliMeasure true false (p₂ j.1) {y j}) := by
  ext E hE
  rw [withDensity_apply _ hE]
  have hsing : ∀ (q : ℕ → unitInterval) (y : s → Bool),
      (Measure.pi fun j : s ↦ bernoulliMeasure true false (q j.1)) {y} =
        ∏ j : s, bernoulliMeasure true false (q j.1) {y j} := fun q y ↦ by
    have heq : ({y} : Set (s → Bool)) = (Set.univ : Set s).pi fun j ↦ {y j} := by
      ext z; simp [funext_iff]
    rw [heq, Measure.pi_pi]
  have hsum : ∀ ν : Measure (s → Bool),
      ν E = ∑ y : s → Bool, E.indicator (fun _ ↦ 1) y * ν {y} := fun ν ↦ by
    have hind : ∫⁻ y, E.indicator (fun _ : s → Bool ↦ (1 : ℝ≥0∞)) y ∂ν = ν E := by
      rw [lintegral_indicator hE, setLIntegral_one]
    rw [← hind, lintegral_fintype]
  let r : (s → Bool) → ℝ≥0∞ := fun y ↦ ∏ j : s,
    bernoulliMeasure true false (p₁ j.1) {y j} / bernoulliMeasure true false (p₂ j.1) {y j}
  have hint : ∫⁻ y in E, r y ∂(Measure.pi fun j : s ↦
        bernoulliMeasure true false (p₂ j.1)) =
      ∑ y : s → Bool, E.indicator r y *
        (Measure.pi fun j : s ↦ bernoulliMeasure true false (p₂ j.1)) {y} := by
    rw [← lintegral_indicator hE, lintegral_fintype]
  rw [hsum, hint]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ E
  · simp only [Set.indicator_of_mem hy, one_mul, hsing, r, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h0 : bernoulliMeasure true false (p₂ j.1) {y j} = 0
    · rw [h_ac j.1 j.2 h0, h0, mul_zero]
    · exact (ENNReal.div_mul_cancel h0 (bernoulliMeasure_singleton_ne_top (p₂ j.1) (y j))).symm
  · simp [Set.indicator_of_notMem hy]

private lemma map_measurableEquiv_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure α) (e : α ≃ᵐ β) {f : β → ℝ≥0∞}
    (hf : Measurable f) :
    (ν.withDensity (f ∘ e)).map e = (ν.map e).withDensity f := by
  ext E hE
  rw [Measure.map_apply e.measurable hE, withDensity_apply _ (e.measurable hE),
    withDensity_apply _ hE, ← lintegral_indicator (e.measurable hE),
    ← lintegral_indicator hE, lintegral_map (hf.indicator hE) e.measurable]
  rfl

/-- Exact `withDensity` decomposition of `bernoulliProductMeasure p₁` with respect to
`bernoulliProductMeasure p₂` when $p_1$ and $p_2$ agree outside $s$ and satisfy coordinatewise
absolute continuity on $s$. -/
theorem bernoulliProductMeasure_eq_withDensity_of_eq_notMem {p₁ p₂ : ℕ → unitInterval}
    {s : Finset ℕ} (h_eq : ∀ j ∉ s, p₁ j = p₂ j)
    (h_ac : ∀ j ∈ s,
      bernoulliMeasure true false (p₁ j) ≪ bernoulliMeasure true false (p₂ j)) :
    bernoulliProductMeasure p₁ =
      (bernoulliProductMeasure p₂).withDensity (bernoulliProductLikRatio p₁ p₂ s) := by
  let r : (s → Bool) → ℝ≥0∞ := fun y ↦ ∏ j : s,
    bernoulliMeasure true false (p₁ j.1) {y j} / bernoulliMeasure true false (p₂ j.1) {y j}
  have hr_meas : Measurable r := Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_of_countable fun b : Bool ↦
      bernoulliMeasure true false (p₁ j.1) {b} /
        bernoulliMeasure true false (p₂ j.1) {b}).comp (measurable_pi_apply j)
  have hcomp : bernoulliProductLikRatio p₁ p₂ s =
      (fun z : (s → Bool) × ({j : ℕ // j ∉ s} → Bool) ↦ r z.1) ∘
        piSplitFinsetBool s := by
    funext x
    simp only [bernoulliProductLikRatio_apply, Function.comp_apply, r, piSplitFinsetBool]
    exact (Finset.prod_coe_sort s fun j ↦
      bernoulliMeasure true false (p₁ j) {x j} / bernoulliMeasure true false (p₂ j) {x j}).symm
  have htail : (fun j : {j : ℕ // j ∉ s} ↦ bernoulliMeasure true false (p₁ j.1)) =
      fun j : {j : ℕ // j ∉ s} ↦ bernoulliMeasure true false (p₂ j.1) :=
    funext fun j ↦ congrArg (bernoulliMeasure true false) (h_eq j.1 j.2)
  rw [← (piSplitFinsetBool s).map_symm_map (μ := bernoulliProductMeasure p₁),
    map_bernoulliProductMeasure_piSplitFinsetBool p₁ s, htail,
    pi_bernoulliMeasure_eq_withDensity p₁ p₂ s h_ac, prod_withDensity_left hr_meas,
    ← map_bernoulliProductMeasure_piSplitFinsetBool p₂ s, hcomp,
    ← map_measurableEquiv_withDensity (bernoulliProductMeasure p₂) (piSplitFinsetBool s)
      (f := fun z ↦ r z.1) (hr_meas.comp measurable_fst),
    (piSplitFinsetBool s).map_symm_map]

/-- Absolute continuity $\mu(p_1) \ll \mu(p_2)$ when $p_1$ and $p_2$ agree outside a finite set
$s$ and satisfy coordinatewise absolute continuity on $s$. -/
theorem bernoulliProductMeasure_ac_of_eq_notMem {p₁ p₂ : ℕ → unitInterval} {s : Finset ℕ}
    (h_eq : ∀ j ∉ s, p₁ j = p₂ j)
    (h_ac : ∀ j ∈ s,
      bernoulliMeasure true false (p₁ j) ≪ bernoulliMeasure true false (p₂ j)) :
    bernoulliProductMeasure p₁ ≪ bernoulliProductMeasure p₂ := by
  rw [bernoulliProductMeasure_eq_withDensity_of_eq_notMem h_eq h_ac]
  exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere Radon–Nikodym derivative identity
$d\mu(p_1) / d\mu(p_2) = \text{bernoulliProductLikRatio } p_1\ p_2\ s$ under finite modification
and coordinatewise absolute continuity. -/
theorem rnDeriv_bernoulliProductMeasure_of_eq_notMem {p₁ p₂ : ℕ → unitInterval}
    {s : Finset ℕ} (h_eq : ∀ j ∉ s, p₁ j = p₂ j)
    (h_ac : ∀ j ∈ s,
      bernoulliMeasure true false (p₁ j) ≪ bernoulliMeasure true false (p₂ j)) :
    (bernoulliProductMeasure p₁).rnDeriv (bernoulliProductMeasure p₂)
      =ᵐ[bernoulliProductMeasure p₂] bernoulliProductLikRatio p₁ p₂ s := by
  rw [bernoulliProductMeasure_eq_withDensity_of_eq_notMem h_eq h_ac]
  exact Measure.rnDeriv_withDensity (bernoulliProductMeasure p₂)
    (measurable_bernoulliProductLikRatio p₁ p₂ s)

end LikelihoodRatioAndRadonNikodym

/-! ### 2. Product KL and Jeffreys Divergence Tensorization -/

section ProductTensorization

/-- Exact finite-set tensorization of `klDiv` on `bernoulliProductMeasure` when $p_1$ and $p_2$
agree outside `s : Finset ℕ`. -/
theorem klDiv_bernoulliProductMeasure_of_eq_notMem {p₁ p₂ : ℕ → unitInterval}
    {s : Finset ℕ} (h : ∀ j ∉ s, p₁ j = p₂ j) :
    klDiv (bernoulliProductMeasure p₁) (bernoulliProductMeasure p₂) =
      ∑ j ∈ s, binaryKL (p₁ j) (p₂ j) := by
  rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def,
    klDiv_infinitePi_eq_sum_of_eq_notMem
      fun j hj ↦ congrArg (bernoulliMeasure true false) (h j hj)]
  exact Finset.sum_congr rfl fun j _ ↦ (binaryKL_def (p₁ j) (p₂ j)).symm

/-- Exact $n$-sample finite-set tensorization of `klDiv` on `bernoulliSampleMeasure` when $p_1$
and $p_2$ agree outside `s : Finset ℕ`. -/
theorem klDiv_bernoulliSampleMeasure_of_eq_notMem (n : ℕ) {p₁ p₂ : ℕ → unitInterval}
    {s : Finset ℕ} (h : ∀ j ∉ s, p₁ j = p₂ j) :
    klDiv (bernoulliSampleMeasure n p₁) (bernoulliSampleMeasure n p₂) =
      (n : ℝ≥0∞) * ∑ j ∈ s, binaryKL (p₁ j) (p₂ j) := by
  rw [bernoulliSampleMeasure_def, bernoulliSampleMeasure_def, klDiv_pi_const,
    Fintype.card_fin, klDiv_bernoulliProductMeasure_of_eq_notMem h]

/-- Exact finite-set tensorization of `jeffreysDiv` on `bernoulliProductMeasure` when $p_1$ and
$p_2$ agree outside `s : Finset ℕ`. -/
theorem jeffreysDiv_bernoulliProductMeasure_of_eq_notMem {p₁ p₂ : ℕ → unitInterval}
    {s : Finset ℕ} (h : ∀ j ∉ s, p₁ j = p₂ j) :
    jeffreysDiv (bernoulliProductMeasure p₁) (bernoulliProductMeasure p₂) =
      ∑ j ∈ s, binaryJeffreys (p₁ j) (p₂ j) := by
  rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def,
    jeffreysDiv_infinitePi_eq_sum_of_eq_notMem
      fun j hj ↦ congrArg (bernoulliMeasure true false) (h j hj)]
  exact Finset.sum_congr rfl fun j _ ↦ (binaryJeffreys_def (p₁ j) (p₂ j)).symm

/-- Exact $n$-sample finite-set tensorization of `jeffreysDiv` on `bernoulliSampleMeasure` when
$p_1$ and $p_2$ agree outside `s : Finset ℕ`. -/
theorem jeffreysDiv_bernoulliSampleMeasure_of_eq_notMem (n : ℕ) {p₁ p₂ : ℕ → unitInterval}
    {s : Finset ℕ} (h : ∀ j ∉ s, p₁ j = p₂ j) :
    jeffreysDiv (bernoulliSampleMeasure n p₁) (bernoulliSampleMeasure n p₂) =
      (n : ℝ≥0∞) * ∑ j ∈ s, binaryJeffreys (p₁ j) (p₂ j) := by
  rw [jeffreysDiv_def, klDiv_bernoulliSampleMeasure_of_eq_notMem n h,
    klDiv_bernoulliSampleMeasure_of_eq_notMem n fun j hj ↦ (h j hj).symm, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (binaryJeffreys_eq_add (p₁ j) (p₂ j)).symm

/-- Exact prefix tensorization of `klDiv` on `bernoulliProductMeasure` when profiles agree
from index `m` onward. -/
theorem klDiv_bernoulliProductMeasure_of_eq_ge {p₁ p₂ : ℕ → unitInterval} {m : ℕ}
    (h : ∀ j ≥ m, p₁ j = p₂ j) :
    klDiv (bernoulliProductMeasure p₁) (bernoulliProductMeasure p₂) =
      ∑ j ∈ Finset.range m, binaryKL (p₁ j) (p₂ j) :=
  klDiv_bernoulliProductMeasure_of_eq_notMem fun j hj ↦
    h j (by simpa [Finset.mem_range] using hj)

/-- Exact $n$-sample tensorization of `klDiv` on `bernoulliSampleMeasure` when profiles agree
from index `m` onward. -/
theorem klDiv_bernoulliSampleMeasure_of_eq_ge (n : ℕ) {p₁ p₂ : ℕ → unitInterval} {m : ℕ}
    (h : ∀ j ≥ m, p₁ j = p₂ j) :
    klDiv (bernoulliSampleMeasure n p₁) (bernoulliSampleMeasure n p₂) =
      (n : ℝ≥0∞) * ∑ j ∈ Finset.range m, binaryKL (p₁ j) (p₂ j) :=
  klDiv_bernoulliSampleMeasure_of_eq_notMem n fun j hj ↦
    h j (by simpa [Finset.mem_range] using hj)

end ProductTensorization

/-! ### 3. Exact Bump and Step Profile KL Identities -/

section BumpAndStepProfiles

private lemma lgcBumpProfile_eq_step_of_ge {m k j : ℕ} (hk : k < m) (hj : j ≥ m)
    (q q' : unitInterval) : lgcBumpProfile m k q q' j = lgcStepProfile m q j := by
  simp [lgcBumpProfile_apply, lgcStepProfile_apply, not_lt.mpr hj, show j ≠ k by omega]

/-- Exact KL divergence from a single-coordinate bump profile ($k < m$) to the step profile. -/
theorem klDiv_bernoulliSampleMeasure_lgcBumpProfile_step (n : ℕ) {m k : ℕ} (hk : k < m)
    (q q' : unitInterval) :
    klDiv (bernoulliSampleMeasure n (lgcBumpProfile m k q q'))
        (bernoulliSampleMeasure n (lgcStepProfile m q)) =
      (n : ℝ≥0∞) * binaryKL q' q := by
  rw [klDiv_bernoulliSampleMeasure_of_eq_ge (m := m) n
    fun j hj ↦ lgcBumpProfile_eq_step_of_ge hk hj q q']
  congr 1; rw [Finset.sum_eq_single k]
  · simp [lgcBumpProfile_apply, lgcStepProfile_apply, hk]
  · intro j hj hjk; simp [lgcBumpProfile_apply, lgcStepProfile_apply, Finset.mem_range.mp hj, hjk]
  · exact fun hk' ↦ absurd (Finset.mem_range.mpr hk) hk'

/-- Exact KL divergence from the step profile to a single-coordinate bump profile ($k < m$). -/
theorem klDiv_bernoulliSampleMeasure_step_lgcBumpProfile (n : ℕ) {m k : ℕ} (hk : k < m)
    (q q' : unitInterval) :
    klDiv (bernoulliSampleMeasure n (lgcStepProfile m q))
        (bernoulliSampleMeasure n (lgcBumpProfile m k q q')) =
      (n : ℝ≥0∞) * binaryKL q q' := by
  rw [klDiv_bernoulliSampleMeasure_of_eq_ge (m := m) n
    fun j hj ↦ (lgcBumpProfile_eq_step_of_ge hk hj q q').symm]
  congr 1; rw [Finset.sum_eq_single k]
  · simp [lgcBumpProfile_apply, lgcStepProfile_apply, hk]
  · intro j hj hjk; simp [lgcBumpProfile_apply, lgcStepProfile_apply, Finset.mem_range.mp hj, hjk]
  · exact fun hk' ↦ absurd (Finset.mem_range.mpr hk) hk'

/-- Exact KL divergence between two distinct bump profiles ($k < m$, $\ell < m$, $k \ne \ell$). -/
theorem klDiv_bernoulliSampleMeasure_lgcBumpProfile_eq (n : ℕ) {m k ℓ : ℕ}
    (hk : k < m) (hℓ : ℓ < m) (hne : k ≠ ℓ) (q q' : unitInterval) :
    klDiv (bernoulliSampleMeasure n (lgcBumpProfile m k q q'))
        (bernoulliSampleMeasure n (lgcBumpProfile m ℓ q q')) =
      (n : ℝ≥0∞) * binaryJeffreys q q' := by
  rw [klDiv_bernoulliSampleMeasure_of_eq_ge (m := m) n fun j hj ↦
    (lgcBumpProfile_eq_step_of_ge hk hj q q').trans
      (lgcBumpProfile_eq_step_of_ge hℓ hj q q').symm]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hℓ⟩)]
  have hzero : ∑ j ∈ ((Finset.range m).erase k).erase ℓ,
      binaryKL (lgcBumpProfile m k q q' j) (lgcBumpProfile m ℓ q q' j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjℓ : j ≠ ℓ := Finset.ne_of_mem_erase hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hjm : j < m := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
      simp [lgcBumpProfile_apply, hjm, hjk, hjℓ]
  rw [hzero, add_zero, binaryJeffreys_eq_add, add_comm]
  simp [lgcBumpProfile_apply, hk, hℓ, hne, hne.symm]

/-- Universal pairwise KL upper bound on bump/step profiles for all `k ≤ m` and `ℓ ≤ m`. -/
theorem klDiv_bernoulliSampleMeasure_lgcBumpProfile_le (n : ℕ) {m k ℓ : ℕ}
    (hk : k ≤ m) (hℓ : ℓ ≤ m) (q q' : unitInterval) :
    klDiv (bernoulliSampleMeasure n (lgcBumpProfile m k q q'))
        (bernoulliSampleMeasure n (lgcBumpProfile m ℓ q q')) ≤
      (n : ℝ≥0∞) * binaryJeffreys q q' := by
  by_cases heq : k = ℓ
  · subst heq; rw [klDiv_self]; exact zero_le
  · rcases hk.lt_or_eq with hkl | hkm
    · rcases hℓ.lt_or_eq with hℓl | hℓm
      · exact (klDiv_bernoulliSampleMeasure_lgcBumpProfile_eq n hkl hℓl heq q q').le
      · rw [hℓm, lgcBumpProfile_self_eq_step,
          klDiv_bernoulliSampleMeasure_lgcBumpProfile_step n hkl q q', binaryJeffreys_eq_add]
        exact mul_le_mul_right le_add_self _
    · have hℓl : ℓ < m := lt_of_le_of_ne hℓ (hkm ▸ Ne.symm heq)
      rw [hkm, lgcBumpProfile_self_eq_step,
        klDiv_bernoulliSampleMeasure_step_lgcBumpProfile n hℓl q q', binaryJeffreys_eq_add]
      exact mul_le_mul_right le_self_add _

/-- Concrete non-vacuity witness: at $n = 1, m = 2, k = 0, q = 1 / 4, q' = 1 / 2$, the bump-to-step
sample relative entropy is strictly positive and finite. -/
theorem klDiv_bernoulliSampleMeasure_lgcBumpProfile_step_pos_lt_top :
    let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let q' : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    0 < klDiv (bernoulliSampleMeasure 1 (lgcBumpProfile 2 0 q q'))
        (bernoulliSampleMeasure 1 (lgcStepProfile 2 q)) ∧
      klDiv (bernoulliSampleMeasure 1 (lgcBumpProfile 2 0 q q'))
        (bernoulliSampleMeasure 1 (lgcStepProfile 2 q)) < ∞ := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q' : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change 0 < klDiv (bernoulliSampleMeasure 1 (lgcBumpProfile 2 0 q q'))
      (bernoulliSampleMeasure 1 (lgcStepProfile 2 q)) ∧
    klDiv (bernoulliSampleMeasure 1 (lgcBumpProfile 2 0 q q'))
      (bernoulliSampleMeasure 1 (lgcStepProfile 2 q)) < ∞
  rw [klDiv_bernoulliSampleMeasure_lgcBumpProfile_step 1 (by omega) q q', Nat.cast_one, one_mul]
  refine ⟨pos_iff_ne_zero.mpr ?_,
    (binaryKL_ne_top_of_pos_of_lt_one q' (q := q) (by norm_num [q]) (by norm_num [q])).lt_top⟩
  rw [ne_eq, binaryKL_eq_zero_iff]
  intro heq
  have hval : (1 / 2 : ℝ) = 1 / 4 := congrArg Subtype.val heq
  norm_num at hval

end BumpAndStepProfiles

end PaperLib.ProbabilityTheory
