module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import PaperLib.Statistics.Classification.Softmax

import Mathlib.MeasureTheory.Measure.Trim

/-!
# Multiclass Bayes Risk, Posterior Class Probabilities, and Plug-In Excess Risk Bounds

Measure-theoretic multiclass classification risk, conditional class posterior probabilities, Bayes
plug-in classifiers, exact pairwise excess risk decomposition, Bayes optimality, and $\ell^\infty$
and $\ell^1$ plug-in excess risk bounds:

1. **Multiclass 0-1 classification risk (`ProbabilityTheory.multiclassRisk`)**: misclassification
   probability `P.real {ω | g (X ω) ≠ Y ω}`, nonnegativity, and unit upper bound on probability
   spaces.
2. **Posterior class probabilities (`ProbabilityTheory.IsPosteriorClassProb`)**: measurable class
   posteriors `π : ι → 𝒳 → ℝ` matching `P.real (X ⁻¹' A ∩ {ω | Y ω = k})` on feature events,
   automatic Bochner integrability and a.e. nonnegativity, a.e. simplex summation
   (`ae_sum_posterior_eq_one`), and exact characterization via conditional expectation
   (`isPosteriorClassProb_iff_condExp`).
3. **Bayes plug-in classifiers (`ProbabilityTheory.IsBayesPlugInClassifier`)**: measurable
   pointwise maximizers of `π`, constructive measurable existence (`exists_isBayesPlugInClassifier`)
   via deterministic tie-breaking, and softmax plug-in bridge (`isBayesPlugInClassifier_softmax`,
   `isBayesPlugInClassifier_uniformSoftmax`).
4. **Risk representation, Bayes optimality, and excess risk bounds**:
   - Exact risk formula `multiclassRisk_eq_one_sub_integral`.
   - Exact pairwise excess risk decomposition `multiclassRisk_sub_eq_integral_sum`.
   - Bayes optimality `multiclassRisk_le_of_isBayesPlugInClassifier`.
   - Plug-in excess risk bounds `multiclassRisk_sub_le_two_mul_integral_sup` and
     `multiclassRisk_sub_le_two_mul_sum_integral`.

## Main declarations

- `ProbabilityTheory.multiclassRisk`, `ProbabilityTheory.multiclassRisk_def`,
  `ProbabilityTheory.multiclassRisk_nonneg`, `ProbabilityTheory.multiclassRisk_le_one`,
  `ProbabilityTheory.multiclassRisk_mem_Icc`, `ProbabilityTheory.multiclassRisk_zero`,
  `ProbabilityTheory.multiclassRisk_comp_eq_zero`.
- `ProbabilityTheory.IsPosteriorClassProb`, `ProbabilityTheory.isPosteriorClassProb_iff`,
  `ProbabilityTheory.integrable_comp_of_isPosteriorClassProb`,
  `ProbabilityTheory.ae_nonneg_comp_of_isPosteriorClassProb`,
  `ProbabilityTheory.ae_sum_posterior_eq_one`,
  `ProbabilityTheory.condExp_indicator_eq_of_isPosteriorClassProb`,
  `ProbabilityTheory.isPosteriorClassProb_iff_condExp`.
- `ProbabilityTheory.IsBayesPlugInClassifier`, `ProbabilityTheory.isBayesPlugInClassifier_def`,
  `ProbabilityTheory.isBayesPlugInClassifier_iff`,
  `ProbabilityTheory.exists_isBayesPlugInClassifier`,
  `ProbabilityTheory.isBayesPlugInClassifier_softmax`,
  `ProbabilityTheory.isBayesPlugInClassifier_uniformSoftmax`.
- `ProbabilityTheory.multiclassRisk_eq_one_sub_integral`,
  `ProbabilityTheory.multiclassRisk_sub_eq_integral_sum`,
  `ProbabilityTheory.multiclassRisk_le_of_isBayesPlugInClassifier`,
  `ProbabilityTheory.multiclassRisk_sub_le_two_mul_integral_sup`,
  `ProbabilityTheory.multiclassRisk_sub_le_two_mul_sum_integral`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Multiclass classification risk and posterior class probabilities -/

section RiskAndPosterior

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω) :
    P.real S ≤ 1 :=
  (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ

/-- Multiclass 0-1 classification risk `P.real {ω | g (X ω) ≠ Y ω}` of a classifier `g : 𝒳 → ι`
for feature random variable `X : Ω → 𝒳` and label `Y : Ω → ι`. -/
@[expose] noncomputable def multiclassRisk {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → ι) (g : 𝒳 → ι) : ℝ :=
  P.real {ω | g (X ω) ≠ Y ω}

/-- Unfolding formula for `multiclassRisk`. -/
theorem multiclassRisk_def {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → ι) (g : 𝒳 → ι) :
    multiclassRisk P X Y g = P.real {ω | g (X ω) ≠ Y ω} :=
  rfl

/-- `multiclassRisk` is nonnegative. -/
theorem multiclassRisk_nonneg {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → ι) (g : 𝒳 → ι) :
    0 ≤ multiclassRisk P X Y g :=
  measureReal_nonneg

/-- On a probability space, `multiclassRisk` is bounded above by `1`. -/
theorem multiclassRisk_le_one {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → 𝒳) (Y : Ω → ι) (g : 𝒳 → ι) :
    multiclassRisk P X Y g ≤ 1 :=
  measureReal_le_one_of_prob P _

/-- On a probability space, `multiclassRisk` lies in `[0, 1]`. -/
theorem multiclassRisk_mem_Icc {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → 𝒳) (Y : Ω → ι) (g : 𝒳 → ι) :
    multiclassRisk P X Y g ∈ Set.Icc 0 1 :=
  ⟨multiclassRisk_nonneg P X Y g, multiclassRisk_le_one P X Y g⟩

/-- Under the zero measure, `multiclassRisk` vanishes. -/
@[simp]
theorem multiclassRisk_zero {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (X : Ω → 𝒳) (Y : Ω → ι) (g : 𝒳 → ι) :
    multiclassRisk (0 : Measure Ω) X Y g = 0 := by
  simp [multiclassRisk_def]

/-- A noiseless label `Y = g ∘ X` incurs zero `multiclassRisk` under classifier `g`. -/
@[simp]
theorem multiclassRisk_comp_eq_zero {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (g : 𝒳 → ι) :
    multiclassRisk P X (g ∘ X) g = 0 := by
  simp [multiclassRisk_def]

/-- `IsPosteriorClassProb P X Y π` states that each class posterior `π k : 𝒳 → ℝ` is Borel
measurable and satisfies `P.real (X ⁻¹' A ∩ {ω | Y ω = k}) = ∫ ω in X ⁻¹' A, π k (X ω) ∂P` for
every measurable feature set `A`. -/
@[expose] def IsPosteriorClassProb {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → ι) (π : ι → 𝒳 → ℝ) : Prop :=
  (∀ k, Measurable (π k)) ∧
    ∀ k, ∀ A, MeasurableSet A →
      P.real (X ⁻¹' A ∩ {ω | Y ω = k}) = ∫ ω in X ⁻¹' A, π k (X ω) ∂P

/-- Unfolding equivalence for `IsPosteriorClassProb`. -/
theorem isPosteriorClassProb_iff {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → ι) (π : ι → 𝒳 → ℝ) :
    IsPosteriorClassProb P X Y π ↔
      (∀ k, Measurable (π k)) ∧
        ∀ k, ∀ A, MeasurableSet A →
          P.real (X ⁻¹' A ∩ {ω | Y ω = k}) = ∫ ω in X ⁻¹' A, π k (X ω) ∂P :=
  Iff.rfl

private lemma lintegral_ofReal_pos_and_neg_of_isPosteriorClassProb {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} {π : ι → 𝒳 → ℝ}
    (hπ : IsPosteriorClassProb P X Y π) (k : ι) :
    (∫⁻ ω in X ⁻¹' {x | 0 ≤ π k x}, ENNReal.ofReal (π k (X ω)) ∂P ≤ 1) ∧
      (∫⁻ ω in X ⁻¹' {x | π k x < 0}, ENNReal.ofReal (-(π k (X ω))) ∂P = 0) := by
  let f : Ω → ℝ := fun ω ↦ π k (X ω)
  have hf_meas : Measurable f := (hπ.1 k).comp hX
  constructor
  · let A : ℕ → Set 𝒳 := fun n ↦ {x | 0 ≤ π k x ∧ π k x ≤ (n : ℝ)}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      (measurableSet_le measurable_const (hπ.1 k)).inter
        (measurableSet_le (hπ.1 k) measurable_const)
    let g : ℕ → Ω → ℝ≥0∞ := fun n ↦ (X ⁻¹' A n).indicator (fun ω ↦ ENNReal.ofReal (f ω))
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      hf_meas.ennreal_ofReal.indicator (hX (hA_meas n))
    have hg_mono : Monotone g := fun m n hmn ω ↦ by
      dsimp only [g]
      by_cases hω : ω ∈ X ⁻¹' A m
      · have hω' : ω ∈ X ⁻¹' A n := by
          refine ⟨hω.1, hω.2.trans ?_⟩
          exact_mod_cast hmn
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
      · rw [Set.indicator_of_notMem hω]
        exact bot_le
    have hg_bound : ∀ n, ∫⁻ ω, g n ω ∂P ≤ 1 := fun n ↦ by
      rw [lintegral_indicator (hX (hA_meas n))]
      have hint : IntegrableOn f (X ⁻¹' A n) P := by
        refine (integrable_const (n : ℝ)).mono' hf_meas.aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem (hX (hA_meas n)) fun ω hω ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
        exact hω.2
      have hnn : 0 ≤ᵐ[P.restrict (X ⁻¹' A n)] f :=
        ae_restrict_of_forall_mem (hX (hA_meas n)) fun _ hω ↦ hω.1
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← hπ.2 k (A n) (hA_meas n)]
      exact ENNReal.ofReal_le_one.mpr (measureReal_le_one_of_prob P _)
    have hsup :
        (⨆ n, g n) = (X ⁻¹' {x | 0 ≤ π k x}).indicator (fun ω ↦ ENNReal.ofReal (f ω)) := by
      ext ω
      rw [iSup_apply]
      by_cases hω : 0 ≤ π k (X ω)
      · obtain ⟨n, hn⟩ := exists_nat_ge (π k (X ω))
        have hmem_n : ω ∈ X ⁻¹' A n := ⟨hω, hn⟩
        have hmem : ω ∈ X ⁻¹' {x | 0 ≤ π k x} := hω
        rw [Set.indicator_of_mem hmem]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun m ↦ ?_
          dsimp only [g]
          by_cases hm : ω ∈ X ⁻¹' A m
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]; exact bot_le
        · have hgn : g n ω = ENNReal.ofReal (f ω) := Set.indicator_of_mem hmem_n _
          rw [← hgn]
          exact le_iSup (fun m ↦ g m ω) n
      · have hnot : ω ∉ X ⁻¹' {x | 0 ≤ π k x} := hω
        rw [Set.indicator_of_notMem hnot]
        refine le_antisymm (iSup_le fun m ↦ ?_) bot_le
        have hnot_m : ω ∉ X ⁻¹' A m := fun hm ↦ hω hm.1
        dsimp only [g]
        rw [Set.indicator_of_notMem hnot_m]
    rw [← lintegral_indicator (hX (measurableSet_le measurable_const (hπ.1 k))), ← hsup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hg_meas hg_mono]
    exact iSup_le hg_bound
  · let B : ℕ → Set 𝒳 := fun n ↦ {x | -(n : ℝ) ≤ π k x ∧ π k x < 0}
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
      (measurableSet_le measurable_const (hπ.1 k)).inter
        (measurableSet_lt (hπ.1 k) measurable_const)
    let g : ℕ → Ω → ℝ≥0∞ := fun n ↦ (X ⁻¹' B n).indicator (fun ω ↦ ENNReal.ofReal (-f ω))
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      hf_meas.neg.ennreal_ofReal.indicator (hX (hB_meas n))
    have hg_mono : Monotone g := fun m n hmn ω ↦ by
      dsimp only [g]
      by_cases hω : ω ∈ X ⁻¹' B m
      · have hω' : ω ∈ X ⁻¹' B n := by
          refine ⟨le_trans ?_ hω.1, hω.2⟩
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          linarith
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
      · rw [Set.indicator_of_notMem hω]
        exact bot_le
    have hg_zero : ∀ n, ∫⁻ ω, g n ω ∂P = 0 := fun n ↦ by
      rw [lintegral_indicator (hX (hB_meas n))]
      have hint : IntegrableOn (fun ω ↦ -f ω) (X ⁻¹' B n) P := by
        refine (integrable_const (n : ℝ)).mono' hf_meas.neg.aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem (hX (hB_meas n)) fun ω hω ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [f]; linarith [hω.2])]
        dsimp only [f]
        linarith [hω.1]
      have hnn : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P.restrict (X ⁻¹' B n)] (fun ω ↦ -f ω) :=
        ae_restrict_of_forall_mem (hX (hB_meas n)) fun _ hω ↦ by dsimp only [f]; linarith [hω.2]
      have hint_eq : ∫ ω in X ⁻¹' B n, (-f ω) ∂P = 0 := by
        have hpos : 0 ≤ ∫ ω in X ⁻¹' B n, (-f ω) ∂P := integral_nonneg_of_ae hnn
        have hneg : ∫ ω in X ⁻¹' B n, (-f ω) ∂P = -P.real (X ⁻¹' B n ∩ {ω | Y ω = k}) := by
          rw [integral_neg, ← hπ.2 k (B n) (hB_meas n)]
        have hnonpos : ∫ ω in X ⁻¹' B n, (-f ω) ∂P ≤ 0 := by
          rw [hneg]
          exact neg_nonpos.mpr measureReal_nonneg
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hint_eq, ENNReal.ofReal_zero]
    have hsup :
        (⨆ n, g n) = (X ⁻¹' {x | π k x < 0}).indicator (fun ω ↦ ENNReal.ofReal (-f ω)) := by
      ext ω
      rw [iSup_apply]
      by_cases hω : π k (X ω) < 0
      · obtain ⟨n, hn⟩ := exists_nat_ge (-π k (X ω))
        have hmem_n : ω ∈ X ⁻¹' B n := ⟨by linarith, hω⟩
        have hmem : ω ∈ X ⁻¹' {x | π k x < 0} := hω
        rw [Set.indicator_of_mem hmem]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun m ↦ ?_
          dsimp only [g]
          by_cases hm : ω ∈ X ⁻¹' B m
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]; exact bot_le
        · have hgn : g n ω = ENNReal.ofReal (-f ω) := Set.indicator_of_mem hmem_n _
          rw [← hgn]
          exact le_iSup (fun m ↦ g m ω) n
      · have hnot : ω ∉ X ⁻¹' {x | π k x < 0} := hω
        rw [Set.indicator_of_notMem hnot]
        refine le_antisymm (iSup_le fun m ↦ ?_) bot_le
        have hnot_m : ω ∉ X ⁻¹' B m := fun hm ↦ hω hm.2
        dsimp only [g]
        rw [Set.indicator_of_notMem hnot_m]
    rw [← lintegral_indicator (hX (measurableSet_lt (hπ.1 k) measurable_const)), ← hsup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hg_meas hg_mono]
    simp [hg_zero]

/-- Any posterior class probability `π k` satisfying `IsPosteriorClassProb P X Y π` is Bochner
integrable after composition with `X`. -/
theorem integrable_comp_of_isPosteriorClassProb {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} {π : ι → 𝒳 → ℝ}
    (hπ : IsPosteriorClassProb P X Y π) (k : ι) :
    Integrable (fun ω ↦ π k (X ω)) P := by
  let f : Ω → ℝ := fun ω ↦ π k (X ω)
  have hf_meas : Measurable f := (hπ.1 k).comp hX
  obtain ⟨hpos_le, hneg_eq⟩ := lintegral_ofReal_pos_and_neg_of_isPosteriorClassProb P hX hπ k
  have hS_pos : MeasurableSet (X ⁻¹' {x | 0 ≤ π k x}) :=
    hX (measurableSet_le measurable_const (hπ.1 k))
  have hS_neg : MeasurableSet (X ⁻¹' {x | π k x < 0}) :=
    hX (measurableSet_lt (hπ.1 k) measurable_const)
  have hpt : (fun ω ↦ ‖f ω‖ₑ) =
      (X ⁻¹' {x | 0 ≤ π k x}).indicator (fun ω ↦ ENNReal.ofReal (f ω)) +
        (X ⁻¹' {x | π k x < 0}).indicator (fun ω ↦ ENNReal.ofReal (-f ω)) := by
    ext ω
    simp only [Pi.add_apply]
    by_cases hω : 0 ≤ π k (X ω)
    · have hmem : ω ∈ X ⁻¹' {x | 0 ≤ π k x} := hω
      have hnot : ω ∉ X ⁻¹' {x | π k x < 0} := not_lt.mpr hω
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero,
        Real.eNorm_of_nonneg hω]
    · have hlt : π k (X ω) < 0 := lt_of_not_ge hω
      have hnot : ω ∉ X ⁻¹' {x | 0 ≤ π k x} := hω
      have hmem : ω ∈ X ⁻¹' {x | π k x < 0} := hlt
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
      have hneg_nn : 0 ≤ -f ω := by dsimp only [f]; linarith
      rw [← eNorm_neg, Real.eNorm_of_nonneg hneg_nn]
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖f ω‖ₑ ∂P < ⊤
  rw [hpt]
  change (∫⁻ ω,
      ((X ⁻¹' {x | 0 ≤ π k x}).indicator (fun ω ↦ ENNReal.ofReal (f ω)) ω +
        (X ⁻¹' {x | π k x < 0}).indicator (fun ω ↦ ENNReal.ofReal (-f ω)) ω) ∂P) < ⊤
  rw [lintegral_add_left (hf_meas.ennreal_ofReal.indicator hS_pos),
    lintegral_indicator hS_pos, lintegral_indicator hS_neg]
  calc (∫⁻ ω in X ⁻¹' {x | 0 ≤ π k x}, ENNReal.ofReal (f ω) ∂P) +
        (∫⁻ ω in X ⁻¹' {x | π k x < 0}, ENNReal.ofReal (-f ω) ∂P)
      ≤ 1 + 0 := add_le_add hpos_le hneg_eq.le
    _ < ⊤ := by simp

/-- Any posterior class probability `π k` satisfying `IsPosteriorClassProb P X Y π` is
`P`-almost surely nonnegative after composition with `X`. -/
theorem ae_nonneg_comp_of_isPosteriorClassProb {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} {π : ι → 𝒳 → ℝ}
    (hπ : IsPosteriorClassProb P X Y π) (k : ι) :
    0 ≤ᵐ[P] fun ω ↦ π k (X ω) := by
  let f : Ω → ℝ := fun ω ↦ π k (X ω)
  have hf_meas : Measurable f := (hπ.1 k).comp hX
  have hS_neg : MeasurableSet (X ⁻¹' {x | π k x < 0}) :=
    hX (measurableSet_lt (hπ.1 k) measurable_const)
  have hneg_meas : Measurable (fun ω ↦ ENNReal.ofReal (-f ω)) :=
    hf_meas.neg.ennreal_ofReal
  have hneg_eq :
      ∫⁻ ω, (X ⁻¹' {x | π k x < 0}).indicator (fun ω ↦ ENNReal.ofReal (-f ω)) ω ∂P = 0 := by
    rw [lintegral_indicator hS_neg]
    exact (lintegral_ofReal_pos_and_neg_of_isPosteriorClassProb P hX hπ k).2
  rw [lintegral_eq_zero_iff (hneg_meas.indicator hS_neg)] at hneg_eq
  change ∀ᵐ ω ∂P, (0 : ℝ) ≤ π k (X ω)
  filter_upwards [hneg_eq] with ω hω
  by_contra hlt
  push Not at hlt
  have hmem : ω ∈ X ⁻¹' {x | π k x < 0} := hlt
  rw [Set.indicator_of_mem hmem] at hω
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (-f ω) :=
    ENNReal.ofReal_pos.mpr (by dsimp only [f]; linarith)
  exact hpos.ne' hω

/-- Posterior class probabilities satisfying `IsPosteriorClassProb P X Y π` sum to `1`
`P`-almost surely over a finite label type `ι`. -/
theorem ae_sum_posterior_eq_one {Ω 𝒳 ι : Type*}
    [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π : ι → 𝒳 → ℝ} (hπ : IsPosteriorClassProb P X Y π) :
    ∀ᵐ ω ∂P, ∑ k : ι, π k (X ω) = 1 := by
  classical
  have hmX : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hX_comap : Measurable[MeasurableSpace.comap X m𝒳] X :=
    measurable_iff_comap_le.mpr le_rfl
  let F : Ω → ℝ := fun ω ↦ ∑ k : ι, π k (X ω)
  have hF_int : Integrable F P :=
    integrable_finsetSum Finset.univ fun k _ ↦ integrable_comp_of_isPosteriorClassProb P hX hπ k
  have hF_meas : AEStronglyMeasurable[MeasurableSpace.comap X m𝒳] F P := by
    have hm : Measurable[MeasurableSpace.comap X m𝒳] F :=
      Finset.measurable_sum Finset.univ fun k _ ↦ (hπ.1 k).comp hX_comap
    exact hm.stronglyMeasurable.aestronglyMeasurable
  have h1_meas : AEStronglyMeasurable[MeasurableSpace.comap X m𝒳] (fun _ : Ω ↦ (1 : ℝ)) P :=
    stronglyMeasurable_const.aestronglyMeasurable
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hmX
    (fun s _ _ ↦ hF_int.integrableOn) (fun s _ _ ↦ (integrable_const (1 : ℝ)).integrableOn)
    (fun s hs _ ↦ ?_) hF_meas h1_meas
  rcases hs with ⟨A, hA, rfl⟩
  have hsum_int :
      ∫ ω in X ⁻¹' A, F ω ∂P = ∑ k : ι, ∫ ω in X ⁻¹' A, π k (X ω) ∂P :=
    integral_finsetSum Finset.univ fun k _ ↦
      (integrable_comp_of_isPosteriorClassProb P hX hπ k).integrableOn
  have hind_int : ∀ k : ι,
      P.real (X ⁻¹' A ∩ {ω | Y ω = k}) =
        ∫ ω in X ⁻¹' A, Set.indicator {ω | Y ω = k} (fun _ ↦ (1 : ℝ)) ω ∂P := fun k ↦ by
    have hYk : MeasurableSet {ω | Y ω = k} := hY (measurableSet_singleton k)
    rw [setIntegral_indicator hYk, setIntegral_const, smul_eq_mul, mul_one]
  have hind_sum :
      (fun ω : Ω ↦ ∑ k : ι, Set.indicator {ω' | Y ω' = k} (fun _ ↦ (1 : ℝ)) ω) =
        fun _ ↦ (1 : ℝ) := by
    ext ω
    rw [Finset.sum_eq_single (Y ω)]
    · simp
    · intro k _ hk
      simp [Set.indicator_of_notMem, Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ (Y ω)) hmem
  have hint_ind_sum :
      (∑ k : ι, ∫ ω in X ⁻¹' A, Set.indicator {ω | Y ω = k} (fun _ ↦ (1 : ℝ)) ω ∂P) =
        ∫ ω in X ⁻¹' A, (∑ k : ι, Set.indicator {ω | Y ω = k} (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_finsetSum Finset.univ fun k _ ↦
      ((integrable_const (1 : ℝ)).indicator (hY (measurableSet_singleton k))).integrableOn).symm
  rw [hsum_int]
  simp_rw [← hπ.2 _ A hA, hind_int]
  rw [hint_ind_sum, hind_sum]

/-- Forward implication from `IsPosteriorClassProb` to conditional expectation of class
indicators given `MeasurableSpace.comap X ‹MeasurableSpace 𝒳›`. -/
theorem condExp_indicator_eq_of_isPosteriorClassProb {Ω 𝒳 ι : Type*}
    [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π : ι → 𝒳 → ℝ} (hπ : IsPosteriorClassProb P X Y π) (k : ι) :
    P[Set.indicator {ω | Y ω = k} 1 | MeasurableSpace.comap X m𝒳] =ᵐ[P]
      fun ω ↦ π k (X ω) := by
  have hmX : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hX_comap : Measurable[MeasurableSpace.comap X m𝒳] X :=
    measurable_iff_comap_le.mpr le_rfl
  have hYk : MeasurableSet {ω | Y ω = k} := hY (measurableSet_singleton k)
  have hf_int : Integrable (Set.indicator {ω | Y ω = k} (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hYk
  have hg_int : Integrable (fun ω ↦ π k (X ω)) P :=
    integrable_comp_of_isPosteriorClassProb P hX hπ k
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmX hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    ((hπ.1 k).comp hX_comap).stronglyMeasurable.aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  rw [← hπ.2 k A hA, setIntegral_indicator hYk]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Exact equivalence between `IsPosteriorClassProb P X Y π` and the `condExp` representation
`P[Set.indicator {ω | Y ω = k} 1 | MeasurableSpace.comap X ‹MeasurableSpace 𝒳›] =ᵐ[P] π k ∘ X`. -/
theorem isPosteriorClassProb_iff_condExp {Ω 𝒳 ι : Type*}
    [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π : ι → 𝒳 → ℝ} (hπ_meas : ∀ k, Measurable (π k)) :
    IsPosteriorClassProb P X Y π ↔
      ∀ k, P[Set.indicator {ω | Y ω = k} 1 | MeasurableSpace.comap X m𝒳] =ᵐ[P]
        fun ω ↦ π k (X ω) := by
  refine ⟨fun hπ k ↦ condExp_indicator_eq_of_isPosteriorClassProb P hX hY hπ k, fun hce ↦ ?_⟩
  refine ⟨hπ_meas, fun k A hA ↦ ?_⟩
  have hmX : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hYk : MeasurableSet {ω | Y ω = k} := hY (measurableSet_singleton k)
  have hf_int : Integrable (Set.indicator {ω | Y ω = k} (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hYk
  have hs : MeasurableSet[MeasurableSpace.comap X m𝒳] (X ⁻¹' A) := ⟨A, hA, rfl⟩
  rw [← setIntegral_congr_ae (hmX _ hs) ((hce k).mono fun ω hω _ ↦ hω),
    setIntegral_condExp hmX hf_int hs, setIntegral_indicator hYk]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one]

end RiskAndPosterior

/-! ### Bayes plug-in classifiers, optimality, and excess risk bounds -/

section BayesOptimality

/-- `IsBayesPlugInClassifier π g` states that `g : 𝒳 → ι` is Borel measurable and achieves the
pointwise maximum of `k ↦ π k x` at every feature value `x : 𝒳`. -/
@[expose] def IsBayesPlugInClassifier {𝒳 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ι]
    (π : ι → 𝒳 → ℝ) (g : 𝒳 → ι) : Prop :=
  Measurable g ∧ ∀ x k, π k x ≤ π (g x) x

/-- Definitional characterization of `IsBayesPlugInClassifier`. -/
theorem isBayesPlugInClassifier_def {𝒳 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ι]
    (π : ι → 𝒳 → ℝ) (g : 𝒳 → ι) :
    IsBayesPlugInClassifier π g ↔ Measurable g ∧ ∀ x k, π k x ≤ π (g x) x :=
  Iff.rfl

/-- Unfolding equivalence for `IsBayesPlugInClassifier`. -/
theorem isBayesPlugInClassifier_iff {𝒳 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ι]
    (π : ι → 𝒳 → ℝ) (g : 𝒳 → ι) :
    IsBayesPlugInClassifier π g ↔ Measurable g ∧ ∀ x k, π k x ≤ π (g x) x :=
  Iff.rfl

private noncomputable def argmaxFin {𝒳 : Type*} :
    ∀ {m : ℕ}, (Fin (m + 1) → 𝒳 → ℝ) → 𝒳 → Fin (m + 1)
  | 0, _, _ => 0
  | m + 1, f, x =>
      let prev := argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc) x
      if f prev.castSucc x < f (Fin.last (m + 1)) x then Fin.last (m + 1) else prev.castSucc

private lemma measurable_argmaxFin {𝒳 : Type*} [MeasurableSpace 𝒳] :
    ∀ {m : ℕ} {f : Fin (m + 1) → 𝒳 → ℝ}, (∀ i, Measurable (f i)) →
      Measurable (argmaxFin f)
  | 0, _, _ => measurable_const
  | m + 1, f, hf => by
      have hprev : Measurable (argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc)) :=
        measurable_argmaxFin fun i ↦ hf i.castSucc
      have hcomp : Measurable
          (fun x ↦ f (argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc) x).castSucc x) := by
        have heq : (fun x ↦ f (argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc) x).castSucc x) =
            fun x ↦ ∑ i : Fin (m + 1),
              Set.indicator ((argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc)) ⁻¹' {i})
                (f i.castSucc) x := by
          ext x
          rw [Finset.sum_eq_single (argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc) x)]
          · simp
          · intro i _ hi
            simp [Set.indicator_of_notMem, Ne.symm hi]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          (hf i.castSucc).indicator (hprev (measurableSet_singleton i))
      have hlt : MeasurableSet {x |
          f (argmaxFin (fun i : Fin (m + 1) ↦ f i.castSucc) x).castSucc x <
            f (Fin.last (m + 1)) x} :=
        measurableSet_lt hcomp (hf (Fin.last (m + 1)))
      exact Measurable.ite hlt measurable_const
        ((measurable_of_countable (α := Fin (m + 1)) Fin.castSucc).comp hprev)

private lemma le_argmaxFin {𝒳 : Type*} :
    ∀ {m : ℕ} (f : Fin (m + 1) → 𝒳 → ℝ) (x : 𝒳) (j : Fin (m + 1)),
      f j x ≤ f (argmaxFin f x) x
  | 0, f, x, j => by
      rw [Fin.eq_zero j]
      exact le_rfl
  | m + 1, f, x, j => by
      dsimp only [argmaxFin]
      split_ifs with hlt
      · refine Fin.lastCases le_rfl (fun i ↦ ?_) j
        exact (le_argmaxFin (fun k : Fin (m + 1) ↦ f k.castSucc) x i).trans hlt.le
      · push Not at hlt
        refine Fin.lastCases hlt (fun i ↦ ?_) j
        exact le_argmaxFin (fun k : Fin (m + 1) ↦ f k.castSucc) x i

/-- Constructive existence of a Borel measurable Bayes plug-in classifier for any measurable
family `π : ι → 𝒳 → ℝ` over a finite nonempty label type `ι`. -/
theorem exists_isBayesPlugInClassifier {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Finite ι] [Nonempty ι] [MeasurableSpace ι]
    (π : ι → 𝒳 → ℝ) (hπ : ∀ k, Measurable (π k)) :
    ∃ g : 𝒳 → ι, IsBayesPlugInClassifier π g := by
  have _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
  let g : 𝒳 → ι := fun x ↦ e.symm (argmaxFin (fun i ↦ π (e.symm i)) x)
  refine ⟨g, ?_, ?_⟩
  · exact (measurable_of_countable (α := Fin (m + 1)) e.symm).comp
      (measurable_argmaxFin fun i ↦ hπ (e.symm i))
  · intro x k
    have hle := le_argmaxFin (fun i ↦ π (e.symm i)) x (e k)
    simpa only [g, Equiv.symm_apply_apply] using hle

/-- A measurable classifier maximizing `w k * Real.exp (s x k)` is a Bayes plug-in classifier for
the weighted softmax posterior `fun k x ↦ weightedSoftmax w (s x) k`. -/
theorem isBayesPlugInClassifier_softmax {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [MeasurableSpace ι] {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (s : 𝒳 → ι → ℝ) {g : 𝒳 → ι} (hg : Measurable g)
    (hmax : ∀ x k, w k * Real.exp (s x k) ≤ w (g x) * Real.exp (s x (g x))) :
    IsBayesPlugInClassifier (fun k x ↦ weightedSoftmax w (s x) k) g :=
  ⟨hg, fun x k ↦ (weightedSoftmax_le_iff hw₀ hw_pos (s x) k (g x)).mpr (hmax x k)⟩

/-- A measurable classifier maximizing raw logits `s x k` is a Bayes plug-in classifier for the
canonical uniform softmax posterior `fun k x ↦ (Finset.univ : Finset ι).softmax (s x) k`. -/
theorem isBayesPlugInClassifier_uniformSoftmax {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [MeasurableSpace ι] (s : 𝒳 → ι → ℝ) {g : 𝒳 → ι}
    (hg : Measurable g) (hmax : ∀ x k, s x k ≤ s x (g x)) :
    IsBayesPlugInClassifier (fun k x ↦ (Finset.univ : Finset ι).softmax (s x) k) g :=
  ⟨hg, fun x k ↦ (univ_softmax_le_iff (s x) k (g x)).mpr (hmax x k)⟩

private lemma integrable_eval_of_isPosteriorClassProb {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} {π : ι → 𝒳 → ℝ}
    (hπ : IsPosteriorClassProb P X Y π) {g : 𝒳 → ι} (hg : Measurable g) :
    Integrable (fun ω ↦ π (g (X ω)) (X ω)) P := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have heq : (fun ω ↦ π (g (X ω)) (X ω)) =
      fun ω ↦ ∑ k : ι, (X ⁻¹' (g ⁻¹' {k})).indicator (fun ω' ↦ π k (X ω')) ω := by
    ext ω
    rw [Finset.sum_eq_single (g (X ω))]
    · simp
    · intro k _ hk
      simp [Set.indicator_of_notMem, Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_comp_of_isPosteriorClassProb P hX hπ k).indicator
      (hX (hg (measurableSet_singleton k)))

private lemma integrable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
      have heq : (fun ω ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i ω)) =
          fun ω ↦ f a ω ⊔ t.sup' ht (fun i ↦ f i ω) := by
        ext ω; exact Finset.sup'_cons ht (f := fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_cons_self a t)).sup
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Exact risk identity: under `IsPosteriorClassProb P X Y π`, the 0-1 classification risk of any
measurable classifier `g` equals `1 - ∫ ω, π (g (X ω)) (X ω) ∂P` (where `∑ k, π k (X ω) = 1`
`P`-almost surely by `ae_sum_posterior_eq_one`). -/
theorem multiclassRisk_eq_one_sub_integral {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π : ι → 𝒳 → ℝ} (hπ : IsPosteriorClassProb P X Y π)
    {g : 𝒳 → ι} (hg : Measurable g) :
    multiclassRisk P X Y g = 1 - ∫ ω, π (g (X ω)) (X ω) ∂P := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let E : ι → Set Ω := fun k ↦ X ⁻¹' (g ⁻¹' {k}) ∩ {ω | Y ω = k}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (hX (hg (measurableSet_singleton k))).inter (hY (measurableSet_singleton k))
  have hunion : {ω | g (X ω) = Y ω} = ⋃ k ∈ (Finset.univ : Finset ι), E k := by
    ext ω
    simp [E, eq_comm]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) E := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcorrect_meas : MeasurableSet {ω | g (X ω) = Y ω} := by
    rw [hunion]
    exact Finset.measurableSet_biUnion Finset.univ fun k _ ↦ hE_meas k
  have hcompl : {ω | g (X ω) ≠ Y ω} = {ω | g (X ω) = Y ω}ᶜ := by
    ext ω; simp
  have heval_eq : (fun ω ↦ π (g (X ω)) (X ω)) =
      fun ω ↦ ∑ k : ι, (X ⁻¹' (g ⁻¹' {k})).indicator (fun ω' ↦ π k (X ω')) ω := by
    ext ω
    rw [Finset.sum_eq_single (g (X ω))]
    · simp
    · intro k _ hk
      simp [Set.indicator_of_notMem, Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hint_eq : ∫ ω, π (g (X ω)) (X ω) ∂P = P.real {ω | g (X ω) = Y ω} := by
    rw [heval_eq, integral_finsetSum Finset.univ fun k _ ↦
      (integrable_comp_of_isPosteriorClassProb P hX hπ k).indicator
        (hX (hg (measurableSet_singleton k)))]
    simp_rw [integral_indicator (hX (hg (measurableSet_singleton _))),
      ← hπ.2 _ _ (hg (measurableSet_singleton _))]
    rw [hunion, measureReal_biUnion_finset hdisj fun k _ ↦ hE_meas k]
  rw [multiclassRisk_def, hcompl, measureReal_compl hcorrect_meas, probReal_univ, hint_eq]

/-- Exact pairwise excess risk decomposition: for any two measurable classifiers `g` and `g*`,
the excess risk `multiclassRisk P X Y g - multiclassRisk P X Y g*` equals the sum over ordered
distinct class pairs `(i, k)` of the expected posterior advantage `π i (X ω) - π k (X ω)` on the
disagreement region `{g(X) = k ∧ g*(X) = i}`. -/
theorem multiclassRisk_sub_eq_integral_sum {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π : ι → 𝒳 → ℝ} (hπ : IsPosteriorClassProb P X Y π)
    {g g_star : 𝒳 → ι} (hg : Measurable g) (hg_star : Measurable g_star) :
    multiclassRisk P X Y g - multiclassRisk P X Y g_star =
      ∑ i : ι, ∑ k ∈ Finset.univ.erase i,
        ∫ ω, (π i (X ω) - π k (X ω)) *
          (if g (X ω) = k ∧ g_star (X ω) = i then (1 : ℝ) else 0) ∂P := by
  have _ : Finite ι := Finite.of_fintype ι
  rw [multiclassRisk_eq_one_sub_integral P hX hY hπ hg,
    multiclassRisk_eq_one_sub_integral P hX hY hπ hg_star]
  have hsub_int : ∫ ω, π (g_star (X ω)) (X ω) ∂P - ∫ ω, π (g (X ω)) (X ω) ∂P =
      ∫ ω, (π (g_star (X ω)) (X ω) - π (g (X ω)) (X ω)) ∂P :=
    (integral_sub (integrable_eval_of_isPosteriorClassProb P hX hπ hg_star)
      (integrable_eval_of_isPosteriorClassProb P hX hπ hg)).symm
  have hterm_int : ∀ (i k : ι),
      Integrable (fun ω ↦ (π i (X ω) - π k (X ω)) *
        (if g (X ω) = k ∧ g_star (X ω) = i then (1 : ℝ) else 0)) P := fun i k ↦ by
    let S : Set Ω := X ⁻¹' (g ⁻¹' {k}) ∩ X ⁻¹' (g_star ⁻¹' {i})
    have hS : MeasurableSet S :=
      (hX (hg (measurableSet_singleton k))).inter (hX (hg_star (measurableSet_singleton i)))
    have hind : (fun ω ↦ (π i (X ω) - π k (X ω)) *
        (if g (X ω) = k ∧ g_star (X ω) = i then (1 : ℝ) else 0)) =
        S.indicator (fun ω ↦ π i (X ω) - π k (X ω)) := by
      ext ω
      split_ifs with hω
      · have hmem : ω ∈ S := hω
        rw [mul_one, Set.indicator_of_mem hmem]
      · have hnot : ω ∉ S := hω
        rw [mul_zero, Set.indicator_of_notMem hnot]
    rw [hind]
    exact ((integrable_comp_of_isPosteriorClassProb P hX hπ i).sub
      (integrable_comp_of_isPosteriorClassProb P hX hπ k)).indicator hS
  have hpt : ∀ ω : Ω,
      π (g_star (X ω)) (X ω) - π (g (X ω)) (X ω) =
        ∑ i : ι, ∑ k ∈ Finset.univ.erase i,
          (π i (X ω) - π k (X ω)) *
            (if g (X ω) = k ∧ g_star (X ω) = i then (1 : ℝ) else 0) := fun ω ↦ by
    rw [Finset.sum_eq_single (g_star (X ω))]
    · by_cases hsame : g (X ω) = g_star (X ω)
      · rw [hsame, sub_self]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have hne : k ≠ g_star (X ω) := (Finset.mem_erase.mp hk).1
        split_ifs with h1
        · exact absurd h1.1.symm hne
        · exact mul_zero _
      · have hmem : g (X ω) ∈ Finset.univ.erase (g_star (X ω)) :=
          Finset.mem_erase.mpr ⟨hsame, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (g (X ω))]
        · simp
        · intro k _ hk
          split_ifs with h1
          · exact absurd h1.1 hk.symm
          · exact mul_zero _
        · intro hnot
          exact absurd hmem hnot
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h1
      · exact absurd h1.2 hi.symm
      · exact mul_zero _
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hlin : (1 - ∫ ω, π (g (X ω)) (X ω) ∂P) - (1 - ∫ ω, π (g_star (X ω)) (X ω) ∂P) =
      ∫ ω, π (g_star (X ω)) (X ω) ∂P - ∫ ω, π (g (X ω)) (X ω) ∂P := by ring
  rw [hlin, hsub_int]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum (Finset.univ.erase i) fun k _ ↦ hterm_int i k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_finsetSum (Finset.univ.erase i) fun k _ ↦ hterm_int i k

/-- Bayes optimality: any Bayes plug-in classifier `g*` for a true posterior `π` minimizes
`multiclassRisk P X Y` over all Borel measurable classifiers `g`. -/
theorem multiclassRisk_le_of_isBayesPlugInClassifier {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π : ι → 𝒳 → ℝ} (hπ : IsPosteriorClassProb P X Y π)
    {g_star g : 𝒳 → ι} (hg_star : IsBayesPlugInClassifier π g_star) (hg : Measurable g) :
    multiclassRisk P X Y g_star ≤ multiclassRisk P X Y g := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [multiclassRisk_eq_one_sub_integral P hX hY hπ hg_star.1,
    multiclassRisk_eq_one_sub_integral P hX hY hπ hg]
  have hint_le : ∫ ω, π (g (X ω)) (X ω) ∂P ≤ ∫ ω, π (g_star (X ω)) (X ω) ∂P :=
    integral_mono (integrable_eval_of_isPosteriorClassProb P hX hπ hg)
      (integrable_eval_of_isPosteriorClassProb P hX hπ hg_star.1)
      fun ω ↦ hg_star.2 (X ω) (g (X ω))
  linarith

/-- $\ell^\infty$ plug-in excess risk bound: if `g*` is Bayes optimal for `π*` and `g_hat` is a
Bayes plug-in classifier for an integrable score family `π_hat`, then `multiclassRisk P X Y g_hat
- multiclassRisk P X Y g* ≤ 2 * ∫ ω, sup'_k |π* k (X ω) - π_hat k (X ω)| ∂P`. -/
theorem multiclassRisk_sub_le_two_mul_integral_sup {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π_star π_hat : ι → 𝒳 → ℝ} (hπ_star : IsPosteriorClassProb P X Y π_star)
    (hπ_hat_int : ∀ k, Integrable (fun ω ↦ π_hat k (X ω)) P)
    {g_star g_hat : 𝒳 → ι} (hg_star : IsBayesPlugInClassifier π_star g_star)
    (hg_hat : IsBayesPlugInClassifier π_hat g_hat) :
    multiclassRisk P X Y g_hat - multiclassRisk P X Y g_star ≤
      2 * ∫ ω,
        (Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) ∂P := by
  have _ : Finite ι := Finite.of_fintype ι
  rw [multiclassRisk_eq_one_sub_integral P hX hY hπ_star hg_hat.1,
    multiclassRisk_eq_one_sub_integral P hX hY hπ_star hg_star.1]
  have hsub_eq :
      (1 - ∫ ω, π_star (g_hat (X ω)) (X ω) ∂P) - (1 - ∫ ω, π_star (g_star (X ω)) (X ω) ∂P) =
        ∫ ω, π_star (g_star (X ω)) (X ω) ∂P - ∫ ω, π_star (g_hat (X ω)) (X ω) ∂P := by ring
  have hlin :
      (1 - ∫ ω, π_star (g_hat (X ω)) (X ω) ∂P) - (1 - ∫ ω, π_star (g_star (X ω)) (X ω) ∂P) =
        ∫ ω, (π_star (g_star (X ω)) (X ω) - π_star (g_hat (X ω)) (X ω)) ∂P := by
    rw [hsub_eq, ← integral_sub (integrable_eval_of_isPosteriorClassProb P hX hπ_star hg_star.1)
      (integrable_eval_of_isPosteriorClassProb P hX hπ_star hg_hat.1)]
  have hsup_int : Integrable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) P :=
    integrable_finset_sup' Finset.univ Finset.univ_nonempty fun k _ ↦
      ((integrable_comp_of_isPosteriorClassProb P hX hπ_star k).sub (hπ_hat_int k)).abs
  have hpt : ∀ ω : Ω,
      π_star (g_star (X ω)) (X ω) - π_star (g_hat (X ω)) (X ω) ≤
        2 * (Finset.univ.sup' Finset.univ_nonempty
          fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) := fun ω ↦ by
    have hhat : π_hat (g_star (X ω)) (X ω) ≤ π_hat (g_hat (X ω)) (X ω) :=
      hg_hat.2 (X ω) (g_star (X ω))
    have h1 : π_star (g_star (X ω)) (X ω) - π_hat (g_star (X ω)) (X ω) ≤
        Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)| :=
      (le_abs_self _).trans
        (Finset.le_sup' (fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) (Finset.mem_univ _))
    have h2 : π_hat (g_hat (X ω)) (X ω) - π_star (g_hat (X ω)) (X ω) ≤
        Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)| := by
      calc π_hat (g_hat (X ω)) (X ω) - π_star (g_hat (X ω)) (X ω)
          ≤ |π_hat (g_hat (X ω)) (X ω) - π_star (g_hat (X ω)) (X ω)| := le_abs_self _
        _ = |π_star (g_hat (X ω)) (X ω) - π_hat (g_hat (X ω)) (X ω)| := abs_sub_comm _ _
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)| :=
            Finset.le_sup' (fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) (Finset.mem_univ _)
    linarith
  rw [hlin, ← integral_const_mul]
  exact integral_mono
    ((integrable_eval_of_isPosteriorClassProb P hX hπ_star hg_star.1).sub
      (integrable_eval_of_isPosteriorClassProb P hX hπ_star hg_hat.1))
    (hsup_int.const_mul 2) hpt

/-- $\ell^1$ plug-in excess risk bound: under the same hypotheses as
`multiclassRisk_sub_le_two_mul_integral_sup`, the excess risk is bounded by
`2 * ∑ k : ι, ∫ ω, |π_star k (X ω) - π_hat k (X ω)| ∂P`. -/
theorem multiclassRisk_sub_le_two_mul_sum_integral {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ι} (hY : Measurable Y)
    {π_star π_hat : ι → 𝒳 → ℝ} (hπ_star : IsPosteriorClassProb P X Y π_star)
    (hπ_hat_int : ∀ k, Integrable (fun ω ↦ π_hat k (X ω)) P)
    {g_star g_hat : 𝒳 → ι} (hg_star : IsBayesPlugInClassifier π_star g_star)
    (hg_hat : IsBayesPlugInClassifier π_hat g_hat) :
    multiclassRisk P X Y g_hat - multiclassRisk P X Y g_star ≤
      2 * ∑ k : ι, ∫ ω, |π_star k (X ω) - π_hat k (X ω)| ∂P := by
  refine (multiclassRisk_sub_le_two_mul_integral_sup
    P hX hY hπ_star hπ_hat_int hg_star hg_hat).trans ?_
  have habs_int : ∀ k : ι, Integrable (fun ω ↦ |π_star k (X ω) - π_hat k (X ω)|) P := fun k ↦
    ((integrable_comp_of_isPosteriorClassProb P hX hπ_star k).sub (hπ_hat_int k)).abs
  have hsup_int : Integrable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) P :=
    integrable_finset_sup' Finset.univ Finset.univ_nonempty fun k _ ↦ habs_int k
  have hpt : ∀ ω : Ω,
      (Finset.univ.sup' Finset.univ_nonempty fun k ↦ |π_star k (X ω) - π_hat k (X ω)|) ≤
        ∑ k : ι, |π_star k (X ω) - π_hat k (X ω)| := fun ω ↦
    Finset.sup'_le _ _ fun k _ ↦
      Finset.single_le_sum (f := fun j ↦ |π_star j (X ω) - π_hat j (X ω)|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
  rw [← integral_finsetSum Finset.univ fun k _ ↦ habs_int k]
  exact mul_le_mul_of_nonneg_left
    (integral_mono hsup_int (integrable_finsetSum Finset.univ fun k _ ↦ habs_int k) hpt)
    (by norm_num)

end BayesOptimality

end ProbabilityTheory
