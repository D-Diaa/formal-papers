module

public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Map

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

/-!
# Conditional Null Sign-Flip Invariance for Knockoff Statistics

Foundational probability and measurability theory for the Barber--Candes (2015) conditional null
sign-flip property (`Statistics.HasCondNullSignFlips`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Coordinate sign-flip operator and conditioning observable**: `Statistics.flipSigns`,
   `Statistics.knockoffCondObservable`, and `Statistics.knockoffCondMeasurableSpace` generating
   `\mathcal{G} = \sigma(|W|, W_{H₀ᶜ})`.
2. **Active and positive null coordinate sets**: `Statistics.nonzeroNulls` and
   `Statistics.posNulls`, together with sign-flip equivariance identities.
3. **Conditional null sign-flip invariance**: `Statistics.HasCondNullSignFlips` and its exact
   equivalence `Statistics.hasCondNullSignFlips_iff_map_flipSigns` with invariance of the joint
   law of `W` under flipping signs on arbitrary subsets `T ⊆ H₀`, plus the marginal half-coin
   lemma `Statistics.HasCondNullSignFlips.measure_pos_eq_half`.

## Main declarations

- `Statistics.flipSigns`, `Statistics.knockoffCondObservable`,
  `Statistics.knockoffCondMeasurableSpace`.
- `Statistics.nonzeroNulls`, `Statistics.posNulls`.
- `Statistics.HasCondNullSignFlips`, `Statistics.hasCondNullSignFlips_iff_map_flipSigns`,
  `Statistics.HasCondNullSignFlips.map_flipSigns`,
  `Statistics.HasCondNullSignFlips.measure_pos_eq_half`.
-/

public section

open MeasureTheory Set
open scoped Finset ENNReal

namespace Statistics

section SignFlips

variable {ι 𝒳 : Type*}

/-- Flip the signs of the coordinates of `w : ι → ℝ` belonging to `S : Finset ι`. -/
noncomputable def flipSigns (S : Finset ι) (w : ι → ℝ) : ι → ℝ :=
  fun i ↦ @ite ℝ (i ∈ S) (Classical.propDecidable _) (-w i) (w i)

/-- Definitional equality for `Statistics.flipSigns`. -/
theorem flipSigns_def (S : Finset ι) (w : ι → ℝ) :
    flipSigns S w = fun i ↦ @ite ℝ (i ∈ S) (Classical.propDecidable _) (-w i) (w i) := by rfl

@[simp, grind =]
theorem flipSigns_apply (S : Finset ι) (w : ι → ℝ) (i : ι) [Decidable (i ∈ S)] :
    flipSigns S w i = if i ∈ S then -w i else w i := by
  rw [flipSigns_def]; congr!

@[simp]
theorem flipSigns_empty (w : ι → ℝ) : flipSigns ∅ w = w := by
  classical
  ext i; simp

/-- Applying `Statistics.flipSigns S` twice restores the original vector. -/
theorem flipSigns_flipSigns (S : Finset ι) (w : ι → ℝ) :
    flipSigns S (flipSigns S w) = w := by
  classical
  ext i; by_cases hi : i ∈ S <;> simp [hi]

@[simp]
theorem abs_flipSigns (S : Finset ι) (w : ι → ℝ) (i : ι) : |flipSigns S w i| = |w i| := by
  classical
  by_cases hi : i ∈ S <;> simp [hi]

/-- `Statistics.flipSigns S` is measurable on `ι → ℝ`. -/
theorem measurable_flipSigns (S : Finset ι) : Measurable (flipSigns S) := by
  classical
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [show (fun w : ι → ℝ ↦ flipSigns S w i) = fun w ↦ -w i from
      funext fun w ↦ by simp [flipSigns_apply, hi]]; exact (measurable_pi_apply i).neg
  · rw [show (fun w : ι → ℝ ↦ flipSigns S w i) = fun w ↦ w i from
      funext fun w ↦ by simp [flipSigns_apply, hi]]; exact measurable_pi_apply i

/-- The observable `(|W|, W_{H₀ᶜ})` upon which the Knockoff+ sign-flip assumption conditions. -/
def knockoffCondObservable (H₀ : Finset ι) (w : ι → ℝ) : (ι → ℝ) × ({i : ι // i ∉ H₀} → ℝ) :=
  (fun i ↦ |w i|, fun i ↦ w i.1)

/-- Definitional equality for `Statistics.knockoffCondObservable`. -/
theorem knockoffCondObservable_def (H₀ : Finset ι) (w : ι → ℝ) :
    knockoffCondObservable H₀ w = (fun i ↦ |w i|, fun i ↦ w i.1) := by rfl

/-- `Statistics.knockoffCondObservable H₀` is measurable on `ι → ℝ`. -/
theorem measurable_knockoffCondObservable (H₀ : Finset ι) :
    Measurable (knockoffCondObservable H₀) := by
  rw [show knockoffCondObservable H₀ = fun w ↦ (fun i ↦ |w i|, fun i ↦ w i.1) from
    funext (knockoffCondObservable_def H₀)]
  exact (Measurable.of_eval fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i : {i : ι // i ∉ H₀} ↦ measurable_pi_apply i.1)

/-- Flipping signs on `S ⊆ H₀` preserves `Statistics.knockoffCondObservable H₀`. -/
theorem knockoffCondObservable_flipSigns {H₀ S : Finset ι} (hS : S ⊆ H₀) (w : ι → ℝ) :
    knockoffCondObservable H₀ (flipSigns S w) = knockoffCondObservable H₀ w := by
  classical
  rw [knockoffCondObservable_def, knockoffCondObservable_def]; ext i
  · exact abs_flipSigns S w i
  · dsimp only; rw [flipSigns_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h fun h' ↦ i.2 (hS h')

/-- The conditioning `σ`-algebra `\mathcal{G} = \sigma(|W|, W_{H₀ᶜ})`. -/
@[instance_reducible]
noncomputable def knockoffCondMeasurableSpace (H₀ : Finset ι) (W : 𝒳 → ι → ℝ) :
    MeasurableSpace 𝒳 :=
  MeasurableSpace.comap (fun x ↦ knockoffCondObservable H₀ (W x)) inferInstance

/-- Definitional equality for `Statistics.knockoffCondMeasurableSpace`. -/
theorem knockoffCondMeasurableSpace_def (H₀ : Finset ι) (W : 𝒳 → ι → ℝ) :
    knockoffCondMeasurableSpace H₀ W =
      MeasurableSpace.comap (fun x ↦ knockoffCondObservable H₀ (W x)) inferInstance := by rfl

/-- The finite set of nonzero null coordinates `{i ∈ H₀ | 0 < |w i|}`. -/
noncomputable def nonzeroNulls (H₀ : Finset ι) (w : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ 0 < |w i|) (Classical.decPred _) H₀

/-- Definitional equality for `Statistics.nonzeroNulls`. -/
theorem nonzeroNulls_def (H₀ : Finset ι) (w : ι → ℝ) :
    nonzeroNulls H₀ w = @Finset.filter ι (fun i ↦ 0 < |w i|) (Classical.decPred _) H₀ := by rfl

@[simp, grind =]
theorem mem_nonzeroNulls_iff (H₀ : Finset ι) (w : ι → ℝ) (i : ι) :
    i ∈ nonzeroNulls H₀ w ↔ i ∈ H₀ ∧ 0 < |w i| := by
  rw [nonzeroNulls_def]; exact @Finset.mem_filter ι _ (Classical.decPred _) H₀ i

/-- `Statistics.nonzeroNulls H₀ w` is a subset of `H₀`. -/
theorem nonzeroNulls_subset (H₀ : Finset ι) (w : ι → ℝ) : nonzeroNulls H₀ w ⊆ H₀ :=
  fun _ hi ↦ ((mem_nonzeroNulls_iff H₀ w _).mp hi).1

@[simp]
theorem nonzeroNulls_flipSigns (H₀ S : Finset ι) (w : ι → ℝ) :
    nonzeroNulls H₀ (flipSigns S w) = nonzeroNulls H₀ w := by
  ext i; simp

/-- The finite set of strictly positive null coordinates `{i ∈ H₀ | 0 < w i}`. -/
noncomputable def posNulls (H₀ : Finset ι) (w : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ 0 < w i) (Classical.decPred _) H₀

/-- Definitional equality for `Statistics.posNulls`. -/
theorem posNulls_def (H₀ : Finset ι) (w : ι → ℝ) :
    posNulls H₀ w = @Finset.filter ι (fun i ↦ 0 < w i) (Classical.decPred _) H₀ := by rfl

@[simp, grind =]
theorem mem_posNulls_iff (H₀ : Finset ι) (w : ι → ℝ) (i : ι) :
    i ∈ posNulls H₀ w ↔ i ∈ H₀ ∧ 0 < w i := by
  rw [posNulls_def]; exact @Finset.mem_filter ι _ (Classical.decPred _) H₀ i

/-- Every positive null coordinate belongs to `Statistics.nonzeroNulls H₀ w`. -/
theorem posNulls_subset_nonzeroNulls (H₀ : Finset ι) (w : ι → ℝ) :
    posNulls H₀ w ⊆ nonzeroNulls H₀ w := fun i hi ↦
  let h := (mem_posNulls_iff H₀ w i).mp hi
  (mem_nonzeroNulls_iff H₀ w i).mpr ⟨h.1, abs_pos.mpr h.2.ne'⟩

/-- Conditional null sign-flip property (Barber and Candes 2015, Assumption 1): conditional on
`\mathcal{G} = \sigma(|W|, W_{H₀ᶜ})`, the signs of `{i ∈ H₀ | 0 < |W_i|}` are
i.i.d. Rademacher. -/
def HasCondNullSignFlips [MeasurableSpace 𝒳] (H₀ : Finset ι) (W : 𝒳 → ι → ℝ)
    (μ : Measure 𝒳) : Prop :=
  ∀ (B : Set 𝒳), MeasurableSet[knockoffCondMeasurableSpace H₀ W] B →
    ∀ (A : Finset ι), A ⊆ H₀ → ∀ (S : Finset ι), S ⊆ A →
      μ (B ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) =
        (2⁻¹ : ℝ≥0∞) ^ (#A) * μ (B ∩ {x | nonzeroNulls H₀ (W x) = A})

/-- Definitional equality for `Statistics.HasCondNullSignFlips`. -/
theorem hasCondNullSignFlips_def [MeasurableSpace 𝒳] (H₀ : Finset ι) (W : 𝒳 → ι → ℝ)
    (μ : Measure 𝒳) : HasCondNullSignFlips H₀ W μ =
      ∀ (B : Set 𝒳), MeasurableSet[knockoffCondMeasurableSpace H₀ W] B →
        ∀ (A : Finset ι), A ⊆ H₀ → ∀ (S : Finset ι), S ⊆ A →
          μ (B ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) =
            (2⁻¹ : ℝ≥0∞) ^ (#A) * μ (B ∩ {x | nonzeroNulls H₀ (W x) = A}) := by rfl

@[simp, grind =]
theorem hasCondNullSignFlips_iff [MeasurableSpace 𝒳] (H₀ : Finset ι)
    (W : 𝒳 → ι → ℝ) (μ : Measure 𝒳) : HasCondNullSignFlips H₀ W μ ↔
      ∀ (B : Set 𝒳), MeasurableSet[knockoffCondMeasurableSpace H₀ W] B →
        ∀ (A : Finset ι), A ⊆ H₀ → ∀ (S : Finset ι), S ⊆ A →
          μ (B ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) =
            (2⁻¹ : ℝ≥0∞) ^ (#A) * μ (B ∩ {x | nonzeroNulls H₀ (W x) = A}) := by
  rw [hasCondNullSignFlips_def]

private noncomputable def reconstructVec (H₀ S : Finset ι)
    (obs : (ι → ℝ) × ({i : ι // i ∉ H₀} → ℝ)) (i : ι) : ℝ :=
  @dite ℝ (i ∈ H₀) (Classical.propDecidable _)
    (fun _ ↦ @ite ℝ (i ∈ S) (Classical.propDecidable _) (obs.1 i) (-(obs.1 i)))
    (fun h ↦ obs.2 ⟨i, h⟩)

private theorem measurable_reconstructVec (H₀ S : Finset ι) :
    Measurable (reconstructVec H₀ S) := by
  classical
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ H₀
  · by_cases hiS : i ∈ S
    · rw [show (fun c ↦ reconstructVec H₀ S c i) = fun c ↦ c.1 i from
        funext fun c ↦ by simp [reconstructVec, hi, hiS]]
      exact (measurable_pi_apply i).comp measurable_fst
    · rw [show (fun c ↦ reconstructVec H₀ S c i) = fun c ↦ -(c.1 i) from
        funext fun c ↦ by simp [reconstructVec, hi, hiS]]
      exact ((measurable_pi_apply i).comp measurable_fst).neg
  · rw [show (fun c ↦ reconstructVec H₀ S c i) = fun c ↦ c.2 ⟨i, hi⟩ from
      funext fun c ↦ by simp [reconstructVec, hi]]
    exact (measurable_pi_apply (⟨i, hi⟩ : {j : ι // j ∉ H₀})).comp measurable_snd

private theorem posNulls_flipSigns_eq_symmDiff [DecidableEq ι] {H₀ A S T : Finset ι}
    (hAH₀ : A ⊆ H₀) (hSA : S ⊆ A) (_ : T ⊆ H₀) {w : ι → ℝ} (hwA : nonzeroNulls H₀ w = A)
    (hwS : posNulls H₀ w = S) : posNulls H₀ (flipSigns T w) = symmDiff S (T ∩ A) := by
  ext i; simp only [mem_posNulls_iff, Finset.mem_symmDiff, Finset.mem_inter, flipSigns_apply]
  by_cases hiA : i ∈ A
  · have hne : w i ≠ 0 := abs_pos.mp ((mem_nonzeroNulls_iff H₀ w i).mp (hwA ▸ hiA)).2
    have hpos : 0 < w i ↔ i ∈ S := by
      have := mem_posNulls_iff H₀ w i; rw [hwS] at this; simpa [hAH₀ hiA] using this.symm
    by_cases hiT : i ∈ T
    · have hw : w i < 0 ↔ i ∉ S := by
        rw [← hpos]; exact ⟨fun h hp ↦ h.not_gt hp, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne⟩
      simp [hAH₀ hiA, hiA, hiT, hw]
    · simp [hAH₀ hiA, hiT, hpos]
  · have hiS : i ∉ S := fun h ↦ hiA (hSA h)
    by_cases hiH₀ : i ∈ H₀
    · have hw0 : w i = 0 := by
        by_contra hne; exact hiA (hwA ▸ (mem_nonzeroNulls_iff H₀ w i).mpr ⟨hiH₀, abs_pos.mpr hne⟩)
      simp [hiA, hiS, hw0]
    · simp [hiH₀, hiS, hiA]

private theorem reconstructVec_condObservable_eq {H₀ S : Finset ι} {w : ι → ℝ}
    (hwS : posNulls H₀ w = S) : reconstructVec H₀ S (knockoffCondObservable H₀ w) = w := by
  classical
  ext i; dsimp only [reconstructVec, knockoffCondObservable]; split_ifs with hiH₀ hiS
  · exact abs_of_pos ((mem_posNulls_iff H₀ w i).mp (hwS ▸ hiS)).2
  · by_cases hw0 : w i = 0
    · simp [hw0]
    · have hnp : ¬ 0 < w i := fun hpos ↦ hiS (hwS ▸ (mem_posNulls_iff H₀ w i).mpr ⟨hiH₀, hpos⟩)
      rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hnp) hw0), neg_neg]
  · rfl

private theorem measurableSet_filter_eq_ko [MeasurableSpace 𝒳] {P : ι → 𝒳 → Prop}
    (hP : ∀ i, MeasurableSet {x | P i x}) (H₀ A : Finset ι) :
    MeasurableSet {x | @Finset.filter ι (fun i ↦ P i x) (Classical.decPred _) H₀ = A} := by
  classical
  by_cases hA : A ⊆ H₀
  · have h_eq : {x | @Finset.filter ι (fun i ↦ P i x) (Classical.decPred _) H₀ = A} =
        (⋂ i ∈ A, {x | P i x}) ∩ (⋂ i ∈ H₀ \ A, {x | ¬ P i x}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun hx ↦ ⟨fun i hi ↦ ((hx i).mpr hi).2, fun i ⟨hH, hn⟩ hP ↦ hn ((hx i).mp ⟨hH, hP⟩)⟩,
        fun ⟨hp, hn⟩ i ↦ ⟨fun ⟨hH, hP⟩ ↦ by_contra fun hnA ↦ hn i ⟨hH, hnA⟩ hP,
          fun hi ↦ ⟨hA hi, hp i hi⟩⟩⟩
    rw [h_eq]; exact (Finset.measurableSet_biInter A fun i _ ↦ hP i).inter
      (Finset.measurableSet_biInter (H₀ \ A) fun i _ ↦ (hP i).compl)
  · rw [show {x | @Finset.filter ι (fun i ↦ P i x) (Classical.decPred _) H₀ = A} = ∅ from by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ hA (hx ▸ Finset.filter_subset _ _)]
    exact MeasurableSet.empty

private theorem measurableSet_nonzeroNulls [MeasurableSpace 𝒳] (H₀ A : Finset ι)
    {W : 𝒳 → ι → ℝ} (hW : Measurable W) : MeasurableSet {x | nonzeroNulls H₀ (W x) = A} := by
  simp_rw [nonzeroNulls_def]; exact measurableSet_filter_eq_ko (fun i ↦ measurableSet_lt
    measurable_const (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hW))) H₀ A

private theorem measurableSet_posNulls [MeasurableSpace 𝒳] (H₀ S : Finset ι)
    {W : 𝒳 → ι → ℝ} (hW : Measurable W) : MeasurableSet {x | posNulls H₀ (W x) = S} := by
  simp_rw [posNulls_def]; exact measurableSet_filter_eq_ko
    (fun i ↦ measurableSet_lt measurable_const ((measurable_pi_apply i).comp hW)) H₀ S

private theorem measure_inter_nonzero_eq_sum_pos [MeasurableSpace 𝒳] (H₀ A : Finset ι)
    {W : 𝒳 → ι → ℝ} (hW : Measurable W) (μ : Measure 𝒳) {E : Set 𝒳} (hE : MeasurableSet E) :
    μ (E ∩ {x | nonzeroNulls H₀ (W x) = A}) = ∑ S ∈ A.powerset,
      μ (E ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) := by
  have hunion : E ∩ {x | nonzeroNulls H₀ (W x) = A} =
      ⋃ S ∈ A.powerset, E ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powerset]
    exact ⟨fun ⟨hxE, hxA⟩ ↦ ⟨posNulls H₀ (W x), hxA ▸ posNulls_subset_nonzeroNulls H₀ (W x),
      hxE, hxA, rfl⟩, fun ⟨_, _, hxE, hxA, _⟩ ↦ ⟨hxE, hxA⟩⟩
  rw [hunion]; exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr
    fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ hne (h1.symm.trans h2)) fun S _ ↦
      hE.inter ((measurableSet_nonzeroNulls H₀ A hW).inter (measurableSet_posNulls H₀ S hW))

private theorem measure_eq_sum_nonzero_pos [MeasurableSpace 𝒳] (H₀ : Finset ι)
    {W : 𝒳 → ι → ℝ} (hW : Measurable W) (μ : Measure 𝒳) {E : Set 𝒳} (hE : MeasurableSet E) :
    μ E = ∑ A ∈ H₀.powerset, ∑ S ∈ A.powerset,
      μ (E ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) := by
  have hunionA : E = ⋃ A ∈ H₀.powerset, E ∩ {x | nonzeroNulls H₀ (W x) = A} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset]
    exact ⟨fun hx ↦ ⟨nonzeroNulls H₀ (W x), nonzeroNulls_subset H₀ (W x), hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hunionA]
  rw [measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun A _ ↦ measure_inter_nonzero_eq_sum_pos H₀ A hW μ hE
  · intro _ _ _ _ hne; exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  · exact fun A _ ↦ hE.inter (measurableSet_nonzeroNulls H₀ A hW)

/-- Exact equivalence between `HasCondNullSignFlips H₀ W μ` and invariance of the law of `W`
under flipping signs on any subset `T ⊆ H₀`. -/
theorem hasCondNullSignFlips_iff_map_flipSigns [MeasurableSpace 𝒳] (H₀ : Finset ι)
    {W : 𝒳 → ι → ℝ} (hW : Measurable W) (μ : Measure 𝒳) :
    HasCondNullSignFlips H₀ W μ ↔
      ∀ T : Finset ι, T ⊆ H₀ → Measure.map (fun x ↦ flipSigns T (W x)) μ = Measure.map W μ := by
  classical
  constructor
  · intro hFlips T hTH₀; refine Measure.ext fun D hD ↦ ?_
    have hWT : Measurable fun x ↦ flipSigns T (W x) := (measurable_flipSigns T).comp hW
    rw [Measure.map_apply hWT hD, Measure.map_apply hW hD,
      measure_eq_sum_nonzero_pos H₀ hW μ (hD.preimage hWT),
      measure_eq_sum_nonzero_pos H₀ hW μ (hD.preimage hW)]
    refine Finset.sum_congr rfl fun A hA ↦ ?_; rw [Finset.mem_powerset] at hA
    have hsub {X : Finset ι} (hX : X ⊆ A) : symmDiff X (T ∩ A) ⊆ A :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset hX Finset.inter_subset_right)
    refine Finset.sum_bij (fun S _ ↦ symmDiff S (T ∩ A))
      (fun S hS ↦ Finset.mem_powerset.mpr (hsub (Finset.mem_powerset.mp hS)))
      (fun _ _ _ _ hEq ↦ by
        simpa [symmDiff_symmDiff_cancel_right] using congrArg (fun X ↦ symmDiff X (T ∩ A)) hEq)
      (fun S' hS' ↦ ⟨symmDiff S' (T ∩ A),
        Finset.mem_powerset.mpr (hsub (Finset.mem_powerset.mp hS')), by simp⟩) (fun S hS ↦ ?_)
    rw [Finset.mem_powerset] at hS; let S' := symmDiff S (T ∩ A)
    let B : Set 𝒳 := (fun x ↦ reconstructVec H₀ S' (knockoffCondObservable H₀ (W x))) ⁻¹' D
    have hB : MeasurableSet[knockoffCondMeasurableSpace H₀ W] B :=
      ⟨reconstructVec H₀ S' ⁻¹' D, hD.preimage (measurable_reconstructVec H₀ S'), rfl⟩
    have hlhs : (fun x ↦ flipSigns T (W x)) ⁻¹' D ∩
        {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S} =
        B ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B]
      refine and_congr_left fun ⟨hxA, hxS⟩ ↦ ?_
      have hrec := reconstructVec_condObservable_eq (posNulls_flipSigns_eq_symmDiff hA hS hTH₀ hxA
        hxS)
      rw [knockoffCondObservable_flipSigns hTH₀ (W x)] at hrec; rw [hrec]
    have hrhs : W ⁻¹' D ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S'} =
        B ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S'} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B]
      exact and_congr_left fun ⟨_, hxS'⟩ ↦ by rw [reconstructVec_condObservable_eq hxS']
    rw [hlhs, hrhs, hFlips B hB A hA S hS, hFlips B hB A hA S' (hsub hS)]
  · intro hMap B hB A hA S hS; obtain ⟨C, hC, rfl⟩ := hB
    let B' := (fun x ↦ knockoffCondObservable H₀ (W x)) ⁻¹' C
    let D (S' : Finset ι) : Set (ι → ℝ) :=
      (knockoffCondObservable H₀ ⁻¹' C) ∩ {w | nonzeroNulls H₀ w = A ∧ posNulls H₀ w = S'}
    have hD (S' : Finset ι) : MeasurableSet (D S') :=
      (hC.preimage (measurable_knockoffCondObservable H₀)).inter
        ((measurableSet_nonzeroNulls H₀ A measurable_id).inter
          (measurableSet_posNulls H₀ S' measurable_id))
    have h_const (S' : Finset ι) (hS' : S' ⊆ A) :
        μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S'}) =
          μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) := by
      let T := symmDiff S S'
      have hTA : T ⊆ A := Finset.symmDiff_subset_union.trans (Finset.union_subset hS hS')
      have hTH₀ : T ⊆ H₀ := hTA.trans hA
      have hpre : flipSigns T ⁻¹' (D S) = D S' := by
        ext w; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, D]
        rw [knockoffCondObservable_flipSigns hTH₀ w, nonzeroNulls_flipSigns]
        refine and_congr_right fun _ ↦ and_congr_right fun hwA ↦ ⟨fun hpos ↦ ?_, fun hwS' ↦ ?_⟩
        · have heq := posNulls_flipSigns_eq_symmDiff hA hS hTH₀
            (by rw [nonzeroNulls_flipSigns, hwA]) hpos
          rw [flipSigns_flipSigns] at heq; rw [heq, Finset.inter_eq_left.mpr hTA]; simp [T]
        · rw [posNulls_flipSigns_eq_symmDiff hA hS' hTH₀ hwA hwS', Finset.inter_eq_left.mpr hTA,
            symmDiff_comm]; simp [T]
      change μ (W ⁻¹' D S') = μ (W ⁻¹' D S)
      rw [← Measure.map_apply hW (hD S'), ← Measure.map_apply hW (hD S), ← hpre,
        ← Measure.map_apply (measurable_flipSigns T) (hD S),
        Measure.map_map (measurable_flipSigns T) hW, Function.comp_def]
      exact congrArg (fun ν : Measure (ι → ℝ) ↦ ν (D S)) (hMap T hTH₀)
    have hB' : MeasurableSet B' := hC.preimage ((measurable_knockoffCondObservable H₀).comp hW)
    change μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ posNulls H₀ (W x) = S}) =
      (2⁻¹ : ℝ≥0∞) ^ (#A) * μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A})
    rw [measure_inter_nonzero_eq_sum_pos H₀ A hW μ hB', Finset.sum_congr rfl fun S' hS' ↦
        h_const S' (Finset.mem_powerset.mp hS'), Finset.sum_const, Finset.card_powerset,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- Dot-notation projection from `HasCondNullSignFlips` to subset sign-flip invariance. -/
theorem HasCondNullSignFlips.map_flipSigns [MeasurableSpace 𝒳] {H₀ : Finset ι}
    {W : 𝒳 → ι → ℝ} {μ : Measure 𝒳} (hFlips : HasCondNullSignFlips H₀ W μ)
    (hW : Measurable W) {T : Finset ι} (hT : T ⊆ H₀) :
    Measure.map (fun x ↦ flipSigns T (W x)) μ = Measure.map W μ :=
  (hasCondNullSignFlips_iff_map_flipSigns H₀ hW μ).mp hFlips T hT

/-- Under `HasCondNullSignFlips`, each nonzero null statistic `W_i` (`i ∈ A ⊆ H₀`) takes a
positive value with conditional probability `1 / 2` given `\mathcal{G}`. -/
theorem HasCondNullSignFlips.measure_pos_eq_half [MeasurableSpace 𝒳] {H₀ : Finset ι}
    {W : 𝒳 → ι → ℝ} {μ : Measure 𝒳} (hFlips : HasCondNullSignFlips H₀ W μ)
    (hW : Measurable W) {B : Set 𝒳} (hB : MeasurableSet[knockoffCondMeasurableSpace H₀ W] B)
    {A : Finset ι} (hA : A ⊆ H₀) {i : ι} (hi : i ∈ A) :
    μ (B ∩ {x | nonzeroNulls H₀ (W x) = A ∧ 0 < W x i}) =
      (2⁻¹ : ℝ≥0∞) * μ (B ∩ {x | nonzeroNulls H₀ (W x) = A}) := by
  classical
  obtain ⟨C, hC, rfl⟩ := hB; let B' := (fun x ↦ knockoffCondObservable H₀ (W x)) ⁻¹' C
  let Dp : Set (ι → ℝ) :=
    (knockoffCondObservable H₀ ⁻¹' C) ∩ {w | nonzeroNulls H₀ w = A ∧ 0 < w i}
  have hDp : MeasurableSet Dp := (hC.preimage (measurable_knockoffCondObservable H₀)).inter
    ((measurableSet_nonzeroNulls H₀ A measurable_id).inter
      (measurableSet_lt measurable_const (measurable_pi_apply i)))
  have hTH₀ : ({i} : Finset ι) ⊆ H₀ := Finset.singleton_subset_iff.mpr (hA hi)
  have hEq : μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ W x i < 0}) =
      μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ 0 < W x i}) := by
    have hpre : (flipSigns ({i} : Finset ι) ∘ W) ⁻¹' Dp =
        B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ W x i < 0} := by
      ext x; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Dp, B']
      rw [knockoffCondObservable_flipSigns hTH₀, nonzeroNulls_flipSigns, flipSigns_apply]; simp
    rw [← hpre, ← Measure.map_apply ((measurable_flipSigns {i}).comp hW) hDp]
    change (Measure.map (fun x ↦ flipSigns {i} (W x)) μ) Dp = _
    rw [hFlips.map_flipSigns hW hTH₀, Measure.map_apply hW hDp]; rfl
  have hSplit : B' ∩ {x | nonzeroNulls H₀ (W x) = A} =
      (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ 0 < W x i}) ∪
        (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ W x i < 0}) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxB, hxA⟩ ↦ (lt_or_gt_of_ne (abs_pos.mp ((mem_nonzeroNulls_iff H₀ (W x) i).mp
      (hxA ▸ hi)).2)).elim (fun hn ↦ Or.inr ⟨hxB, hxA, hn⟩) (fun hp ↦ Or.inl ⟨hxB, hxA, hp⟩),
      fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)⟩
  have hdisj : Disjoint (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ 0 < W x i})
      (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ W x i < 0}) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, hp⟩ ⟨_, _, hn⟩ ↦ lt_asymm hp hn
  have hm_neg : MeasurableSet (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ W x i < 0}) :=
    (hC.preimage ((measurable_knockoffCondObservable H₀).comp hW)).inter
      ((measurableSet_nonzeroNulls H₀ A hW).inter
        (measurableSet_lt ((measurable_pi_apply i).comp hW) measurable_const))
  change μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A ∧ 0 < W x i}) =
    (2⁻¹ : ℝ≥0∞) * μ (B' ∩ {x | nonzeroNulls H₀ (W x) = A})
  rw [hSplit, measure_union hdisj hm_neg, hEq, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end SignFlips

end Statistics
