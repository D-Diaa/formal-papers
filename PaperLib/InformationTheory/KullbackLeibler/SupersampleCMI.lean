module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Supersample Conditional Mutual Information and Loss-Difference CMI

This module develops a paper-independent, universe-polymorphic formalization of the
Steinke–Zakynthinou supersample conditional mutual information (CMI) framework and the
Wang–Mao loss-difference CMI (ld-CMI) framework on top of `InformationTheory.mutualInfoRV`
and `InformationTheory.condMutualInfoRV`.

## Main definitions

* `InformationTheory.mutualInfoRVBits`, `InformationTheory.condMutualInfoBits`: mutual and
  conditional mutual information expressed in bits (base-2 logarithms).
* `InformationTheory.SupersampleSpace`, `InformationTheory.supersampleMeasure`: the canonical
  product probability space carrying `2 × n` i.i.d. candidates, `n` independent uniform selector
  bits, an algorithm randomness seed, and `n` independent standard Gaussian noise coordinates.
* `InformationTheory.bitSign`, `InformationTheory.trainSample`, `InformationTheory.ghostSample`,
  `InformationTheory.lossDiffRelease`: signed selector encoding, training/ghost sample extraction,
  and per-pair loss-difference releases.
* `InformationTheory.sumIndivInfoBits`, `InformationTheory.jointInfoBits`,
  `InformationTheory.candCondInfoBits`, `InformationTheory.sumPairCondInfoBits`: bit-scaled
  individual, joint, candidate-conditioned, and per-pair supersample information measures.
* `InformationTheory.popRisk`, `InformationTheory.empRisk`, `InformationTheory.expectedGenGap`:
  population risk, empirical risk, and expected generalization gap.

## Main results

* `InformationTheory.condMutualInfoBits_le_log2_card`: discrete cardinality upper bound in bits,
  with specialization `InformationTheory.condMutualInfoBits_fin_bool_le` to `n`-bit vectors.
* `InformationTheory.map_trainSample_ghostSample_seed_supersampleMeasure`: joint law of the
  training sample, seed, and ghost sample under the supersample measure.
* `InformationTheory.candCondInfoBits_le` and
  `InformationTheory.sumIndivInfoBits_le_sumPairCondInfoBits`: fundamental upper bound and
  conditioning monotonicity for supersample information measures.
* `InformationTheory.mul_expectedGenGap_eq_sum_signed_lossDiff`: the signed-mean generalization
  identity `n * gen = ∑ i, E[σ_i * (f(θ, Z_{1,i}) - f(θ, Z_{0,i}))]`.

All results are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace InformationTheory

public section

/-! ### Bit-scaled mutual and conditional mutual information -/

section BitScaledInfo

variable {Ω α β γ δ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Mutual information between two random variables expressed in bits (base-2 logarithm). -/
noncomputable def mutualInfoRVBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (mutualInfoRV X Y P).toReal / Real.log 2

/-- Unfolding formula for `mutualInfoRVBits`. -/
theorem mutualInfoRVBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoRVBits X Y P = (mutualInfoRV X Y P).toReal / Real.log 2 := by rfl

/-- Mutual information in bits is non-negative. -/
theorem mutualInfoRVBits_nonneg (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoRVBits X Y P :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

/-- Mutual information in bits is symmetric in its two random variable arguments. -/
theorem mutualInfoRVBits_comm {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRVBits X Y P = mutualInfoRVBits Y X P := by
  rw [mutualInfoRVBits_def, mutualInfoRVBits_def, mutualInfoRV_comm hX hY]

/-- Data processing inequality for bit-scaled mutual information when the original mutual
information is finite. -/
theorem mutualInfoRVBits_comp_le {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hf : Measurable f) (hg : Measurable g) (hfin : mutualInfoRV X Y P ≠ ⊤) :
    mutualInfoRVBits (f ∘ X) (g ∘ Y) P ≤ mutualInfoRVBits X Y P := by
  rw [mutualInfoRVBits_def, mutualInfoRVBits_def]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfin (mutualInfoRV_comp_le hX hY hf hg))
    (Real.log_nonneg (by norm_num))

/-- Conditional mutual information between `X` and `Y` given `Z`, expressed in bits. -/
noncomputable def condMutualInfoBits [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (condMutualInfoRV X Y Z P).toReal / Real.log 2

/-- Unfolding formula for `condMutualInfoBits`. -/
theorem condMutualInfoBits_def [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condMutualInfoBits X Y Z P = (condMutualInfoRV X Y Z P).toReal / Real.log 2 := by rfl

/-- Conditional mutual information in bits is non-negative. -/
theorem condMutualInfoBits_nonneg [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ condMutualInfoBits X Y Z P :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

/-- Conditional mutual information in bits is symmetric in its first two arguments. -/
theorem condMutualInfoBits_comm [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoBits X Y Z P = condMutualInfoBits Y X Z P := by
  rw [condMutualInfoBits_def, condMutualInfoBits_def, condMutualInfoRV_comm hX hY hZ]

/-- If `X` is independent of `Z` and the conditional mutual information `I(X; Y | Z)` is finite,
conditioning on `Z` does not decrease bit-scaled mutual information. -/
theorem mutualInfoRVBits_le_condMutualInfoBits_of_indepFun [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hind : X ⟂ᵢ[P] Z) (hfin : condMutualInfoRV X Y Z P ≠ ⊤) :
    mutualInfoRVBits X Y P ≤ condMutualInfoBits X Y Z P := by
  rw [mutualInfoRVBits_def, condMutualInfoBits_def]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfin (mutualInfoRV_le_condMutualInfoRV_of_indepFun hX hY hZ hind))
    (Real.log_nonneg (by norm_num))

/-- Discrete cardinality upper bound for conditional mutual information in bits: when `Y` takes
values in a finite space `β`, `I(X; Y | Z) ≤ log₂ |β|`. -/
theorem condMutualInfoBits_le_log2_card [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] [Fintype β] [MeasurableSingletonClass β]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoBits X Y Z P ≤ Real.log (Fintype.card β) / Real.log 2 := by
  rw [condMutualInfoBits_def, condMutualInfoRV_comm hX hY hZ]
  have hprob : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hle : (condMutualInfoRV Y X Z P).toReal ≤ Real.log (Fintype.card β) := by
    calc (condMutualInfoRV Y X Z P).toReal
      _ ≤ shannonEntropyRVReal Y P := toReal_condMutualInfoRV_le_shannonEntropyRVReal hY hX hZ
      _ = shannonEntropyReal (P.map Y) := shannonEntropyRVReal_def Y P
      _ ≤ Real.log (Fintype.card β) := shannonEntropyReal_le_log_card (P.map Y)
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

/-- Specialization of `condMutualInfoBits_le_log2_card` to `n`-bit vectors `Y : Ω → Fin n → Bool`,
giving `I(X; Y | Z) ≤ n`. -/
theorem condMutualInfoBits_fin_bool_le [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ] {n : ℕ}
    {X : Ω → α} {Y : Ω → Fin n → Bool} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoBits X Y Z P ≤ (n : ℝ) := by
  have hle := condMutualInfoBits_le_log2_card hX hY hZ
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [hcard, Real.log_pow, mul_div_cancel_right₀ _ hlog2] at hle
  exact hle

end BitScaledInfo

/-! ### Supersample probability space, selections, signs, and loss-difference releases -/

section SupersampleBasics

/-- The canonical supersample probability space for sample size `n`, carrying:
1. a `2 × n` array of candidate examples (`Bool → Fin n → Z`),
2. `n` selector bits (`Fin n → Bool`),
3. an auxiliary algorithm randomness seed (`ΩR`), and
4. `n` real-valued noise coordinates (`Fin n → ℝ`). -/
abbrev SupersampleSpace (Z ΩR : Type*) (n : ℕ) :=
  ((Bool → Fin n → Z) × (Fin n → Bool)) × (ΩR × (Fin n → ℝ))

variable {Θ Z ΩR : Type*} {n : ℕ}

/-- Projection to the `2 × n` supersample candidate matrix. -/
def supersampleCandidates (ω : SupersampleSpace Z ΩR n) : Bool → Fin n → Z := ω.1.1

/-- Unfolding formula for `supersampleCandidates`. -/
theorem supersampleCandidates_def :
    (supersampleCandidates : SupersampleSpace Z ΩR n → Bool → Fin n → Z) = fun ω ↦ ω.1.1 := by rfl

/-- Evaluation of `supersampleCandidates`. -/
@[simp]
theorem supersampleCandidates_apply (ω : SupersampleSpace Z ΩR n) :
    supersampleCandidates ω = ω.1.1 := by rfl

/-- Projection to the `n` supersample selector bits. -/
def supersampleBits (ω : SupersampleSpace Z ΩR n) : Fin n → Bool := ω.1.2

/-- Unfolding formula for `supersampleBits`. -/
theorem supersampleBits_def :
    (supersampleBits : SupersampleSpace Z ΩR n → Fin n → Bool) = fun ω ↦ ω.1.2 := by rfl

/-- Evaluation of `supersampleBits`. -/
@[simp]
theorem supersampleBits_apply (ω : SupersampleSpace Z ΩR n) :
    supersampleBits ω = ω.1.2 := by rfl

/-- Projection to the auxiliary algorithm randomness seed. -/
def supersampleSeed (ω : SupersampleSpace Z ΩR n) : ΩR := ω.2.1

/-- Unfolding formula for `supersampleSeed`. -/
theorem supersampleSeed_def :
    (supersampleSeed : SupersampleSpace Z ΩR n → ΩR) = fun ω ↦ ω.2.1 := by rfl

/-- Evaluation of `supersampleSeed`. -/
@[simp]
theorem supersampleSeed_apply (ω : SupersampleSpace Z ΩR n) :
    supersampleSeed ω = ω.2.1 := by rfl

/-- Projection to the `n` auxiliary Gaussian noise coordinates. -/
def supersampleNoise (ω : SupersampleSpace Z ΩR n) : Fin n → ℝ := ω.2.2

/-- Unfolding formula for `supersampleNoise`. -/
theorem supersampleNoise_def :
    (supersampleNoise : SupersampleSpace Z ΩR n → Fin n → ℝ) = fun ω ↦ ω.2.2 := by rfl

/-- Evaluation of `supersampleNoise`. -/
@[simp]
theorem supersampleNoise_apply (ω : SupersampleSpace Z ΩR n) :
    supersampleNoise ω = ω.2.2 := by rfl

/-- Measurability of `supersampleCandidates`. -/
theorem measurable_supersampleCandidates [MeasurableSpace Z] [MeasurableSpace ΩR] :
    Measurable (supersampleCandidates : SupersampleSpace Z ΩR n → Bool → Fin n → Z) :=
  measurable_fst.comp measurable_fst

/-- Measurability of `supersampleBits`. -/
theorem measurable_supersampleBits [MeasurableSpace Z] [MeasurableSpace ΩR] :
    Measurable (supersampleBits : SupersampleSpace Z ΩR n → Fin n → Bool) :=
  measurable_snd.comp measurable_fst

/-- Measurability of `supersampleSeed`. -/
theorem measurable_supersampleSeed [MeasurableSpace Z] [MeasurableSpace ΩR] :
    Measurable (supersampleSeed : SupersampleSpace Z ΩR n → ΩR) :=
  measurable_fst.comp measurable_snd

/-- Measurability of `supersampleNoise`. -/
theorem measurable_supersampleNoise [MeasurableSpace Z] [MeasurableSpace ΩR] :
    Measurable (supersampleNoise : SupersampleSpace Z ΩR n → Fin n → ℝ) :=
  measurable_snd.comp measurable_snd

/-- Sign encoding of a selector bit: `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- Unfolding formula for `bitSign`. -/
theorem bitSign_def : bitSign = fun b : Bool ↦ if b then (-1 : ℝ) else 1 := by rfl

/-- `bitSign false = 1`. -/
@[simp]
theorem bitSign_false : bitSign false = 1 := by rfl

/-- `bitSign true = -1`. -/
@[simp]
theorem bitSign_true : bitSign true = -1 := by rfl

/-- The square of `bitSign b` is `1`. -/
@[simp]
theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- The absolute value of `bitSign b` is `1`. -/
@[simp]
theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num

/-- Negating a selector bit negates its sign. -/
theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num

/-- Measurability of `bitSign`. -/
theorem measurable_bitSign : Measurable bitSign :=
  Measurable.of_discrete

/-- Training sample selected from the `2 × n` candidate matrix `Ztilde` by selector bits `U`. -/
def trainSample (Ztilde : Bool → Fin n → Z) (U : Fin n → Bool) : Fin n → Z :=
  fun i ↦ Ztilde (U i) i

/-- Unfolding formula for `trainSample`. -/
theorem trainSample_def :
    (trainSample : (Bool → Fin n → Z) → (Fin n → Bool) → Fin n → Z) =
      fun Ztilde U i ↦ Ztilde (U i) i := by rfl

/-- Coordinate evaluation of `trainSample`. -/
@[simp]
theorem trainSample_apply (Ztilde : Bool → Fin n → Z) (U : Fin n → Bool) (i : Fin n) :
    trainSample Ztilde U i = Ztilde (U i) i := by rfl

/-- Ghost (unselected) sample complementary to `trainSample`. -/
def ghostSample (Ztilde : Bool → Fin n → Z) (U : Fin n → Bool) : Fin n → Z :=
  fun i ↦ Ztilde (!(U i)) i

/-- Unfolding formula for `ghostSample`. -/
theorem ghostSample_def :
    (ghostSample : (Bool → Fin n → Z) → (Fin n → Bool) → Fin n → Z) =
      fun Ztilde U i ↦ Ztilde (!(U i)) i := by rfl

/-- Coordinate evaluation of `ghostSample`. -/
@[simp]
theorem ghostSample_apply (Ztilde : Bool → Fin n → Z) (U : Fin n → Bool) (i : Fin n) :
    ghostSample Ztilde U i = Ztilde (!(U i)) i := by rfl

/-- Joint measurability of `trainSample` in the candidate matrix and selector bits. -/
theorem measurable_trainSample [MeasurableSpace Z] :
    Measurable fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ trainSample p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have heq : (fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ trainSample p.1 p.2 i) =
      fun p ↦ if p.2 i = true then p.1 true i else p.1 false i := by
    ext ⟨Ztilde, U⟩
    cases h : U i <;> simp [trainSample_apply, h]
  rw [heq]
  have hU_i : Measurable (fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hset : MeasurableSet {p : (Bool → Fin n → Z) × (Fin n → Bool) | p.2 i = true} := by
    simpa [Set.preimage] using hU_i (measurableSet_singleton true)
  exact Measurable.ite hset
    ((measurable_pi_apply i).comp ((measurable_pi_apply true).comp measurable_fst))
    ((measurable_pi_apply i).comp ((measurable_pi_apply false).comp measurable_fst))

/-- Joint measurability of `ghostSample` in the candidate matrix and selector bits. -/
theorem measurable_ghostSample [MeasurableSpace Z] :
    Measurable fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ ghostSample p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have heq : (fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ ghostSample p.1 p.2 i) =
      fun p ↦ if p.2 i = true then p.1 false i else p.1 true i := by
    ext ⟨Ztilde, U⟩
    cases h : U i <;> simp [ghostSample_apply, h]
  rw [heq]
  have hU_i : Measurable (fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hset : MeasurableSet {p : (Bool → Fin n → Z) × (Fin n → Bool) | p.2 i = true} := by
    simpa [Set.preimage] using hU_i (measurableSet_singleton true)
  exact Measurable.ite hset
    ((measurable_pi_apply i).comp ((measurable_pi_apply false).comp measurable_fst))
    ((measurable_pi_apply i).comp ((measurable_pi_apply true).comp measurable_fst))

/-- Per-pair loss-difference release `i ↦ f θ (Ztilde true i) - f θ (Ztilde false i)`. -/
def lossDiffRelease (f : Θ → Z → ℝ) (θ : Θ) (Ztilde : Bool → Fin n → Z) : Fin n → ℝ :=
  fun i ↦ f θ (Ztilde true i) - f θ (Ztilde false i)

/-- Unfolding formula for `lossDiffRelease`. -/
theorem lossDiffRelease_def (f : Θ → Z → ℝ) (θ : Θ) (Ztilde : Bool → Fin n → Z) :
    lossDiffRelease f θ Ztilde = fun i ↦ f θ (Ztilde true i) - f θ (Ztilde false i) := by rfl

/-- Coordinate evaluation of `lossDiffRelease`. -/
@[simp]
theorem lossDiffRelease_apply (f : Θ → Z → ℝ) (θ : Θ) (Ztilde : Bool → Fin n → Z) (i : Fin n) :
    lossDiffRelease f θ Ztilde i = f θ (Ztilde true i) - f θ (Ztilde false i) := by rfl

/-- Multiplying the `i`-th loss difference by `bitSign (U i)` yields the ghost-minus-training
loss difference on pair `i`. -/
theorem bitSign_mul_lossDiffRelease (f : Θ → Z → ℝ) (θ : Θ) (Ztilde : Bool → Fin n → Z)
    (U : Fin n → Bool) (i : Fin n) :
    bitSign (U i) * lossDiffRelease f θ Ztilde i =
      f θ (ghostSample Ztilde U i) - f θ (trainSample Ztilde U i) := by
  cases h : U i <;> simp [lossDiffRelease_apply, ghostSample_apply, trainSample_apply, h]

/-- Adding a data-independent regularizer `g θ` to a loss leaves `lossDiffRelease` unchanged. -/
theorem lossDiffRelease_add_reg (g : Θ → ℝ) (h : Θ → Z → ℝ) (θ : Θ)
    (Ztilde : Bool → Fin n → Z) :
    lossDiffRelease (fun θ z ↦ g θ + h θ z) θ Ztilde = lossDiffRelease h θ Ztilde := by
  ext i
  simp [lossDiffRelease_apply]

end SupersampleBasics

/-! ### Supersample probability measure and joint-law invariance -/

section SupersampleMeasure

variable {Z ΩR : Type*} [MeasurableSpace Z] [MeasurableSpace ΩR]

/-- The canonical product probability measure on `SupersampleSpace Z ΩR n`:
`2 × n` i.i.d. draws from `D`, `n` i.i.d. uniform bits, seed law `μR`, and `n` i.i.d. standard
Gaussian coordinates. -/
noncomputable def supersampleMeasure (n : ℕ) (D : Measure Z) (μR : Measure ΩR) :
    Measure (SupersampleSpace Z ΩR n) :=
  ((Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D).prod
    (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)).prod
    (μR.prod (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1))

/-- Unfolding formula for `supersampleMeasure`. -/
theorem supersampleMeasure_def (n : ℕ) (D : Measure Z) (μR : Measure ΩR) :
    supersampleMeasure n D μR =
      ((Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D).prod
        (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)).prod
        (μR.prod (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)) := by rfl

/-- `supersampleMeasure n D μR` is a finite measure whenever `D` and `μR` are finite. -/
instance isFiniteMeasure_supersampleMeasure (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR] :
    IsFiniteMeasure (supersampleMeasure n D μR) := by
  rw [supersampleMeasure_def]
  infer_instance

/-- `supersampleMeasure n D μR` is a probability measure whenever `D` and `μR` are probability
measures. -/
instance isProbabilityMeasure_supersampleMeasure (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR] :
    IsProbabilityMeasure (supersampleMeasure n D μR) := by
  rw [supersampleMeasure_def]
  infer_instance

/-- Under `supersampleMeasure n D μR`, the selector bits vector `U` is independent of the
candidate matrix `Ztilde`. -/
theorem indepFun_supersampleBits_supersampleCandidates (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR] :
    (supersampleBits (Z := Z) (ΩR := ΩR) (n := n)) ⟂ᵢ[supersampleMeasure n D μR]
      (supersampleCandidates (Z := Z) (ΩR := ΩR) (n := n)) := by
  let μCand : Measure (Bool → Fin n → Z) := Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D
  let μBits : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  have hmap : (supersampleMeasure n D μR).map Prod.fst = μCand.prod μBits := by
    rw [supersampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_supersampleBits.aemeasurable
    measurable_supersampleCandidates.aemeasurable]
  have h1 : (supersampleMeasure n D μR).map
      (fun ω ↦ (supersampleBits ω, supersampleCandidates ω)) =
      ((supersampleMeasure n D μR).map Prod.fst).map Prod.swap := by
    rw [Measure.map_map measurable_swap measurable_fst]
    rfl
  have h2 : (supersampleMeasure n D μR).map supersampleBits =
      ((supersampleMeasure n D μR).map Prod.fst).map Prod.snd := by
    rw [Measure.map_map measurable_snd measurable_fst]
    rfl
  have h3 : (supersampleMeasure n D μR).map supersampleCandidates =
      ((supersampleMeasure n D μR).map Prod.fst).map Prod.fst := by
    rw [Measure.map_map measurable_fst measurable_fst]
    rfl
  rw [h1, h2, h3, hmap, Measure.prod_swap, Measure.map_snd_prod, Measure.map_fst_prod,
    measure_univ, measure_univ, one_smul, one_smul]

/-- Under `supersampleMeasure n D μR`, each individual selector bit `U_i` is independent of the
candidate matrix `Ztilde`. -/
theorem indepFun_supersampleBit_supersampleCandidates (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR] (i : Fin n) :
    (fun ω : SupersampleSpace Z ΩR n ↦ supersampleBits ω i) ⟂ᵢ[supersampleMeasure n D μR]
      supersampleCandidates :=
  (indepFun_supersampleBits_supersampleCandidates n D μR).comp (measurable_pi_apply i)
    measurable_id

private def boolSwapEquiv {n : ℕ} (U : Fin n → Bool) :
    ((_ : Bool) × Fin n) ≃ ((_ : Bool) × Fin n) where
  toFun p := ⟨xor p.1 (U p.2), p.2⟩
  invFun p := ⟨xor p.1 (U p.2), p.2⟩
  left_inv := fun ⟨b, i⟩ ↦ by cases b <;> cases h : U i <;> simp [h]
  right_inv := fun ⟨b, i⟩ ↦ by cases b <;> cases h : U i <;> simp [h]

private lemma measurePreserving_boolPi_to_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (fun f : Bool → α ↦ (f false, f true))
      (Measure.pi fun _ : Bool ↦ μ) (μ.prod μ) := by
  have hm : Measurable (fun f : Bool → α ↦ (f false, f true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine ⟨hm, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun f : Bool → α ↦ (f false, f true)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun b : Bool ↦ if b then t else s) := by
    ext f
    simp
  rw [hpre, Measure.pi_pi]
  simp [mul_comm]

private lemma map_trainSample_ghostSample_fixed (n : ℕ) (D : Measure Z)
    [IsProbabilityMeasure D] (U : Fin n → Bool) :
    (Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D).map
      (fun Ztilde ↦ (trainSample Ztilde U, ghostSample Ztilde U)) =
      (Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D) := by
  let μCand : Measure (Bool → Fin n → Z) := Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D
  let μFlat : Measure ((_ : Bool) × Fin n → Z) := Measure.pi fun _ : (_ : Bool) × Fin n ↦ D
  let e1 := MeasurableEquiv.piCurry (fun _ : Bool ↦ fun _ : Fin n ↦ Z)
  have h1 : MeasurePreserving e1 μFlat μCand :=
    TauCeti.measurePreserving_piCurry (fun (_ : Bool) (_ : Fin n) ↦ D)
  have h1_symm : MeasurePreserving e1.symm μCand μFlat := h1.symm
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : (_ : Bool) × Fin n ↦ Z)
      (boolSwapEquiv U)) μFlat μFlat :=
    measurePreserving_piCongrLeft (fun _ : (_ : Bool) × Fin n ↦ D) (boolSwapEquiv U)
  have h3 : MeasurePreserving (fun f : Bool → Fin n → Z ↦ (f false, f true))
      μCand ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D)) :=
    measurePreserving_boolPi_to_prod (Measure.pi fun _ : Fin n ↦ D)
  have hcomp : MeasurePreserving
      ((fun f : Bool → Fin n → Z ↦ (f false, f true)) ∘
        e1 ∘ (MeasurableEquiv.piCongrLeft (fun _ : (_ : Bool) × Fin n ↦ Z) (boolSwapEquiv U)) ∘
        e1.symm)
      μCand ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D)) :=
    h3.comp (h1.comp (h2.comp h1_symm))
  have hfun : ((fun f : Bool → Fin n → Z ↦ (f false, f true)) ∘
      e1 ∘ (MeasurableEquiv.piCongrLeft (fun _ : (_ : Bool) × Fin n ↦ Z) (boolSwapEquiv U)) ∘
      e1.symm) = fun Ztilde ↦ (trainSample Ztilde U, ghostSample Ztilde U) := by
    ext Ztilde i
    · change Equiv.piCongrLeft (fun _ : (_ : Bool) × Fin n ↦ Z) (boolSwapEquiv U)
        (Sigma.uncurry Ztilde) ⟨false, i⟩ = Ztilde (U i) i
      have harg : (⟨false, i⟩ : (_ : Bool) × Fin n) = boolSwapEquiv U ⟨U i, i⟩ := by
        cases h : U i <;> simp [boolSwapEquiv, h]
      rw [harg, Equiv.piCongrLeft_apply_apply]
      rfl
    · change Equiv.piCongrLeft (fun _ : (_ : Bool) × Fin n ↦ Z) (boolSwapEquiv U)
        (Sigma.uncurry Ztilde) ⟨true, i⟩ = Ztilde (!(U i)) i
      have harg : (⟨true, i⟩ : (_ : Bool) × Fin n) = boolSwapEquiv U ⟨!(U i), i⟩ := by
        cases h : U i <;> simp [boolSwapEquiv, h]
      rw [harg, Equiv.piCongrLeft_apply_apply]
      rfl
  rw [hfun] at hcomp
  exact hcomp.map_eq

private lemma map_trainSample_ghostSample_prod (n : ℕ) (D : Measure Z)
    [IsProbabilityMeasure D] :
    ((Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D).prod
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)).map
      (fun p : (Bool → Fin n → Z) × (Fin n → Bool) ↦ (trainSample p.1 p.2, ghostSample p.1 p.2)) =
      (Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D) := by
  let ψ : (Bool → Fin n → Z) × (Fin n → Bool) → (Fin n → Z) × (Fin n → Z) :=
    fun p ↦ (trainSample p.1 p.2, ghostSample p.1 p.2)
  have hψ : Measurable ψ := measurable_trainSample.prodMk measurable_ghostSample
  ext E hE
  rw [Measure.map_apply hψ hE, Measure.prod_apply_symm (hψ hE)]
  have hslice : ∀ U : Fin n → Bool,
      (Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D)
        ((fun Ztilde ↦ (Ztilde, U)) ⁻¹' (ψ ⁻¹' E)) =
      ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D)) E := fun U ↦ by
    have hψU : Measurable (fun Ztilde ↦ (trainSample Ztilde U, ghostSample Ztilde U)) :=
      hψ.comp (measurable_id.prodMk measurable_const)
    rw [← map_trainSample_ghostSample_fixed n D U, Measure.map_apply hψU hE]
    rfl
  simp_rw [hslice]
  rw [lintegral_const, measure_univ, mul_one]

/-- Under `supersampleMeasure n D μR`, the triple `((S_n, R), Z^gh)` consisting of the training
sample, algorithm seed, and ghost sample has product law `(D^n × μR) × D^n`. In particular,
`(S_n, R)` has law `D^n × μR`, and the ghost sample is i.i.d. `D` and independent of `(S_n, R)`. -/
theorem map_trainSample_ghostSample_seed_supersampleMeasure (n : ℕ) (D : Measure Z)
    (μR : Measure ΩR) [IsProbabilityMeasure D] [IsProbabilityMeasure μR] :
    (supersampleMeasure n D μR).map
      (fun ω ↦ ((trainSample (supersampleCandidates ω) (supersampleBits ω),
        supersampleSeed ω), ghostSample (supersampleCandidates ω) (supersampleBits ω))) =
      ((Measure.pi fun _ : Fin n ↦ D).prod μR).prod (Measure.pi fun _ : Fin n ↦ D) := by
  let μCandBits : Measure ((Bool → Fin n → Z) × (Fin n → Bool)) :=
    (Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin n ↦ D).prod
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)
  let μD : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ D
  have hproj_m : Measurable (fun ω : SupersampleSpace Z ΩR n ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h1 : (supersampleMeasure n D μR).map
      (fun ω ↦ (ω.1, ω.2.1)) = μCandBits.prod μR := by
    rw [supersampleMeasure_def]
    have hm : (fun ω : SupersampleSpace Z ΩR n ↦ (ω.1, ω.2.1)) = Prod.map id Prod.fst := rfl
    rw [hm, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  let ψ : (Bool → Fin n → Z) × (Fin n → Bool) → (Fin n → Z) × (Fin n → Z) :=
    fun p ↦ (trainSample p.1 p.2, ghostSample p.1 p.2)
  have hψ : Measurable ψ := measurable_trainSample.prodMk measurable_ghostSample
  have h2 : (μCandBits.prod μR).map (Prod.map ψ id) = (μD.prod μD).prod μR := by
    rw [← Measure.map_prod_map _ _ hψ measurable_id, Measure.map_id,
      map_trainSample_ghostSample_prod n D]
  let rearr : ((Fin n → Z) × (Fin n → Z)) × ΩR → ((Fin n → Z) × ΩR) × (Fin n → Z) :=
    fun p ↦ ((p.1.1, p.2), p.1.2)
  have hrearr_meas : Measurable rearr :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have h3 : ((μD.prod μD).prod μR).map rearr = (μD.prod μR).prod μD := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hrearr_meas (hs.prod ht)]
    rw [Measure.prod_apply (hrearr_meas (hs.prod ht))]
    rw [Measure.prod_apply hs]
    have hinner : ∀ x : (Fin n → Z) × (Fin n → Z),
        μR (Prod.mk x ⁻¹' (rearr ⁻¹' (s ×ˢ t))) =
        (Prod.snd ⁻¹' t).indicator
          (fun p : (Fin n → Z) × (Fin n → Z) ↦ μR (Prod.mk p.1 ⁻¹' s)) x := by
      intro ⟨a, b⟩
      by_cases hb : b ∈ t
      · simp only [Set.indicator_of_mem (show (a, b) ∈ Prod.snd ⁻¹' t from hb)]
        congr 1
        ext r
        simp [rearr, hb]
      · simp only [Set.indicator_of_notMem (show (a, b) ∉ Prod.snd ⁻¹' t from hb)]
        have hemp : Prod.mk (a, b) ⁻¹' (rearr ⁻¹' (s ×ˢ t)) = ∅ := by
          ext r; simp [rearr, hb]
        rw [hemp, measure_empty]
    simp_rw [hinner]
    have hind_meas : Measurable
        ((Prod.snd ⁻¹' t).indicator
          (fun p : (Fin n → Z) × (Fin n → Z) ↦ μR (Prod.mk p.1 ⁻¹' s))) :=
      ((measurable_measure_prodMk_left hs).comp measurable_fst).indicator (measurable_snd ht)
    rw [lintegral_prod _ hind_meas.aemeasurable]
    have hsplit : ∀ a : Fin n → Z,
        ∫⁻ b, (Prod.snd ⁻¹' t).indicator
            (fun p : (Fin n → Z) × (Fin n → Z) ↦ μR (Prod.mk p.1 ⁻¹' s)) (a, b) ∂μD =
          μR (Prod.mk a ⁻¹' s) * μD t := fun a ↦ by
      have heq : (fun b ↦ (Prod.snd ⁻¹' t).indicator
            (fun p : (Fin n → Z) × (Fin n → Z) ↦ μR (Prod.mk p.1 ⁻¹' s)) (a, b)) =
          t.indicator (fun _ ↦ μR (Prod.mk a ⁻¹' s)) := by
        ext b
        by_cases hb : b ∈ t <;> simp [hb]
      rw [heq, lintegral_indicator ht, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
    simp_rw [hsplit]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
  have hfull :
      (fun ω : SupersampleSpace Z ΩR n ↦
        ((trainSample (supersampleCandidates ω) (supersampleBits ω), supersampleSeed ω),
          ghostSample (supersampleCandidates ω) (supersampleBits ω))) =
      rearr ∘ Prod.map ψ id ∘ (fun ω : SupersampleSpace Z ΩR n ↦ (ω.1, ω.2.1)) := rfl
  rw [hfull, ← Measure.map_map hrearr_meas ((hψ.prodMap measurable_id).comp hproj_m),
    ← Measure.map_map (hψ.prodMap measurable_id) hproj_m, h1, h2, h3]

end SupersampleMeasure

/-! ### Supersample information measures in bits -/

section SupersampleInfo

variable {Z ΩR : Type*} [MeasurableSpace Z] [MeasurableSpace ΩR]

/-- Sum of per-coordinate mutual informations `∑ i, I(Y_i; U_i)` in bits under the supersample
measure. -/
noncomputable def sumIndivInfoBits (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, mutualInfoRVBits (fun ω ↦ Y ω i) (fun ω ↦ supersampleBits ω i)
    (supersampleMeasure n D μR)

/-- Unfolding formula for `sumIndivInfoBits`. -/
theorem sumIndivInfoBits_def (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    sumIndivInfoBits n D μR Y =
      ∑ i : Fin n, mutualInfoRVBits (fun ω ↦ Y ω i) (fun ω ↦ supersampleBits ω i)
        (supersampleMeasure n D μR) := by rfl

/-- `sumIndivInfoBits` is non-negative. -/
theorem sumIndivInfoBits_nonneg (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    0 ≤ sumIndivInfoBits n D μR Y :=
  Finset.sum_nonneg fun _ _ ↦ mutualInfoRVBits_nonneg _ _ _

/-- Joint mutual information `I(Y; U)` in bits under the supersample measure. -/
noncomputable def jointInfoBits (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) : ℝ :=
  mutualInfoRVBits Y supersampleBits (supersampleMeasure n D μR)

/-- Unfolding formula for `jointInfoBits`. -/
theorem jointInfoBits_def (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    jointInfoBits n D μR Y =
      mutualInfoRVBits Y supersampleBits (supersampleMeasure n D μR) := by rfl

/-- `jointInfoBits` is non-negative. -/
theorem jointInfoBits_nonneg (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    0 ≤ jointInfoBits n D μR Y :=
  mutualInfoRVBits_nonneg _ _ _

/-- Candidate-conditioned mutual information `I(Y; U | Ztilde)` in bits under the supersample
measure. -/
noncomputable def candCondInfoBits (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR]
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) : ℝ :=
  condMutualInfoBits Y supersampleBits supersampleCandidates (supersampleMeasure n D μR)

/-- Unfolding formula for `candCondInfoBits`. -/
theorem candCondInfoBits_def (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR]
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    candCondInfoBits n D μR Y =
      condMutualInfoBits Y supersampleBits supersampleCandidates
        (supersampleMeasure n D μR) := by rfl

/-- `candCondInfoBits` is non-negative. -/
theorem candCondInfoBits_nonneg (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR]
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    0 ≤ candCondInfoBits n D μR Y :=
  condMutualInfoBits_nonneg _ _ _ _

/-- Sum of per-pair candidate-conditioned mutual informations `∑ i, I(Y_i; U_i | Ztilde)` in bits
under the supersample measure. -/
noncomputable def sumPairCondInfoBits (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR]
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, condMutualInfoBits (fun ω ↦ Y ω i) (fun ω ↦ supersampleBits ω i)
    supersampleCandidates (supersampleMeasure n D μR)

/-- Unfolding formula for `sumPairCondInfoBits`. -/
theorem sumPairCondInfoBits_def (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR]
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    sumPairCondInfoBits n D μR Y =
      ∑ i : Fin n, condMutualInfoBits (fun ω ↦ Y ω i) (fun ω ↦ supersampleBits ω i)
        supersampleCandidates (supersampleMeasure n D μR) := by rfl

/-- `sumPairCondInfoBits` is non-negative. -/
theorem sumPairCondInfoBits_nonneg (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsFiniteMeasure D] [IsFiniteMeasure μR]
    (Y : SupersampleSpace Z ΩR n → Fin n → ℝ) :
    0 ≤ sumPairCondInfoBits n D μR Y :=
  Finset.sum_nonneg fun _ _ ↦ condMutualInfoBits_nonneg _ _ _ _

/-- The candidate-conditioned mutual information in bits is bounded above by the sample size `n`. -/
theorem candCondInfoBits_le [StandardBorelSpace Z] [Nonempty Z]
    (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR]
    {Y : SupersampleSpace Z ΩR n → Fin n → ℝ}
    (hY : AEMeasurable Y (supersampleMeasure n D μR)) :
    candCondInfoBits n D μR Y ≤ (n : ℝ) := by
  rw [candCondInfoBits_def]
  exact condMutualInfoBits_fin_bool_le hY measurable_supersampleBits.aemeasurable
    measurable_supersampleCandidates.aemeasurable

/-- Joint supersample mutual information is bounded above by candidate-conditioned mutual
information: `I(Y; U) ≤ I(Y; U | Ztilde)`. -/
theorem jointInfoBits_le_candCondInfoBits [StandardBorelSpace Z] [Nonempty Z]
    (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR]
    {Y : SupersampleSpace Z ΩR n → Fin n → ℝ}
    (hY : AEMeasurable Y (supersampleMeasure n D μR)) :
    jointInfoBits n D μR Y ≤ candCondInfoBits n D μR Y := by
  have hU := measurable_supersampleBits (Z := Z) (ΩR := ΩR) (n := n)
  have hC := measurable_supersampleCandidates (Z := Z) (ΩR := ΩR) (n := n)
  rw [jointInfoBits_def, candCondInfoBits_def,
    mutualInfoRVBits_comm hY hU.aemeasurable,
    condMutualInfoBits_comm hY hU.aemeasurable hC.aemeasurable]
  have hfin : condMutualInfoRV supersampleBits Y supersampleCandidates
      (supersampleMeasure n D μR) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hU.aemeasurable hY hC.aemeasurable)
  exact mutualInfoRVBits_le_condMutualInfoBits_of_indepFun hU.aemeasurable hY hC.aemeasurable
    (indepFun_supersampleBits_supersampleCandidates n D μR) hfin

/-- Conditioning on the candidate matrix does not decrease the sum of per-coordinate mutual
informations: `∑ i, I(Y_i; U_i) ≤ ∑ i, I(Y_i; U_i | Ztilde)`. -/
theorem sumIndivInfoBits_le_sumPairCondInfoBits [StandardBorelSpace Z] [Nonempty Z]
    (n : ℕ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR]
    {Y : SupersampleSpace Z ΩR n → Fin n → ℝ}
    (hY : AEMeasurable Y (supersampleMeasure n D μR)) :
    sumIndivInfoBits n D μR Y ≤ sumPairCondInfoBits n D μR Y := by
  rw [sumIndivInfoBits_def, sumPairCondInfoBits_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hYi : AEMeasurable (fun ω ↦ Y ω i) (supersampleMeasure n D μR) :=
    (measurable_pi_apply i).comp_aemeasurable hY
  have hUi : Measurable (fun ω : SupersampleSpace Z ΩR n ↦ supersampleBits ω i) :=
    (measurable_pi_apply i).comp measurable_supersampleBits
  have hC := measurable_supersampleCandidates (Z := Z) (ΩR := ΩR) (n := n)
  rw [mutualInfoRVBits_comm hYi hUi.aemeasurable,
    condMutualInfoBits_comm hYi hUi.aemeasurable hC.aemeasurable]
  have hfin : condMutualInfoRV (fun ω ↦ supersampleBits ω i) (fun ω ↦ Y ω i)
      supersampleCandidates (supersampleMeasure n D μR) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hUi.aemeasurable hYi hC.aemeasurable)
  exact mutualInfoRVBits_le_condMutualInfoBits_of_indepFun hUi.aemeasurable hYi hC.aemeasurable
    (indepFun_supersampleBit_supersampleCandidates n D μR i) hfin

end SupersampleInfo

/-! ### Risks, expected generalization gap, and the signed-mean identity -/

section RisksAndGenGap

variable {Θ Z ΩR : Type*}

/-- Population risk of parameter `θ` under data distribution `D`. -/
noncomputable def popRisk [MeasurableSpace Z] (f : Θ → Z → ℝ) (D : Measure Z) (θ : Θ) : ℝ :=
  ∫ z, f θ z ∂D

/-- Unfolding formula for `popRisk`. -/
theorem popRisk_def [MeasurableSpace Z] (f : Θ → Z → ℝ) (D : Measure Z) (θ : Θ) :
    popRisk f D θ = ∫ z, f θ z ∂D := by rfl

/-- Empirical risk of parameter `θ` on a sample `S : Fin n → Z`. -/
noncomputable def empRisk {n : ℕ} (f : Θ → Z → ℝ) (S : Fin n → Z) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f θ (S i)

/-- Unfolding formula for `empRisk`. -/
theorem empRisk_def {n : ℕ} (f : Θ → Z → ℝ) (S : Fin n → Z) (θ : Θ) :
    empRisk f S θ = (n : ℝ)⁻¹ * ∑ i : Fin n, f θ (S i) := by rfl

/-- Expected generalization gap `E[R_D(A(S, R)) - R_S(A(S, R))]` of a randomized learning
algorithm `A : (Fin n → Z) × ΩR → Θ`. -/
noncomputable def expectedGenGap [MeasurableSpace Z] [MeasurableSpace ΩR] {n : ℕ}
    (f : Θ → Z → ℝ) (D : Measure Z) (μR : Measure ΩR) (A : (Fin n → Z) × ΩR → Θ) : ℝ :=
  ∫ ω, (popRisk f D (A ω) - empRisk f ω.1 (A ω)) ∂((Measure.pi fun _ : Fin n ↦ D).prod μR)

/-- Unfolding formula for `expectedGenGap`. -/
theorem expectedGenGap_def [MeasurableSpace Z] [MeasurableSpace ΩR] {n : ℕ}
    (f : Θ → Z → ℝ) (D : Measure Z) (μR : Measure ΩR) (A : (Fin n → Z) × ΩR → Θ) :
    expectedGenGap f D μR A =
      ∫ ω, (popRisk f D (A ω) - empRisk f ω.1 (A ω)) ∂((Measure.pi fun _ : Fin n ↦ D).prod μR) := by
  rfl

/-- **Signed-mean generalization identity**: for any jointly measurable loss `f` and measurable
randomized algorithm `A` satisfying the natural integrability conditions,
`n * expectedGenGap f D μR A = ∑ i, E[bitSign (U_i) * lossDiffRelease f (A(S, R)) Ztilde i]`. -/
theorem mul_expectedGenGap_eq_sum_signed_lossDiff
    [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace ΩR] {n : ℕ}
    (f : Θ → Z → ℝ) (D : Measure Z) (μR : Measure ΩR)
    [IsProbabilityMeasure D] [IsProbabilityMeasure μR]
    (A : (Fin n → Z) × ΩR → Θ)
    (hf : Measurable (Function.uncurry f)) (hA : Measurable A)
    (hpop : Integrable (fun p : ((Fin n → Z) × ΩR) × Z ↦ f (A p.1) p.2)
      (((Measure.pi fun _ : Fin n ↦ D).prod μR).prod D))
    (hemp : ∀ i : Fin n, Integrable (fun ω : (Fin n → Z) × ΩR ↦ f (A ω) (ω.1 i))
      ((Measure.pi fun _ : Fin n ↦ D).prod μR)) :
    (n : ℝ) * expectedGenGap f D μR A =
      ∑ i : Fin n, ∫ ω, bitSign (supersampleBits ω i) *
        lossDiffRelease f
          (A (trainSample (supersampleCandidates ω) (supersampleBits ω), supersampleSeed ω))
          (supersampleCandidates ω) i ∂supersampleMeasure n D μR := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let μSR : Measure ((Fin n → Z) × ΩR) := (Measure.pi fun _ : Fin n ↦ D).prod μR
  let P : Measure (SupersampleSpace Z ΩR n) := supersampleMeasure n D μR
  have hpop_int : Integrable (fun ω ↦ popRisk f D (A ω)) μSR :=
    hpop.integral_prod_left
  have hemp_int : Integrable (fun ω ↦ empRisk f ω.1 (A ω)) μSR :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hemp i).const_mul (n : ℝ)⁻¹
  have hpop_eq : ∫ ω, popRisk f D (A ω) ∂μSR =
      ∫ p : ((Fin n → Z) × ΩR) × Z, f (A p.1) p.2 ∂(μSR.prod D) :=
    (integral_prod _ hpop).symm
  have hemp_eq : ∫ ω, empRisk f ω.1 (A ω) ∂μSR =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, f (A ω) (ω.1 i) ∂μSR := by
    simp only [empRisk_def]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hemp i]
  have hgen : (n : ℝ) * expectedGenGap f D μR A =
      ∑ i : Fin n, ((∫ p : ((Fin n → Z) × ΩR) × Z, f (A p.1) p.2 ∂(μSR.prod D)) -
        ∫ ω, f (A ω) (ω.1 i) ∂μSR) := by
    rw [expectedGenGap_def, integral_sub hpop_int hemp_int, hpop_eq, hemp_eq,
      mul_sub, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hgen]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let Φ : SupersampleSpace Z ΩR n → ((Fin n → Z) × ΩR) × (Fin n → Z) :=
    fun ω ↦ ((trainSample (supersampleCandidates ω) (supersampleBits ω), supersampleSeed ω),
      ghostSample (supersampleCandidates ω) (supersampleBits ω))
  have htrain_m : Measurable (fun ω : SupersampleSpace Z ΩR n ↦
      trainSample (supersampleCandidates ω) (supersampleBits ω)) :=
    measurable_trainSample.comp (measurable_supersampleCandidates.prodMk measurable_supersampleBits)
  have hghost_m : Measurable (fun ω : SupersampleSpace Z ΩR n ↦
      ghostSample (supersampleCandidates ω) (supersampleBits ω)) :=
    measurable_ghostSample.comp (measurable_supersampleCandidates.prodMk measurable_supersampleBits)
  have hΦ_m : Measurable Φ := (htrain_m.prodMk measurable_supersampleSeed).prodMk hghost_m
  have hΦ_map : P.map Φ = μSR.prod (Measure.pi fun _ : Fin n ↦ D) :=
    map_trainSample_ghostSample_seed_supersampleMeasure n D μR
  let ψG : SupersampleSpace Z ΩR n → ((Fin n → Z) × ΩR) × Z :=
    fun ω ↦ ((trainSample (supersampleCandidates ω) (supersampleBits ω), supersampleSeed ω),
      ghostSample (supersampleCandidates ω) (supersampleBits ω) i)
  have hghost_i_m : Measurable (fun ω : SupersampleSpace Z ΩR n ↦
      ghostSample (supersampleCandidates ω) (supersampleBits ω) i) := by
    change Measurable ((fun f : Fin n → Z ↦ f i) ∘
      fun ω ↦ ghostSample (supersampleCandidates ω) (supersampleBits ω))
    exact (measurable_pi_apply i).comp hghost_m
  have hψG_m : Measurable ψG :=
    (htrain_m.prodMk measurable_supersampleSeed).prodMk hghost_i_m
  have hψG_map : P.map ψG = μSR.prod D := by
    have hcomp : ψG = Prod.map id (Function.eval i) ∘ Φ := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply i)) hΦ_m, hΦ_map,
      ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i), Measure.map_id,
      (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq]
  let ψT : SupersampleSpace Z ΩR n → (Fin n → Z) × ΩR :=
    fun ω ↦ (trainSample (supersampleCandidates ω) (supersampleBits ω), supersampleSeed ω)
  have hψT_m : Measurable ψT := htrain_m.prodMk measurable_supersampleSeed
  have hψT_map : P.map ψT = μSR := by
    have hcomp : ψT = Prod.fst ∘ Φ := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hΦ_m, hΦ_map, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hfA_G_m : Measurable (fun p : ((Fin n → Z) × ΩR) × Z ↦ f (A p.1) p.2) :=
    hf.comp ((hA.comp measurable_fst).prodMk measurable_snd)
  have hfA_T_m : Measurable (fun ω : (Fin n → Z) × ΩR ↦ f (A ω) (ω.1 i)) :=
    hf.comp (hA.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hint_G : Integrable (fun ω ↦ f (A (ψT ω)) (ghostSample (supersampleCandidates ω)
      (supersampleBits ω) i)) P := by
    have hpop' : Integrable (fun p : ((Fin n → Z) × ΩR) × Z ↦ f (A p.1) p.2) (P.map ψG) := by
      rw [hψG_map]
      exact hpop
    exact (integrable_map_measure hfA_G_m.aestronglyMeasurable hψG_m.aemeasurable).mp hpop'
  have hint_T : Integrable (fun ω ↦ f (A (ψT ω)) (trainSample (supersampleCandidates ω)
      (supersampleBits ω) i)) P := by
    have hemp' : Integrable (fun ω : (Fin n → Z) × ΩR ↦ f (A ω) (ω.1 i)) (P.map ψT) := by
      rw [hψT_map]
      exact hemp i
    exact (integrable_map_measure hfA_T_m.aestronglyMeasurable hψT_m.aemeasurable).mp hemp'
  have hG_eq : ∫ p : ((Fin n → Z) × ΩR) × Z, f (A p.1) p.2 ∂(μSR.prod D) =
      ∫ ω, f (A (ψT ω)) (ghostSample (supersampleCandidates ω) (supersampleBits ω) i) ∂P := by
    rw [← hψG_map, integral_map hψG_m.aemeasurable hfA_G_m.aestronglyMeasurable]
  have hT_eq : ∫ ω, f (A ω) (ω.1 i) ∂μSR =
      ∫ ω, f (A (ψT ω)) (trainSample (supersampleCandidates ω) (supersampleBits ω) i) ∂P := by
    rw [← hψT_map, integral_map hψT_m.aemeasurable hfA_T_m.aestronglyMeasurable]
  rw [hG_eq, hT_eq, ← integral_sub hint_G hint_T]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (bitSign_mul_lossDiffRelease f (A (ψT ω)) (supersampleCandidates ω)
    (supersampleBits ω) i).symm

end RisksAndGenGap

end

end InformationTheory
