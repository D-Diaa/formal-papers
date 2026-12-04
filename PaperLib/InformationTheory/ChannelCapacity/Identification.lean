module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCapacity.Identification.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Randomized Identification Codes, Output Event Probabilities, and Identification Capacity

Foundational definitions and API for randomized identification via discrete memoryless channels in
the sense of Ahlswede and Dueck (1989): output distribution lemmas for `uniformFinsetPMF`,
block-output event probabilities `idOutProb` with monotonicity, complement, finite union, mixture,
and uniform-codebook laws, randomized `(n, N)` identification codes `IdentificationCode`, Type I /
Type II error bounds `IdentificationCode.IsErrorBounded` (including monotonicity, injective
restriction, trivial `N ≤ 1` codes, and the cardinality bound `N ≤ 2 ^ (|Y| ^ n)` whenever
`λ₁ + λ₂ < 1`), maximum code size `maxIdCodeSize`, achievable double-exponential identification
rates `IsAchievableIdRate`, identification capacity `idCapacity`, and explicit deterministic
(`N = 2`) and randomized (`N = 6`) witnesses on the noiseless binary symmetric channel
`binarySymmetricChannel 0`.

## Main declarations

- `InformationTheory.toReal_uniformFinsetPMF_apply_of_mem`,
  `InformationTheory.toReal_uniformFinsetPMF_apply_of_notMem`,
  `InformationTheory.uniformFinsetPMF_singleton`,
  `InformationTheory.channelOutputPMF_uniformFinsetPMF`,
  `InformationTheory.toReal_channelOutputPMF_uniformFinsetPMF`.
- `InformationTheory.idOutProb`, `InformationTheory.idOutProb_empty`,
  `InformationTheory.idOutProb_univ`, `InformationTheory.idOutProb_nonneg`,
  `InformationTheory.idOutProb_le_one`, `InformationTheory.idOutProb_compl`,
  `InformationTheory.idOutProb_mono`, `InformationTheory.idOutProb_biUnion_le`,
  `InformationTheory.idOutProb_pure_eq_sum`, `InformationTheory.idOutProb_eq_sum_encoder`,
  `InformationTheory.idOutProb_mix_left`, `InformationTheory.idOutProb_uniform_finset`.
- `InformationTheory.IdentificationCode`, `InformationTheory.IdentificationCode.restrict`,
  `InformationTheory.IdentificationCode.IsErrorBounded`,
  `InformationTheory.IdentificationCode.IsErrorBounded.mono`,
  `InformationTheory.IdentificationCode.IsErrorBounded.restrict`,
  `InformationTheory.IdentificationCode.IsErrorBounded.of_le_one`,
  `InformationTheory.IdentificationCode.IsErrorBounded.decoder_injective`,
  `InformationTheory.IdentificationCode.IsErrorBounded.card_le_two_pow`.
- `InformationTheory.maxIdCodeSize`, `InformationTheory.IsAchievableIdRate`,
  `InformationTheory.idCapacity`, `InformationTheory.idCapacity_nonneg`,
  `InformationTheory.idCapacity_le_logb_card_right`,
  `InformationTheory.idCapacity_eq_zero_of_subsingleton_left`,
  `InformationTheory.idCapacity_eq_zero_of_subsingleton_right`.
- `InformationTheory.bscZeroTwoCode`, `InformationTheory.bscZeroTwoCode_isErrorBounded`,
  `InformationTheory.maxIdCodeSize_binarySymmetricChannel_zero_one`,
  `InformationTheory.bscZeroPairCode`, `InformationTheory.bscZeroPairCode_isErrorBounded`,
  `InformationTheory.isAchievableIdRate_zero_binarySymmetricChannel_zero`,
  `InformationTheory.idCapacity_binarySymmetricChannel_zero_le_infoCapacity`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set

namespace InformationTheory

open PaperLib.InformationTheory

/-! ### Uniform probability mass functions on nonempty finite sets -/

section UniformFinsetPMF

variable {α β : Type*} [DecidableEq α]

/-- Real-valued evaluation of `uniformFinsetPMF s hs` on an element `a ∈ s`. -/
theorem toReal_uniformFinsetPMF_apply_of_mem {s : Finset α} (hs : s.Nonempty) {a : α}
    (ha : a ∈ s) : (uniformFinsetPMF s hs a).toReal = (s.card : ℝ)⁻¹ := by
  simp [ha, ENNReal.toReal_inv]

/-- Real-valued evaluation of `uniformFinsetPMF s hs` outside `s`. -/
theorem toReal_uniformFinsetPMF_apply_of_notMem {s : Finset α} (hs : s.Nonempty) {a : α}
    (ha : a ∉ s) : (uniformFinsetPMF s hs a).toReal = 0 := by
  simp [ha]

/-- The uniform distribution on a singleton `{a}` is `PMF.pure a`. -/
@[simp]
theorem uniformFinsetPMF_singleton (a : α) :
    uniformFinsetPMF ({a} : Finset α) (Finset.singleton_nonempty a) = PMF.pure a := by
  ext x
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [PMF.pure_apply, hxa]

/-- Channel output distribution under a uniform input distribution on `s : Finset α`. -/
theorem channelOutputPMF_uniformFinsetPMF (s : Finset α) (hs : s.Nonempty)
    (W : DiscreteChannel α β) (y : β) :
    channelOutputPMF (uniformFinsetPMF s hs) W y = (s.card : ℝ≥0∞)⁻¹ * ∑ x ∈ s, W x y := by
  rw [channelOutputPMF_def, PMF.bind_apply, tsum_eq_sum (s := s)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [uniformFinsetPMF_apply_of_mem hs hx]
  · intro x hx
    rw [uniformFinsetPMF_apply_of_notMem hs hx, zero_mul]

/-- Real-valued channel output probability under a uniform input distribution on `s : Finset α`. -/
theorem toReal_channelOutputPMF_uniformFinsetPMF (s : Finset α) (hs : s.Nonempty)
    (W : DiscreteChannel α β) (y : β) :
    (channelOutputPMF (uniformFinsetPMF s hs) W y).toReal =
      (∑ x ∈ s, (W x y).toReal) / (s.card : ℝ) := by
  rw [channelOutputPMF_uniformFinsetPMF, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun x _ ↦ (W x).apply_ne_top y, inv_mul_eq_div]

end UniformFinsetPMF

/-! ### Block-output event probability `idOutProb` -/

section IdOutProb

variable {X Y : Type*} [Fintype Y]

/-- Probability that an `n`-letter channel output falls in `D : Set (Fin n → Y)` when input
distribution `Q : PMF (Fin n → X)` is transmitted through `dmcExtend n W`. -/
def idOutProb (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D : Set (Fin n → Y)) : ℝ :=
  ∑ y : Fin n → Y, D.indicator (fun y ↦ (channelOutputPMF Q (dmcExtend n W) y).toReal) y

/-- Definitional unfolding of `idOutProb`. -/
lemma idOutProb_def (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D : Set (Fin n → Y)) :
    idOutProb W Q D =
      ∑ y : Fin n → Y, D.indicator (fun y ↦ (channelOutputPMF Q (dmcExtend n W) y).toReal) y := by
  rfl

/-- Output probability of the empty event is `0`. -/
@[simp, grind =]
theorem idOutProb_empty (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X)) :
    idOutProb W Q (∅ : Set (Fin n → Y)) = 0 := by
  simp [idOutProb_def]

/-- Output probability of the full space `Set.univ` is `1`. -/
@[simp, grind =]
theorem idOutProb_univ (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X)) :
    idOutProb W Q (Set.univ : Set (Fin n → Y)) = 1 := by
  simp [idOutProb_def, (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one]

/-- Output event probabilities are nonnegative. -/
theorem idOutProb_nonneg (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D : Set (Fin n → Y)) : 0 ≤ idOutProb W Q D :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

/-- Output event probabilities are at most `1`. -/
theorem idOutProb_le_one (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D : Set (Fin n → Y)) : idOutProb W Q D ≤ 1 := by
  rw [idOutProb_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
    (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one
  exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ ENNReal.toReal_nonneg)

/-- Event and complement output probabilities sum to `1`. -/
theorem idOutProb_add_compl (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D : Set (Fin n → Y)) : idOutProb W Q D + idOutProb W Q Dᶜ = 1 := by
  rw [idOutProb_def, idOutProb_def, ← Finset.sum_add_distrib]
  have hsum : ∀ y : Fin n → Y,
      D.indicator (fun z ↦ (channelOutputPMF Q (dmcExtend n W) z).toReal) y +
        Dᶜ.indicator (fun z ↦ (channelOutputPMF Q (dmcExtend n W) z).toReal) y =
        (channelOutputPMF Q (dmcExtend n W) y).toReal := fun y ↦ by
    by_cases hy : y ∈ D <;> simp [hy]
  simp_rw [hsum, (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one]

/-- Output probability of the complement `Dᶜ` equals `1 - idOutProb W Q D`. -/
theorem idOutProb_compl (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D : Set (Fin n → Y)) : idOutProb W Q Dᶜ = 1 - idOutProb W Q D := by
  linarith [idOutProb_add_compl W Q D]

/-- Monotonicity of `idOutProb` under set inclusion. -/
theorem idOutProb_mono (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    {D₁ D₂ : Set (Fin n → Y)} (hD : D₁ ⊆ D₂) : idOutProb W Q D₁ ≤ idOutProb W Q D₂ :=
  Finset.sum_le_sum fun y _ ↦
    Set.indicator_le_indicator_of_subset hD (fun _ ↦ ENNReal.toReal_nonneg) y

/-- Finite union bound for `idOutProb` over two events. -/
theorem idOutProb_union_le (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (D₁ D₂ : Set (Fin n → Y)) :
    idOutProb W Q (D₁ ∪ D₂) ≤ idOutProb W Q D₁ + idOutProb W Q D₂ := by
  rw [idOutProb_def, idOutProb_def, idOutProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h1 : y ∈ D₁ <;> by_cases h2 : y ∈ D₂ <;> simp [h1, h2, ENNReal.toReal_nonneg]

/-- Finite union bound for `idOutProb` over an indexed `Finset` family of events. -/
theorem idOutProb_biUnion_le {ι : Type*} (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (s : Finset ι) (E : ι → Set (Fin n → Y)) :
    idOutProb W Q (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, idOutProb W Q (E i) := by
  rw [idOutProb_def]
  simp_rw [idOutProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ ⋃ i ∈ s, E i
  · rw [Set.indicator_of_mem hy]
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    calc
      (channelOutputPMF Q (dmcExtend n W) y).toReal
          = (E i).indicator (fun z ↦ (channelOutputPMF Q (dmcExtend n W) z).toReal) y := by
              rw [Set.indicator_of_mem hyi]
      _ ≤ ∑ j ∈ s, (E j).indicator (fun z ↦ (channelOutputPMF Q (dmcExtend n W) z).toReal) y :=
          Finset.single_le_sum
            (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) y) hi
  · rw [Set.indicator_of_notMem hy]
    exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) y

/-- Explicit formula for `idOutProb` under a deterministic input word `PMF.pure x`. -/
theorem idOutProb_pure_eq_sum (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (D : Set (Fin n → Y)) :
    idOutProb W (PMF.pure x) D =
      ∑ y : Fin n → Y, D.indicator (fun y ↦ (dmcExtend n W x y).toReal) y := by
  simp [idOutProb_def, channelOutputPMF_pure]

/-- Expansion of `idOutProb W Q D` as a `Q`-weighted expectation of deterministic codeword
output probabilities `idOutProb W (PMF.pure x) D` on a finite input alphabet `X`. -/
theorem idOutProb_eq_sum_encoder [Fintype X] (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) (D : Set (Fin n → Y)) :
    idOutProb W Q D = ∑ x : Fin n → X, (Q x).toReal * idOutProb W (PMF.pure x) D := by
  rw [idOutProb_def]
  have hrow : ∀ y : Fin n → Y,
      D.indicator (fun z ↦ (channelOutputPMF Q (dmcExtend n W) z).toReal) y =
        ∑ x : Fin n → X, (Q x).toReal *
          D.indicator (fun z ↦ (dmcExtend n W x z).toReal) y := fun y ↦ by
    by_cases hy : y ∈ D
    · simp only [Set.indicator_of_mem hy, toReal_channelOutputPMF_apply]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, ← idOutProb_pure_eq_sum]

/-- Linearity of `idOutProb` under convex mixtures of input distributions. -/
theorem idOutProb_mix_left (W : DiscreteChannel X Y) {n : ℕ} {a b : ℝ≥0} (hab : a + b = 1)
    (Q₁ Q₂ : PMF (Fin n → X)) (D : Set (Fin n → Y)) :
    idOutProb W (Q₁.mix hab Q₂) D =
      (a : ℝ) * idOutProb W Q₁ D + (b : ℝ) * idOutProb W Q₂ D := by
  rw [idOutProb_def, idOutProb_def, idOutProb_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmix : (channelOutputPMF (Q₁.mix hab Q₂) (dmcExtend n W) y).toReal =
      (a : ℝ) * (channelOutputPMF Q₁ (dmcExtend n W) y).toReal +
        (b : ℝ) * (channelOutputPMF Q₂ (dmcExtend n W) y).toReal := by
    rw [channelOutputPMF_mix_left, PMF.mix_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ((channelOutputPMF Q₁ (dmcExtend n W)).apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ((channelOutputPMF Q₂ (dmcExtend n W)).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  by_cases hy : y ∈ D <;> simp [hy, hmix]

/-- Output event probability under a uniform input distribution on a nonempty finite set
`A : Finset (Fin n → X)` equals the arithmetic mean over `x ∈ A`. -/
theorem idOutProb_uniform_finset [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    {A : Finset (Fin n → X)} (hA : A.Nonempty) (D : Set (Fin n → Y)) :
    idOutProb W (uniformFinsetPMF A hA) D =
      (∑ x ∈ A, idOutProb W (PMF.pure x) D) / (A.card : ℝ) := by
  rw [idOutProb_def]
  have hrow : ∀ y : Fin n → Y,
      D.indicator (fun z ↦ (channelOutputPMF (uniformFinsetPMF A hA) (dmcExtend n W) z).toReal) y =
        (∑ x ∈ A, D.indicator (fun z ↦ (dmcExtend n W x z).toReal) y) / (A.card : ℝ) := fun y ↦ by
    by_cases hy : y ∈ D
    · simp [hy, toReal_channelOutputPMF_uniformFinsetPMF]
    · simp [hy]
  simp_rw [hrow, ← Finset.sum_div, Finset.sum_comm (s := Finset.univ) (t := A)]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ (idOutProb_pure_eq_sum W x D).symm

/-- Output probability of a finite set coerced from `S : Finset (Fin n → Y)`. -/
theorem idOutProb_coe_finset (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (S : Finset (Fin n → Y)) :
    idOutProb W Q (S : Set (Fin n → Y)) =
      ∑ y ∈ S, (channelOutputPMF Q (dmcExtend n W) y).toReal := by
  rw [idOutProb_def, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun y hy ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hy) _
  · intro y _ hy
    exact Set.indicator_of_notMem (Finset.mem_coe.not.mpr hy) _

end IdOutProb

/-! ### Randomized identification codes and error bounds -/

section IdentificationCodes

variable {X Y : Type*}

/-- Randomized `(n, N)` identification code for a discrete channel from `X` to `Y`, consisting
of a randomized encoder `Fin N → PMF (Fin n → X)` and a family of decoding acceptance sets
`Fin N → Set (Fin n → Y)` (not required to be pairwise disjoint). -/
@[ext]
structure IdentificationCode (X Y : Type*) (n N : ℕ) where
  /-- Randomized encoder assigning an `n`-letter input distribution to each message `i : Fin N`. -/
  encoder : Fin N → PMF (Fin n → X)
  /-- Decoding acceptance region in `Fin n → Y` for each identity `i : Fin N`. -/
  decoder : Fin N → Set (Fin n → Y)

/-- Restrict an `(n, N)` identification code along an injection `ι : Fin M ↪ Fin N`. -/
def IdentificationCode.restrict {n N : ℕ} (C : IdentificationCode X Y n N) {M : ℕ}
    (ι : Fin M ↪ Fin N) : IdentificationCode X Y n M where
  encoder i := C.encoder (ι i)
  decoder i := C.decoder (ι i)

/-- Definitional unfolding of `IdentificationCode.restrict`. -/
lemma IdentificationCode.restrict_def {n N : ℕ} (C : IdentificationCode X Y n N) {M : ℕ}
    (ι : Fin M ↪ Fin N) :
    C.restrict ι = { encoder := fun i ↦ C.encoder (ι i), decoder := fun i ↦ C.decoder (ι i) } := by
  rfl

/-- Encoder evaluation on a restricted identification code. -/
@[simp, grind =]
theorem IdentificationCode.restrict_encoder {n N : ℕ} (C : IdentificationCode X Y n N) {M : ℕ}
    (ι : Fin M ↪ Fin N) (i : Fin M) : (C.restrict ι).encoder i = C.encoder (ι i) := by
  rfl

/-- Decoder evaluation on a restricted identification code. -/
@[simp, grind =]
theorem IdentificationCode.restrict_decoder {n N : ℕ} (C : IdentificationCode X Y n N) {M : ℕ}
    (ι : Fin M ↪ Fin N) (i : Fin M) : (C.restrict ι).decoder i = C.decoder (ι i) := by
  rfl

section ErrorBounded

variable [Fintype Y]

/-- An `(n, N)` identification code `C` is `(λ₁, λ₂)`-error-bounded on channel `W` if every
missed-detection probability is at most `λ₁` and every false-alarm probability (`i ≠ j`) is at
most `λ₂`. -/
def IdentificationCode.IsErrorBounded (W : DiscreteChannel X Y) {n N : ℕ}
    (C : IdentificationCode X Y n N) (lam₁ lam₂ : ℝ) : Prop :=
  (∀ i : Fin N, idOutProb W (C.encoder i) (C.decoder i)ᶜ ≤ lam₁) ∧
    (∀ i j : Fin N, i ≠ j → idOutProb W (C.encoder i) (C.decoder j) ≤ lam₂)

/-- Definitional unfolding of `IdentificationCode.IsErrorBounded`. -/
lemma IdentificationCode.isErrorBounded_def (W : DiscreteChannel X Y) {n N : ℕ}
    (C : IdentificationCode X Y n N) (lam₁ lam₂ : ℝ) :
    C.IsErrorBounded W lam₁ lam₂ =
      ((∀ i : Fin N, idOutProb W (C.encoder i) (C.decoder i)ᶜ ≤ lam₁) ∧
        (∀ i j : Fin N, i ≠ j → idOutProb W (C.encoder i) (C.decoder j) ≤ lam₂)) := by
  rfl

/-- Equivalence characterization of `IdentificationCode.IsErrorBounded`. -/
@[simp, grind =]
theorem IdentificationCode.isErrorBounded_iff {W : DiscreteChannel X Y} {n N : ℕ}
    {C : IdentificationCode X Y n N} {lam₁ lam₂ : ℝ} :
    C.IsErrorBounded W lam₁ lam₂ ↔
      (∀ i : Fin N, idOutProb W (C.encoder i) (C.decoder i)ᶜ ≤ lam₁) ∧
        (∀ i j : Fin N, i ≠ j → idOutProb W (C.encoder i) (C.decoder j) ≤ lam₂) := by
  rw [IdentificationCode.isErrorBounded_def]

/-- Error bounds weaken monotonically under larger error thresholds `lam₁ ≤ lam₁'` and
`lam₂ ≤ lam₂'`. -/
theorem IdentificationCode.IsErrorBounded.mono {W : DiscreteChannel X Y} {n N : ℕ}
    {C : IdentificationCode X Y n N} {lam₁ lam₁' lam₂ lam₂' : ℝ}
    (hC : C.IsErrorBounded W lam₁ lam₂) (h₁ : lam₁ ≤ lam₁') (h₂ : lam₂ ≤ lam₂') :
    C.IsErrorBounded W lam₁' lam₂' :=
  ⟨fun i ↦ (hC.1 i).trans h₁, fun i j hij ↦ (hC.2 i j hij).trans h₂⟩

/-- Restricting an error-bounded identification code along an embedding preserves the error
bounds. -/
theorem IdentificationCode.IsErrorBounded.restrict {W : DiscreteChannel X Y} {n N : ℕ}
    {C : IdentificationCode X Y n N} {lam₁ lam₂ : ℝ} (hC : C.IsErrorBounded W lam₁ lam₂)
    {M : ℕ} (ι : Fin M ↪ Fin N) : (C.restrict ι).IsErrorBounded W lam₁ lam₂ :=
  ⟨fun i ↦ hC.1 (ι i), fun i j hij ↦ hC.2 (ι i) (ι j) (ι.injective.ne hij)⟩

/-- Any `(n, N)` code with `N ≤ 1` and full acceptance regions `Set.univ` is `(λ₁, λ₂)`-
error-bounded for every `λ₁ ≥ 0` and every `λ₂ : ℝ`. -/
theorem IdentificationCode.IsErrorBounded.of_le_one (W : DiscreteChannel X Y) {n N : ℕ}
    (hN : N ≤ 1) (Q : Fin N → PMF (Fin n → X)) {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) (lam₂ : ℝ) :
    ({ encoder := Q, decoder := fun _ ↦ Set.univ } :
      IdentificationCode X Y n N).IsErrorBounded W lam₁ lam₂ := by
  have hsub : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr hN
  refine ⟨fun i ↦ ?_, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  simpa using h₁

/-- On a nonempty input alphabet, a trivial error-bounded identification code of size `N ≤ 1`
always exists whenever `0 ≤ lam₁`. -/
theorem IdentificationCode.exists_isErrorBounded_of_le_one [Nonempty X] (W : DiscreteChannel X Y)
    (n : ℕ) {N : ℕ} (hN : N ≤ 1) {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) (lam₂ : ℝ) :
    ∃ C : IdentificationCode X Y n N, C.IsErrorBounded W lam₁ lam₂ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨{ encoder := fun _ ↦ PMF.pure (fun _ ↦ x₀), decoder := fun _ ↦ Set.univ },
    IdentificationCode.IsErrorBounded.of_le_one W hN _ h₁ lam₂⟩

/-- On a subsingleton message type `Fin N`, Type II error is vacuous. -/
theorem IdentificationCode.isErrorBounded_of_subsingleton {W : DiscreteChannel X Y} {n N : ℕ}
    [Subsingleton (Fin N)] {C : IdentificationCode X Y n N} {lam₁ : ℝ}
    (h₁ : ∀ i : Fin N, idOutProb W (C.encoder i) (C.decoder i)ᶜ ≤ lam₁) (lam₂ : ℝ) :
    C.IsErrorBounded W lam₁ lam₂ :=
  ⟨h₁, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩

/-- Whenever `lam₁ + lam₂ < 1`, the decoder family of any `(lam₁, lam₂)`-error-bounded
identification code must be injective. -/
theorem IdentificationCode.IsErrorBounded.decoder_injective {W : DiscreteChannel X Y} {n N : ℕ}
    {C : IdentificationCode X Y n N} {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1)
    (hC : C.IsErrorBounded W lam₁ lam₂) : Function.Injective C.decoder := by
  intro i j hij
  by_contra hne
  have h1 : idOutProb W (C.encoder i) (C.decoder i)ᶜ ≤ lam₁ := hC.1 i
  have h2 : idOutProb W (C.encoder i) (C.decoder i) ≤ lam₂ := by
    rw [hij]; exact hC.2 i j hne
  linarith [idOutProb_add_compl W (C.encoder i) (C.decoder i)]

/-- Whenever `lam₁ + lam₂ < 1`, any `(lam₁, lam₂)`-error-bounded identification code has at most
`2 ^ (Fintype.card Y ^ n)` messages. -/
theorem IdentificationCode.IsErrorBounded.card_le_two_pow {W : DiscreteChannel X Y} {n N : ℕ}
    {C : IdentificationCode X Y n N} {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1)
    (hC : C.IsErrorBounded W lam₁ lam₂) : N ≤ 2 ^ (Fintype.card Y ^ n) := by
  classical
  have hle := Fintype.card_le_of_injective C.decoder (hC.decoder_injective hlam)
  simpa [Fintype.card_fin, Fintype.card_set, Fintype.card_fun] using hle

/-- On a `Subsingleton` input alphabet `X`, no `(lam₁, lam₂)`-error-bounded identification code
with `lam₁ + lam₂ < 1` can distinguish more than `1` message. -/
theorem IdentificationCode.IsErrorBounded.le_one_of_subsingleton_left [Subsingleton X]
    {W : DiscreteChannel X Y} {n N : ℕ} {C : IdentificationCode X Y n N} {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) (hC : C.IsErrorBounded W lam₁ lam₂) : N ≤ 1 := by
  by_contra hN
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have henc : C.encoder i = C.encoder j := by
    ext x
    have hi : C.encoder i = PMF.pure x := by
      ext x'
      rw [Subsingleton.elim x' x, PMF.pure_apply_self]
      have h1 := (C.encoder i).tsum_coe
      rwa [tsum_eq_single x fun z hz ↦ absurd (Subsingleton.elim z x) hz] at h1
    have hj : C.encoder j = PMF.pure x := by
      ext x'
      rw [Subsingleton.elim x' x, PMF.pure_apply_self]
      have h1 := (C.encoder j).tsum_coe
      rwa [tsum_eq_single x fun z hz ↦ absurd (Subsingleton.elim z x) hz] at h1
    rw [hi, hj]
  have hmiss : idOutProb W (C.encoder i) (C.decoder j)ᶜ ≤ lam₁ := by
    rw [henc]; exact hC.1 j
  have hfa : idOutProb W (C.encoder i) (C.decoder j) ≤ lam₂ := hC.2 i j hij
  linarith [idOutProb_add_compl W (C.encoder i) (C.decoder j)]

/-- On a `Subsingleton` output alphabet `Y`, no `(lam₁, lam₂)`-error-bounded identification code
with `lam₁ + lam₂ < 1` can distinguish more than `1` message. -/
theorem IdentificationCode.IsErrorBounded.le_one_of_subsingleton_right [Subsingleton Y]
    {W : DiscreteChannel X Y} {n N : ℕ} {C : IdentificationCode X Y n N} {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) (hC : C.IsErrorBounded W lam₁ lam₂) : N ≤ 1 := by
  by_contra hN
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hdec : C.decoder i = ∅ ∨ C.decoder i = Set.univ := by
    by_cases hne : (C.decoder i).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      exact Or.inr (Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y y₀ ▸ hy₀)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  rcases hdec with hdec | hdec
  · have h1 : (1 : ℝ) ≤ lam₁ := by simpa [hdec] using hC.1 i
    have h2' : (0 : ℝ) ≤ lam₂ := by simpa [hdec] using hC.2 j i hij.symm
    linarith
  · have h1 : (0 : ℝ) ≤ lam₁ := by simpa [hdec] using hC.1 i
    have h2' : (1 : ℝ) ≤ lam₂ := by simpa [hdec] using hC.2 j i hij.symm
    linarith

end ErrorBounded

end IdentificationCodes

/-! ### Maximum code size, achievable identification rates, and identification capacity -/

section AchievableRatesAndCapacity

variable {X Y : Type*} [Fintype Y]

/-- Maximum number of messages `N` identifiable over `n` uses of `W` with Type I error at most
`lam₁` and Type II error at most `lam₂`. -/
def maxIdCodeSize (W : DiscreteChannel X Y) (n : ℕ) (lam₁ lam₂ : ℝ) : ℕ :=
  sSup {N : ℕ | ∃ C : IdentificationCode X Y n N, C.IsErrorBounded W lam₁ lam₂}

/-- Definitional unfolding of `maxIdCodeSize`. -/
lemma maxIdCodeSize_def (W : DiscreteChannel X Y) (n : ℕ) (lam₁ lam₂ : ℝ) :
    maxIdCodeSize W n lam₁ lam₂ =
      sSup {N : ℕ | ∃ C : IdentificationCode X Y n N, C.IsErrorBounded W lam₁ lam₂} := by
  rfl

private lemma idCodeSizes_nonempty (W : DiscreteChannel X Y) (n : ℕ) (lam₁ lam₂ : ℝ) :
    {N : ℕ | ∃ C : IdentificationCode X Y n N, C.IsErrorBounded W lam₁ lam₂}.Nonempty :=
  ⟨0, ⟨{ encoder := Fin.elim0, decoder := Fin.elim0 },
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩⟩

/-- When `lam₁ + lam₂ < 1`, the set of achievable `(n, N)` identification code sizes is bounded
above by `2 ^ (Fintype.card Y ^ n)`. -/
theorem bddAbove_idCodeSizes (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) :
    BddAbove {N : ℕ | ∃ C : IdentificationCode X Y n N, C.IsErrorBounded W lam₁ lam₂} :=
  ⟨2 ^ (Fintype.card Y ^ n), fun _ ⟨_, hC⟩ ↦ hC.card_le_two_pow hlam⟩

/-- Every `(lam₁, lam₂)`-error-bounded identification code with `lam₁ + lam₂ < 1` satisfies
`N ≤ maxIdCodeSize W n lam₁ lam₂`. -/
theorem le_maxIdCodeSize {W : DiscreteChannel X Y} {n N : ℕ} {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) (C : IdentificationCode X Y n N)
    (hC : C.IsErrorBounded W lam₁ lam₂) : N ≤ maxIdCodeSize W n lam₁ lam₂ :=
  le_csSup (bddAbove_idCodeSizes W n hlam) ⟨C, hC⟩

/-- Upper cardinality bound `maxIdCodeSize W n lam₁ lam₂ ≤ 2 ^ (Fintype.card Y ^ n)` whenever
`lam₁ + lam₂ < 1`. -/
theorem maxIdCodeSize_le_two_pow (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) : maxIdCodeSize W n lam₁ lam₂ ≤ 2 ^ (Fintype.card Y ^ n) :=
  csSup_le (idCodeSizes_nonempty W n lam₁ lam₂) fun _ ⟨_, hC⟩ ↦ hC.card_le_two_pow hlam

/-- Attainment of `maxIdCodeSize W n lam₁ lam₂` whenever `lam₁ + lam₂ < 1`. -/
theorem exists_code_maxIdCodeSize (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) :
    ∃ C : IdentificationCode X Y n (maxIdCodeSize W n lam₁ lam₂),
      C.IsErrorBounded W lam₁ lam₂ :=
  Nat.sSup_mem (idCodeSizes_nonempty W n lam₁ lam₂) (bddAbove_idCodeSizes W n hlam)

/-- On a nonempty input alphabet with `0 ≤ lam₁` and `lam₁ + lam₂ < 1`, at least `1` message is
identifiable. -/
theorem one_le_maxIdCodeSize [Nonempty X] (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 ≤ lam₁) (hlam : lam₁ + lam₂ < 1) : 1 ≤ maxIdCodeSize W n lam₁ lam₂ := by
  obtain ⟨C, hC⟩ := IdentificationCode.exists_isErrorBounded_of_le_one W n le_rfl h₁ lam₂
  exact le_maxIdCodeSize hlam C hC

/-- Monotonicity of `maxIdCodeSize` in the error bounds `lam₁ ≤ lam₁'`, `lam₂ ≤ lam₂'` when
`lam₁' + lam₂' < 1`. -/
theorem maxIdCodeSize_mono (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₁' lam₂ lam₂' : ℝ}
    (h₁ : lam₁ ≤ lam₁') (h₂ : lam₂ ≤ lam₂') (hlam' : lam₁' + lam₂' < 1) :
    maxIdCodeSize W n lam₁ lam₂ ≤ maxIdCodeSize W n lam₁' lam₂' := by
  refine csSup_le (idCodeSizes_nonempty W n lam₁ lam₂) ?_
  rintro N ⟨C, hC⟩
  exact le_maxIdCodeSize hlam' C (hC.mono h₁ h₂)

/-- A nonnegative real number `R` is an *achievable identification rate* for `W` if for every
`lam₁, lam₂ > 0` and every slack `γ > 0`, for all sufficiently large blocklengths `n`, there exists
an `(n, N)` identification code with `(lam₁, lam₂)` error bounds and
`(2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ Real.logb 2 N`. -/
def IsAchievableIdRate (W : DiscreteChannel X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ lam₁ > 0, ∀ lam₂ > 0, ∀ γ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
    ∃ N : ℕ, ∃ C : IdentificationCode X Y n N,
      (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ Real.logb 2 (N : ℝ) ∧ C.IsErrorBounded W lam₁ lam₂

/-- Definitional unfolding of `IsAchievableIdRate`. -/
lemma isAchievableIdRate_def (W : DiscreteChannel X Y) (R : ℝ) :
    IsAchievableIdRate W R =
      (0 ≤ R ∧ ∀ lam₁ > 0, ∀ lam₂ > 0, ∀ γ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
        ∃ N : ℕ, ∃ C : IdentificationCode X Y n N,
          (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ Real.logb 2 (N : ℝ) ∧
            C.IsErrorBounded W lam₁ lam₂) := by
  rfl

/-- Equivalence characterization of `IsAchievableIdRate`. -/
@[simp, grind =]
theorem isAchievableIdRate_iff {W : DiscreteChannel X Y} {R : ℝ} :
    IsAchievableIdRate W R ↔
      0 ≤ R ∧ ∀ lam₁ > 0, ∀ lam₂ > 0, ∀ γ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
        ∃ N : ℕ, ∃ C : IdentificationCode X Y n N,
          (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ Real.logb 2 (N : ℝ) ∧
            C.IsErrorBounded W lam₁ lam₂ := by
  rw [isAchievableIdRate_def]

private lemma rpow_le_logb_iff_rpow_rpow_le (x : ℝ) (N : ℕ) :
    (2 : ℝ) ^ x ≤ Real.logb 2 (N : ℝ) ↔ (2 : ℝ) ^ ((2 : ℝ) ^ x) ≤ (N : ℝ) := by
  have hx_pos : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [CharP.cast_eq_zero, Real.logb_zero, hx_pos.not_ge, false_iff, not_le]
    exact lt_trans zero_lt_one (Real.one_lt_rpow (by norm_num) hx_pos)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hN_pos]

/-- Equivalent double-exponential size formulation of `IsAchievableIdRate`. -/
theorem isAchievableIdRate_iff_rpow {W : DiscreteChannel X Y} {R : ℝ} :
    IsAchievableIdRate W R ↔
      0 ≤ R ∧ ∀ lam₁ > 0, ∀ lam₂ > 0, ∀ γ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
        ∃ N : ℕ, ∃ C : IdentificationCode X Y n N,
          (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (R - γ))) ≤ (N : ℝ) ∧
            C.IsErrorBounded W lam₁ lam₂ := by
  simp only [isAchievableIdRate_iff, rpow_le_logb_iff_rpow_rpow_le]

/-- Equivalent `maxIdCodeSize` formulation of `IsAchievableIdRate`. -/
theorem isAchievableIdRate_iff_maxIdCodeSize {W : DiscreteChannel X Y} {R : ℝ} :
    IsAchievableIdRate W R ↔
      0 ≤ R ∧ ∀ lam₁ > 0, ∀ lam₂ > 0, lam₁ + lam₂ < 1 → ∀ γ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
        (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ Real.logb 2 (maxIdCodeSize W n lam₁ lam₂ : ℝ) := by
  refine ⟨fun ⟨hR0, h⟩ ↦ ⟨hR0, fun lam₁ h1 lam₂ h2 hlam γ hγ ↦ ?_⟩,
      fun ⟨hR0, h⟩ ↦ ⟨hR0, fun lam₁ h1 lam₂ h2 γ hγ ↦ ?_⟩⟩
  · filter_upwards [h lam₁ h1 lam₂ h2 γ hγ] with n ⟨N, C, hN, hC⟩
    have hN2 : (2 : ℝ) ^ ((n : ℝ) * (R - γ)) > 0 := by positivity
    have hlog_pos : 0 < Real.logb 2 (N : ℝ) := hN2.trans_le hN
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      simp [hN0] at hlog_pos
    have hle : N ≤ maxIdCodeSize W n lam₁ lam₂ := le_maxIdCodeSize hlam C hC
    have hleR : (N : ℝ) ≤ (maxIdCodeSize W n lam₁ lam₂ : ℝ) := Nat.cast_le.mpr hle
    exact hN.trans (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hN_pos) hleR)
  · let l₁ := min lam₁ (1 / 4)
    let l₂ := min lam₂ (1 / 4)
    have hl1 : 0 < l₁ := lt_min h1 (by norm_num)
    have hl2 : 0 < l₂ := lt_min h2 (by norm_num)
    have hl12 : l₁ + l₂ < 1 := by linarith [min_le_right lam₁ (1 / 4), min_le_right lam₂ (1 / 4)]
    filter_upwards [h l₁ hl1 l₂ hl2 hl12 γ hγ] with n hn
    obtain ⟨C, hC⟩ := exists_code_maxIdCodeSize W n hl12
    exact ⟨maxIdCodeSize W n l₁ l₂, C, hn,
      hC.mono (min_le_left _ _) (min_le_left _ _)⟩

/-- Downward monotonicity of achievable identification rates (`0 ≤ R' ≤ R`). -/
theorem IsAchievableIdRate.mono {W : DiscreteChannel X Y} {R R' : ℝ} (hR' : 0 ≤ R')
    (hRR' : R' ≤ R) (hR : IsAchievableIdRate W R) : IsAchievableIdRate W R' := by
  refine ⟨hR', fun lam₁ h1 lam₂ h2 γ hγ ↦ ?_⟩
  filter_upwards [hR.2 lam₁ h1 lam₂ h2 γ hγ] with n ⟨N, C, hN, hC⟩
  refine ⟨N, C, le_trans ?_ hN, hC⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hRR' γ) (Nat.cast_nonneg n))

/-- Every achievable identification rate is bounded above by `Real.logb 2 (Fintype.card Y)`. -/
theorem IsAchievableIdRate.le_logb_card_right {W : DiscreteChannel X Y} {R : ℝ}
    (hR : IsAchievableIdRate W R) : R ≤ Real.logb 2 (Fintype.card Y) := by
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hsum : (1 / 4 : ℝ) + 1 / 4 < 1 := by norm_num
  have hev := (hR.2 (1 / 4) h14 (1 / 4) h14 γ hγ).and (Filter.eventually_ge_atTop 1)
  obtain ⟨n, ⟨N, C, hN, hC⟩, hn1⟩ := hev.exists
  have hN_card : N ≤ 2 ^ (Fintype.card Y ^ n) := hC.card_le_two_pow hsum
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (R - γ)) := by positivity
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    have hle1 : N ≤ 1 := by omega
    have hlog0 : Real.logb 2 (N : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> simp
    linarith
  have hY_pos : 1 ≤ Fintype.card Y := by
    by_contra h0
    have hY0 : Fintype.card Y = 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hpow0 : Fintype.card Y ^ n = 0 := by simp [hY0, hn0]
    rw [hpow0, pow_zero] at hN_card
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hY_real_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by positivity
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (Fintype.card Y ^ n) := by exact_mod_cast hN_card
  have hlog_le : Real.logb 2 (N : ℝ) ≤ ((Fintype.card Y : ℝ) ^ n) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hN_pos]
    exact hN_le_pow.trans_eq (by rw [← Real.rpow_natCast]; norm_cast)
  have hY_rpow : (Fintype.card Y : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card Y)) := by
    calc
      (Fintype.card Y : ℝ) ^ n = (Fintype.card Y : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ = ((2 : ℝ) ^ Real.logb 2 (Fintype.card Y)) ^ (n : ℝ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hY_real_pos]
      _ = (2 : ℝ) ^ (Real.logb 2 (Fintype.card Y) * (n : ℝ)) :=
            (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card Y)) := by rw [mul_comm]
  have hlexp : (n : ℝ) * (R - γ) ≤ (n : ℝ) * Real.logb 2 (Fintype.card Y) := by
    rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    exact hN.trans (hlog_le.trans_eq hY_rpow)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  linarith [le_of_mul_le_mul_left hlexp hn_pos]

/-- On a `Subsingleton` input alphabet `X`, no identification rate is achievable. -/
theorem not_isAchievableIdRate_of_subsingleton_left [Subsingleton X] (W : DiscreteChannel X Y)
    (R : ℝ) : ¬ IsAchievableIdRate W R := by
  intro hR
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hsum : (1 / 4 : ℝ) + 1 / 4 < 1 := by norm_num
  obtain ⟨n, ⟨N, C, hN, hC⟩⟩ := (hR.2 (1 / 4) h14 (1 / 4) h14 1 zero_lt_one).exists
  have hle1 : N ≤ 1 := hC.le_one_of_subsingleton_left hsum
  have hlog0 : Real.logb 2 (N : ℝ) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (R - 1)) := by positivity
  linarith

/-- On a `Subsingleton` output alphabet `Y`, no identification rate is achievable. -/
theorem not_isAchievableIdRate_of_subsingleton_right [Subsingleton Y] (W : DiscreteChannel X Y)
    (R : ℝ) : ¬ IsAchievableIdRate W R := by
  intro hR
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hsum : (1 / 4 : ℝ) + 1 / 4 < 1 := by norm_num
  obtain ⟨n, ⟨N, C, hN, hC⟩⟩ := (hR.2 (1 / 4) h14 (1 / 4) h14 1 zero_lt_one).exists
  have hle1 : N ≤ 1 := hC.le_one_of_subsingleton_right hsum
  have hlog0 : Real.logb 2 (N : ℝ) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (R - 1)) := by positivity
  linarith

/-- Identification capacity `C_ID(W)` of a discrete channel `W`, defined as the supremum of all
achievable identification rates. -/
def idCapacity (W : DiscreteChannel X Y) : ℝ :=
  sSup {R : ℝ | IsAchievableIdRate W R}

/-- Definitional unfolding of `idCapacity`. -/
lemma idCapacity_def (W : DiscreteChannel X Y) :
    idCapacity W = sSup {R : ℝ | IsAchievableIdRate W R} := by
  rfl

/-- The set of achievable identification rates is bounded above by `Real.logb 2 (Fintype.card Y)`.
-/
theorem bddAbove_isAchievableIdRate (W : DiscreteChannel X Y) :
    BddAbove {R : ℝ | IsAchievableIdRate W R} :=
  ⟨Real.logb 2 (Fintype.card Y), fun _ hR ↦ hR.le_logb_card_right⟩

/-- Every achievable identification rate is at most `idCapacity W`. -/
theorem IsAchievableIdRate.le_idCapacity {W : DiscreteChannel X Y} {R : ℝ}
    (hR : IsAchievableIdRate W R) : R ≤ idCapacity W :=
  le_csSup (bddAbove_isAchievableIdRate W) hR

/-- Identification capacity is always nonnegative. -/
theorem idCapacity_nonneg (W : DiscreteChannel X Y) : 0 ≤ idCapacity W :=
  Real.sSup_nonneg fun _ hR ↦ hR.1

/-- Identification capacity never exceeds `Real.logb 2 (Fintype.card Y)`. -/
theorem idCapacity_le_logb_card_right (W : DiscreteChannel X Y) :
    idCapacity W ≤ Real.logb 2 (Fintype.card Y) := by
  by_cases hne : ({R : ℝ | IsAchievableIdRate W R}).Nonempty
  · exact csSup_le hne fun _ hR ↦ hR.le_logb_card_right
  · rw [idCapacity_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    rcases eq_or_ne (Fintype.card Y) 0 with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
      exact Real.logb_nonneg (by norm_num) h1

/-- Identification capacity vanishes on any `Subsingleton` input alphabet `X`. -/
@[simp]
theorem idCapacity_eq_zero_of_subsingleton_left [Subsingleton X] (W : DiscreteChannel X Y) :
    idCapacity W = 0 := by
  have hempty : {R : ℝ | IsAchievableIdRate W R} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦ not_isAchievableIdRate_of_subsingleton_left W R hR
  rw [idCapacity_def, hempty, Real.sSup_empty]

/-- Identification capacity vanishes on any `Subsingleton` output alphabet `Y`. -/
@[simp]
theorem idCapacity_eq_zero_of_subsingleton_right [Subsingleton Y] (W : DiscreteChannel X Y) :
    idCapacity W = 0 := by
  have hempty : {R : ℝ | IsAchievableIdRate W R} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦
      not_isAchievableIdRate_of_subsingleton_right W R hR
  rw [idCapacity_def, hempty, Real.sSup_empty]

end AchievableRatesAndCapacity

/-! ### Concrete non-degenerate witnesses on `binarySymmetricChannel 0` -/

section BinarySymmetricChannelWitness

/-- The `n`-fold memoryless extension of the noiseless binary channel `binarySymmetricChannel 0`
maps every input word `x` to `PMF.pure x`. -/
theorem dmcExtend_binarySymmetricChannel_zero (n : ℕ) (x : Fin n → Bool) :
    dmcExtend n (binarySymmetricChannel 0 le_rfl zero_le_one) x = PMF.pure x := by
  classical
  ext y
  rw [dmcExtend_apply, PMF.pi_apply, PMF.pure_apply]
  by_cases hy : y = x
  · subst hy
    simp [binarySymmetricChannel_apply]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ x i := by
      by_contra h; exact hy (funext fun i ↦ by by_contra h'; exact h ⟨i, h'⟩)
    split_ifs
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [binarySymmetricChannel_apply, hi]

/-- Output event probability of `D` under `PMF.pure x` across `binarySymmetricChannel 0` equals
`D.indicator (fun _ ↦ 1) x`. -/
theorem idOutProb_binarySymmetricChannel_zero_pure (n : ℕ) (x : Fin n → Bool)
    (D : Set (Fin n → Bool)) :
    idOutProb (binarySymmetricChannel 0 le_rfl zero_le_one) (PMF.pure x) D =
      D.indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [idOutProb_pure_eq_sum]
  simp_rw [dmcExtend_binarySymmetricChannel_zero]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x ∈ D <;> simp [PMF.pure_apply, hx]
  · intro y _ hy
    simp [PMF.pure_apply, hy]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

/-- Output event probability of `(B : Set (Fin n → Bool))` under a uniform distribution on a
nonempty `A : Finset (Fin n → Bool)` across `binarySymmetricChannel 0` equals `|A ∩ B| / |A|`. -/
theorem idOutProb_binarySymmetricChannel_zero_uniformFinset (n : ℕ) {A : Finset (Fin n → Bool)}
    (hA : A.Nonempty) (B : Finset (Fin n → Bool)) :
    idOutProb (binarySymmetricChannel 0 le_rfl zero_le_one) (uniformFinsetPMF A hA)
        (B : Set (Fin n → Bool)) =
      ((A ∩ B).card : ℝ) / (A.card : ℝ) := by
  rw [idOutProb_uniform_finset]
  simp_rw [idOutProb_binarySymmetricChannel_zero_pure]
  congr 1
  have hsum : (∑ x ∈ A, (B : Set (Fin n → Bool)).indicator (fun _ ↦ (1 : ℝ)) x) =
      ∑ x ∈ A, if x ∈ B then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ B <;> simp [hx]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Canonical deterministic `N = 2` identification code on `binarySymmetricChannel 0` at block
length `n`, sending constant `false` for `i = 0` and constant `true` for `i = 1`. -/
def bscZeroTwoCode (n : ℕ) : IdentificationCode Bool Bool n 2 where
  encoder i := PMF.pure fun _ ↦ decide (i = 1)
  decoder i := {fun _ ↦ decide (i = 1)}

/-- Definitional unfolding of `bscZeroTwoCode`. -/
lemma bscZeroTwoCode_def (n : ℕ) :
    bscZeroTwoCode n =
      { encoder := fun i ↦ PMF.pure fun _ ↦ decide (i = 1)
        decoder := fun i ↦ {fun _ ↦ decide (i = 1)} } := by
  rfl

/-- For every block length `n ≥ 1`, `bscZeroTwoCode n` achieves `(0, 0)` error on
`binarySymmetricChannel 0`. -/
theorem bscZeroTwoCode_isErrorBounded {n : ℕ} (hn : 1 ≤ n) :
    (bscZeroTwoCode n).IsErrorBounded (binarySymmetricChannel 0 le_rfl zero_le_one) 0 0 := by
  rw [IdentificationCode.isErrorBounded_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [idOutProb_compl, bscZeroTwoCode_def, idOutProb_binarySymmetricChannel_zero_pure]
    simp
  · rw [bscZeroTwoCode_def, idOutProb_binarySymmetricChannel_zero_pure]
    have hne : (fun _ : Fin n ↦ decide (i = 1)) ≠ (fun _ : Fin n ↦ decide (j = 1)) := by
      intro heq
      have h0 := congrFun heq ⟨0, hn⟩
      fin_cases i <;> fin_cases j <;> simp_all
    simp [hne]

/-- Exact maximum `(0, 0)`-error identification code size at block length `n = 1` on
`binarySymmetricChannel 0` equals `2`. -/
theorem maxIdCodeSize_binarySymmetricChannel_zero_one :
    maxIdCodeSize (binarySymmetricChannel 0 le_rfl zero_le_one) 1 0 0 = 2 := by
  refine le_antisymm ?_
    (le_maxIdCodeSize (by norm_num) (bscZeroTwoCode 1) (bscZeroTwoCode_isErrorBounded le_rfl))
  refine csSup_le (idCodeSizes_nonempty _ 1 0 0) ?_
  rintro N ⟨C, hC⟩
  have hinj : ∃ f : Fin N → (Fin 1 → Bool), Function.Injective f := by
    choose f hf using fun i : Fin N ↦ (C.encoder i).support_nonempty
    refine ⟨f, fun i j hij ↦ ?_⟩
    by_contra hne
    have hpos : 0 < (C.encoder i (f i)).toReal :=
      ENNReal.toReal_pos (hf i) ((C.encoder i).apply_ne_top (f i))
    have hi_not_j : f i ∉ C.decoder j := by
      intro hj
      have hfa : (C.encoder i (f i)).toReal ≤
          idOutProb (binarySymmetricChannel 0 le_rfl zero_le_one)
            (C.encoder i) (C.decoder j) := by
        rw [idOutProb_eq_sum_encoder]
        refine Finset.single_le_sum (fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (idOutProb_nonneg _ _ _))
            (Finset.mem_univ (f i)) |>.trans_eq' ?_
        rw [idOutProb_binarySymmetricChannel_zero_pure, Set.indicator_of_mem hj, mul_one]
      linarith [hC.2 i j hne]
    have hj_mem : f j ∈ C.decoder j := by
      by_contra hnot
      have hposj : 0 < (C.encoder j (f j)).toReal :=
        ENNReal.toReal_pos (hf j) ((C.encoder j).apply_ne_top (f j))
      have hmiss : (C.encoder j (f j)).toReal ≤
          idOutProb (binarySymmetricChannel 0 le_rfl zero_le_one)
            (C.encoder j) (C.decoder j)ᶜ := by
        rw [idOutProb_eq_sum_encoder]
        refine Finset.single_le_sum (fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (idOutProb_nonneg _ _ _))
            (Finset.mem_univ (f j)) |>.trans_eq' ?_
        rw [idOutProb_binarySymmetricChannel_zero_pure, Set.indicator_of_mem hnot, mul_one]
      linarith [hC.1 j]
    exact hi_not_j (hij ▸ hj_mem)
  obtain ⟨f, hf⟩ := hinj
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fin, Fintype.card_fun] using hcard

private def bscTwoPairFinset (i : Fin 6) : Finset (Fin 2 → Bool) :=
  let w00 : Fin 2 → Bool := ![false, false]
  let w01 : Fin 2 → Bool := ![false, true]
  let w10 : Fin 2 → Bool := ![true, false]
  let w11 : Fin 2 → Bool := ![true, true]
  match i with
  | ⟨0, _⟩ => {w00, w01}
  | ⟨1, _⟩ => {w00, w10}
  | ⟨2, _⟩ => {w00, w11}
  | ⟨3, _⟩ => {w01, w10}
  | ⟨4, _⟩ => {w01, w11}
  | ⟨5, _⟩ => {w10, w11}

private lemma bscTwoPairFinset_card : ∀ i : Fin 6, (bscTwoPairFinset i).card = 2 := by
  decide

private lemma bscTwoPairFinset_nonempty (i : Fin 6) : (bscTwoPairFinset i).Nonempty :=
  Finset.card_pos.mp (by rw [bscTwoPairFinset_card i]; omega)

private lemma bscTwoPairFinset_inter_card_le :
    ∀ i j : Fin 6, i ≠ j → (bscTwoPairFinset i ∩ bscTwoPairFinset j).card ≤ 1 := by
  decide

/-- Explicit randomized `(2, 6)` identification code on `binarySymmetricChannel 0` whose
message count `6` exceeds the deterministic block-code bound `2 ^ 2 = 4`. -/
def bscZeroPairCode : IdentificationCode Bool Bool 2 6 where
  encoder i := uniformFinsetPMF (bscTwoPairFinset i) (bscTwoPairFinset_nonempty i)
  decoder i := (bscTwoPairFinset i : Set (Fin 2 → Bool))

/-- `bscZeroPairCode` achieves error `(0, 1 / 2)` on `binarySymmetricChannel 0` (with
`0 + 1 / 2 < 1`). -/
theorem bscZeroPairCode_isErrorBounded :
    bscZeroPairCode.IsErrorBounded (binarySymmetricChannel 0 le_rfl zero_le_one) 0 (1 / 2) := by
  rw [IdentificationCode.isErrorBounded_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have henc : bscZeroPairCode.encoder i =
        uniformFinsetPMF (bscTwoPairFinset i) (bscTwoPairFinset_nonempty i) := rfl
    have hdec : bscZeroPairCode.decoder i = (bscTwoPairFinset i : Set (Fin 2 → Bool)) := rfl
    rw [idOutProb_compl, henc, hdec,
      idOutProb_binarySymmetricChannel_zero_uniformFinset, Finset.inter_self,
      bscTwoPairFinset_card i]
    norm_num
  · have henc : bscZeroPairCode.encoder i =
        uniformFinsetPMF (bscTwoPairFinset i) (bscTwoPairFinset_nonempty i) := rfl
    have hdec : bscZeroPairCode.decoder j = (bscTwoPairFinset j : Set (Fin 2 → Bool)) := rfl
    rw [henc, hdec, idOutProb_binarySymmetricChannel_zero_uniformFinset,
      bscTwoPairFinset_card i]
    have hle : ((bscTwoPairFinset i ∩ bscTwoPairFinset j).card : ℝ) ≤ 1 := by
      exact_mod_cast bscTwoPairFinset_inter_card_le i j hij
    linarith

/-- The randomized `(2, 6)` witness yields
`6 ≤ maxIdCodeSize (binarySymmetricChannel 0) 2 0 (1 / 2)`, strictly exceeding the deterministic
block-length-`2` capacity `2 ^ 2 = 4`. -/
theorem six_le_maxIdCodeSize_binarySymmetricChannel_zero_two :
    6 ≤ maxIdCodeSize (binarySymmetricChannel 0 le_rfl zero_le_one) 2 0 (1 / 2) :=
  le_maxIdCodeSize (by norm_num) bscZeroPairCode bscZeroPairCode_isErrorBounded

/-- Rate `0` is an achievable identification rate for `binarySymmetricChannel 0`, witnessed by
the `N = 2` code family `bscZeroTwoCode n`. -/
theorem isAchievableIdRate_zero_binarySymmetricChannel_zero :
    IsAchievableIdRate (binarySymmetricChannel 0 le_rfl zero_le_one) 0 := by
  rw [isAchievableIdRate_iff]
  refine ⟨le_rfl, fun lam₁ h1 lam₂ h2 γ hγ ↦ ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ⟨2, bscZeroTwoCode n, ?_, ?_⟩⟩
  · have hexp : (n : ℝ) * (0 - γ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
    have hpow : (2 : ℝ) ^ ((n : ℝ) * (0 - γ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hpow
  · exact (bscZeroTwoCode_isErrorBounded hn).mono h1.le h2.le

/-- Identification capacity of `binarySymmetricChannel 0` is bounded above by its Shannon
information capacity `infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one)`. -/
theorem idCapacity_binarySymmetricChannel_zero_le_infoCapacity :
    idCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) ≤
      infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) := by
  have hle := idCapacity_le_logb_card_right (binarySymmetricChannel 0 le_rfl zero_le_one)
  have hinfo : infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) = 1 := by
    rw [infoCapacity_binarySymmetricChannel, Real.qaryEntropyBase_def, Nat.cast_ofNat,
      Real.qaryEntropy_two]
    simp
  simpa [Fintype.card_bool, hinfo, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hle

end BinarySymmetricChannelWitness

end InformationTheory

end
