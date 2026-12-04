module

public import PaperLib.InformationTheory.ChannelCapacity.GeneralizedMutualInfo
public import PaperLib.InformationTheory.Entropy.SourceCoding

import PaperLib.Probability.Independence.KolmogorovWeakLaw
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random-Coding Achievability for Generalized Mutual Information

This module develops $n$-fold memoryless product Markov kernels `kernelPi`, deterministic
measurable block codes `MeasurableBlockCode`, measurable metric maximum-likelihood (`q`-ML)
decoders `metricMLDecoder`, operational rate and capacity definitions in nats, the non-asymptotic
random-coding bound, tie-preserving half-codebook expurgation, and Khinchin-$L^1$ WLLN
achievability of `gmi p W q` on arbitrary measurable output spaces.

## Main declarations

- `InformationTheory.kernelPi`, `InformationTheory.kernelPi_def`,
  `InformationTheory.kernelPi_apply`, `InformationTheory.isMarkovKernel_kernelPi`:
  $n$-fold memoryless product Markov kernel $W^n : X^n \leadsto Y^n$.
- `InformationTheory.MeasurableBlockCode`, `InformationTheory.kernelCodeWordError`,
  `InformationTheory.kernelAvgBlockError`, `InformationTheory.kernelMaxBlockError`:
  deterministic $(n, M)$ block codes with measurable decoders and block error probabilities.
- `InformationTheory.IsMetricMLDecoder`, `InformationTheory.isMetricMLDecoder_iff`,
  `InformationTheory.metricMLDecoder`, `InformationTheory.measurable_metricMLDecoder`,
  `InformationTheory.isMetricMLDecoder_metricMLDecoder`:
  metric maximum-likelihood ($q$-ML) decoding predicate and explicit measurable tie-breaking rule.
- `InformationTheory.IsKernelAchievableAvgRate`, `InformationTheory.IsKernelAchievableMaxRate`,
  `InformationTheory.IsMetricAchievableAvgRate`, `InformationTheory.IsMetricAchievableMaxRate`,
  `InformationTheory.operationalKernelAvgCapacity`,
  `InformationTheory.operationalKernelMaxCapacity`,
  `InformationTheory.operationalMetricAvgCapacity`,
  `InformationTheory.operationalMetricMaxCapacity`, `InformationTheory.channelInfoCapacityNats`:
  achievable rates in nats per channel use and operational/information capacities.
- `InformationTheory.exists_metricML_measurableBlockCode_avgBlockError_le`,
  `InformationTheory.exists_expurgated_metricML_measurableBlockCode_maxBlockError_le`,
  `InformationTheory.isMetricAchievableMaxRate_of_lt_gmiObjective`,
  `InformationTheory.isMetricAchievableMaxRate_of_lt_gmi`,
  `InformationTheory.isMetricAchievableAvgRate_of_lt_gmi`:
  random-coding bound, tie-preserving half-codebook expurgation, and operational achievability of
  `gmi p W q`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section MemorylessKernelAndCodes

section KernelPi

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma measurable_pi_kernel_eval (n : ℕ) (W : Kernel X Y) [IsMarkovKernel W] :
    Measurable fun x : Fin n → X ↦ Measure.pi fun i : Fin n ↦ W (x i) := by
  have hinf : Measurable fun x : Fin n → X ↦ Measure.infinitePi fun i : Fin n ↦ W (x i) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
    rintro S ⟨s, t, ht, rfl⟩
    simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
    have heq : (fun x : Fin n → X ↦
        Measure.infinitePi (fun i : Fin n ↦ W (x i)) ((s : Set (Fin n)).pi t)) =
        fun x ↦ ∏ i ∈ s, W (x i) (t i) := by
      ext x
      exact Measure.infinitePi_pi (fun i : Fin n ↦ W (x i)) (fun i _ ↦ ht i)
    rw [heq]
    exact Finset.measurable_prod s fun i _ ↦ (W.measurable_coe (ht i)).comp (measurable_pi_apply i)
  have heq : (fun x : Fin n → X ↦ Measure.pi fun i : Fin n ↦ W (x i)) =
      fun x ↦ Measure.infinitePi fun i ↦ W (x i) :=
    funext fun x ↦ (Measure.infinitePi_eq_pi (fun i ↦ W (x i))).symm
  rw [heq]
  exact hinf

/-- The $n$-fold memoryless product Markov kernel $W^n : X^n \leadsto Y^n$ associated to a
Markov kernel `W : Kernel X Y`. -/
def kernelPi (n : ℕ) (W : Kernel X Y) [IsMarkovKernel W] : Kernel (Fin n → X) (Fin n → Y) where
  toFun x := Measure.pi fun i : Fin n ↦ W (x i)
  measurable' := measurable_pi_kernel_eval n W

/-- Definitional unfolding of `kernelPi`. -/
theorem kernelPi_def (n : ℕ) (W : Kernel X Y) [IsMarkovKernel W] :
    (kernelPi n W : (Fin n → X) → Measure (Fin n → Y)) =
      fun x ↦ Measure.pi fun i : Fin n ↦ W (x i) := by
  rfl

/-- Application of `kernelPi n W` at an input word `x : Fin n → X`. -/
@[simp, grind =]
theorem kernelPi_apply (n : ℕ) (W : Kernel X Y) [IsMarkovKernel W] (x : Fin n → X) :
    kernelPi n W x = Measure.pi fun i : Fin n ↦ W (x i) := by
  rfl

/-- `kernelPi n W` is a Markov kernel. -/
instance isMarkovKernel_kernelPi (n : ℕ) (W : Kernel X Y) [IsMarkovKernel W] :
    IsMarkovKernel (kernelPi n W) :=
  ⟨fun x ↦ by rw [kernelPi_apply]; infer_instance⟩

end KernelPi

section BlockCodes

/-- Deterministic `(n, M)` block code for a measurable-output channel from `X` to `Y`, equipped
with a measurable decoder `(Fin n → Y) → Fin M`. -/
@[ext]
structure MeasurableBlockCode (X Y : Type*) [MeasurableSpace Y] (n M : ℕ) where
  /-- Block encoder mapping each message index `m : Fin M` to a length-`n` input codeword. -/
  encoder : Fin M → (Fin n → X)
  /-- Measurable block decoder mapping each received output word to a message estimate. -/
  decoder : (Fin n → Y) → Fin M
  /-- Measurability certificate for the block decoder. -/
  measurable_decoder : Measurable decoder

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Codeword decoding error probability `W^n (C.encoder m) {y | C.decoder y ≠ m}`. -/
def kernelCodeWordError (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) (m : Fin M) : ℝ :=
  (kernelPi n W (C.encoder m)).real {y : Fin n → Y | C.decoder y ≠ m}

/-- Definitional unfolding of `kernelCodeWordError`. -/
theorem kernelCodeWordError_def (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) (m : Fin M) :
    kernelCodeWordError W C m =
      (kernelPi n W (C.encoder m)).real {y : Fin n → Y | C.decoder y ≠ m} := by
  rfl

private lemma kernelCodeWordError_nonneg (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) (m : Fin M) :
    0 ≤ kernelCodeWordError W C m :=
  measureReal_nonneg

private lemma kernelCodeWordError_le_one (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) (m : Fin M) :
    kernelCodeWordError W C m ≤ 1 :=
  measureReal_le_one

/-- Uniform-message average block decoding error probability
`kernelAvgBlockError W C = (∑ m : Fin M, kernelCodeWordError W C m) / M`. -/
def kernelAvgBlockError (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) : ℝ :=
  (∑ m : Fin M, kernelCodeWordError W C m) / (M : ℝ)

/-- Definitional unfolding of `kernelAvgBlockError`. -/
theorem kernelAvgBlockError_def (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) :
    kernelAvgBlockError W C = (∑ m : Fin M, kernelCodeWordError W C m) / (M : ℝ) := by
  rfl

/-- Worst-case maximum block decoding error probability
`kernelMaxBlockError W C = sSup (Set.range (kernelCodeWordError W C))`. -/
def kernelMaxBlockError (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ kernelCodeWordError W C m)

/-- Definitional unfolding of `kernelMaxBlockError`. -/
theorem kernelMaxBlockError_def (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) :
    kernelMaxBlockError W C = sSup (Set.range fun m : Fin M ↦ kernelCodeWordError W C m) := by
  rfl

private lemma bddAbove_range_kernelCodeWordError (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) :
    BddAbove (Set.range fun m : Fin M ↦ kernelCodeWordError W C m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact kernelCodeWordError_le_one W C m⟩

private lemma kernelCodeWordError_le_kernelMaxBlockError (W : Kernel X Y) [IsMarkovKernel W]
    {n M : ℕ} (C : MeasurableBlockCode X Y n M) (m : Fin M) :
    kernelCodeWordError W C m ≤ kernelMaxBlockError W C :=
  le_csSup (bddAbove_range_kernelCodeWordError W C) ⟨m, rfl⟩

private lemma kernelMaxBlockError_le_iff (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) (hM : 0 < M) {ε : ℝ} :
    kernelMaxBlockError W C ≤ ε ↔ ∀ m : Fin M, kernelCodeWordError W C m ≤ ε := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [kernelMaxBlockError_def,
    csSup_le_iff (bddAbove_range_kernelCodeWordError W C) (Set.range_nonempty _),
    Set.forall_mem_range]

private lemma kernelAvgBlockError_nonneg (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) :
    0 ≤ kernelAvgBlockError W C := by
  rw [kernelAvgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ kernelCodeWordError_nonneg W C m)
    (Nat.cast_nonneg M)

private lemma kernelAvgBlockError_le_kernelMaxBlockError (W : Kernel X Y) [IsMarkovKernel W]
    {n M : ℕ} (C : MeasurableBlockCode X Y n M) (hM : 0 < M) :
    kernelAvgBlockError W C ≤ kernelMaxBlockError W C := by
  rw [kernelAvgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
  calc ∑ m : Fin M, kernelCodeWordError W C m
      ≤ ∑ _m : Fin M, kernelMaxBlockError W C :=
        Finset.sum_le_sum fun m _ ↦ kernelCodeWordError_le_kernelMaxBlockError W C m
    _ = kernelMaxBlockError W C * (M : ℝ) := by simp [mul_comm]

private lemma kernelMaxBlockError_nonneg (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    (C : MeasurableBlockCode X Y n M) (hM : 0 < M) :
    0 ≤ kernelMaxBlockError W C :=
  (kernelCodeWordError_nonneg W C ⟨0, hM⟩).trans
    (kernelCodeWordError_le_kernelMaxBlockError W C ⟨0, hM⟩)

end BlockCodes

section MetricMLDecoder

variable {X : Type*} {Y : Type*} [MeasurableSpace Y]

/-- Predicate expressing that `C.decoder` is a **metric maximum-likelihood (`q`-ML) decoder**
maximizing the product decoding metric `∏ t : Fin n, q (C.encoder m t) (y t)` over `m : Fin M`.
-/
def IsMetricMLDecoder (q : X → Y → ℝ) (n : ℕ) {M : ℕ} (C : MeasurableBlockCode X Y n M) :
    Prop :=
  ∀ (y : Fin n → Y) (m : Fin M),
    (∏ t : Fin n, q (C.encoder m t) (y t)) ≤ ∏ t : Fin n, q (C.encoder (C.decoder y) t) (y t)

/-- Unfolding characterization of `IsMetricMLDecoder`. -/
@[simp, grind =]
theorem isMetricMLDecoder_iff {q : X → Y → ℝ} {n M : ℕ} {C : MeasurableBlockCode X Y n M} :
    IsMetricMLDecoder q n C ↔ ∀ (y : Fin n → Y) (m : Fin M),
      (∏ t : Fin n, q (C.encoder m t) (y t)) ≤
        ∏ t : Fin n, q (C.encoder (C.decoder y) t) (y t) :=
  Iff.rfl

private def metricMLDecoderAux (q : X → Y → ℝ) (n : ℕ) {M : ℕ}
    (enc : Fin M → (Fin n → X)) : ∀ k : ℕ, k < M → (Fin n → Y) → Fin M
  | 0, hk, _ => ⟨0, hk⟩
  | k + 1, hk, y =>
      let prev := metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk) y
      if (∏ t : Fin n, q (enc prev t) (y t)) < (∏ t : Fin n, q (enc ⟨k + 1, hk⟩ t) (y t))
      then ⟨k + 1, hk⟩ else prev

omit [MeasurableSpace Y] in
private lemma metricMLDecoderAux_le (q : X → Y → ℝ) (n : ℕ) {M : ℕ}
    (enc : Fin M → (Fin n → X)) :
    ∀ (k : ℕ) (hk : k < M) (y : Fin n → Y) (j : ℕ) (_ : j ≤ k) (hj : j < M),
      (∏ t : Fin n, q (enc ⟨j, hj⟩ t) (y t)) ≤
        ∏ t : Fin n, q (enc (metricMLDecoderAux q n enc k hk y) t) (y t)
  | 0, hk, y, j, hjk, hj => by
      have hj0 : j = 0 := Nat.le_zero.mp hjk
      subst hj0
      exact le_rfl
  | k + 1, hk, y, j, hjk, hj => by
      dsimp only [metricMLDecoderAux]
      split_ifs with hlt
      · rcases Nat.lt_or_eq_of_le hjk with hjk' | rfl
        · have hprev := metricMLDecoderAux_le q n enc k (Nat.lt_of_succ_lt hk) y j
            (Nat.lt_succ_iff.mp hjk') hj
          exact hprev.trans hlt.le
        · exact le_rfl
      · rcases Nat.lt_or_eq_of_le hjk with hjk' | rfl
        · exact metricMLDecoderAux_le q n enc k (Nat.lt_of_succ_lt hk) y j
            (Nat.lt_succ_iff.mp hjk') hj
        · exact not_lt.mp hlt

private lemma measurable_metricMLDecoderAux (q : X → Y → ℝ) (hqm : ∀ x', Measurable (q x'))
    (n : ℕ) {M : ℕ} (enc : Fin M → (Fin n → X)) :
    ∀ (k : ℕ) (hk : k < M), Measurable (metricMLDecoderAux q n enc k hk)
  | 0, _ => measurable_const
  | k + 1, hk => by
      have ih : Measurable (metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk)) :=
        measurable_metricMLDecoderAux q hqm n enc k (Nat.lt_of_succ_lt hk)
      let score : Fin M → (Fin n → Y) → ℝ := fun m y ↦ ∏ t : Fin n, q (enc m t) (y t)
      have hscore : ∀ m : Fin M, Measurable (score m) := fun m ↦
        Finset.measurable_prod Finset.univ fun t _ ↦
          (hqm (enc m t)).comp (measurable_pi_apply t)
      have hprev_eq : (fun y : Fin n → Y ↦
          score (metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk) y) y) =
          fun y ↦ ∑ m : Fin M,
            if metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk) y = m
            then score m y else 0 := by
        ext y
        rw [Finset.sum_eq_single (metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk) y)]
        · simp
        · intro m _ hm
          simp [hm.symm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hprev_meas : Measurable fun y : Fin n → Y ↦
          score (metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk) y) y := by
        rw [hprev_eq]
        refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
        exact Measurable.ite (ih (measurableSet_singleton m)) (hscore m) measurable_const
      have hcond : MeasurableSet {y : Fin n → Y |
          score (metricMLDecoderAux q n enc k (Nat.lt_of_succ_lt hk) y) y <
            score ⟨k + 1, hk⟩ y} :=
        measurableSet_lt hprev_meas (hscore ⟨k + 1, hk⟩)
      exact Measurable.ite hcond measurable_const ih

/-- Canonical deterministic metric maximum-likelihood decoder for `0 < M`, selecting the smallest
message index `m : Fin M` maximizing `∏ t : Fin n, q (enc m t) (y t)`. -/
def metricMLDecoder (q : X → Y → ℝ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (enc : Fin M → (Fin n → X)) (y : Fin n → Y) : Fin M :=
  metricMLDecoderAux q n enc (M - 1) (Nat.sub_lt hM zero_lt_one) y

/-- Measurability of `metricMLDecoder` when every metric slice `q x'` is measurable. -/
theorem measurable_metricMLDecoder (q : X → Y → ℝ) (hqm : ∀ x', Measurable (q x'))
    (n : ℕ) {M : ℕ} (hM : 0 < M) (enc : Fin M → (Fin n → X)) :
    Measurable (metricMLDecoder q n hM enc) :=
  measurable_metricMLDecoderAux q hqm n enc (M - 1) (Nat.sub_lt hM zero_lt_one)

/-- Every `MeasurableBlockCode` using `metricMLDecoder q n hM enc` satisfies `IsMetricMLDecoder`.
-/
theorem isMetricMLDecoder_metricMLDecoder (q : X → Y → ℝ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (enc : Fin M → (Fin n → X)) (hm : Measurable (metricMLDecoder q n hM enc)) :
    IsMetricMLDecoder q n
      { encoder := enc, decoder := metricMLDecoder q n hM enc, measurable_decoder := hm } :=
  fun y m ↦ metricMLDecoderAux_le q n enc (M - 1) (Nat.sub_lt hM zero_lt_one) y m.1
    (Nat.le_pred_of_lt m.isLt) m.isLt

end MetricMLDecoder

end MemorylessKernelAndCodes

section AchievableRatesAndCapacities

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A rate `R ≥ 0` (in nats per channel use) is achievable under average block error for
`W : Kernel X Y` if there exist measurable `(n, M n)` block codes with `1 ≤ M n`,
`R ≤ Real.log (M n) / n` for `n ≥ 1`, and `kernelAvgBlockError W (C n) → 0`. -/
def IsKernelAchievableAvgRate (W : Kernel X Y) [IsMarkovKernel W] (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
      Tendsto (fun n ↦ kernelAvgBlockError W (C n)) atTop (𝓝 0)

/-- Logical equivalence characterizing `IsKernelAchievableAvgRate`. -/
@[simp, grind =]
theorem isKernelAchievableAvgRate_iff {W : Kernel X Y} [IsMarkovKernel W] {R : ℝ} :
    IsKernelAchievableAvgRate W R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
          Tendsto (fun n ↦ kernelAvgBlockError W (C n)) atTop (𝓝 0) :=
  Iff.rfl

/-- A rate `R ≥ 0` (in nats per channel use) is achievable under maximum block error for
`W : Kernel X Y` if there exist measurable `(n, M n)` block codes with `1 ≤ M n`,
`R ≤ Real.log (M n) / n` for `n ≥ 1`, and `kernelMaxBlockError W (C n) → 0`. -/
def IsKernelAchievableMaxRate (W : Kernel X Y) [IsMarkovKernel W] (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
      Tendsto (fun n ↦ kernelMaxBlockError W (C n)) atTop (𝓝 0)

/-- Logical equivalence characterizing `IsKernelAchievableMaxRate`. -/
@[simp, grind =]
theorem isKernelAchievableMaxRate_iff {W : Kernel X Y} [IsMarkovKernel W] {R : ℝ} :
    IsKernelAchievableMaxRate W R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
          Tendsto (fun n ↦ kernelMaxBlockError W (C n)) atTop (𝓝 0) :=
  Iff.rfl

/-- A rate `R ≥ 0` (in nats per channel use) is `q`-metric achievable under average block error for
`W` if there exist `q`-ML measurable block codes achieving rate `R` with vanishing average error.
-/
def IsMetricAchievableAvgRate (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) (R : ℝ) :
    Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
    (∀ n, IsMetricMLDecoder q n (C n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
      Tendsto (fun n ↦ kernelAvgBlockError W (C n)) atTop (𝓝 0)

/-- Logical equivalence characterizing `IsMetricAchievableAvgRate`. -/
@[simp, grind =]
theorem isMetricAchievableAvgRate_iff {W : Kernel X Y} [IsMarkovKernel W]
    {q : X → Y → ℝ} {R : ℝ} :
    IsMetricAchievableAvgRate W q R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
        (∀ n, IsMetricMLDecoder q n (C n)) ∧
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
          Tendsto (fun n ↦ kernelAvgBlockError W (C n)) atTop (𝓝 0) :=
  Iff.rfl

/-- A rate `R ≥ 0` (in nats per channel use) is `q`-metric achievable under maximum block error for
`W` if there exist `q`-ML measurable block codes achieving rate `R` with vanishing maximum error.
-/
def IsMetricAchievableMaxRate (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) (R : ℝ) :
    Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
    (∀ n, IsMetricMLDecoder q n (C n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
      Tendsto (fun n ↦ kernelMaxBlockError W (C n)) atTop (𝓝 0)

/-- Logical equivalence characterizing `IsMetricAchievableMaxRate`. -/
@[simp, grind =]
theorem isMetricAchievableMaxRate_iff {W : Kernel X Y} [IsMarkovKernel W]
    {q : X → Y → ℝ} {R : ℝ} :
    IsMetricAchievableMaxRate W q R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, MeasurableBlockCode X Y n (M n)),
        (∀ n, IsMetricMLDecoder q n (C n)) ∧
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ)) ∧
          Tendsto (fun n ↦ kernelMaxBlockError W (C n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Operational average-error capacity (in nats) of `W : Kernel X Y`. -/
def operationalKernelAvgCapacity (W : Kernel X Y) [IsMarkovKernel W] : ℝ :=
  sSup {R : ℝ | IsKernelAchievableAvgRate W R}

/-- Definitional unfolding of `operationalKernelAvgCapacity`. -/
theorem operationalKernelAvgCapacity_def (W : Kernel X Y) [IsMarkovKernel W] :
    operationalKernelAvgCapacity W = sSup {R : ℝ | IsKernelAchievableAvgRate W R} := by
  rfl

/-- Operational maximum-error capacity (in nats) of `W : Kernel X Y`. -/
def operationalKernelMaxCapacity (W : Kernel X Y) [IsMarkovKernel W] : ℝ :=
  sSup {R : ℝ | IsKernelAchievableMaxRate W R}

/-- Definitional unfolding of `operationalKernelMaxCapacity`. -/
theorem operationalKernelMaxCapacity_def (W : Kernel X Y) [IsMarkovKernel W] :
    operationalKernelMaxCapacity W = sSup {R : ℝ | IsKernelAchievableMaxRate W R} := by
  rfl

/-- Operational `q`-metric average-error capacity (in nats) of `W` under decoding metric `q`. -/
def operationalMetricAvgCapacity (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) : ℝ :=
  sSup {R : ℝ | IsMetricAchievableAvgRate W q R}

/-- Definitional unfolding of `operationalMetricAvgCapacity`. -/
theorem operationalMetricAvgCapacity_def (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) :
    operationalMetricAvgCapacity W q = sSup {R : ℝ | IsMetricAchievableAvgRate W q R} := by
  rfl

/-- Operational `q`-metric maximum-error capacity (in nats) of `W` under decoding metric `q`. -/
def operationalMetricMaxCapacity (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) : ℝ :=
  sSup {R : ℝ | IsMetricAchievableMaxRate W q R}

/-- Definitional unfolding of `operationalMetricMaxCapacity`. -/
theorem operationalMetricMaxCapacity_def (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) :
    operationalMetricMaxCapacity W q = sSup {R : ℝ | IsMetricAchievableMaxRate W q R} := by
  rfl

/-- Single-letter information capacity `sup_{p : PMF X} (channelMutualInfo p.toMeasure W).toReal`
(in nats) of a Markov channel `W : Kernel X Y`. -/
def channelInfoCapacityNats (W : Kernel X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ (channelMutualInfo p.toMeasure W).toReal)

/-- Definitional unfolding of `channelInfoCapacityNats`. -/
theorem channelInfoCapacityNats_def (W : Kernel X Y) :
    channelInfoCapacityNats W =
      sSup (Set.range fun p : PMF X ↦ (channelMutualInfo p.toMeasure W).toReal) := by
  rfl

/-- Every `q`-metric maximum-error achievable rate is `q`-metric average-error achievable. -/
theorem IsMetricAchievableMaxRate.isMetricAchievableAvgRate {W : Kernel X Y} [IsMarkovKernel W]
    {q : X → Y → ℝ} {R : ℝ} (h : IsMetricAchievableMaxRate W q R) :
    IsMetricAchievableAvgRate W q R := by
  obtain ⟨hR0, M, C, hML, hM, herr⟩ := h
  refine ⟨hR0, M, C, hML, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact kernelAvgBlockError_nonneg W (C n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact kernelAvgBlockError_le_kernelMaxBlockError W (C n) (hM n hn).1

/-- Every `q`-metric maximum-error achievable rate is achievable under unconstrained measurable
block codes. -/
theorem IsMetricAchievableMaxRate.isKernelAchievableMaxRate {W : Kernel X Y} [IsMarkovKernel W]
    {q : X → Y → ℝ} {R : ℝ} (h : IsMetricAchievableMaxRate W q R) :
    IsKernelAchievableMaxRate W R :=
  ⟨h.1, h.2.choose, h.2.choose_spec.choose, h.2.choose_spec.choose_spec.2⟩

/-- Every `q`-metric average-error achievable rate is achievable under unconstrained measurable
block codes. -/
theorem IsMetricAchievableAvgRate.isKernelAchievableAvgRate {W : Kernel X Y} [IsMarkovKernel W]
    {q : X → Y → ℝ} {R : ℝ} (h : IsMetricAchievableAvgRate W q R) :
    IsKernelAchievableAvgRate W R :=
  ⟨h.1, h.2.choose, h.2.choose_spec.choose, h.2.choose_spec.choose_spec.2⟩

/-- Every unconstrained maximum-error achievable rate is average-error achievable. -/
theorem IsKernelAchievableMaxRate.isKernelAchievableAvgRate {W : Kernel X Y} [IsMarkovKernel W]
    {R : ℝ} (h : IsKernelAchievableMaxRate W R) :
    IsKernelAchievableAvgRate W R := by
  obtain ⟨hR0, M, C, hM, herr⟩ := h
  refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact kernelAvgBlockError_nonneg W (C n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact kernelAvgBlockError_le_kernelMaxBlockError W (C n) (hM n hn).1

/-- Zero rate `0` is `q`-metric achievable under maximum block error whenever `X` is nonempty. -/
theorem isMetricAchievableMaxRate_zero [Nonempty X] (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) :
    IsMetricAchievableMaxRate W q 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let C : ∀ n, MeasurableBlockCode X Y n 1 := fun n ↦
    { encoder := fun _ _ ↦ x₀
      decoder := fun _ ↦ 0
      measurable_decoder := measurable_const }
  refine ⟨le_rfl, fun _ ↦ 1, C, fun n _ m ↦ ?_, fun _ _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  · rw [Subsingleton.elim m 0]
  · have herr0 : ∀ n, kernelMaxBlockError W (C n) = 0 := fun n ↦
      le_antisymm ((kernelMaxBlockError_le_iff W (C n) Nat.one_pos).mpr fun m ↦ by
        simp [kernelCodeWordError_def, C, Subsingleton.elim m 0])
        (kernelMaxBlockError_nonneg W (C n) Nat.one_pos)
    simp_rw [herr0]
    exact tendsto_const_nhds

/-- Zero rate `0` is `q`-metric achievable under average block error whenever `X` is nonempty. -/
theorem isMetricAchievableAvgRate_zero [Nonempty X] (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) :
    IsMetricAchievableAvgRate W q 0 :=
  (isMetricAchievableMaxRate_zero W q).isMetricAchievableAvgRate

/-- Zero rate `0` is achievable under maximum block error whenever `X` is nonempty. -/
theorem isKernelAchievableMaxRate_zero [Nonempty X] (W : Kernel X Y) [IsMarkovKernel W] :
    IsKernelAchievableMaxRate W 0 :=
  (isMetricAchievableMaxRate_zero W (fun _ _ ↦ 1)).isKernelAchievableMaxRate

/-- Zero rate `0` is achievable under average block error whenever `X` is nonempty. -/
theorem isKernelAchievableAvgRate_zero [Nonempty X] (W : Kernel X Y) [IsMarkovKernel W] :
    IsKernelAchievableAvgRate W 0 :=
  (isKernelAchievableMaxRate_zero W).isKernelAchievableAvgRate

/-- `0 ≤ channelInfoCapacityNats W` whenever `X` is finite and nonempty. -/
theorem channelInfoCapacityNats_nonneg [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (W : Kernel X Y) [IsMarkovKernel W] :
    0 ≤ channelInfoCapacityNats W := by
  have _ : Fintype X := Fintype.ofFinite X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_csSup ?_ ⟨PMF.pure x₀, ?_⟩
  · refine ⟨Real.log (Fintype.card X : ℝ), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (channelMutualInfo_le_log_card p W)).trans
      (le_of_eq (ENNReal.toReal_ofReal (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))))
  · simp [PMF.toMeasure_pure]

end AchievableRatesAndCapacities

section Helpers

private def prodPiEquiv (n : ℕ) (A B : Type*) : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) where
  toFun z i := (z.1 i, z.2 i)
  invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def prodPiMeasEquiv (n : ℕ) (A B : Type*) [MeasurableSpace A] [MeasurableSpace B] :
    ((Fin n → A) × (Fin n → B)) ≃ᵐ (Fin n → A × B) where
  toEquiv := prodPiEquiv n A B
  measurable_toFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma map_prodPiMeasEquiv_compProd {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (n : ℕ) (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] :
    (((PMF.pi fun _ : Fin n ↦ p).toMeasure ⊗ₘ kernelPi n W).map (prodPiMeasEquiv n X Y)) =
      Measure.pi fun _ : Fin n ↦ p.toMeasure ⊗ₘ W := by
  have _ : Fintype X := Fintype.ofFinite X
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (prodPiMeasEquiv n X Y).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (prodPiMeasEquiv n X Y) ⁻¹' (Set.univ.pi s) =
      {z : (Fin n → X) × (Fin n → Y) | ∀ i : Fin n, (z.1 i, z.2 i) ∈ s i} := by
    ext ⟨x, y⟩
    simp [prodPiMeasEquiv, prodPiEquiv]
  have hm_pre : MeasurableSet
      {z : (Fin n → X) × (Fin n → Y) | ∀ i : Fin n, (z.1 i, z.2 i) ∈ s i} :=
    hpre ▸ (prodPiMeasEquiv n X Y).measurable (MeasurableSet.univ_pi hs)
  rw [hpre, Measure.compProd_apply hm_pre, lintegral_fintype]
  have hfib : ∀ x : Fin n → X,
      Prod.mk x ⁻¹' {z : (Fin n → X) × (Fin n → Y) | ∀ i : Fin n, (z.1 i, z.2 i) ∈ s i} =
        Set.univ.pi fun i : Fin n ↦ Prod.mk (x i) ⁻¹' s i := fun x ↦ by
    ext y
    simp
  have hterm : ∀ x : Fin n → X,
      kernelPi n W x (Prod.mk x ⁻¹'
          {z : (Fin n → X) × (Fin n → Y) | ∀ i : Fin n, (z.1 i, z.2 i) ∈ s i}) *
        (PMF.pi fun _ : Fin n ↦ p).toMeasure {x} =
        ∏ i : Fin n, p (x i) * W (x i) (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    rw [mul_comm, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), hfib,
      kernelPi_apply, Measure.pi_pi, PMF.pi_apply, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Fintype.prod_sum fun (i : Fin n) (a : X) ↦
    p a * W a (Prod.mk a ⁻¹' s i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.compProd_apply (hs i), lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)]

private lemma map_infinitePi_eval_fin {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω (i : Fin n) ↦ ω i.1) =
      Measure.pi fun _ : Fin n ↦ μ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm_map : Measurable (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hm_map (MeasurableSet.univ_pi hs)]
  let I : Finset ℕ := Finset.range n
  let t : ℕ → Set α := fun k ↦ if h : k < n then s ⟨k, h⟩ else Set.univ
  have ht : ∀ k ∈ I, MeasurableSet (t k) := fun k _ ↦ by
    dsimp [t]
    split_ifs with hk
    · exact hs ⟨k, hk⟩
    · exact MeasurableSet.univ
  have hpre : (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.1) ⁻¹' Set.univ.pi s = (I : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_pi, I, Finset.mem_range, t]
    constructor
    · intro h k hk
      simp only [hk, ↓reduceDIte]
      exact h ⟨k, hk⟩ (Set.mem_univ _)
    · intro h i _
      simpa [i.isLt] using h i.1 i.isLt
  rw [hpre, Measure.infinitePi_pi _ ht]
  calc (∏ k ∈ Finset.range n, μ (t k))
      = ∏ i : Fin n, μ (t i.1) := by
        rw [← Fin.prod_univ_eq_prod_range (fun k ↦ μ (t k)) n]
    _ = ∏ i : Fin n, μ (s i) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt]

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal
  rw [hk]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ)
    (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) *
            (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal := fun b rest2 ↦ by
      have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
      rw [hj0, piSplit_toReal μ j₀ b rest2]
      ring
    simp_rw [hs2, ← Finset.mul_sum,
      (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall
  push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos := ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict
  linarith

end Helpers

section Expurgation

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Markov half-codebook expurgation preserving measurable `q`-ML decoding**. -/
theorem exists_expurgated_metricML_measurableBlockCode_maxBlockError_le (W : Kernel X Y)
    [IsMarkovKernel W] (q : X → Y → ℝ) (hqm : ∀ x', Measurable (q x')) (n : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (C : MeasurableBlockCode X Y n (2 * M)) (hML : IsMetricMLDecoder q n C) :
    ∃ C' : MeasurableBlockCode X Y n M,
      IsMetricMLDecoder q n C' ∧ kernelMaxBlockError W C' ≤ 2 * kernelAvgBlockError W C := by
  classical
  have hM_pos : 0 < M := hM
  let G : Finset (Fin (2 * M)) :=
    Finset.univ.filter fun m ↦ kernelCodeWordError W C m ≤ 2 * kernelAvgBlockError W C
  have hG_card : M ≤ G.card := by
    by_contra hlt
    push Not at hlt
    let B : Finset (Fin (2 * M)) :=
      Finset.univ.filter fun m ↦ ¬ kernelCodeWordError W C m ≤ 2 * kernelAvgBlockError W C
    have hpart : G.card + B.card = 2 * M := by
      simpa [G, B, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (p := fun m : Fin (2 * M) ↦ kernelCodeWordError W C m ≤ 2 * kernelAvgBlockError W C)
        (s := Finset.univ)
    have hB_gt : M < B.card := by omega
    have hsum_gt : (B.card : ℝ) * (2 * kernelAvgBlockError W C) <
        ∑ m ∈ B, kernelCodeWordError W C m := by
      rw [show (B.card : ℝ) * (2 * kernelAvgBlockError W C) =
        ∑ _m ∈ B, 2 * kernelAvgBlockError W C by simp]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun m hm ↦
        not_le.mp (Finset.mem_filter.mp hm).2
    have hsum_le : (∑ m ∈ B, kernelCodeWordError W C m) ≤
        (2 * M : ℝ) * kernelAvgBlockError W C :=
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦ kernelCodeWordError_nonneg W C m).trans_eq <| by
        rw [kernelAvgBlockError_def, Nat.cast_mul, Nat.cast_ofNat,
          mul_div_cancel₀ _ (by positivity : (2 * (M : ℝ)) ≠ 0)]
    nlinarith [kernelAvgBlockError_nonneg W C, (show (M : ℝ) ≤ B.card by exact_mod_cast hB_gt.le)]
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG_card
  let ι : Fin M ↪o Fin (2 * M) := S.orderEmbOfFin hScard
  let enc' : Fin M → (Fin n → X) := fun k ↦ C.encoder (ι k)
  let fallback : (Fin n → Y) → Fin M := metricMLDecoder q n hM_pos enc'
  let dec' : (Fin n → Y) → Fin M := fun y ↦
    if h : ∃ k : Fin M, ι k = C.decoder y then h.choose else fallback y
  have hdec'_meas : Measurable dec' := by
    have hcond : MeasurableSet {y : Fin n → Y | ∃ k : Fin M, ι k = C.decoder y} := by
      have heq : {y : Fin n → Y | ∃ k : Fin M, ι k = C.decoder y} =
          ⋃ k : Fin M, C.decoder ⁻¹' {ι k} := by
        ext y
        simp [eq_comm]
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦ C.measurable_decoder (measurableSet_singleton (ι k))
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : dec' ⁻¹' {k} =
        C.decoder ⁻¹' {ι k} ∪
          ({y : Fin n → Y | ∃ k' : Fin M, ι k' = C.decoder y}ᶜ ∩ fallback ⁻¹' {k}) := by
      ext y
      simp only [dec', Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases h : ∃ k' : Fin M, ι k' = C.decoder y
      · rw [dite_eq_left h]
        constructor
        · intro hk
          left
          rw [← hk]
          exact h.choose_spec.symm
        · rintro (hy | ⟨hno, _⟩)
          · exact ι.injective (h.choose_spec.trans hy)
          · exact False.elim (hno h)
      · rw [dite_eq_right h]
        constructor
        · intro hk
          right
          exact ⟨h, hk⟩
        · rintro (hy | ⟨_, hk⟩)
          · exact False.elim (h ⟨k, hy.symm⟩)
          · exact hk
    rw [hpre]
    exact (C.measurable_decoder (measurableSet_singleton (ι k))).union
      (hcond.compl.inter ((measurable_metricMLDecoder q hqm n hM_pos enc')
        (measurableSet_singleton k)))
  let C' : MeasurableBlockCode X Y n M :=
    { encoder := enc', decoder := dec', measurable_decoder := hdec'_meas }
  have hML' : IsMetricMLDecoder q n C' := fun y k' ↦ by
    dsimp only [C', dec']
    split_ifs with h
    · rw [show enc' h.choose = C.encoder (C.decoder y) from congrArg C.encoder h.choose_spec]
      exact hML y (ι k')
    · exact isMetricMLDecoder_metricMLDecoder q n hM_pos enc'
        (measurable_metricMLDecoder q hqm n hM_pos enc') y k'
  refine ⟨C', hML', (kernelMaxBlockError_le_iff W C' hM_pos).mpr fun k ↦ ?_⟩
  refine (?_ : kernelCodeWordError W C' k ≤ kernelCodeWordError W C (ι k)).trans
    ((Finset.mem_filter.mp (hSG (S.orderEmbOfFin_mem hScard k))).2)
  rw [kernelCodeWordError_def, kernelCodeWordError_def]
  have hW_eq : kernelPi n W (C'.encoder k) = kernelPi n W (C.encoder (ι k)) := rfl
  rw [hW_eq]
  refine measureReal_mono fun y hy ↦ ?_
  dsimp only [Set.mem_ofPred_eq, C', dec'] at hy ⊢
  intro heq
  apply hy
  have hex : ∃ k' : Fin M, ι k' = C.decoder y := ⟨k, heq.symm⟩
  rw [dite_eq_left hex]
  exact ι.injective (hex.choose_spec.trans heq)

end Expurgation

section Achievability

section GmiScoreSum

variable {X : Type*} {Y : Type*} [Fintype X]

private lemma gmiScore_sum_eq_log_div (p : PMF X) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (s : ℝ) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (∑ t : Fin n, gmiScore p q s (x t) (y t)) =
      Real.log ((∏ t : Fin n, q (x t) (y t)) ^ s /
        ∑ x' : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x').toReal *
          (∏ t : Fin n, q (x' t) (y t)) ^ s) := by
  let pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  have hqn_pos : ∀ x' : Fin n → X, 0 < ∏ t : Fin n, q (x' t) (y t) := fun x' ↦
    Finset.prod_pos fun t _ ↦ hq (x' t) (y t)
  have hrpow_prod : ∀ (u : Finset (Fin n)) (f : Fin n → ℝ),
      (∀ t ∈ u, 0 ≤ f t) → (∏ t ∈ u, f t) ^ s = ∏ t ∈ u, (f t) ^ s := by
    intro u f hf
    induction u using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a u))
          (Finset.prod_nonneg fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)),
        ih (fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))]
  have hsum_fac : (∑ x' : Fin n → X, (pₙ x').toReal * (∏ t : Fin n, q (x' t) (y t)) ^ s) =
      ∏ t : Fin n, ∑ a : X, (p a).toReal * (q a (y t)) ^ s := by
    have hprod_eq : ∀ x' : Fin n → X,
        (pₙ x').toReal * (∏ t : Fin n, q (x' t) (y t)) ^ s =
          ∏ t : Fin n, ((p (x' t)).toReal * (q (x' t) (y t)) ^ s) := fun x' ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod,
        hrpow_prod Finset.univ (fun t ↦ q (x' t) (y t)) (fun t _ ↦ (hq (x' t) (y t)).le),
        ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    exact (Fintype.prod_sum fun (t : Fin n) (a : X) ↦ (p a).toReal * (q a (y t)) ^ s).symm
  have hden_pos : ∀ t : Fin n, 0 < ∑ a : X, (p a).toReal * (q a (y t)) ^ s := fun t ↦ by
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_pos_of_pos (hq a (y t)) s).le)
      ⟨a₀, Finset.mem_univ a₀, mul_pos
        (ENNReal.toReal_pos ((p.mem_support_iff a₀).mp ha₀) (p.apply_ne_top a₀))
        (Real.rpow_pos_of_pos (hq a₀ (y t)) s)⟩
  rw [hsum_fac, Real.log_div (Real.rpow_pos_of_pos (hqn_pos x) s).ne'
      (Finset.prod_pos fun t _ ↦ hden_pos t).ne',
    Real.log_rpow (hqn_pos x), Real.log_prod (fun t _ ↦ (hq (x t) (y t)).ne'),
    Real.log_prod (fun t _ ↦ (hden_pos t).ne'), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [gmiScore_def]

end GmiScoreSum

variable {X : Type*} {Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

/-- **Non-asymptotic random-coding bound for `q`-ML decoding** on an arbitrary measurable output
space `Y`: for `0 < s`, `1 ≤ M`, and threshold `τ`, there exists a measurable `(n, M)` block code
using `metricMLDecoder q` whose average block error probability is at most the missed-score
probability plus `M * exp (-τ)`. -/
theorem exists_metricML_measurableBlockCode_avgBlockError_le (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    {s : ℝ} (hs : 0 < s) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    ∃ C : MeasurableBlockCode X Y n M,
      IsMetricMLDecoder q n C ∧
        kernelAvgBlockError W C ≤
          ((PMF.pi fun _ : Fin n ↦ p).toMeasure ⊗ₘ kernelPi n W).real
            {z : (Fin n → X) × (Fin n → Y) |
              τ < ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t)}ᶜ +
            (M : ℝ) * Real.exp (-τ) := by
  classical
  have hM_pos : 0 < M := hM
  set pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  set codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ pₙ
  set A : Set ((Fin n → X) × (Fin n → Y)) :=
    {z : (Fin n → X) × (Fin n → Y) | τ < ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t)}
  have hm_score : Measurable fun z : (Fin n → X) × (Fin n → Y) ↦
      ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t) := by
    change Measurable fun z : (Fin n → X) × (Fin n → Y) ↦
      ∑ t : Fin n, (fun p' : X × Y ↦ gmiScore p q s p'.1 p'.2) (z.1 t, z.2 t)
    exact Finset.measurable_sum Finset.univ fun t _ ↦ (measurable_gmiScore p q hqm s).comp
      (((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd))
  have hmA : MeasurableSet A := measurableSet_lt measurable_const hm_score
  let qₙ : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦ ∏ t : Fin n, q (x t) (y t)
  have hqₙ_pos : ∀ x y, 0 < qₙ x y := fun x y ↦ Finset.prod_pos fun t _ ↦ hq (x t) (y t)
  have hm_qₙ : ∀ x : Fin n → X, Measurable (qₙ x) := fun x ↦
    Finset.measurable_prod Finset.univ fun t _ ↦ (hqm (x t)).comp (measurable_pi_apply t)
  let miss : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦ if (x, y) ∈ A then 0 else 1
  let hit : (Fin n → X) → (Fin n → X) → (Fin n → Y) → ℝ := fun x x' y ↦
    if (x, y) ∈ A ∧ qₙ x y ≤ qₙ x' y then 1 else 0
  have hmiss_meas : Measurable fun z : (Fin n → X) × (Fin n → Y) ↦ miss z.1 z.2 :=
    Measurable.ite hmA measurable_const measurable_const
  have hmiss_slice_meas : ∀ x : Fin n → X, Measurable (miss x) := fun x ↦
    hmiss_meas.comp measurable_prodMk_left
  have hhit_meas : ∀ x x' : Fin n → X, Measurable (hit x x') := fun x x' ↦
    Measurable.ite
      ((hmA.preimage measurable_prodMk_left).inter (measurableSet_le (hm_qₙ x) (hm_qₙ x')))
      measurable_const measurable_const
  let C_c : (Fin M → (Fin n → X)) → MeasurableBlockCode X Y n M := fun c ↦
    { encoder := c
      decoder := metricMLDecoder q n hM_pos c
      measurable_decoder := measurable_metricMLDecoder q hqm n hM_pos c }
  have hmiss_nn : ∀ x y, 0 ≤ miss x y := fun x y ↦ by dsimp [miss]; split_ifs <;> norm_num
  have hhit_nn : ∀ x x' y, 0 ≤ hit x x' y := fun x x' y ↦ by dsimp [hit]; split_ifs <;> norm_num
  have hmiss_bd : ∀ x y, miss x y ≤ 1 := fun x y ↦ by dsimp [miss]; split_ifs <;> norm_num
  have hhit_bd : ∀ x x' y, hit x x' y ≤ 1 := fun x x' y ↦ by dsimp [hit]; split_ifs <;> norm_num
  have hdec_pt : ∀ (c : Fin M → (Fin n → X)) (m : Fin M) (y : Fin n → Y),
      ({y' : Fin n → Y | (C_c c).decoder y' ≠ m}.indicator (fun _ ↦ (1 : ℝ)) y) ≤
        miss (c m) y + ∑ m' ∈ Finset.univ.erase m, hit (c m) (c m') y := fun c m y ↦ by
    by_cases herr : (C_c c).decoder y = m
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, herr, ne_eq, not_true_eq_false,
        ↓reduceIte]
      exact add_nonneg (hmiss_nn _ _) (Finset.sum_nonneg fun _ _ ↦ hhit_nn _ _ _)
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, herr, ne_eq, not_false_eq_true,
        ↓reduceIte]
      by_cases hmem : (c m, y) ∈ A
      · have hml := isMetricMLDecoder_metricMLDecoder q n hM_pos c
          (measurable_metricMLDecoder q hqm n hM_pos c) y m
        have h1 : (1 : ℝ) = hit (c m) (c ((C_c c).decoder y)) y := by
          simp only [hit, qₙ, C_c] at hml ⊢
          simp [hmem, hml]
        have hsum1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m, hit (c m) (c m') y :=
          h1.trans_le (Finset.single_le_sum (fun m' _ ↦ hhit_nn (c m) (c m') y)
            (Finset.mem_erase.mpr ⟨herr, Finset.mem_univ _⟩))
        linarith [hmiss_nn (c m) y]
      · have h1 : miss (c m) y = 1 := by simp [miss, hmem]
        linarith [Finset.sum_nonneg (s := Finset.univ.erase m) fun m' _ ↦ hhit_nn (c m) (c m') y]
  have herr_bound : ∀ c m, kernelCodeWordError W (C_c c) m ≤
      (∫ y, miss (c m) y ∂(kernelPi n W (c m))) +
        ∑ m' ∈ Finset.univ.erase m, ∫ y, hit (c m) (c m') y ∂(kernelPi n W (c m)) := fun c m ↦ by
    have hm_err : MeasurableSet {y : Fin n → Y | (C_c c).decoder y ≠ m} :=
      ((C_c c).measurable_decoder (measurableSet_singleton m).compl)
    have hint_err : Integrable
        ({y : Fin n → Y | (C_c c).decoder y ≠ m}.indicator (fun _ ↦ (1 : ℝ)))
        (kernelPi n W (c m)) :=
      (integrable_const (1 : ℝ)).indicator hm_err
    have hint_miss : Integrable (miss (c m)) (kernelPi n W (c m)) :=
      Integrable.of_bound (hmiss_slice_meas (c m)).aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hmiss_nn _ _)]; exact hmiss_bd _ _)
    have hint_hit : ∀ m' : Fin M, Integrable (hit (c m) (c m')) (kernelPi n W (c m)) := fun m' ↦
      Integrable.of_bound (hhit_meas (c m) (c m')).aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hhit_nn _ _ _)]; exact hhit_bd _ _ _)
    have hint_rhs : Integrable (fun y ↦ miss (c m) y +
        ∑ m' ∈ Finset.univ.erase m, hit (c m) (c m') y) (kernelPi n W (c m)) :=
      hint_miss.add (integrable_finsetSum _ fun m' _ ↦ hint_hit m')
    have hle := integral_mono hint_err hint_rhs (hdec_pt c m)
    rw [integral_indicator hm_err, setIntegral_const, smul_eq_mul, mul_one,
      integral_add hint_miss (integrable_finsetSum _ fun m' _ ↦ hint_hit m'),
      integral_finsetSum _ (fun m' _ ↦ hint_hit m')] at hle
    exact hle
  set Pmiss : ℝ := (pₙ.toMeasure ⊗ₘ kernelPi n W).real Aᶜ
  have hPmiss_eq : (∑ x : Fin n → X, (pₙ x).toReal * ∫ y, miss x y ∂(kernelPi n W x)) = Pmiss := by
    have hint_miss_prod : Integrable (fun z : (Fin n → X) × (Fin n → Y) ↦ miss z.1 z.2)
        (pₙ.toMeasure ⊗ₘ kernelPi n W) :=
      Integrable.of_bound hmiss_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hmiss_nn _ _)]; exact hmiss_bd _ _)
    have hcomp := Measure.integral_compProd hint_miss_prod
    have houter : (∫ a : Fin n → X, ∫ b : Fin n → Y, miss a b ∂(kernelPi n W a)
        ∂pₙ.toMeasure) =
        ∑ x : Fin n → X, (pₙ.toMeasure).real {x} * ∫ y, miss x y ∂(kernelPi n W x) := by
      simpa [smul_eq_mul] using
        (integral_fintype (f := fun a : Fin n → X ↦ ∫ b : Fin n → Y, miss a b ∂(kernelPi n W a))
          (μ := pₙ.toMeasure) Integrable.of_finite)
    have hsum_eq : (∑ x : Fin n → X, (pₙ.toMeasure).real {x} *
        ∫ y, miss x y ∂(kernelPi n W x)) =
        ∑ x : Fin n → X, (pₙ x).toReal * ∫ y, miss x y ∂(kernelPi n W x) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Measure.real_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
    rw [← hsum_eq, ← houter]
    have hcomp' : ∫ x : (Fin n → X) × (Fin n → Y), miss x.1 x.2 ∂(pₙ.toMeasure ⊗ₘ kernelPi n W) =
        ∫ a : Fin n → X, ∫ b : Fin n → Y, miss a b ∂(kernelPi n W a) ∂pₙ.toMeasure := hcomp
    rw [← hcomp']
    have hmiss_ind : (fun z : (Fin n → X) × (Fin n → Y) ↦ miss z.1 z.2) =
        Aᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      by_cases hz : z ∈ A <;> simp [miss, hz]
    rw [hmiss_ind, integral_indicator hmA.compl, setIntegral_const, smul_eq_mul, mul_one]
  have hhit_pair_le : ∀ x x' : Fin n → X, ∀ y : Fin n → Y,
      hit x x' y ≤ Real.exp (-τ) * ((qₙ x' y) ^ s /
        ∑ u : Fin n → X, (pₙ u).toReal * (qₙ u y) ^ s) := fun x x' y ↦ by
    by_cases hcond : (x, y) ∈ A ∧ qₙ x y ≤ qₙ x' y
    · simp only [hit, hcond, and_self, ↓reduceIte]
      have hmem : (x, y) ∈ A := hcond.1
      have hle_q : qₙ x y ≤ qₙ x' y := hcond.2
      have hrpow_le : (qₙ x y) ^ s ≤ (qₙ x' y) ^ s :=
        Real.rpow_le_rpow (hqₙ_pos x y).le hle_q hs.le
      let Zₙ : ℝ := ∑ u : Fin n → X, (pₙ u).toReal * (qₙ u y) ^ s
      have hZₙ_pos : 0 < Zₙ := by
        obtain ⟨u₀, hu₀⟩ := pₙ.support_nonempty
        exact Finset.sum_pos' (fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_pos_of_pos (hqₙ_pos u y) s).le)
          ⟨u₀, Finset.mem_univ u₀, mul_pos
            (ENNReal.toReal_pos ((pₙ.mem_support_iff u₀).mp hu₀) (pₙ.apply_ne_top u₀))
            (Real.rpow_pos_of_pos (hqₙ_pos u₀ y) s)⟩
      have hlog : τ < Real.log ((qₙ x y) ^ s / Zₙ) := by
        simpa [A, gmiScore_sum_eq_log_div p q hq s n x y, qₙ, pₙ, Zₙ] using hmem
      have hexp : Real.exp τ < (qₙ x y) ^ s / Zₙ := by
        calc Real.exp τ < Real.exp (Real.log ((qₙ x y) ^ s / Zₙ)) := Real.exp_lt_exp.mpr hlog
          _ = (qₙ x y) ^ s / Zₙ :=
              Real.exp_log (div_pos (Real.rpow_pos_of_pos (hqₙ_pos x y) s) hZₙ_pos)
      have h1 : 1 ≤ Real.exp (-τ) * ((qₙ x y) ^ s / Zₙ) := by
        rw [Real.exp_neg]
        calc (1 : ℝ) = (Real.exp τ)⁻¹ * Real.exp τ :=
              (inv_mul_cancel₀ (Real.exp_pos τ).ne').symm
          _ ≤ (Real.exp τ)⁻¹ * ((qₙ x y) ^ s / Zₙ) :=
              mul_le_mul_of_nonneg_left hexp.le (inv_nonneg.mpr (Real.exp_pos τ).le)
      calc (1 : ℝ) ≤ Real.exp (-τ) * ((qₙ x y) ^ s / Zₙ) := h1
        _ ≤ Real.exp (-τ) * ((qₙ x' y) ^ s / Zₙ) := by gcongr
    · simp only [hit, hcond, ↓reduceIte]
      have hZₙ_nn : 0 ≤ ∑ u : Fin n → X, (pₙ u).toReal * (qₙ u y) ^ s :=
        Finset.sum_nonneg fun u _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_pos_of_pos (hqₙ_pos u y) s).le
      exact mul_nonneg (Real.exp_nonneg (-τ))
        (div_nonneg (Real.rpow_pos_of_pos (hqₙ_pos x' y) s).le hZₙ_nn)
  have hcode_exp : ∀ m : Fin M,
      (∑ c : Fin M → (Fin n → X), (codePMF c).toReal * kernelCodeWordError W (C_c c) m) ≤
        Pmiss + (M : ℝ) * Real.exp (-τ) := fun m ↦ by
    have h1 : (∑ c, (codePMF c).toReal * kernelCodeWordError W (C_c c) m) ≤
        (∑ c, (codePMF c).toReal * ∫ y, miss (c m) y ∂(kernelPi n W (c m))) +
          ∑ m' ∈ Finset.univ.erase m, ∑ c,
            (codePMF c).toReal * ∫ y, hit (c m) (c m') y ∂(kernelPi n W (c m)) := by
      have hpt : ∀ c, (codePMF c).toReal * kernelCodeWordError W (C_c c) m ≤
          (codePMF c).toReal * ∫ y, miss (c m) y ∂(kernelPi n W (c m)) +
            ∑ m' ∈ Finset.univ.erase m,
              (codePMF c).toReal * ∫ y, hit (c m) (c m') y ∂(kernelPi n W (c m)) := fun c ↦ by
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left (herr_bound c m) ENNReal.toReal_nonneg
      exact (Finset.sum_le_sum fun c _ ↦ hpt c).trans_eq <| by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
    have hterm1 : (∑ c, (codePMF c).toReal * ∫ y, miss (c m) y ∂(kernelPi n W (c m))) = Pmiss := by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl,
        sum_pi_eval_mul M pₙ (fun x ↦ ∫ y, miss x y ∂(kernelPi n W x)) m, hPmiss_eq]
    have hterm2 : ∀ m' ∈ Finset.univ.erase m,
        (∑ c, (codePMF c).toReal * ∫ y, hit (c m) (c m') y ∂(kernelPi n W (c m))) ≤
          Real.exp (-τ) := fun m' hm' ↦ by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl,
        sum_pi_pair_mul pₙ (Finset.mem_erase.mp hm').1
          (fun xm xm' ↦ ∫ y, hit xm xm' y ∂(kernelPi n W xm))]
      have hinner : ∀ x : Fin n → X,
          (∑ x' : Fin n → X, (pₙ x').toReal * ∫ y, hit x x' y ∂(kernelPi n W x)) ≤
            Real.exp (-τ) := fun x ↦ by
        have hint_x : ∀ x' : Fin n → X,
            Integrable (fun y ↦ (pₙ x').toReal * hit x x' y) (kernelPi n W x) := fun x' ↦
          (Integrable.of_bound (hhit_meas x x').aestronglyMeasurable 1
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hhit_nn _ _ _)]
              exact hhit_bd _ _ _)).const_mul _
        have hsum_int : (∑ x' : Fin n → X, (pₙ x').toReal * ∫ y, hit x x' y ∂(kernelPi n W x)) =
            ∫ y, (∑ x' : Fin n → X, (pₙ x').toReal * hit x x' y) ∂(kernelPi n W x) := by
          simp_rw [← integral_const_mul]
          exact (integral_finsetSum Finset.univ fun x' _ ↦ hint_x x').symm
        rw [hsum_int]
        have hpt_sum : ∀ y : Fin n → Y,
            (∑ x' : Fin n → X, (pₙ x').toReal * hit x x' y) ≤ Real.exp (-τ) := fun y ↦ by
          let Zₙ : ℝ := ∑ u : Fin n → X, (pₙ u).toReal * (qₙ u y) ^ s
          have hZₙ_pos : 0 < Zₙ := by
            obtain ⟨u₀, hu₀⟩ := pₙ.support_nonempty
            exact Finset.sum_pos' (fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Real.rpow_pos_of_pos (hqₙ_pos u y) s).le)
              ⟨u₀, Finset.mem_univ u₀, mul_pos
                (ENNReal.toReal_pos ((pₙ.mem_support_iff u₀).mp hu₀) (pₙ.apply_ne_top u₀))
                (Real.rpow_pos_of_pos (hqₙ_pos u₀ y) s)⟩
          calc ∑ x' : Fin n → X, (pₙ x').toReal * hit x x' y
              ≤ ∑ x' : Fin n → X, (pₙ x').toReal *
                  (Real.exp (-τ) * ((qₙ x' y) ^ s / Zₙ)) :=
                Finset.sum_le_sum fun x' _ ↦
                  mul_le_mul_of_nonneg_left (hhit_pair_le x x' y) ENNReal.toReal_nonneg
            _ = ∑ x' : Fin n → X, Real.exp (-τ) * (((pₙ x').toReal * (qₙ x' y) ^ s) / Zₙ) :=
                Finset.sum_congr rfl fun x' _ ↦ by ring
            _ = Real.exp (-τ) * ((∑ x' : Fin n → X, (pₙ x').toReal * (qₙ x' y) ^ s) / Zₙ) := by
                rw [← Finset.mul_sum, ← Finset.sum_div]
            _ = Real.exp (-τ) := by
                dsimp [Zₙ]
                rw [div_self hZₙ_pos.ne', mul_one]
        calc ∫ y, (∑ x' : Fin n → X, (pₙ x').toReal * hit x x' y) ∂(kernelPi n W x)
            ≤ ∫ _y, Real.exp (-τ) ∂(kernelPi n W x) :=
              integral_mono (integrable_finsetSum _ fun x' _ ↦ hint_x x')
                (integrable_const _) hpt_sum
          _ = Real.exp (-τ) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hfac_x : ∀ x : Fin n → X,
          (∑ x' : Fin n → X, (pₙ x).toReal * (pₙ x').toReal *
            ∫ y, hit x x' y ∂(kernelPi n W x)) =
            (pₙ x).toReal * ∑ x' : Fin n → X, (pₙ x').toReal *
              ∫ y, hit x x' y ∂(kernelPi n W x) := fun x ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ by ring
      simp_rw [hfac_x]
      calc ∑ x : Fin n → X, (pₙ x).toReal *
            (∑ x' : Fin n → X, (pₙ x').toReal * ∫ y, hit x x' y ∂(kernelPi n W x))
          ≤ ∑ x : Fin n → X, (pₙ x).toReal * Real.exp (-τ) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hinner x) ENNReal.toReal_nonneg
        _ = Real.exp (-τ) := by rw [← Finset.sum_mul, pₙ.sum_toReal_eq_one, one_mul]
    have hsum2 : (∑ m' ∈ Finset.univ.erase m, ∑ c,
        (codePMF c).toReal * ∫ y, hit (c m) (c m') y ∂(kernelPi n W (c m))) ≤
        (M : ℝ) * Real.exp (-τ) :=
      (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans <|
        (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * Real.exp (-τ)).trans <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast
              (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin M))
            (Real.exp_nonneg (-τ))
    linarith
  have havg_exp : (∑ c, (codePMF c).toReal * kernelAvgBlockError W (C_c c)) ≤
      Pmiss + (M : ℝ) * Real.exp (-τ) := by
    have hc : ∀ c, (codePMF c).toReal * kernelAvgBlockError W (C_c c) =
        (∑ m, (codePMF c).toReal * kernelCodeWordError W (C_c c) m) / (M : ℝ) := fun c ↦ by
      rw [kernelAvgBlockError_def, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [hc, ← Finset.sum_div]
    rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    refine (Finset.sum_le_sum fun m _ ↦ hcode_exp m).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le codePMF havg_exp
  exact ⟨C_c c₀, isMetricMLDecoder_metricMLDecoder q n hM_pos c₀
    (measurable_metricMLDecoder q hqm n hM_pos c₀), hc₀⟩

private lemma tendsto_gmi_miss_prob_zero (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      ((PMF.pi fun _ : Fin n ↦ p).toMeasure ⊗ₘ kernelPi n W).real
        {z : (Fin n → X) × (Fin n → Y) |
          (n : ℝ) * (gmiObjective p W q s - δ) <
            ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t)}ᶜ)
      atTop (𝓝 0) := by
  let J : Measure (X × Y) := p.toMeasure ⊗ₘ W
  let Ω := ℕ → X × Y
  let μ_inf : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ J
  let Z : ℕ → Ω → ℝ := fun i ω ↦ gmiScore p q s (ω i).1 (ω i).2
  have hm_score : Measurable fun z : X × Y ↦ gmiScore p q s z.1 z.2 :=
    measurable_gmiScore p q hqm s
  have hind : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ_inf := fun i j hij ↦
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ J)).indepFun hij).comp
      hm_score hm_score
  have hident : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) μ_inf μ_inf := fun i ↦
    (Measure.identDistrib_eval_infinitePi J i 0).comp hm_score
  have hint_score : Integrable (fun z : X × Y ↦ gmiScore p q s z.1 z.2) J :=
    integrable_gmiScore p W q hq hqm hInt s
  have hmap0 : μ_inf.map (fun ω : Ω ↦ ω 0) = J := Measure.infinitePi_map_eval (fun _ : ℕ ↦ J) 0
  have hint0 : Integrable (Z 0) μ_inf := by
    have hg : Integrable (fun z : X × Y ↦ gmiScore p q s z.1 z.2)
        (μ_inf.map (fun ω : Ω ↦ ω 0)) := by
      rwa [hmap0]
    exact (integrable_map_measure hg.aestronglyMeasurable
      (measurable_pi_apply (0 : ℕ)).aemeasurable).mp hg
  have hmean0 : (∫ ω, Z 0 ω ∂μ_inf) = gmiObjective p W q s := by
    have hsm : AEStronglyMeasurable (fun z : X × Y ↦ gmiScore p q s z.1 z.2)
        (μ_inf.map (fun ω : Ω ↦ ω 0)) := by
      rw [hmap0]
      exact hint_score.aestronglyMeasurable
    rw [gmiObjective_def]
    change _ = ∫ z : X × Y, gmiScore p q s z.1 z.2 ∂J
    rw [← hmap0, integral_map (measurable_pi_apply (0 : ℕ)).aemeasurable hsm]
  have hwlln := ProbabilityTheory.tendsto_average_in_prob_of_integrable hind hident hint0 (δ / 2)
    (half_pos hδ)
  rw [hmean0] at hwlln
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hwlln
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod_eq := map_prodPiMeasEquiv_compProd n p W
  have hinf_eq := map_infinitePi_eval_fin J n
  let E_fin : Set (Fin n → X × Y) :=
    {w : Fin n → X × Y | ∑ t : Fin n, gmiScore p q s (w t).1 (w t).2 ≤
      (n : ℝ) * (gmiObjective p W q s - δ)}
  have hmiss_eq :
      ((PMF.pi fun _ : Fin n ↦ p).toMeasure ⊗ₘ kernelPi n W).real
        {z : (Fin n → X) × (Fin n → Y) |
          (n : ℝ) * (gmiObjective p W q s - δ) <
            ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t)}ᶜ =
        (Measure.pi fun _ : Fin n ↦ J).real E_fin := by
    have hpre : (prodPiMeasEquiv n X Y) ⁻¹' E_fin =
        {z : (Fin n → X) × (Fin n → Y) |
          (n : ℝ) * (gmiObjective p W q s - δ) <
            ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t)}ᶜ := by
      ext z
      simp [E_fin, prodPiMeasEquiv, prodPiEquiv, not_lt]
    have hm_E : MeasurableSet E_fin := by
      refine measurableSet_le ?_ measurable_const
      change Measurable fun w : Fin n → X × Y ↦
        ∑ t : Fin n, (fun p' : X × Y ↦ gmiScore p q s p'.1 p'.2) (w t)
      exact Finset.measurable_sum Finset.univ fun t _ ↦ hm_score.comp (measurable_pi_apply t)
    rw [← hprod_eq, measureReal_def, measureReal_def,
      Measure.map_apply (prodPiMeasEquiv n X Y).measurable hm_E, hpre]
  rw [hmiss_eq, ← hinf_eq]
  have hm_map : Measurable (fun (ω : Ω) (t : Fin n) ↦ ω t.1) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have hm_E : MeasurableSet E_fin := by
    refine measurableSet_le ?_ measurable_const
    change Measurable fun w : Fin n → X × Y ↦
      ∑ t : Fin n, (fun p' : X × Y ↦ gmiScore p q s p'.1 p'.2) (w t)
    exact Finset.measurable_sum Finset.univ fun t _ ↦ hm_score.comp (measurable_pi_apply t)
  rw [measureReal_def, Measure.map_apply hm_map hm_E, ← measureReal_def]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_fin] at hω
  change δ / 2 < |(∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) - gmiObjective p W q s|
  have hsum_range : (∑ i ∈ Finset.range n, Z i ω) =
      ∑ t : Fin n, gmiScore p q s (ω t.1).1 (ω t.1).2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ gmiScore p q s (ω k).1 (ω k).2) n]
  rw [hsum_range]
  have hdiv : (∑ t : Fin n, gmiScore p q s (ω t.1).1 (ω t.1).2) / (n : ℝ) ≤
      gmiObjective p W q s - δ :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  have hneg : δ ≤ |(∑ t : Fin n, gmiScore p q s (ω t.1).1 (ω t.1).2) / (n : ℝ) -
      gmiObjective p W q s| := by
    have hle0 : (∑ t : Fin n, gmiScore p q s (ω t.1).1 (ω t.1).2) / (n : ℝ) -
        gmiObjective p W q s ≤ -δ := by linarith
    exact (by linarith : δ ≤ _).trans (neg_le_abs _)
  linarith

/-- **Mismatched channel coding theorem (`gmiObjective` form)**: for `s > 0` and any rate
`0 ≤ R < gmiObjective p W q s`, `R` is `q`-metric achievable under maximum block error. -/
theorem isMetricAchievableMaxRate_of_lt_gmiObjective [Nonempty X] (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    {s R : ℝ} (hs : 0 < s) (hR0 : 0 ≤ R) (hR : R < gmiObjective p W q s) :
    IsMetricAchievableMaxRate W q R := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set δ : ℝ := (gmiObjective p W q s - R) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set γ : ℝ := gmiObjective p W q s - δ
  have hγ_eq : γ = R + δ := by dsimp [γ, δ]; ring
  let M : ℕ → ℕ := fun n ↦ max 1 ⌈Real.exp ((n : ℝ) * R)⌉₊
  have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_max_left 1 _
  have hM_rate : ∀ n, 1 ≤ n → R ≤ Real.log (M n) / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp_le : Real.exp ((n : ℝ) * R) ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hlog_le : (n : ℝ) * R ≤ Real.log (M n) := by
      calc (n : ℝ) * R = Real.log (Real.exp ((n : ℝ) * R)) := (Real.log_exp _).symm
        _ ≤ Real.log (M n) := Real.log_le_log (Real.exp_pos _) hexp_le
    exact (le_div_iff₀ hn_pos).mpr (by linarith)
  have hM_upper : ∀ n, (2 * M n : ℝ) ≤ 4 * Real.exp ((n : ℝ) * R) := fun n ↦ by
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR0)
    have hceil_lt : (⌈Real.exp ((n : ℝ) * R)⌉₊ : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hMn_le : (M n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      dsimp [M]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    linarith
  let Pmiss : ℕ → ℝ := fun n ↦
    ((PMF.pi fun _ : Fin n ↦ p).toMeasure ⊗ₘ kernelPi n W).real
      {z : (Fin n → X) × (Fin n → Y) |
        (n : ℝ) * γ < ∑ t : Fin n, gmiScore p q s (z.1 t) (z.2 t)}ᶜ
  have hex_code : ∀ n : ℕ, ∃ C' : MeasurableBlockCode X Y n (M n),
      IsMetricMLDecoder q n C' ∧
        (1 ≤ n → kernelMaxBlockError W C' ≤ 2 * (Pmiss n + 4 * (Real.exp (-δ)) ^ n)) :=
    fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | _
      · refine ⟨{ encoder := fun _ _ ↦ x₀
                  decoder := metricMLDecoder q 0 (hM_ge1 0) (fun _ _ ↦ x₀)
                  measurable_decoder := measurable_metricMLDecoder q hqm 0 (hM_ge1 0) _ },
          isMetricMLDecoder_metricMLDecoder q 0 (hM_ge1 0) _
            (measurable_metricMLDecoder q hqm 0 (hM_ge1 0) _),
          fun h ↦ by omega⟩
      · obtain ⟨C₀, hML₀, hC₀⟩ := exists_metricML_measurableBlockCode_avgBlockError_le p W q hq hqm
          hs n (by linarith [hM_ge1 n] : 1 ≤ 2 * M n) ((n : ℝ) * γ)
        obtain ⟨C', hML', hC'⟩ :=
          exists_expurgated_metricML_measurableBlockCode_maxBlockError_le W q hqm n (hM_ge1 n) C₀
            hML₀
        refine ⟨C', hML', fun _ ↦ ?_⟩
        have hexp_term : ((2 * M n : ℕ) : ℝ) * Real.exp (-((n : ℝ) * γ)) ≤
            4 * (Real.exp (-δ)) ^ n := by
          have h1 : ((2 * M n : ℕ) : ℝ) * Real.exp (-((n : ℝ) * γ)) ≤
              (4 * Real.exp ((n : ℝ) * R)) * Real.exp (-((n : ℝ) * γ)) := by
            push_cast
            exact mul_le_mul_of_nonneg_right (hM_upper n) (Real.exp_nonneg _)
          refine h1.trans_eq ?_
          rw [mul_assoc, ← Real.exp_add, hγ_eq,
            show (n : ℝ) * R + -((n : ℝ) * (R + δ)) = (n : ℝ) * (-δ) by ring,
            ← Real.exp_nat_mul]
        dsimp [Pmiss]
        linarith
  choose C hML hC using hex_code
  refine ⟨hR0, M, C, hML, fun n hn ↦ ⟨hM_ge1 n, hM_rate n hn⟩, ?_⟩
  have ht1 : Tendsto Pmiss atTop (𝓝 0) :=
    tendsto_gmi_miss_prob_zero p W q hq hqm hInt s hδ
  have hexp_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have ht2 : Tendsto (fun n : ℕ ↦ 4 * (Real.exp (-δ)) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-δ)) hexp_lt1)
  refine squeeze_zero'
    (eventually_ge_atTop 1 |>.mono fun n _ ↦ kernelMaxBlockError_nonneg W (C n) (hM_ge1 n))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hC n hn)
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (ht1.add ht2))

/-- **Mismatched channel coding theorem (`gmi` form, maximum error)**: every rate
`0 ≤ R < gmi p W q` is `q`-metric achievable under maximum block error. -/
theorem isMetricAchievableMaxRate_of_lt_gmi [Nonempty X] (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < gmi p W q) :
    IsMetricAchievableMaxRate W q R := by
  have hne : ((fun s : ℝ ↦ gmiObjective p W q s) '' Set.Ici 0).Nonempty :=
    ⟨gmiObjective p W q 0, ⟨0, le_rfl, rfl⟩⟩
  rw [gmi_def, lt_csSup_iff (bddAbove_gmiObjective p W q hq hqm hInt) hne] at hR
  obtain ⟨y, ⟨s, hs0, rfl⟩, hRy⟩ := hR
  have hs_pos : 0 < s := by
    rcases hs0.eq_or_lt with rfl | hs
    · dsimp only at hRy
      rw [gmiObjective_zero] at hRy
      linarith
    · exact hs
  exact isMetricAchievableMaxRate_of_lt_gmiObjective p W q hq hqm hInt hs_pos hR0 hRy

/-- **Mismatched channel coding theorem (`gmi` form, average error)**: every rate
`0 ≤ R < gmi p W q` is `q`-metric achievable under average block error. -/
theorem isMetricAchievableAvgRate_of_lt_gmi [Nonempty X] (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < gmi p W q) :
    IsMetricAchievableAvgRate W q R :=
  (isMetricAchievableMaxRate_of_lt_gmi p W q hq hqm hInt hR0 hR).isMetricAchievableAvgRate

end Achievability

end InformationTheory

end
