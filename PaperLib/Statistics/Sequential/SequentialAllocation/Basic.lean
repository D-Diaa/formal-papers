/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

import TauCeti.Probability.StrongLaw

/-!
# Response-Adaptive Multi-Arm Sequential Allocation and Gaussian Product Spaces

Foundations for deterministic and stochastic response-adaptive multi-arm
sequential allocation processes with round-robin burn-in and index-based arm selection:

1. **Constructive Argmax and Sequential Allocation Trajectories**:
   - `PaperLib.ProbabilityTheory.AdaptiveArmState`: state tracking per-arm pull counts
     `counts : Fin K → ℕ` and cumulative observed rewards `sums : Fin K → R` over a general
     response space `R`.
   - `PaperLib.ProbabilityTheory.chooseMaxArm`: constructive tie-breaking arm selector returning
     the smallest arm index maximizing a score vector `f : Fin K → ℝ`.
   - `PaperLib.ProbabilityTheory.adaptiveAllocNextArm`,
     `PaperLib.ProbabilityTheory.adaptiveAllocStep`, and
     `PaperLib.ProbabilityTheory.adaptiveAllocTrajectory`: sequential allocation process with `B`
     round-robin burn-in pulls per arm followed by `chooseMaxArm` selection over
     `score j (st.counts j) ((st.counts j : ℝ)⁻¹ • st.sums j)`, together with projections
     `PaperLib.ProbabilityTheory.adaptiveArmCount`, `PaperLib.ProbabilityTheory.adaptiveArmSum`,
     `PaperLib.ProbabilityTheory.adaptiveArmMean`, and
     `PaperLib.ProbabilityTheory.adaptiveAllocRatio`.
   - Structural trajectory API: total pull conservation (`sum_adaptiveArmCount`), cumulative sum
     representation (`adaptiveArmSum_eq_sum_range`), scaled empirical mean representation
     (`adaptiveArmMean_eq_inv_smul_sum_range` and `adaptiveArmMean_eq_sum_range_div`),
     monotonicity (`monotone_adaptiveArmCount`), exact burn-in counts
     (`adaptiveArmCount_burnin_eq`), post-burn-in lower bounds (`le_adaptiveArmCount_of_le`),
     unit step increments (`adaptiveArmCount_succ_le_add_one`), the last-visit decomposition
     (`exists_last_visit_before` and `exists_last_visit_score_le`), pigeonhole infinite-sampling
     existence (`exists_arm_tendsto_atTop`), and empirical-mean convergence along infinitely
     sampled arms (`tendsto_adaptiveArmMean_of_tendsto_count`).

2. **Canonical Multi-Arm Gaussian Product Space and Simultaneous Strong Laws**:
   - `PaperLib.ProbabilityTheory.gaussianArmProductMeasure`: canonical product probability measure
     `⨂ j : Fin K, (gaussianReal (μ j) (v j))^{⊗ℕ}` on `Fin K → ℕ → ℝ`, with
     `IsProbabilityMeasure`, coordinate `MeasurePreserving`, and full `(j, m) : Fin K × ℕ`
     joint independence (`iIndepFun_uncurry_gaussianArmProductMeasure`).
   - Simultaneous strong laws of large numbers across all `K` arms on both the canonical product
     space (`ae_tendsto_sampleMean_gaussianArmProductMeasure`) and general probability spaces
     (`ae_tendsto_sampleMean_of_hasLaw`), plus empirical-mean convergence along infinitely sampled
     arms (`ae_exists_arm_tendsto_adaptiveArmMean_gaussianArmProductMeasure`).

## References

- Herbert Robbins, *Some aspects of the sequential design of experiments*, Bull. Amer. Math. Soc.
  **58** (1952), 527–535.
- Tze Leung Lai and Herbert Robbins, *Asymptotically efficient adaptive allocation rules*, Adv. in
  Appl. Math. **6** (1985), 4–22.
- Emilie Kaufmann, Olivier Cappé, and Aurélien Garivier, *On the complexity of best-arm
  identification in multi-armed bandit models*, J. Mach. Learn. Res. **17** (2016), 1–42.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Function

namespace PaperLib.ProbabilityTheory

/-! ### 1. Constructive Argmax and Sequential Allocation Trajectories -/

section DeterministicAllocation

/-- Sequential state of a `K`-arm allocation procedure over a response space `R`, tracking each
arm's cumulative pull count and cumulative observed reward sum. -/
@[ext]
structure AdaptiveArmState (K : ℕ) (R : Type*) where
  /-- Number of times each arm `j : Fin K` has been pulled. -/
  counts : Fin K → ℕ
  /-- Cumulative observed reward sum on each arm `j : Fin K`. -/
  sums : Fin K → R

instance (K : ℕ) (R : Type*) [Zero R] : Zero (AdaptiveArmState K R) :=
  ⟨⟨0, 0⟩⟩

instance (K : ℕ) (R : Type*) [Zero R] : Inhabited (AdaptiveArmState K R) :=
  ⟨0⟩

/-- Zero state has zero pull counts on all arms. -/
@[simp, grind =]
theorem AdaptiveArmState.zero_counts (K : ℕ) (R : Type*) [Zero R] :
    (0 : AdaptiveArmState K R).counts = 0 := by
  rfl

/-- Zero state has zero cumulative reward sums on all arms. -/
@[simp, grind =]
theorem AdaptiveArmState.zero_sums (K : ℕ) (R : Type*) [Zero R] :
    (0 : AdaptiveArmState K R).sums = 0 := by
  rfl

/-- Constructive tie-breaking arm selector returning the smallest arm index `j : Fin K`
maximizing `f : Fin K → ℝ`. -/
def chooseMaxArm {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) : Fin K :=
  Finset.min' (Finset.univ.filter fun j ↦ ∀ i, f i ≤ f j) (by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i ↦ hj i (Finset.mem_univ i)⟩⟩)

/-- Every arm has score at most the score of `chooseMaxArm hK f`. -/
theorem chooseMaxArm_spec {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    ∀ i, f i ≤ f (chooseMaxArm hK f) := by
  have hmem : chooseMaxArm hK f ∈ Finset.univ.filter fun j ↦ ∀ i, f i ≤ f j :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- Tie-breaking property of `chooseMaxArm`: `chooseMaxArm hK f` is at most any arm `j` that
achieves the maximum score. -/
theorem chooseMaxArm_le {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) {j : Fin K}
    (hj : ∀ i, f i ≤ f j) : chooseMaxArm hK f ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Characterization of `chooseMaxArm hK f = j` as the smallest index maximizing `f`. -/
theorem chooseMaxArm_eq_iff {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) (j : Fin K) :
    chooseMaxArm hK f = j ↔ (∀ i, f i ≤ f j) ∧ ∀ k, (∀ i, f i ≤ f k) → j ≤ k := by
  refine ⟨?_, fun ⟨hmax, hmin⟩ ↦ le_antisymm (chooseMaxArm_le hK f hmax)
    (hmin _ (chooseMaxArm_spec hK f))⟩
  rintro rfl
  exact ⟨chooseMaxArm_spec hK f, fun _ hk ↦ chooseMaxArm_le hK f hk⟩

/-- On a constant score vector, `chooseMaxArm` selects arm `0`. -/
@[simp]
theorem chooseMaxArm_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    chooseMaxArm hK (fun _ ↦ c) = ⟨0, hK⟩ :=
  le_antisymm (chooseMaxArm_le hK _ fun _ ↦ le_rfl) (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- Congruence of `chooseMaxArm` under pointwise equality of score vectors. -/
theorem chooseMaxArm_congr {K : ℕ} (hK : 0 < K) {f g : Fin K → ℝ} (h : ∀ i, f i = g i) :
    chooseMaxArm hK f = chooseMaxArm hK g :=
  congrArg (chooseMaxArm hK) (funext h)

/-- Arm selected at round `t` given burn-in length `B` per arm, index score function
`score j n m`, and current state `st`: cycles round-robin during burn-in `t < K * B`, and
selects `chooseMaxArm` of `score j (st.counts j) ((st.counts j : ℝ)⁻¹ • st.sums j)` thereafter. -/
def adaptiveAllocNextArm {K : ℕ} {R : Type*} [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (t : ℕ) (st : AdaptiveArmState K R) : Fin K :=
  if t < K * B then ⟨t % K, Nat.mod_lt t hK⟩
  else chooseMaxArm hK fun j ↦ score j (st.counts j) ((st.counts j : ℝ)⁻¹ • st.sums j)

/-- Definitional unfolding of `adaptiveAllocNextArm`. -/
theorem adaptiveAllocNextArm_def {K : ℕ} {R : Type*} [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (t : ℕ) (st : AdaptiveArmState K R) :
    adaptiveAllocNextArm hK B score t st =
      if t < K * B then ⟨t % K, Nat.mod_lt t hK⟩
      else chooseMaxArm hK fun j ↦ score j (st.counts j) ((st.counts j : ℝ)⁻¹ • st.sums j) := by
  rfl

/-- During burn-in (`t < K * B`), `adaptiveAllocNextArm` selects `⟨t % K, Nat.mod_lt t hK⟩`. -/
theorem adaptiveAllocNextArm_of_lt {K : ℕ} {R : Type*} [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) {t : ℕ} (ht : t < K * B) (st : AdaptiveArmState K R) :
    adaptiveAllocNextArm hK B score t st = ⟨t % K, Nat.mod_lt t hK⟩ := by
  rw [adaptiveAllocNextArm]
  split_ifs
  rfl

/-- After burn-in (`K * B ≤ t`), `adaptiveAllocNextArm` selects `chooseMaxArm` of the empirical
arm scores. -/
theorem adaptiveAllocNextArm_of_le {K : ℕ} {R : Type*} [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) {t : ℕ} (ht : K * B ≤ t) (st : AdaptiveArmState K R) :
    adaptiveAllocNextArm hK B score t st =
      chooseMaxArm hK fun j ↦ score j (st.counts j) ((st.counts j : ℝ)⁻¹ • st.sums j) := by
  rw [adaptiveAllocNextArm]
  split_ifs with h
  · exact False.elim (Nat.not_lt.mpr ht h)
  · rfl

/-- After burn-in (`K * B ≤ t`), the arm chosen by `adaptiveAllocNextArm` maximizes the score
across all arms `j : Fin K`. -/
theorem score_le_adaptiveAllocNextArm {K : ℕ} {R : Type*} [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) {t : ℕ} (ht : K * B ≤ t) (st : AdaptiveArmState K R)
    (j : Fin K) :
    score j (st.counts j) ((st.counts j : ℝ)⁻¹ • st.sums j) ≤
      score (adaptiveAllocNextArm hK B score t st)
        (st.counts (adaptiveAllocNextArm hK B score t st))
        ((st.counts (adaptiveAllocNextArm hK B score t st) : ℝ)⁻¹ •
          st.sums (adaptiveAllocNextArm hK B score t st)) := by
  rw [adaptiveAllocNextArm_of_le hK B score ht st]
  exact chooseMaxArm_spec hK
    (fun i ↦ score i (st.counts i) ((st.counts i : ℝ)⁻¹ • st.sums i)) j

/-- One-step state transition of the sequential allocation procedure at round `t` under per-arm
reward stream `x : Fin K → ℕ → R`. -/
def adaptiveAllocStep {K : ℕ} {R : Type*} [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (st : AdaptiveArmState K R) :
    AdaptiveArmState K R :=
  let a := adaptiveAllocNextArm hK B score t st
  { counts := fun j ↦ if j = a then st.counts j + 1 else st.counts j
    sums := fun j ↦ if j = a then st.sums j + x j (st.counts j) else st.sums j }

/-- One-step update rule for `counts` under `adaptiveAllocStep`. -/
@[simp, grind =]
theorem adaptiveAllocStep_counts {K : ℕ} {R : Type*} [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (st : AdaptiveArmState K R)
    (j : Fin K) :
    (adaptiveAllocStep hK B score x t st).counts j =
      if j = adaptiveAllocNextArm hK B score t st then st.counts j + 1 else st.counts j := by
  rfl

/-- One-step update rule for `sums` under `adaptiveAllocStep`. -/
@[simp, grind =]
theorem adaptiveAllocStep_sums {K : ℕ} {R : Type*} [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (st : AdaptiveArmState K R)
    (j : Fin K) :
    (adaptiveAllocStep hK B score x t st).sums j =
      if j = adaptiveAllocNextArm hK B score t st then st.sums j + x j (st.counts j)
      else st.sums j := by
  rfl

/-- Trajectory of `AdaptiveArmState K R` after `t` sequential pulls starting from `⟨0, 0⟩`. -/
def adaptiveAllocTrajectory {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) : AdaptiveArmState K R :=
  Nat.rec ⟨0, 0⟩ (adaptiveAllocStep hK B score x) t

/-- Number of pulls allocated to arm `j` during the first `t` rounds. -/
def adaptiveArmCount {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (j : Fin K) : ℕ :=
  (adaptiveAllocTrajectory hK B score x t).counts j

/-- Cumulative reward observed on arm `j` during the first `t` rounds. -/
def adaptiveArmSum {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (j : Fin K) : R :=
  (adaptiveAllocTrajectory hK B score x t).sums j

/-- Empirical sample mean `(adaptiveArmCount hK B score x t j : ℝ)⁻¹ • adaptiveArmSum ...` of
rewards observed on arm `j` after `t` rounds (scaling by `(0 : ℝ)⁻¹ = 0` when
`adaptiveArmCount hK B score x t j = 0`). -/
def adaptiveArmMean {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (j : Fin K) : R :=
  (adaptiveArmCount hK B score x t j : ℝ)⁻¹ • adaptiveArmSum hK B score x t j

/-- Empirical allocation fraction `(adaptiveArmCount hK B score x t j : ℝ) / t` of arm `j` after
`t` rounds (totalized to `0` when `t = 0`). -/
def adaptiveAllocRatio {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (t : ℕ) (j : Fin K) : ℝ :=
  (adaptiveArmCount hK B score x t j : ℝ) / t

section TrajectoryAPI

variable {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R]
  (hK : 0 < K) (B : ℕ) (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R)

/-- Initial trajectory state at round `0`. -/
@[simp, grind =]
theorem adaptiveAllocTrajectory_zero :
    adaptiveAllocTrajectory hK B score x 0 = ⟨0, 0⟩ := by
  rfl

/-- One-step recursion for `adaptiveAllocTrajectory`. -/
@[simp, grind =]
theorem adaptiveAllocTrajectory_succ (t : ℕ) :
    adaptiveAllocTrajectory hK B score x (t + 1) =
      adaptiveAllocStep hK B score x t (adaptiveAllocTrajectory hK B score x t) := by
  rfl

/-- Projection of `adaptiveAllocTrajectory` onto `counts` equals `adaptiveArmCount`. -/
theorem adaptiveAllocTrajectory_counts_eq (t : ℕ) (j : Fin K) :
    (adaptiveAllocTrajectory hK B score x t).counts j = adaptiveArmCount hK B score x t j := by
  rfl

/-- Projection of `adaptiveAllocTrajectory` onto `sums` equals `adaptiveArmSum`. -/
theorem adaptiveAllocTrajectory_sums_eq (t : ℕ) (j : Fin K) :
    (adaptiveAllocTrajectory hK B score x t).sums j = adaptiveArmSum hK B score x t j := by
  rfl

/-- Initial pull count of arm `j` at round `0` is `0`. -/
@[simp, grind =]
theorem adaptiveArmCount_zero (j : Fin K) :
    adaptiveArmCount hK B score x 0 j = 0 := by
  rfl

/-- Initial cumulative reward sum of arm `j` at round `0` is `0`. -/
@[simp, grind =]
theorem adaptiveArmSum_zero (j : Fin K) :
    adaptiveArmSum hK B score x 0 j = 0 := by
  rfl

/-- One-step update for `adaptiveArmCount`. -/
@[simp, grind =]
theorem adaptiveArmCount_succ (t : ℕ) (j : Fin K) :
    adaptiveArmCount hK B score x (t + 1) j =
      if j = adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)
      then adaptiveArmCount hK B score x t j + 1
      else adaptiveArmCount hK B score x t j := by
  rfl

/-- One-step update for `adaptiveArmSum`. -/
@[simp, grind =]
theorem adaptiveArmSum_succ (t : ℕ) (j : Fin K) :
    adaptiveArmSum hK B score x (t + 1) j =
      if j = adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)
      then adaptiveArmSum hK B score x t j + x j (adaptiveArmCount hK B score x t j)
      else adaptiveArmSum hK B score x t j := by
  rfl

/-- Definitional unfolding of `adaptiveArmMean`. -/
theorem adaptiveArmMean_def (t : ℕ) (j : Fin K) :
    adaptiveArmMean hK B score x t j =
      (adaptiveArmCount hK B score x t j : ℝ)⁻¹ • adaptiveArmSum hK B score x t j := by
  rfl

/-- Definitional unfolding of `adaptiveAllocRatio`. -/
theorem adaptiveAllocRatio_def (t : ℕ) (j : Fin K) :
    adaptiveAllocRatio hK B score x t j =
      (adaptiveArmCount hK B score x t j : ℝ) / t := by
  rfl

/-- Initial empirical allocation ratio of arm `j` at round `0` is `0`. -/
@[simp, grind =]
theorem adaptiveAllocRatio_zero (j : Fin K) :
    adaptiveAllocRatio hK B score x 0 j = 0 := by
  simp [adaptiveAllocRatio]

/-- Pull count increment on the selected arm at round `t`. -/
theorem adaptiveArmCount_succ_self (t : ℕ) :
    adaptiveArmCount hK B score x (t + 1)
        (adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)) =
      adaptiveArmCount hK B score x t
        (adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)) + 1 := by
  simp

/-- Pull count invariance on any arm not selected at round `t`. -/
theorem adaptiveArmCount_succ_of_ne {t : ℕ} {j : Fin K}
    (hj : j ≠ adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)) :
    adaptiveArmCount hK B score x (t + 1) j = adaptiveArmCount hK B score x t j := by
  rw [adaptiveArmCount_succ]
  split_ifs with h
  · exact False.elim (hj h)
  · rfl

/-- Cumulative reward sum update on the selected arm at round `t`. -/
theorem adaptiveArmSum_succ_self (t : ℕ) :
    let a := adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)
    adaptiveArmSum hK B score x (t + 1) a =
      adaptiveArmSum hK B score x t a + x a (adaptiveArmCount hK B score x t a) := by
  simp

/-- Cumulative reward sum invariance on any arm not selected at round `t`. -/
theorem adaptiveArmSum_succ_of_ne {t : ℕ} {j : Fin K}
    (hj : j ≠ adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)) :
    adaptiveArmSum hK B score x (t + 1) j = adaptiveArmSum hK B score x t j := by
  rw [adaptiveArmSum_succ]
  split_ifs with h
  · exact False.elim (hj h)
  · rfl

/-- Additive indicator form of the one-step pull count update. -/
theorem adaptiveArmCount_succ_eq_add_ite (t : ℕ) (j : Fin K) :
    adaptiveArmCount hK B score x (t + 1) j =
      adaptiveArmCount hK B score x t j +
        if j = adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t)
        then 1 else 0 := by
  rw [adaptiveArmCount_succ]
  split_ifs <;> simp

/-- Conservation of total pulls across all `K` arms at every round `t`. -/
theorem sum_adaptiveArmCount (t : ℕ) :
    ∑ j, adaptiveArmCount hK B score x t j = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [adaptiveArmCount_succ_eq_add_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [ih]

/-- One-step monotonicity of arm pull counts. -/
theorem adaptiveArmCount_le_succ (t : ℕ) (j : Fin K) :
    adaptiveArmCount hK B score x t j ≤ adaptiveArmCount hK B score x (t + 1) j := by
  rw [adaptiveArmCount_succ]
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

/-- Pull counts `t ↦ adaptiveArmCount hK B score x t j` are monotone nondecreasing in `t`. -/
theorem monotone_adaptiveArmCount (j : Fin K) :
    Monotone fun t ↦ adaptiveArmCount hK B score x t j :=
  monotone_nat_of_le_succ fun t ↦ adaptiveArmCount_le_succ hK B score x t j

/-- No arm can be pulled more than `t` times in the first `t` rounds. -/
theorem adaptiveArmCount_le_self (t : ℕ) (j : Fin K) :
    adaptiveArmCount hK B score x t j ≤ t := by
  calc
    adaptiveArmCount hK B score x t j
      ≤ ∑ i, adaptiveArmCount hK B score x t i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ = t := sum_adaptiveArmCount hK B score x t

private lemma adaptiveArmCount_eq_card_filter_of_le {t : ℕ} (ht : t ≤ K * B) (j : Fin K) :
    adaptiveArmCount hK B score x t j =
      ((Finset.range t).filter fun s ↦ s % K = (j : ℕ)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < K * B := ht
    have hnext : adaptiveAllocNextArm hK B score t (adaptiveAllocTrajectory hK B score x t) =
        ⟨t % K, Nat.mod_lt t hK⟩ :=
      adaptiveAllocNextArm_of_lt hK B score ht_lt _
    rw [adaptiveArmCount_succ, hnext, ih ht_lt.le, Finset.range_add_one, Finset.filter_insert]
    have hj_iff : j = ⟨t % K, Nat.mod_lt t hK⟩ ↔ t % K = (j : ℕ) := by
      rw [Fin.ext_iff, eq_comm]
    split_ifs with h1 h2 h2
    · exact (Finset.card_insert_of_notMem (by simp)).symm
    · exact False.elim (h2 (hj_iff.mp h1))
    · exact False.elim (h1 (hj_iff.mpr h2))
    · rfl

/-- Exact round-robin burn-in identity: after `K * B` rounds, every arm `j : Fin K` has been
pulled exactly `B` times. -/
theorem adaptiveArmCount_burnin_eq (j : Fin K) :
    adaptiveArmCount hK B score x (K * B) j = B := by
  rw [adaptiveArmCount_eq_card_filter_of_le hK B score x le_rfl j]
  symm
  nth_rw 1 [← Finset.card_range B]
  refine Finset.card_bij (fun (q : ℕ) _ ↦ K * q + (j : ℕ)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc
        K * q + (j : ℕ) < K * q + K := Nat.add_lt_add_left j.isLt (K * q)
        _ = K * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ K * B := Nat.mul_le_mul_left K hq
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  · intro q₁ _ q₂ _ hq
    have hq' : (K * q₁ + (j : ℕ)) / K = (K * q₂ + (j : ℕ)) / K := congrArg (· / K) hq
    simpa [Nat.mul_add_div hK, Nat.div_eq_of_lt j.isLt] using hq'
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_range, hs_mod⟩
    rw [Finset.mem_range] at hs_range
    refine ⟨s / K, Finset.mem_range.mpr ?_, ?_⟩
    · refine Nat.lt_of_mul_lt_mul_left (a := K) ?_
      calc
        K * (s / K) ≤ K * (s / K) + s % K := Nat.le_add_right _ _
        _ = s := Nat.div_add_mod s K
        _ < K * B := hs_range
    · rw [← hs_mod, Nat.div_add_mod s K]

/-- Post-burn-in lower bound: for `K * B ≤ t`, every arm has at least `B` pulls. -/
theorem le_adaptiveArmCount_of_le {t : ℕ} (ht : K * B ≤ t) (j : Fin K) :
    B ≤ adaptiveArmCount hK B score x t j := by
  nth_rw 1 [← adaptiveArmCount_burnin_eq hK B score x j]
  exact monotone_adaptiveArmCount hK B score x j ht

/-- When `1 ≤ B` and `K * B ≤ t`, every arm has strictly positive pull count. -/
theorem pos_adaptiveArmCount_of_le {t : ℕ} (hB : 1 ≤ B) (ht : K * B ≤ t) (j : Fin K) :
    0 < adaptiveArmCount hK B score x t j :=
  lt_of_lt_of_le hB (le_adaptiveArmCount_of_le hK B score x ht j)

/-- Unit step upper bound: each pull count increases by at most `1` per round. -/
theorem adaptiveArmCount_succ_le_add_one (t : ℕ) (j : Fin K) :
    adaptiveArmCount hK B score x (t + 1) j ≤ adaptiveArmCount hK B score x t j + 1 := by
  rw [adaptiveArmCount_succ]
  split_ifs
  · exact le_rfl
  · exact Nat.le_succ _

/-- Lipschitz increment bound for arm pull counts: `N_j(t) ≤ N_j(s) + (t - s)` for `s ≤ t`. -/
theorem adaptiveArmCount_le_add_sub {s t : ℕ} (hst : s ≤ t) (j : Fin K) :
    adaptiveArmCount hK B score x t j ≤ adaptiveArmCount hK B score x s j + (t - s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      adaptiveArmCount hK B score x (s + (k + 1)) j
        = adaptiveArmCount hK B score x (s + k + 1) j := by rw [Nat.add_assoc]
      _ ≤ adaptiveArmCount hK B score x (s + k) j + 1 :=
        adaptiveArmCount_succ_le_add_one hK B score x (s + k) j
      _ ≤ (adaptiveArmCount hK B score x s j + k) + 1 := Nat.add_le_add_right ih 1
      _ = adaptiveArmCount hK B score x s j + (k + 1) := Nat.add_assoc _ _ _

/-- Last-visit decomposition: whenever `K * B ≤ t` and arm `j` has strictly more than `B` pulls at
round `t`, there is a post-burn-in round `s` with `K * B ≤ s < t` at which arm `j` was selected
and had pull count `adaptiveArmCount hK B score x t j - 1`. -/
theorem exists_last_visit_before {t : ℕ} (ht : K * B ≤ t) {j : Fin K}
    (hj : B < adaptiveArmCount hK B score x t j) :
    ∃ s, K * B ≤ s ∧ s < t ∧
      adaptiveAllocNextArm hK B score s (adaptiveAllocTrajectory hK B score x s) = j ∧
      adaptiveArmCount hK B score x s j + 1 = adaptiveArmCount hK B score x t j := by
  set N := adaptiveArmCount hK B score x t j
  have hKB_lt : K * B < t := by
    refine lt_of_le_of_ne ht ?_
    rintro rfl
    have hburn : N = B := adaptiveArmCount_burnin_eq hK B score x j
    omega
  let S : Finset ℕ := (Finset.range t).filter fun u ↦ adaptiveArmCount hK B score x u j < N
  have hKB_mem : K * B ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hKB_lt, by
      rw [adaptiveArmCount_burnin_eq]
      exact hj⟩
  let s := S.max' ⟨K * B, hKB_mem⟩
  have hs_mem : s ∈ S := Finset.max'_mem S ⟨K * B, hKB_mem⟩
  rcases Finset.mem_filter.mp hs_mem with ⟨hs_range, hs_ltN⟩
  have hs_lt : s < t := Finset.mem_range.mp hs_range
  have hKB_le : K * B ≤ s := Finset.le_max' S (K * B) hKB_mem
  have hs1_le : s + 1 ≤ t := hs_lt
  have hN_le_s1 : N ≤ adaptiveArmCount hK B score x (s + 1) j := by
    by_contra hlt
    rw [Nat.not_le] at hlt
    rcases lt_or_eq_of_le hs1_le with hs1_lt | hs1_eq
    · have hs1_mem : s + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs1_lt, hlt⟩
      have hle : s + 1 ≤ s := Finset.le_max' S (s + 1) hs1_mem
      exact Nat.not_succ_le_self s hle
    · rw [hs1_eq] at hlt
      exact lt_irrefl N hlt
  have hs1_le_s_add : adaptiveArmCount hK B score x (s + 1) j ≤
      adaptiveArmCount hK B score x s j + 1 :=
    adaptiveArmCount_succ_le_add_one hK B score x s j
  have hs_eq : adaptiveArmCount hK B score x s j + 1 = N :=
    le_antisymm hs_ltN (le_trans hN_le_s1 hs1_le_s_add)
  have hs1_eq_N : adaptiveArmCount hK B score x (s + 1) j = N :=
    le_antisymm (le_trans hs1_le_s_add hs_eq.le) hN_le_s1
  have hnext :
      adaptiveAllocNextArm hK B score s (adaptiveAllocTrajectory hK B score x s) = j := by
    by_contra hne
    have hsame : adaptiveArmCount hK B score x (s + 1) j =
        adaptiveArmCount hK B score x s j :=
      adaptiveArmCount_succ_of_ne hK B score x (Ne.symm hne)
    rw [hs1_eq_N, ← hs_eq] at hsame
    exact Nat.not_succ_le_self _ hsame.le
  exact ⟨s, hKB_le, hs_lt, hnext, hs_eq⟩

/-- Last-visit score optimality: whenever `K * B ≤ t` and `B < adaptiveArmCount hK B score x t j`,
there is a post-burn-in round `s < t` where `N_j(s) + 1 = N_j(t)` and arm `j`'s score at round `s`
dominates every arm `k`'s score at round `s`. -/
theorem exists_last_visit_score_le {t : ℕ} (ht : K * B ≤ t) {j : Fin K}
    (hj : B < adaptiveArmCount hK B score x t j) :
    ∃ s, K * B ≤ s ∧ s < t ∧
      adaptiveArmCount hK B score x s j + 1 = adaptiveArmCount hK B score x t j ∧
      ∀ k, score k (adaptiveArmCount hK B score x s k) (adaptiveArmMean hK B score x s k) ≤
        score j (adaptiveArmCount hK B score x s j) (adaptiveArmMean hK B score x s j) := by
  obtain ⟨s, hs_ge, hs_lt, hnext, hcount⟩ := exists_last_visit_before hK B score x ht hj
  refine ⟨s, hs_ge, hs_lt, hcount, fun k ↦ ?_⟩
  have hle := score_le_adaptiveAllocNextArm hK B score hs_ge
    (adaptiveAllocTrajectory hK B score x s) k
  rw [hnext] at hle
  exact hle

/-- Pigeonhole infinite-sampling theorem: at least one arm `j : Fin K` is pulled infinitely often
as `t → ∞`. -/
theorem exists_arm_tendsto_atTop :
    ∃ j, Tendsto (adaptiveArmCount hK B score x · j) atTop atTop := by
  by_contra hnone
  push Not at hnone
  have hbdd : ∀ j : Fin K, ∃ b : ℕ, ∀ t : ℕ, adaptiveArmCount hK B score x t j ≤ b := by
    intro j
    have hj := hnone j
    rw [tendsto_atTop_atTop] at hj
    push Not at hj
    obtain ⟨b, hb⟩ := hj
    refine ⟨b, fun t ↦ ?_⟩
    obtain ⟨a, hta, hab⟩ := hb t
    exact le_trans (monotone_adaptiveArmCount hK B score x j hta) hab.le
  choose b hb using hbdd
  have hsum_le : ∀ t : ℕ, t ≤ ∑ j : Fin K, b j := fun t ↦ by
    calc
      t = ∑ j : Fin K, adaptiveArmCount hK B score x t j :=
        (sum_adaptiveArmCount hK B score x t).symm
      _ ≤ ∑ j : Fin K, b j := Finset.sum_le_sum fun j _ ↦ hb j t
  exact Nat.not_succ_le_self (∑ j : Fin K, b j) (hsum_le ((∑ j : Fin K, b j) + 1))

/-- Empirical allocation ratios are nonnegative at all rounds `t`. -/
theorem adaptiveAllocRatio_nonneg (t : ℕ) (j : Fin K) :
    0 ≤ adaptiveAllocRatio hK B score x t j := by
  rw [adaptiveAllocRatio]
  positivity

/-- Empirical allocation ratios are at most `1` at all rounds `t`. -/
theorem adaptiveAllocRatio_le_one (t : ℕ) (j : Fin K) :
    adaptiveAllocRatio hK B score x t j ≤ 1 := by
  rw [adaptiveAllocRatio]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    rw [div_le_one ht_pos]
    exact Nat.cast_le.mpr (adaptiveArmCount_le_self hK B score x t j)

/-- Empirical allocation ratios sum to `1` across all `K` arms for every `t ≠ 0`. -/
theorem sum_adaptiveAllocRatio {t : ℕ} (ht : t ≠ 0) :
    ∑ j, adaptiveAllocRatio hK B score x t j = 1 := by
  simp_rw [adaptiveAllocRatio, ← Finset.sum_div, ← Nat.cast_sum,
    sum_adaptiveArmCount hK B score x t]
  exact div_self (Nat.cast_ne_zero.mpr ht)

/-- Prefix-congruence of `adaptiveAllocTrajectory`: if two reward streams `x₁` and `x₂` agree
on all pull indices `i < t`, then their trajectories at round `t` are identical. -/
theorem adaptiveAllocTrajectory_congr {x₁ x₂ : Fin K → ℕ → R} {t : ℕ}
    (hx : ∀ j, ∀ i < t, x₁ j i = x₂ j i) :
    adaptiveAllocTrajectory hK B score x₁ t = adaptiveAllocTrajectory hK B score x₂ t := by
  suffices h : ∀ s ≤ t,
      adaptiveAllocTrajectory hK B score x₁ s = adaptiveAllocTrajectory hK B score x₂ s from
    h t le_rfl
  intro s hs
  induction s with
  | zero => simp [adaptiveAllocTrajectory_zero]
  | succ s ih =>
    have hs_lt : s < t := hs
    have hst : adaptiveAllocTrajectory hK B score x₁ s =
        adaptiveAllocTrajectory hK B score x₂ s := ih hs_lt.le
    simp only [adaptiveAllocTrajectory_succ]
    rw [← hst]
    set st := adaptiveAllocTrajectory hK B score x₁ s
    set a := adaptiveAllocNextArm hK B score s st
    have ha_lt : st.counts a < t :=
      lt_of_le_of_lt (adaptiveArmCount_le_self hK B score x₁ s a) hs_lt
    ext j
    · simp only [adaptiveAllocStep_counts]
    · simp only [adaptiveAllocStep_sums]
      split_ifs with hja
      · rw [hja, hx a (st.counts a) ha_lt]
      · rfl

/-- Prefix-congruence of `adaptiveArmCount`. -/
theorem adaptiveArmCount_congr {x₁ x₂ : Fin K → ℕ → R} {t : ℕ}
    (hx : ∀ j, ∀ i < t, x₁ j i = x₂ j i) (j : Fin K) :
    adaptiveArmCount hK B score x₁ t j = adaptiveArmCount hK B score x₂ t j :=
  congrArg (fun st ↦ st.counts j) (adaptiveAllocTrajectory_congr hK B score hx)

/-- Prefix-congruence of `adaptiveArmSum`. -/
theorem adaptiveArmSum_congr {x₁ x₂ : Fin K → ℕ → R} {t : ℕ}
    (hx : ∀ j, ∀ i < t, x₁ j i = x₂ j i) (j : Fin K) :
    adaptiveArmSum hK B score x₁ t j = adaptiveArmSum hK B score x₂ t j :=
  congrArg (fun st ↦ st.sums j) (adaptiveAllocTrajectory_congr hK B score hx)

end TrajectoryAPI

/-- Initial empirical sample mean of arm `j` at round `0` is `0`. -/
@[simp, grind =]
theorem adaptiveArmMean_zero {K : ℕ} {R : Type*} [Zero R] [Add R] [SMulZeroClass ℝ R]
    (hK : 0 < K) (B : ℕ) (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (j : Fin K) :
    adaptiveArmMean hK B score x 0 j = 0 := by
  simp [adaptiveArmMean]

/-- Cumulative reward on arm `j` after `t` rounds equals the partial sum of its first
`adaptiveArmCount hK B score x t j` rewards. -/
theorem adaptiveArmSum_eq_sum_range {K : ℕ} {R : Type*} [AddCommMonoid R] [SMul ℝ R]
    (hK : 0 < K) (B : ℕ) (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R)
    (t : ℕ) (j : Fin K) :
    adaptiveArmSum hK B score x t j =
      ∑ i ∈ Finset.range (adaptiveArmCount hK B score x t j), x j i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [adaptiveArmSum_succ, adaptiveArmCount_succ]
    split_ifs
    · rw [Finset.sum_range_succ, ih]
    · exact ih

/-- Empirical sample mean on arm `j` expressed directly as the scaled partial sum of its first
`adaptiveArmCount hK B score x t j` rewards. -/
theorem adaptiveArmMean_eq_inv_smul_sum_range {K : ℕ} {R : Type*} [AddCommMonoid R] [SMul ℝ R]
    (hK : 0 < K) (B : ℕ) (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R)
    (t : ℕ) (j : Fin K) :
    adaptiveArmMean hK B score x t j =
      (adaptiveArmCount hK B score x t j : ℝ)⁻¹ •
        ∑ i ∈ Finset.range (adaptiveArmCount hK B score x t j), x j i := by
  rw [adaptiveArmMean_def, adaptiveArmSum_eq_sum_range]

/-- Empirical sample mean on arm `j` expressed as a quotient in `ℝ` in terms of its pull count. -/
theorem adaptiveArmMean_eq_sum_range_div {K : ℕ} (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → ℝ → ℝ) (x : Fin K → ℕ → ℝ) (t : ℕ) (j : Fin K) :
    adaptiveArmMean hK B score x t j =
      (∑ i ∈ Finset.range (adaptiveArmCount hK B score x t j), x j i) /
        adaptiveArmCount hK B score x t j := by
  rw [adaptiveArmMean_eq_inv_smul_sum_range, smul_eq_mul, inv_mul_eq_div]

/-- If arm `j`'s scaled sample averages converge to `L` and arm `j` is pulled infinitely often,
then its empirical mean along the adaptive trajectory converges to `L`. -/
theorem tendsto_adaptiveArmMean_of_tendsto_count {K : ℕ} {R : Type*} [AddCommMonoid R]
    [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) {j : Fin K} {L : R}
    (hx : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 L))
    (hc : Tendsto (adaptiveArmCount hK B score x · j) atTop atTop) :
    Tendsto (adaptiveArmMean hK B score x · j) atTop (𝓝 L) := by
  simp_rw [adaptiveArmMean_eq_inv_smul_sum_range]
  exact hx.comp hc

end DeterministicAllocation

/-! ### 2. Canonical Multi-Arm Gaussian Product Space and Simultaneous SLLN -/

section GaussianProductSpace

/-- Canonical multi-arm Gaussian probability space `⨂ j : Fin K, (gaussianReal (μ j) (v j))^{⊗ℕ}`
on `Fin K → ℕ → ℝ`, modeling independent i.i.d. Gaussian reward streams across `K` arms. -/
def gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    Measure (Fin K → ℕ → ℝ) :=
  Measure.pi fun j ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ j) (v j)

/-- Definitional unfolding of `gaussianArmProductMeasure`. -/
theorem gaussianArmProductMeasure_def {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    gaussianArmProductMeasure μ v =
      Measure.pi fun j ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ j) (v j) := by
  rfl

/-- `gaussianArmProductMeasure μ v` is a probability measure. -/
instance instIsProbabilityMeasureGaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) :
    IsProbabilityMeasure (gaussianArmProductMeasure μ v) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Projecting onto arm `j`'s reward stream `ω ↦ ω j` is measure-preserving from
`gaussianArmProductMeasure μ v` to `(gaussianReal (μ j) (v j))^{⊗ℕ}`. -/
theorem measurePreserving_arm_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) (j : Fin K) :
    MeasurePreserving (fun ω : Fin K → ℕ → ℝ ↦ ω j)
      (gaussianArmProductMeasure μ v)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ j) (v j)) :=
  measurePreserving_eval
    (fun j : Fin K ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ j) (v j)) j

/-- Evaluating arm `j` at pull index `m` (`ω ↦ ω j m`) is measure-preserving from
`gaussianArmProductMeasure μ v` to `gaussianReal (μ j) (v j)`. -/
theorem measurePreserving_eval_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) (j : Fin K) (m : ℕ) :
    MeasurePreserving (fun ω : Fin K → ℕ → ℝ ↦ ω j m)
      (gaussianArmProductMeasure μ v) (gaussianReal (μ j) (v j)) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal (μ j) (v j)) m).comp
    (measurePreserving_arm_gaussianArmProductMeasure μ v j)

/-- Each coordinate evaluation `ω ↦ ω j m` has law `gaussianReal (μ j) (v j)` under
`gaussianArmProductMeasure μ v`. -/
theorem hasLaw_eval_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (j : Fin K) (m : ℕ) :
    HasLaw (fun ω : Fin K → ℕ → ℝ ↦ ω j m) (gaussianReal (μ j) (v j))
      (gaussianArmProductMeasure μ v) :=
  (measurePreserving_eval_gaussianArmProductMeasure μ v j m).hasLaw

/-- Joint independence of all reward coordinates across `(j, m) : Fin K × ℕ` under
`gaussianArmProductMeasure μ v`. -/
theorem iIndepFun_uncurry_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) :
    iIndepFun (fun (p : Fin K × ℕ) (ω : Fin K → ℕ → ℝ) ↦ ω p.1 p.2)
      (gaussianArmProductMeasure μ v) := by
  rw [gaussianArmProductMeasure, ← Measure.infinitePi_eq_pi]
  exact iIndepFun_uncurry_infinitePi'
    (fun (j : Fin K) (_ : ℕ) ↦ gaussianReal (μ j) (v j))
    (fun _ _ ↦ measurable_id)

/-- Independence of the `K` arm reward streams `j ↦ (ω ↦ ω j)` under
`gaussianArmProductMeasure μ v`. -/
theorem iIndepFun_arm_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    iIndepFun (fun (j : Fin K) (ω : Fin K → ℕ → ℝ) ↦ ω j)
      (gaussianArmProductMeasure μ v) := by
  rw [gaussianArmProductMeasure, ← Measure.infinitePi_eq_pi]
  exact iIndepFun_infinitePi (X := fun (_ : Fin K) (x : ℕ → ℝ) ↦ x) fun _ ↦ measurable_id

/-- Within any fixed arm `j : Fin K`, the reward evaluations `m ↦ (ω ↦ ω j m)` are independent
under `gaussianArmProductMeasure μ v`. -/
theorem iIndepFun_eval_arm_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) (j : Fin K) :
    iIndepFun (fun (m : ℕ) (ω : Fin K → ℕ → ℝ) ↦ ω j m)
      (gaussianArmProductMeasure μ v) :=
  (iIndepFun_uncurry_gaussianArmProductMeasure μ v).precomp
    fun _ _ h ↦ (Prod.mk.inj h).2

/-- Simultaneous strong law of large numbers on `gaussianArmProductMeasure μ v`: almost surely,
every arm `j : Fin K`'s sample average `(∑ i ∈ Finset.range m, ω j i) / m` converges to `μ j`. -/
theorem ae_tendsto_sampleMean_gaussianArmProductMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) :
    ∀ᵐ (ω : Fin K → ℕ → ℝ) ∂gaussianArmProductMeasure μ v, ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (∑ i ∈ Finset.range m, ω j i) / m) atTop (𝓝 (μ j)) := by
  rw [ae_all_iff]
  intro j
  have hint : Integrable (id : ℝ → ℝ) (gaussianReal (μ j) (v j)) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi (gaussianReal (μ j) (v j)) hint
  have harm : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ j) (v j)),
      Tendsto (fun m : ℕ ↦ (∑ i ∈ Finset.range m, x i) / (m : ℝ)) atTop (𝓝 (μ j)) := by
    filter_upwards [hslln] with x hx
    simpa [smul_eq_mul, inv_mul_eq_div, integral_id_gaussianReal] using hx
  exact (measurePreserving_arm_gaussianArmProductMeasure μ v j
    ).quasiMeasurePreserving.tendsto_ae.eventually harm

/-- General simultaneous strong law of large numbers on any probability space `(Ω, P)` for
arm-wise pairwise independent sequences `(X j m)_m` with marginal laws
`gaussianReal (μ j) (v j)`. -/
theorem ae_tendsto_sampleMean_of_hasLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (X : Fin K → ℕ → Ω → ℝ)
    (hindep : ∀ j : Fin K, Pairwise ((· ⟂ᵢ[P] ·) on X j))
    (hX : ∀ j : Fin K, ∀ m : ℕ, HasLaw (X j m) (gaussianReal (μ j) (v j)) P) :
    ∀ᵐ ω ∂P, ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (∑ i ∈ Finset.range m, X j i ω) / m) atTop (𝓝 (μ j)) := by
  rw [ae_all_iff]
  intro j
  have hint : Integrable (X j 0) P :=
    (hX j 0).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hident : ∀ m : ℕ, IdentDistrib (X j m) (X j 0) P P := fun m ↦
    ⟨(hX j m).aemeasurable, (hX j 0).aemeasurable,
      (hX j m).map_eq.trans (hX j 0).map_eq.symm⟩
  have hslln := strong_law_ae (X j) hint (hindep j) hident
  have hmean : P[X j 0] = μ j := by
    rw [(hX j 0).integral_eq, integral_id_gaussianReal]
  filter_upwards [hslln] with ω hω
  simpa [smul_eq_mul, inv_mul_eq_div, hmean] using hω

/-- General simultaneous strong law of large numbers under mutual independence within each arm:
if `(X j m)_m` is an `iIndepFun` sequence with marginal laws `gaussianReal (μ j) (v j)` for each
arm `j : Fin K`, then all `K` sample averages converge `P`-almost surely to `μ j`. -/
theorem ae_tendsto_sampleMean_of_iIndepFun_hasLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (X : Fin K → ℕ → Ω → ℝ)
    (hindep : ∀ j : Fin K, iIndepFun (X j) P)
    (hX : ∀ j : Fin K, ∀ m : ℕ, HasLaw (X j m) (gaussianReal (μ j) (v j)) P) :
    ∀ᵐ ω ∂P, ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (∑ i ∈ Finset.range m, X j i ω) / m) atTop (𝓝 (μ j)) :=
  ae_tendsto_sampleMean_of_hasLaw μ v X (fun j _ _ hij ↦ (hindep j).indepFun hij) hX

/-- Almost surely under `gaussianArmProductMeasure μ v`, at least one arm `j : Fin K` is pulled
infinitely often and its empirical mean `adaptiveArmMean hK B score ω t j` converges to `μ j`. -/
theorem ae_exists_arm_tendsto_adaptiveArmMean_gaussianArmProductMeasure {K : ℕ} (hK : 0 < K)
    (B : ℕ) (score : Fin K → ℕ → ℝ → ℝ) (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    ∀ᵐ ω ∂gaussianArmProductMeasure μ v,
      ∃ j : Fin K,
        Tendsto (adaptiveArmCount hK B score ω · j) atTop atTop ∧
        Tendsto (adaptiveArmMean hK B score ω · j) atTop (𝓝 (μ j)) := by
  filter_upwards [ae_tendsto_sampleMean_gaussianArmProductMeasure μ v] with ω hω
  obtain ⟨j, hj⟩ := exists_arm_tendsto_atTop hK B score ω
  exact ⟨j, hj, tendsto_adaptiveArmMean_of_tendsto_count hK B score ω
    (by simpa only [smul_eq_mul, inv_mul_eq_div] using hω j) hj⟩

end GaussianProductSpace

/-! ### 3. Deterministic Two-Arm Greedy Sanity Benchmarks -/

section Benchmarks

/-- Two-arm deterministic greedy allocation benchmark (`K = 2`, burn-in `B = 1`, empirical mean
score `score _ _ m := m`) on separated constant rewards `x 0 _ = 0`, `x 1 _ = 2`: after one
burn-in pull per arm, the procedure locks onto arm `1` for all `t ≥ 2` and its empirical
allocation ratio converges to `1`. -/
theorem twoArmGreedy_separated_benchmark :
    let hK : 0 < 2 := by decide
    let score : Fin 2 → ℕ → ℝ → ℝ := fun _ _ m ↦ m
    let x : Fin 2 → ℕ → ℝ := fun j _ ↦ if j = 0 then 0 else 2
    (∀ t : ℕ, 2 ≤ t →
      adaptiveAllocNextArm hK 1 score t (adaptiveAllocTrajectory hK 1 score x t) = 1) ∧
    (∀ t : ℕ, 2 ≤ t → adaptiveArmCount hK 1 score x t 1 = t - 1) ∧
    Tendsto (fun t ↦ adaptiveAllocRatio hK 1 score x t 1) atTop (𝓝 1) := by
  intro hK score x
  have h0 : adaptiveAllocNextArm hK 1 score 0 (adaptiveAllocTrajectory hK 1 score x 0) = 0 :=
    adaptiveAllocNextArm_of_lt hK 1 score (by decide) _
  have h1 : adaptiveAllocNextArm hK 1 score 1 (adaptiveAllocTrajectory hK 1 score x 1) = 1 :=
    adaptiveAllocNextArm_of_lt hK 1 score (by decide) _
  have hstep2 : ∀ n : ℕ,
      adaptiveAllocNextArm hK 1 score (n + 2)
        (adaptiveAllocTrajectory hK 1 score x (n + 2)) = 1 ∧
      adaptiveArmCount hK 1 score x (n + 2) 0 = 1 ∧
      adaptiveArmCount hK 1 score x (n + 2) 1 = n + 1 ∧
      adaptiveArmSum hK 1 score x (n + 2) 0 = 0 ∧
      adaptiveArmSum hK 1 score x (n + 2) 1 = 2 * ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      have hc0 : adaptiveArmCount hK 1 score x 2 0 = 1 := by
        change adaptiveArmCount hK 1 score x (1 + 1) 0 = 1
        rw [adaptiveArmCount_succ, h1]
        change (if (0 : Fin 2) = 1 then _ else adaptiveArmCount hK 1 score x (0 + 1) 0) = 1
        rw [adaptiveArmCount_succ, h0]
        simp
      have hc1 : adaptiveArmCount hK 1 score x 2 1 = 1 := by
        change adaptiveArmCount hK 1 score x (1 + 1) 1 = 1
        rw [adaptiveArmCount_succ, h1]
        change (if (1 : Fin 2) = 1 then adaptiveArmCount hK 1 score x (0 + 1) 1 + 1 else _) = 1
        rw [adaptiveArmCount_succ, h0]
        simp
      have hs0 : adaptiveArmSum hK 1 score x 2 0 = 0 := by
        change adaptiveArmSum hK 1 score x (1 + 1) 0 = 0
        rw [adaptiveArmSum_succ, h1]
        change (if (0 : Fin 2) = 1 then _ else adaptiveArmSum hK 1 score x (0 + 1) 0) = 0
        rw [adaptiveArmSum_succ, h0]
        simp [x]
      have hs1 : adaptiveArmSum hK 1 score x 2 1 = 2 := by
        change adaptiveArmSum hK 1 score x (1 + 1) 1 = 2
        rw [adaptiveArmSum_succ, h1]
        change (if (1 : Fin 2) = 1 then
          adaptiveArmSum hK 1 score x (0 + 1) 1 + x 1 (adaptiveArmCount hK 1 score x (0 + 1) 1)
          else _) = 2
        rw [adaptiveArmSum_succ, adaptiveArmCount_succ, h0]
        simp [x]
      have hm0 : ((adaptiveAllocTrajectory hK 1 score x 2).counts 0 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x 2).sums 0 = 0 := by
        rw [adaptiveAllocTrajectory_counts_eq, adaptiveAllocTrajectory_sums_eq, hs0, hc0]
        simp
      have hm1 : ((adaptiveAllocTrajectory hK 1 score x 2).counts 1 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x 2).sums 1 = 2 := by
        rw [adaptiveAllocTrajectory_counts_eq, adaptiveAllocTrajectory_sums_eq, hs1, hc1]
        simp
      have hle : ((adaptiveAllocTrajectory hK 1 score x 2).counts 0 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x 2).sums 0 ≤
          ((adaptiveAllocTrajectory hK 1 score x 2).counts 1 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x 2).sums 1 := by
        rw [hm0, hm1]
        norm_num
      have hnot : ¬ (((adaptiveAllocTrajectory hK 1 score x 2).counts 1 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x 2).sums 1 ≤
          ((adaptiveAllocTrajectory hK 1 score x 2).counts 0 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x 2).sums 0) := by
        rw [hm0, hm1]
        norm_num
      have hnext : adaptiveAllocNextArm hK 1 score 2
          (adaptiveAllocTrajectory hK 1 score x 2) = 1 := by
        rw [adaptiveAllocNextArm_of_le hK 1 score (by decide), chooseMaxArm_eq_iff,
          Fin.forall_fin_two, Fin.forall_fin_two]
        exact ⟨⟨hle, le_rfl⟩, ⟨fun h ↦ False.elim (hnot (h 1)), fun _ ↦ le_rfl⟩⟩
      refine ⟨hnext, hc0, hc1, hs0, ?_⟩
      simpa using hs1
    | succ n ih =>
      rcases ih with ⟨hnext_n, hc0_n, hc1_n, hs0_n, hs1_n⟩
      have hc0 : adaptiveArmCount hK 1 score x (n + 3) 0 = 1 := by
        rw [adaptiveArmCount_succ, hnext_n]
        simpa using hc0_n
      have hc1 : adaptiveArmCount hK 1 score x (n + 3) 1 = n + 2 := by
        rw [adaptiveArmCount_succ, hnext_n]
        simpa using hc1_n
      have hs0 : adaptiveArmSum hK 1 score x (n + 3) 0 = 0 := by
        rw [adaptiveArmSum_succ, hnext_n]
        simpa using hs0_n
      have hs1 : adaptiveArmSum hK 1 score x (n + 3) 1 = 2 * ((n + 1 : ℕ) : ℝ) + 2 := by
        rw [adaptiveArmSum_succ, hnext_n]
        simp only [↓reduceIte]
        rw [hs1_n]
        push_cast
        simp [x]
      have hm0 : ((adaptiveAllocTrajectory hK 1 score x (n + 3)).counts 0 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x (n + 3)).sums 0 = 0 := by
        rw [adaptiveAllocTrajectory_counts_eq, adaptiveAllocTrajectory_sums_eq, hs0, hc0]
        simp
      have hm1 : ((adaptiveAllocTrajectory hK 1 score x (n + 3)).counts 1 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x (n + 3)).sums 1 = 2 := by
        rw [adaptiveAllocTrajectory_counts_eq, adaptiveAllocTrajectory_sums_eq, hs1, hc1,
          smul_eq_mul, inv_mul_eq_div]
        have hpos : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hpos]
        push_cast
        ring
      have hle : ((adaptiveAllocTrajectory hK 1 score x (n + 3)).counts 0 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x (n + 3)).sums 0 ≤
          ((adaptiveAllocTrajectory hK 1 score x (n + 3)).counts 1 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x (n + 3)).sums 1 := by
        rw [hm0, hm1]
        norm_num
      have hnot : ¬ (((adaptiveAllocTrajectory hK 1 score x (n + 3)).counts 1 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x (n + 3)).sums 1 ≤
          ((adaptiveAllocTrajectory hK 1 score x (n + 3)).counts 0 : ℝ)⁻¹ •
          (adaptiveAllocTrajectory hK 1 score x (n + 3)).sums 0) := by
        rw [hm0, hm1]
        norm_num
      have hnext : adaptiveAllocNextArm hK 1 score (n + 3)
          (adaptiveAllocTrajectory hK 1 score x (n + 3)) = 1 := by
        rw [adaptiveAllocNextArm_of_le hK 1 score (by omega), chooseMaxArm_eq_iff,
          Fin.forall_fin_two, Fin.forall_fin_two]
        exact ⟨⟨hle, le_rfl⟩, ⟨fun h ↦ False.elim (hnot (h 1)), fun _ ↦ le_rfl⟩⟩
      refine ⟨hnext, hc0, hc1, hs0, ?_⟩
      rw [hs1]
      push_cast
      ring
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact (hstep2 n).1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simpa using (hstep2 n).2.2.1
  · have hev : ∀ᶠ t : ℕ in atTop,
        adaptiveAllocRatio hK 1 score x t 1 = 1 - 1 / (t : ℝ) := by
      refine eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [adaptiveAllocRatio, (hstep2 n).2.2.1]
      have ht_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht_ne]
      push_cast
      ring
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hinv

/-- Tie-breaking benchmark (`K = 2`, burn-in `B = 1`, equal constant rewards `x _ _ = 1`): after
burn-in, ties are broken deterministically in favor of arm `0` for all `t ≥ 2`. -/
theorem twoArmGreedy_tieBreak_benchmark :
    let hK : 0 < 2 := by decide
    let score : Fin 2 → ℕ → ℝ → ℝ := fun _ _ m ↦ m
    let x : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1
    ∀ t : ℕ, 2 ≤ t →
      adaptiveAllocNextArm hK 1 score t (adaptiveAllocTrajectory hK 1 score x t) = 0 := by
  intro hK score x t ht
  rw [adaptiveAllocNextArm_of_le hK 1 score (by omega)]
  have h0 : adaptiveArmCount hK 1 score x t 0 ≥ 1 :=
    le_adaptiveArmCount_of_le hK 1 score x (by omega) 0
  have h1 : adaptiveArmCount hK 1 score x t 1 ≥ 1 :=
    le_adaptiveArmCount_of_le hK 1 score x (by omega) 1
  have h0_ne : (adaptiveArmCount hK 1 score x t 0 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have h1_ne : (adaptiveArmCount hK 1 score x t 1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((adaptiveAllocTrajectory hK 1 score x t).counts 0 : ℝ)⁻¹ •
      (adaptiveAllocTrajectory hK 1 score x t).sums 0 = 1 := by
    rw [adaptiveAllocTrajectory_counts_eq, adaptiveAllocTrajectory_sums_eq,
      adaptiveArmSum_eq_sum_range, smul_eq_mul, inv_mul_eq_div]
    simp [x, h0_ne]
  have hm1 : ((adaptiveAllocTrajectory hK 1 score x t).counts 1 : ℝ)⁻¹ •
      (adaptiveAllocTrajectory hK 1 score x t).sums 1 = 1 := by
    rw [adaptiveAllocTrajectory_counts_eq, adaptiveAllocTrajectory_sums_eq,
      adaptiveArmSum_eq_sum_range, smul_eq_mul, inv_mul_eq_div]
    simp [x, h1_ne]
  rw [chooseMaxArm_eq_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  have heq : ((adaptiveAllocTrajectory hK 1 score x t).counts 1 : ℝ)⁻¹ •
      (adaptiveAllocTrajectory hK 1 score x t).sums 1 =
      ((adaptiveAllocTrajectory hK 1 score x t).counts 0 : ℝ)⁻¹ •
      (adaptiveAllocTrajectory hK 1 score x t).sums 0 := by
    rw [hm0, hm1]
  exact ⟨⟨le_rfl, heq.le⟩, ⟨fun _ ↦ le_rfl, fun _ ↦ Fin.zero_le 1⟩⟩

end Benchmarks

end PaperLib.ProbabilityTheory
