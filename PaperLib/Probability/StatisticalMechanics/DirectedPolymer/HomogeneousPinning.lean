module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Product.Basic

/-!
# Homogeneous Pinning Model for Two Independent 1D Simple Symmetric Random Walks

This file develops the homogeneous pinning model for the intersection local time of two independent
one-dimensional simple symmetric random walks on `ℤ` started at the origin. Under the canonical
product path law `srw1DLaw.prod srw1DLaw`, we define the intersection count
`L_n(S¹, S²) = #{1 ≤ i ≤ n : S¹_i = S²_i}`, the free and pinned-at-`n` homogeneous pinning
partition functions
`Z_n(t) = 𝔼[exp(t L_n)]` and `Z_n^{con}(t) = 𝔼[exp(t L_n) 1_{S¹_n = S²_n}]`,
and the closed-form pinning free energy formula `f(t) = -log(2 e^{-t} - e^{-2t})` for `t ≥ 0`.

Using the renewal structure of the difference walk `S¹ - S²`, we prove the exact return-probability
identity `u_n = (2n choose n) / 4^n`, the first-return generating function identity
`K(z) = ∑' k, f_k z^k = 1 - √(1 - z)` for `z ∈ [0, 1]`, and the exact pinning renewal equations
for `Z_n^{con}(t)` and `Z_n(t)`. Tilting the renewal weights by `z_t = 2 e^{-t} - e^{-2t} ∈ (0, 1)`
for `t > 0` yields non-asymptotic two-sided bounds on `Z_n(t)`, the exact free-energy limit
`n⁻¹ log Z_n(t) → f(t)` for all `t ≥ 0`, and the sharp small-parameter quadratic asymptotic
`f(t) / t² → 1` as `t → 0⁺`.

## Main declarations

- `PaperLib.ProbabilityTheory.srw1DKernel`: one-dimensional simple symmetric random walk kernel on
  `ℤ`.
- `PaperLib.ProbabilityTheory.srw1DLaw`: canonical path law on `ℕ → ℤ` started at `0`.
- `PaperLib.ProbabilityTheory.pathIntersectionCount`: intersection count
  `#{1 ≤ i ≤ n : S¹ i = S² i}`.
- `PaperLib.ProbabilityTheory.twoWalkPinningZ`,
  `PaperLib.ProbabilityTheory.twoWalkPinningZConstrained`: free and constrained homogeneous pinning
  partition functions.
- `PaperLib.ProbabilityTheory.twoWalkPinningFreeEnergy`: closed-form pinning free energy formula
  `-log (2 * exp (-t) - exp (-2 * t))` for `t ≥ 0`.
- `PaperLib.ProbabilityTheory.twoWalkReturnProb`,
  `PaperLib.ProbabilityTheory.twoWalkFirstReturnProb`,
  `PaperLib.ProbabilityTheory.twoWalkNoReturnProb`: return, first-return, and no-return
  probabilities for two independent walks.
- `PaperLib.ProbabilityTheory.twoWalkReturnProb_eq_centralBinom`,
  `PaperLib.ProbabilityTheory.hasSum_centralBinom_div_four_pow`,
  `PaperLib.ProbabilityTheory.tsum_twoWalkFirstReturnProb_mul_pow`: return-probability formula and
  exact first-return generating function `1 - √(1 - z)`.
- `PaperLib.ProbabilityTheory.twoWalkPinningZConstrained_renewal`,
  `PaperLib.ProbabilityTheory.twoWalkPinningZ_renewal`: discrete renewal equations for the pinning
  partition functions.
- `PaperLib.ProbabilityTheory.twoWalkPinningZ_le`,
  `PaperLib.ProbabilityTheory.le_twoWalkPinningZ`: non-asymptotic two-sided bounds on
  `twoWalkPinningZ n t` for `0 < t`.
- `PaperLib.ProbabilityTheory.tendsto_twoWalkPinningFreeEnergy`,
  `PaperLib.ProbabilityTheory.tendsto_twoWalkPinningFreeEnergy_div_sq`: exact free-energy limit
  and sharp `t → 0⁺` asymptotic.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Shared helpers -/

section Helpers

private lemma two_mul_exp_neg_sub_exp_neg_two_eq (t : ℝ) :
    2 * Real.exp (-t) - Real.exp (-2 * t) = 1 - (1 - Real.exp (-t)) ^ 2 := by
  have hsq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [hsq]; ring

private lemma two_mul_exp_neg_sub_exp_neg_two_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < 2 * Real.exp (-t) - Real.exp (-2 * t) := by
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hsq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [hsq]; nlinarith

private lemma two_mul_exp_neg_sub_exp_neg_two_lt_one {t : ℝ} (ht : 0 < t) :
    2 * Real.exp (-t) - Real.exp (-2 * t) < 1 := by
  rw [two_mul_exp_neg_sub_exp_neg_two_eq]
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith [sq_pos_of_pos (show 0 < 1 - Real.exp (-t) by linarith)]

private lemma two_mul_exp_neg_sub_exp_neg_two_le_one (t : ℝ) :
    2 * Real.exp (-t) - Real.exp (-2 * t) ≤ 1 := by
  rw [two_mul_exp_neg_sub_exp_neg_two_eq]; linarith [sq_nonneg (1 - Real.exp (-t))]

private lemma measurableSet_eq_at (n : ℕ) :
    MeasurableSet {p : (ℕ → ℤ) × (ℕ → ℤ) | p.1 n = p.2 n} :=
  measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd)

private lemma measurableSet_ne_at (n : ℕ) :
    MeasurableSet {p : (ℕ → ℤ) × (ℕ → ℤ) | p.1 n ≠ p.2 n} := (measurableSet_eq_at n).compl

private lemma measurableSet_diff_firstReturn (k : ℕ) :
    MeasurableSet {w : ℕ → ℤ | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0} := by
  have hEq : {w : ℕ → ℤ | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0} =
      {w | w k = 0} ∩ ⋂ j ∈ Finset.Ioo 0 k, {w | w j ≠ 0} := by ext w; simp
  rw [hEq]; exact ((measurable_pi_apply k) (measurableSet_singleton 0)).inter
    (Finset.measurableSet_biInter _ fun j _ ↦
      ((measurable_pi_apply j) (measurableSet_singleton 0)).compl)

private lemma measurableSet_diff_noReturn (m : ℕ) :
    MeasurableSet {w : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 m, w j ≠ 0} := by
  have hEq : {w : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 m, w j ≠ 0} =
      ⋂ j ∈ Finset.Icc 1 m, {w : ℕ → ℤ | w j ≠ 0} := by ext w; simp
  rw [hEq]; exact Finset.measurableSet_biInter _ fun j _ ↦
    ((measurable_pi_apply j) (measurableSet_singleton 0)).compl

private lemma diff_firstReturn_partition (n : ℕ) (hn : 1 ≤ n) :
    let F : ℕ → Set (ℕ → ℤ) := fun k ↦ {w | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0}
    let E : Set (ℕ → ℤ) := {w | w n = 0}
    E = ⋃ k ∈ Finset.Icc 1 n, (F k ∩ E) := by
  intro F E; ext w; simp only [E, F, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro hwn
    have hex : ∃ i, i ∈ Finset.Icc 1 n ∧ w i = 0 := ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hwn⟩
    classical
    let k := Nat.find hex
    have hk : k ∈ Finset.Icc 1 n ∧ w k = 0 := Nat.find_spec hex
    refine ⟨k, hk.1, ⟨hk.2, fun j hj hwj ↦ ?_⟩, hwn⟩
    exact Nat.find_min hex (Finset.mem_Ioo.mp hj).2
      ⟨by simp only [Finset.mem_Ioo, Finset.mem_Icc] at hj hk ⊢; omega, hwj⟩
  · rintro ⟨_, _, _, hwn⟩; exact hwn

private lemma diff_firstReturn_disjoint (n : ℕ) :
    let F : ℕ → Set (ℕ → ℤ) := fun k ↦ {w | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0}
    let E : Set (ℕ → ℤ) := {w | w n = 0}
    Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (fun k ↦ F k ∩ E) := by
  intro F E k hk l hl hkl; rw [Function.onFun, Set.disjoint_left]; intro w hwk hwl
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · exact hwl.1.2 k (Finset.mem_Ioo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1, hlt⟩)
      hwk.1.1
  · exact hwk.1.2 l (Finset.mem_Ioo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_coe.mp hl)).1, hgt⟩)
      hwl.1.1

end Helpers

/-! ### Canonical two-walk model, intersection count, and pinning partition functions -/

section Model

/-- One-dimensional simple symmetric random walk transition kernel on `ℤ`. -/
noncomputable def srw1DKernel : Kernel ℤ ℤ :=
  TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `srw1DKernel`. -/
theorem srw1DKernel_def :
    srw1DKernel = TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [srw1DKernel]

/-- `srw1DKernel` is a Markov kernel. -/
instance instIsMarkovKernelSrw1DKernel : IsMarkovKernel srw1DKernel := by
  rw [srw1DKernel_def]; infer_instance

/-- Canonical path law on `ℕ → ℤ` of a 1D simple symmetric random walk started at `0`. -/
noncomputable def srw1DLaw : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) srw1DKernel

/-- Definitional expansion of `srw1DLaw`. -/
theorem srw1DLaw_def :
    srw1DLaw = TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) srw1DKernel := by
  rw [srw1DLaw]

/-- `srw1DLaw` is a probability measure. -/
instance instIsProbabilityMeasureSrw1DLaw : IsProbabilityMeasure srw1DLaw := by
  rw [srw1DLaw_def]; infer_instance

/-- Number of intersection times in `{1, …, n}` of two integer-valued paths `S1` and `S2`. -/
def pathIntersectionCount (n : ℕ) (S1 S2 : ℕ → ℤ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i ↦ S1 i = S2 i)).card

/-- Definitional expansion of `pathIntersectionCount`. -/
theorem pathIntersectionCount_def (n : ℕ) (S1 S2 : ℕ → ℤ) :
    pathIntersectionCount n S1 S2 = ((Finset.Icc 1 n).filter (fun i ↦ S1 i = S2 i)).card := by
  rw [pathIntersectionCount]

@[simp, grind =]
theorem pathIntersectionCount_zero (S1 S2 : ℕ → ℤ) :
    pathIntersectionCount 0 S1 S2 = 0 := by simp [pathIntersectionCount_def]

@[simp]
theorem pathIntersectionCount_succ (n : ℕ) (S1 S2 : ℕ → ℤ) :
    pathIntersectionCount (n + 1) S1 S2 =
      pathIntersectionCount n S1 S2 + if S1 (n + 1) = S2 (n + 1) then 1 else 0 := by
  rw [pathIntersectionCount_def, pathIntersectionCount_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h <;> simp [Finset.card_insert_of_notMem, h]

/-- `pathIntersectionCount n` is measurable on `(ℕ → ℤ) × (ℕ → ℤ)`. -/
theorem measurable_pathIntersectionCount (n : ℕ) :
    Measurable (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ pathIntersectionCount n p.1 p.2) := by
  induction n with
  | zero =>
    rw [show (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ pathIntersectionCount 0 p.1 p.2) = fun _ ↦ 0 from
      funext fun p ↦ pathIntersectionCount_zero p.1 p.2]
    exact measurable_const
  | succ n ih =>
    rw [show (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ pathIntersectionCount (n + 1) p.1 p.2) = fun p ↦
      pathIntersectionCount n p.1 p.2 + if p.1 (n + 1) = p.2 (n + 1) then (1 : ℕ) else 0 from
      funext fun p ↦ pathIntersectionCount_succ n p.1 p.2]
    exact ih.add (Measurable.ite (measurableSet_eq_at (n + 1)) measurable_const measurable_const)

/-- `pathIntersectionCount n S1 S2` is bounded above by `n`. -/
theorem pathIntersectionCount_le (n : ℕ) (S1 S2 : ℕ → ℤ) :
    pathIntersectionCount n S1 S2 ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Homogeneous pinning partition function for two independent 1D simple symmetric random walks
over time horizon `n` at pinning strength `t`. -/
noncomputable def twoWalkPinningZ (n : ℕ) (t : ℝ) : ℝ :=
  ∫ p : (ℕ → ℤ) × (ℕ → ℤ),
    Real.exp (t * (pathIntersectionCount n p.1 p.2 : ℝ)) ∂(srw1DLaw.prod srw1DLaw)

/-- Definitional expansion of `twoWalkPinningZ`. -/
theorem twoWalkPinningZ_def (n : ℕ) (t : ℝ) :
    twoWalkPinningZ n t =
      ∫ p : (ℕ → ℤ) × (ℕ → ℤ),
        Real.exp (t * (pathIntersectionCount n p.1 p.2 : ℝ)) ∂(srw1DLaw.prod srw1DLaw) := by
  rw [twoWalkPinningZ]

/-- Constrained (pinned-at-`n`) homogeneous pinning partition function for two independent 1D simple
symmetric random walks over time horizon `n` at pinning strength `t`. -/
noncomputable def twoWalkPinningZConstrained (n : ℕ) (t : ℝ) : ℝ :=
  ∫ p : (ℕ → ℤ) × (ℕ → ℤ),
    {q : (ℕ → ℤ) × (ℕ → ℤ) | q.1 n = q.2 n}.indicator
      (fun q ↦ Real.exp (t * (pathIntersectionCount n q.1 q.2 : ℝ))) p
      ∂(srw1DLaw.prod srw1DLaw)

/-- Definitional expansion of `twoWalkPinningZConstrained`. -/
theorem twoWalkPinningZConstrained_def (n : ℕ) (t : ℝ) :
    twoWalkPinningZConstrained n t =
      ∫ p : (ℕ → ℤ) × (ℕ → ℤ),
        {q : (ℕ → ℤ) × (ℕ → ℤ) | q.1 n = q.2 n}.indicator
          (fun q ↦ Real.exp (t * (pathIntersectionCount n q.1 q.2 : ℝ))) p
          ∂(srw1DLaw.prod srw1DLaw) := by
  rw [twoWalkPinningZConstrained]

/-- Closed-form pinning free energy formula `-log(2 e^{-t} - e^{-2t})` for two independent 1D
simple symmetric random walks on the localized regime `t ≥ 0` (where `2 e^{-t} - e^{-2t} ∈ (0, 1]`
and `n⁻¹ log Z_n(t) → twoWalkPinningFreeEnergy t`). Note that this formula is intended for `t ≥ 0`
only; for `t < 0` the pinning model is delocalized with zero free energy and `2 e^{-t} - e^{-2t}`
becomes nonpositive for `t ≤ -log 2`. -/
noncomputable def twoWalkPinningFreeEnergy (t : ℝ) : ℝ :=
  -Real.log (2 * Real.exp (-t) - Real.exp (-2 * t))

/-- Definitional expansion of `twoWalkPinningFreeEnergy`. -/
theorem twoWalkPinningFreeEnergy_def (t : ℝ) :
    twoWalkPinningFreeEnergy t = -Real.log (2 * Real.exp (-t) - Real.exp (-2 * t)) := by
  rw [twoWalkPinningFreeEnergy]

/-- At `t = 0`, the pinning free energy vanishes. -/
@[simp, grind =]
theorem twoWalkPinningFreeEnergy_zero : twoWalkPinningFreeEnergy 0 = 0 := by
  rw [twoWalkPinningFreeEnergy_def]; norm_num

/-- For `t ≥ 0`, the pinning free energy is nonnegative. -/
theorem twoWalkPinningFreeEnergy_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ twoWalkPinningFreeEnergy t := by
  rw [twoWalkPinningFreeEnergy_def, neg_nonneg]
  exact Real.log_nonpos (two_mul_exp_neg_sub_exp_neg_two_pos ht).le
    (two_mul_exp_neg_sub_exp_neg_two_le_one t)

/-- For `t > 0`, the pinning free energy is strictly positive. -/
theorem twoWalkPinningFreeEnergy_pos {t : ℝ} (ht : 0 < t) :
    0 < twoWalkPinningFreeEnergy t := by
  rw [twoWalkPinningFreeEnergy_def, neg_pos]
  exact Real.log_neg (two_mul_exp_neg_sub_exp_neg_two_pos ht.le)
    (two_mul_exp_neg_sub_exp_neg_two_lt_one ht)

private lemma integrable_exp_mul_pathIntersectionCount (n : ℕ) (t : ℝ) :
    Integrable (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦
      Real.exp (t * (pathIntersectionCount n p.1 p.2 : ℝ))) (srw1DLaw.prod srw1DLaw) := by
  have hm : Measurable (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦
      Real.exp (t * (pathIntersectionCount n p.1 p.2 : ℝ))) :=
    (measurable_const.mul (Measurable.of_discrete.comp (measurable_pathIntersectionCount n))).exp
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|t| * (n : ℝ)))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr <| calc
    t * (pathIntersectionCount n p.1 p.2 : ℝ) ≤ |t| * (pathIntersectionCount n p.1 p.2 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (Nat.cast_nonneg _)
    _ ≤ |t| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast pathIntersectionCount_le n p.1 p.2)
        (abs_nonneg t)

/-- At horizon `n = 0`, the pinning partition function equals `1`. -/
@[simp, grind =]
theorem twoWalkPinningZ_zero (t : ℝ) : twoWalkPinningZ 0 t = 1 := by simp [twoWalkPinningZ_def]

/-- For every `n : ℕ` and `t : ℝ`, the pinning partition function is strictly positive. -/
theorem twoWalkPinningZ_pos (n : ℕ) (t : ℝ) : 0 < twoWalkPinningZ n t := by
  rw [twoWalkPinningZ_def]
  have hlow : Real.exp (-|t| * (n : ℝ)) ≤
      ∫ p : (ℕ → ℤ) × (ℕ → ℤ),
        Real.exp (t * (pathIntersectionCount n p.1 p.2 : ℝ)) ∂(srw1DLaw.prod srw1DLaw) := by
    calc Real.exp (-|t| * (n : ℝ))
        = ∫ _ : (ℕ → ℤ) × (ℕ → ℤ), Real.exp (-|t| * (n : ℝ)) ∂(srw1DLaw.prod srw1DLaw) := by simp
      _ ≤ ∫ p : (ℕ → ℤ) × (ℕ → ℤ),
            Real.exp (t * (pathIntersectionCount n p.1 p.2 : ℝ)) ∂(srw1DLaw.prod srw1DLaw) := by
          refine integral_mono (integrable_const _) (integrable_exp_mul_pathIntersectionCount n t)
            fun p ↦ Real.exp_le_exp.mpr ?_
          have h2 : (pathIntersectionCount n p.1 p.2 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast pathIntersectionCount_le n p.1 p.2
          calc -|t| * (n : ℝ) ≤ -|t| * (pathIntersectionCount n p.1 p.2 : ℝ) :=
                mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr (abs_nonneg t))
            _ ≤ t * (pathIntersectionCount n p.1 p.2 : ℝ) :=
                mul_le_mul_of_nonneg_right (neg_abs_le t) (Nat.cast_nonneg _)
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

end Model

/-! ### Difference-walk Markov chain and return probabilities -/

section ReturnProbabilities

/-- Return probability `u_n = ℙ(S¹_n = S²_n)` at time `n` for two independent 1D simple symmetric
random walks started at `0`. -/
noncomputable def twoWalkReturnProb (n : ℕ) : ℝ :=
  (srw1DLaw.prod srw1DLaw).real {p : (ℕ → ℤ) × (ℕ → ℤ) | p.1 n = p.2 n}

/-- Definitional expansion of `twoWalkReturnProb`. -/
theorem twoWalkReturnProb_def (n : ℕ) :
    twoWalkReturnProb n =
      (srw1DLaw.prod srw1DLaw).real {p : (ℕ → ℤ) × (ℕ → ℤ) | p.1 n = p.2 n} := by
  rw [twoWalkReturnProb]

/-- First-return probability `f_k = ℙ(S¹_k = S²_k, ∀ 0 < j < k, S¹_j ≠ S²_j)` for `k ≥ 1`, and
`f_0 = 0`, for two independent 1D simple symmetric random walks started at `0`. -/
noncomputable def twoWalkFirstReturnProb : ℕ → ℝ
  | 0 => 0
  | k + 1 => (srw1DLaw.prod srw1DLaw).real
      {p : (ℕ → ℤ) × (ℕ → ℤ) |
        p.1 (k + 1) = p.2 (k + 1) ∧ ∀ j ∈ Finset.Ioo 0 (k + 1), p.1 j ≠ p.2 j}

/-- At `k = 0`, `twoWalkFirstReturnProb 0 = 0`. -/
@[simp, grind =]
theorem twoWalkFirstReturnProb_zero : twoWalkFirstReturnProb 0 = 0 := by
  rw [twoWalkFirstReturnProb]

/-- For `k ≥ 1`, `twoWalkFirstReturnProb k` is the probability of first meeting at time `k`. -/
theorem twoWalkFirstReturnProb_of_pos {k : ℕ} (hk : 1 ≤ k) :
    twoWalkFirstReturnProb k = (srw1DLaw.prod srw1DLaw).real
      {p : (ℕ → ℤ) × (ℕ → ℤ) |
        p.1 k = p.2 k ∧ ∀ j ∈ Finset.Ioo 0 k, p.1 j ≠ p.2 j} := by
  rcases k with _ | m
  · exact absurd hk (by decide)
  · rfl

/-- Probability `ℙ(∀ j ∈ {1, …, m}, S¹_j ≠ S²_j)` that two independent 1D simple symmetric random
walks started at `0` do not meet during `{1, …, m}`. -/
noncomputable def twoWalkNoReturnProb (m : ℕ) : ℝ :=
  (srw1DLaw.prod srw1DLaw).real
    {p : (ℕ → ℤ) × (ℕ → ℤ) | ∀ j ∈ Finset.Icc 1 m, p.1 j ≠ p.2 j}

/-- Definitional expansion of `twoWalkNoReturnProb`. -/
theorem twoWalkNoReturnProb_def (m : ℕ) :
    twoWalkNoReturnProb m =
      (srw1DLaw.prod srw1DLaw).real
        {p : (ℕ → ℤ) × (ℕ → ℤ) | ∀ j ∈ Finset.Icc 1 m, p.1 j ≠ p.2 j} := by
  rw [twoWalkNoReturnProb]

private lemma measurableSet_firstReturn (k : ℕ) :
    MeasurableSet {p : (ℕ → ℤ) × (ℕ → ℤ) |
      p.1 k = p.2 k ∧ ∀ j ∈ Finset.Ioo 0 k, p.1 j ≠ p.2 j} := by
  have hEq : {p : (ℕ → ℤ) × (ℕ → ℤ) |
      p.1 k = p.2 k ∧ ∀ j ∈ Finset.Ioo 0 k, p.1 j ≠ p.2 j} =
      {p | p.1 k = p.2 k} ∩ ⋂ j ∈ Finset.Ioo 0 k, {p | p.1 j ≠ p.2 j} := by ext p; simp
  rw [hEq]
  exact (measurableSet_eq_at k).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_ne_at j)

private lemma measurableSet_noReturn (m : ℕ) :
    MeasurableSet {p : (ℕ → ℤ) × (ℕ → ℤ) | ∀ j ∈ Finset.Icc 1 m, p.1 j ≠ p.2 j} := by
  have hEq : {p : (ℕ → ℤ) × (ℕ → ℤ) | ∀ j ∈ Finset.Icc 1 m, p.1 j ≠ p.2 j} =
      ⋂ j ∈ Finset.Icc 1 m, {p : (ℕ → ℤ) × (ℕ → ℤ) | p.1 j ≠ p.2 j} := by ext p; simp
  rw [hEq]; exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_ne_at j

/-- Two-step transition kernel `srw1DKernel ^ 2` equals the transition kernel of `S¹ - S²`. -/
private lemma diff_step_law (x y : ℤ) :
    ((srw1DKernel ∥ₖ srw1DKernel) (x, y)).map (fun q : ℤ × ℤ ↦ q.1 - q.2) =
      (srw1DKernel ^ 2) (x - y) := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z),
    Kernel.parallelComp_apply]
  have hp : (srw1DKernel x).prod (srw1DKernel y) ((fun q : ℤ × ℤ ↦ q.1 - q.2) ⁻¹' {z}) =
      ∫⁻ a, srw1DKernel y {b | a - b = z} ∂srw1DKernel x := by
    rw [Measure.prod_apply (Measurable.of_discrete (measurableSet_singleton z))]; rfl
  rw [hp, show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one,
    Kernel.comp_apply' _ _ _ (measurableSet_singleton z), srw1DKernel_def]
  simp only [integerWalk_apply, bernoulliMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply]
  have h12 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) =
      unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩ := by ext; norm_num
  have hdir : ∀ (u v : ℤ), Measure.dirac u {b : ℤ | v - b = z} =
      if v - u = z then 1 else 0 := fun u v ↦ by
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_apply]; simp
  have hdir' : ∀ (u : ℤ), Measure.dirac u {z} = if u = z then 1 else 0 := fun u ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator_apply]; simp [eq_comm]
  simp only [hdir, hdir', ← h12]
  have hL : ∀ (c : ℝ≥0) (a b d e : ℝ≥0∞),
      c • (c • a + c • b) + c • (c • d + c • e) =
        c • (c • b + c • a) + c • (c • e + c • d) := fun c a b d e ↦ by
    rw [add_comm (c • a) (c • b), add_comm (c • d) (c • e)]
  rw [if_congr (show (x + 1 - (y + 1) = z) ↔ x - y + 1 - 1 = z by omega) rfl rfl,
    if_congr (show (x + 1 - (y - 1) = z) ↔ x - y + 1 + 1 = z by omega) rfl rfl,
    if_congr (show (x - 1 - (y + 1) = z) ↔ x - y - 1 - 1 = z by omega) rfl rfl,
    if_congr (show (x - 1 - (y - 1) = z) ↔ x - y - 1 + 1 = z by omega) rfl rfl]
  exact hL _ _ _ _ _

private lemma map_diff_srw1DLaw_prod :
    (srw1DLaw.prod srw1DLaw).map (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ fun n ↦ p.1 n - p.2 n) =
      markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2) := by
  have hzip : (srw1DLaw.prod srw1DLaw).map (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ fun n ↦ (p.1 n, p.2 n)) =
      markovChainLaw ((Measure.dirac (0 : ℤ)).prod (Measure.dirac (0 : ℤ)))
        (srw1DKernel ∥ₖ srw1DKernel) := by
    rw [srw1DLaw_def]
    exact (Measure.markovChainLaw_parallelComp (Measure.dirac (0 : ℤ)) (Measure.dirac (0 : ℤ))
      srw1DKernel srw1DKernel).symm
  have hcomp : (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ fun n ↦ p.1 n - p.2 n) =
      (fun w : ℕ → ℤ × ℤ ↦ fun n ↦ (w n).1 - (w n).2) ∘
        (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ fun n ↦ (p.1 n, p.2 n)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hzip]
  have hmk := Measure.markovChainLaw_map_comp
    ((Measure.dirac (0 : ℤ)).prod (Measure.dirac (0 : ℤ)))
    (srw1DKernel ∥ₖ srw1DKernel) (srw1DKernel ^ 2) (f := fun q : ℤ × ℤ ↦ q.1 - q.2)
    Measurable.of_discrete (fun ⟨x, y⟩ ↦ diff_step_law x y)
  have hdir : ((Measure.dirac (0 : ℤ)).prod (Measure.dirac (0 : ℤ))).map
      (fun q : ℤ × ℤ ↦ q.1 - q.2) = Measure.dirac (0 : ℤ) := by
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' Measurable.of_discrete]; simp
  rwa [hdir] at hmk

private lemma twoWalkReturnProb_eq_diffChain (n : ℕ) :
    twoWalkReturnProb n =
      (markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)).real
        {w : ℕ → ℤ | w n = 0} := by
  rw [twoWalkReturnProb_def, ← map_diff_srw1DLaw_prod]
  have hs : MeasurableSet {w : ℕ → ℤ | w n = 0} :=
    (measurable_pi_apply n) (measurableSet_singleton 0)
  rw [Measure.real_def, Measure.real_def, Measure.map_apply (by fun_prop) hs]
  congr 2; ext p; simp [sub_eq_zero]

private lemma twoWalkFirstReturnProb_eq_diffChain {k : ℕ} (hk : 1 ≤ k) :
    twoWalkFirstReturnProb k =
      (markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)).real
        {w : ℕ → ℤ | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0} := by
  rw [twoWalkFirstReturnProb_of_pos hk, ← map_diff_srw1DLaw_prod]
  rw [Measure.real_def, Measure.real_def,
    Measure.map_apply (by fun_prop) (measurableSet_diff_firstReturn k)]
  congr 2; ext p; simp [sub_eq_zero]

private lemma twoWalkNoReturnProb_eq_diffChain (m : ℕ) :
    twoWalkNoReturnProb m =
      (markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)).real
        {w : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 m, w j ≠ 0} := by
  rw [twoWalkNoReturnProb_def, ← map_diff_srw1DLaw_prod]
  rw [Measure.real_def, Measure.real_def,
    Measure.map_apply (by fun_prop) (measurableSet_diff_noReturn m)]
  congr 2; ext p; simp [sub_eq_zero]

/-- Exact central binomial formula for the return probability of two independent 1D simple
symmetric random walks: `ℙ(S¹_n = S²_n) = (2n choose n) / 4^n`. -/
theorem twoWalkReturnProb_eq_centralBinom (n : ℕ) :
    twoWalkReturnProb n = ((2 * n).choose n : ℝ) / 4 ^ n := by
  rw [twoWalkReturnProb_eq_diffChain, Measure.real_def,
    Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _),
    ← pow_mul, srw1DKernel_def, integerWalk_pow_even_apply_self]
  have hnn : 0 ≤ (((2 * n).choose n : ℝ) * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ)) ^ n) := by
    positivity
  rw [ENNReal.toReal_ofReal hnn, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, ← mul_pow]
  have h4 : ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ n = (4 ^ n : ℝ)⁻¹ := by
    rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [h4, div_eq_mul_inv]

/-- At time `0`, the two walks start at the same site `0`, so `twoWalkReturnProb 0 = 1`. -/
@[simp, grind =]
theorem twoWalkReturnProb_zero : twoWalkReturnProb 0 = 1 := by
  simp [twoWalkReturnProb_eq_centralBinom]

/-- At `m = 0`, the no-return probability over `{1, …, 0} = ∅` equals `1`. -/
@[simp, grind =]
theorem twoWalkNoReturnProb_zero : twoWalkNoReturnProb 0 = 1 := by simp [twoWalkNoReturnProb_def]

/-- Exact one-step pinning partition function: `Z_1(t) = (1 + e^t) / 2`. -/
theorem twoWalkPinningZ_one (t : ℝ) : twoWalkPinningZ 1 t = (1 + Real.exp t) / 2 := by
  rw [twoWalkPinningZ_def]
  set E : Set ((ℕ → ℤ) × (ℕ → ℤ)) := {p | p.1 1 = p.2 1}
  have hE : MeasurableSet E := measurableSet_eq_at 1
  have hsum_fn : (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦
      Real.exp (t * (pathIntersectionCount 1 p.1 p.2 : ℝ))) =
      E.indicator (fun _ ↦ Real.exp t) + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p; by_cases hp : p.1 1 = p.2 1
    · have hpE : p ∈ E := hp
      simp [Set.indicator_of_mem hpE, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpE),
        pathIntersectionCount_succ, hp]
    · have hpE : p ∉ E := hp
      simp [Set.indicator_of_notMem hpE, Set.indicator_of_mem (Set.mem_compl hpE),
        pathIntersectionCount_succ, hp]
  rw [hsum_fn, integral_add' ((integrable_const (Real.exp t)).indicator hE)
    ((integrable_const (1 : ℝ)).indicator hE.compl),
    integral_indicator_const _ hE, integral_indicator_const _ hE.compl]
  have h1 : (srw1DLaw.prod srw1DLaw).real E = 1 / 2 := by
    have h := twoWalkReturnProb_eq_centralBinom 1
    rw [twoWalkReturnProb_def] at h; norm_num at h; exact h
  have h2 : (srw1DLaw.prod srw1DLaw).real Eᶜ = 1 / 2 := by
    rw [measureReal_compl hE, probReal_univ, h1]; norm_num
  simp only [smul_eq_mul, h1, h2]; ring

/-- Nonnegativity of `twoWalkFirstReturnProb k`. -/
theorem twoWalkFirstReturnProb_nonneg (k : ℕ) : 0 ≤ twoWalkFirstReturnProb k := by
  cases k with | zero => simp | succ k => exact measureReal_nonneg

/-- Nonnegativity of `twoWalkNoReturnProb m`. -/
theorem twoWalkNoReturnProb_nonneg (m : ℕ) : 0 ≤ twoWalkNoReturnProb m := measureReal_nonneg

/-- The probability of avoiding intersection on `{1, …, m}` equals `1 - ∑_{k=1}^m f_k`. -/
theorem twoWalkNoReturnProb_eq_one_sub_sum (m : ℕ) :
    twoWalkNoReturnProb m = 1 - ∑ k ∈ Finset.Icc 1 m, twoWalkFirstReturnProb k := by
  set P := srw1DLaw.prod srw1DLaw
  set A : Set ((ℕ → ℤ) × (ℕ → ℤ)) := {p | ∀ j ∈ Finset.Icc 1 m, p.1 j ≠ p.2 j}
  set F : ℕ → Set ((ℕ → ℤ) × (ℕ → ℤ)) :=
    fun k ↦ {p | p.1 k = p.2 k ∧ ∀ j ∈ Finset.Ioo 0 k, p.1 j ≠ p.2 j}
  have hA : MeasurableSet A := measurableSet_noReturn m
  have hF : ∀ k, MeasurableSet (F k) := measurableSet_firstReturn
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) F := by
    intro k hk l hl hkl; rw [Function.onFun, Set.disjoint_left]; intro p hpk hpl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact hpl.2 k (Finset.mem_Ioo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1, hlt⟩)
        hpk.1
    · exact hpk.2 l (Finset.mem_Ioo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_coe.mp hl)).1, hgt⟩)
        hpl.1
  have hcompl : Aᶜ = ⋃ k ∈ Finset.Icc 1 m, F k := by
    ext p
    simp only [A, F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj, hjeq⟩
      have hex : ∃ i, i ∈ Finset.Icc 1 m ∧ p.1 i = p.2 i := ⟨j, hj, hjeq⟩
      classical
      let k := Nat.find hex
      have hk : k ∈ Finset.Icc 1 m ∧ p.1 k = p.2 k := Nat.find_spec hex
      refine ⟨k, hk.1, hk.2, fun i hi hEq ↦ ?_⟩
      have hi1 : i ∈ Finset.Icc 1 m := by
        simp only [Finset.mem_Ioo, Finset.mem_Icc] at hi hk ⊢; omega
      exact Nat.find_min hex (Finset.mem_Ioo.mp hi).2 ⟨hi1, hEq⟩
    · rintro ⟨k, hk, hkeq, _⟩; exact ⟨k, hk, hkeq⟩
  have hsum : P.real Aᶜ = ∑ k ∈ Finset.Icc 1 m, twoWalkFirstReturnProb k := by
    rw [hcompl, measureReal_biUnion_finset hdisj (fun k _ ↦ hF k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (twoWalkFirstReturnProb_of_pos (Finset.mem_Icc.mp hk).1).symm
  rw [twoWalkNoReturnProb_def, ← hsum, measureReal_compl hA, probReal_univ]; ring

private lemma summable_twoWalkFirstReturnProb : Summable twoWalkFirstReturnProb := by
  refine summable_of_sum_range_le twoWalkFirstReturnProb_nonneg (c := 1) fun N ↦ ?_
  cases N with
  | zero => simp
  | succ m =>
    have hsub : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert (by simp), twoWalkFirstReturnProb_zero, zero_add]
    linarith [twoWalkNoReturnProb_eq_one_sub_sum m, twoWalkNoReturnProb_nonneg m]

/-- Helper: Markov factorization on `markovChainLaw (dirac 0) (srw1DKernel ^ 2)` for a
prefix event `H` at time `k` forcing `w k = 0` and a future-path functional `g`. -/
private lemma integral_diffChain_factor_at_zero (k : ℕ)
    {A : Set (Fin (k + 1) → ℤ)} (hA : MeasurableSet A)
    (hA0 : ∀ u ∈ A, u (Fin.last k) = 0) {g : (ℕ → ℤ) → ℝ}
    (hg : Integrable g (markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2))) :
    let μ := markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)
    let H : Set (ℕ → ℤ) := (fun w (i : Fin (k + 1)) ↦ w i.1) ⁻¹' A
    ∫ w in H, g ((shift ℤ)^[k] w) ∂μ = μ.real H * ∫ w, g w ∂μ := by
  intro μ H
  have hmap := Measure.markovChainLaw_restrict_map_shift_iterate
    (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2) k hA
  have hinit : ((μ.restrict H).map (fun w : ℕ → ℤ ↦ w k)) =
      (μ H) • Measure.dirac (0 : ℤ) := by
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply k) hs, Measure.restrict_apply
      ((measurable_pi_apply k) hs), smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℤ) ∈ s
    · have hsub : H ⊆ (fun w : ℕ → ℤ ↦ w k) ⁻¹' s := by
        intro w hw
        have hwk : w k = 0 := hA0 (fun i : Fin (k + 1) ↦ w i.1) hw
        exact (hwk.symm ▸ h0 : w k ∈ s)
      rw [Set.inter_eq_right.mpr hsub, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
    · have hdisj : (fun w : ℕ → ℤ ↦ w k) ⁻¹' s ∩ H = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hws hw; exact h0 (hA0 (fun i : Fin (k + 1) ↦ w i.1) hw ▸ hws)
      rw [hdisj, measure_empty, Set.indicator_of_notMem h0, mul_zero]
  have hmc_smul : markovChainLaw ((μ H) • Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2) =
      (μ H) • μ := by
    have hcomp1 : markovChainLaw ((μ H) • Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2) =
        (srw1DKernel ^ 2).markovChainKernel ∘ₘ ((μ H) • Measure.dirac (0 : ℤ)) :=
      Measure.markovChainLaw_eq_comp _ _
    have hcomp2 : μ = (srw1DKernel ^ 2).markovChainKernel ∘ₘ Measure.dirac (0 : ℤ) :=
      Measure.markovChainLaw_eq_comp _ _
    ext s hs
    rw [hcomp1, Measure.comp_eq_comp_const_apply]
    change ((μ H • Measure.dirac (0 : ℤ)).bind (srw1DKernel ^ 2).markovChainKernel) s = (μ H • μ) s
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_smul_measure, smul_apply,
      smul_eq_mul]
    congr 1; rw [hcomp2, Measure.comp_eq_comp_const_apply]
    exact (Measure.bind_apply hs (Kernel.aemeasurable _)).symm
  have hshift_eq : (μ.restrict H).map (shift ℤ)^[k] = (μ H) • μ := by
    change ((markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)).restrict H).map
      (shift ℤ)^[k] = _
    rw [hmap, hinit, hmc_smul]
  have hg_aestr : AEStronglyMeasurable g ((μ.restrict H).map (shift ℤ)^[k]) :=
    hshift_eq ▸ hg.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _)
  rw [← integral_map (measurable_shift_iterate k).aemeasurable hg_aestr, hshift_eq,
    integral_smul_measure, smul_eq_mul, Measure.real_def]

/-- Exact discrete renewal equation for the return probabilities: for `n ≥ 1`,
`u_n = ∑_{k=1}^n f_k u_{n - k}`. -/
theorem twoWalkReturnProb_renewal {n : ℕ} (hn : 1 ≤ n) :
    twoWalkReturnProb n =
      ∑ k ∈ Finset.Icc 1 n, twoWalkFirstReturnProb k * twoWalkReturnProb (n - k) := by
  set μ := markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)
  set F : ℕ → Set (ℕ → ℤ) := fun k ↦ {w | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0}
  set E : Set (ℕ → ℤ) := {w | w n = 0}
  have hE : MeasurableSet E := (measurable_pi_apply n) (measurableSet_singleton 0)
  have hF : ∀ k, MeasurableSet (F k) := measurableSet_diff_firstReturn
  have hpart : E = ⋃ k ∈ Finset.Icc 1 n, (F k ∩ E) := diff_firstReturn_partition n hn
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (fun k ↦ F k ∩ E) :=
    diff_firstReturn_disjoint n
  rw [twoWalkReturnProb_eq_diffChain]; change μ.real E = _
  rw [hpart, measureReal_biUnion_finset hdisj (fun k _ ↦ (hF k).inter hE)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  let A : Set (Fin (k + 1) → ℤ) :=
    {u | u (Fin.last k) = 0 ∧ ∀ j : Fin (k + 1), 0 < j.1 → j.1 < k → u j ≠ 0}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hFk_eq : F k = (fun w (i : Fin (k + 1)) ↦ w i.1) ⁻¹' A := by
    ext w; simp only [F, A, Set.mem_ofPred_eq, Set.mem_preimage, Fin.val_last, Finset.mem_Ioo]
    exact ⟨fun ⟨hwk, hne⟩ ↦ ⟨hwk, fun j h0 hlt ↦ hne j.1 ⟨h0, hlt⟩⟩,
      fun ⟨hwk, hne⟩ ↦ ⟨hwk, fun j ⟨h0, hlt⟩ ↦ hne ⟨j, by omega⟩ h0 hlt⟩⟩
  let B : Set (ℕ → ℤ) := {w | w (n - k) = 0}
  have hB : MeasurableSet B := (measurable_pi_apply (n - k)) (measurableSet_singleton 0)
  have hshift_ind : ∀ w, B.indicator (fun _ ↦ (1 : ℝ)) ((shift ℤ)^[k] w) =
      E.indicator (fun _ ↦ (1 : ℝ)) w := fun w ↦ by
    have hEq : (shift ℤ)^[k] w (n - k) = w n := by rw [shift_iterate_apply]; congr 1; omega
    by_cases hw : w n = 0
    · rw [Set.indicator_of_mem (by simpa [B, hEq] using hw),
        Set.indicator_of_mem (by simpa [E] using hw)]
    · rw [Set.indicator_of_notMem (by simpa [B, hEq] using hw),
        Set.indicator_of_notMem (by simpa [E] using hw)]
  have hfac := integral_diffChain_factor_at_zero k hA (fun u hu ↦ hu.1)
    ((integrable_const (1 : ℝ)).indicator hB)
  have hLHS : ∫ w in F k, B.indicator (fun _ ↦ (1 : ℝ)) ((shift ℤ)^[k] w) ∂μ =
      μ.real (F k ∩ E) := by
    simp_rw [hshift_ind]; rw [setIntegral_indicator hE, Set.inter_comm]; simp [Measure.real_def]
  have hRHS : ∫ w, B.indicator (fun _ ↦ (1 : ℝ)) w ∂μ = μ.real B := integral_indicator_one hB
  change ∫ w in (fun w i ↦ w i.1) ⁻¹' A, B.indicator (fun _ ↦ (1 : ℝ)) ((shift ℤ)^[k] w) ∂μ =
      μ.real ((fun w i ↦ w i.1) ⁻¹' A) * ∫ w, B.indicator (fun _ ↦ (1 : ℝ)) w ∂μ at hfac
  rw [← hFk_eq, hLHS, hRHS] at hfac
  rw [hfac, twoWalkFirstReturnProb_eq_diffChain hk1, twoWalkReturnProb_eq_diffChain]

/-- Power-series identity for the central binomial coefficients:
`∑_{n=0}^∞ ((2n choose n) / 4^n) z^n = (1 - z)^{-1/2}` for `z ∈ [0, 1)`. -/
theorem hasSum_centralBinom_div_four_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ (((2 * n).choose n : ℝ) / 4 ^ n) * z ^ n)
      ((1 - z) ^ (-(1 / 2 : ℝ))) := by
  have hball : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hz0]
    exact ENNReal.ofReal_lt_one.mpr hz1
  have hfp := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum hball
  have hval : 1 / (1 - (0 + z)) ^ (1 / 2 : ℝ) = (1 - z) ^ (-(1 / 2 : ℝ)) := by
    rw [zero_add, one_div, Real.rpow_neg (by linarith)]
  rw [hval] at hfp
  refine hfp.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; congr 1
  clear hball hfp hval z hz0 hz1
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : Ring.choose ((1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
        ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) *
          Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n := by
      rw [← Ring.multichoose_eq (1 / 2 : ℝ) (n + 1), ← Ring.multichoose_eq (1 / 2 : ℝ) n]
      have hf1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) (n + 1)
      have hf2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
      simp only [nsmul_eq_mul] at hf1 hf2
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, npow_zero,
        pow_one, Nat.cast_id] at hf1
      have hterm_eq : (1 / 2 : ℝ) + (n • (1 : ℝ)) = 1 / 2 + (n : ℝ) := by simp
      rw [hterm_eq, ← hf2, Nat.factorial_succ, Nat.cast_mul] at hf1
      have hfac_ne : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hkey : ((n : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (n + 1) =
          ((1 / 2 : ℝ) + (n : ℝ)) * Ring.multichoose (1 / 2 : ℝ) n := by
        apply mul_left_cancel₀ hfac_ne
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [← hcast]; linarith
      field_simp [hn1_ne]; linarith
    rw [hstep, ← ih]
    have hcb := Nat.succ_mul_centralBinom_succ n
    simp only [Nat.centralBinom_eq_two_mul_choose] at hcb
    have hcbR : ((n + 1 : ℕ) : ℝ) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) =
        (2 * (2 * (n : ℝ) + 1)) * (((2 * n).choose n : ℕ) : ℝ) := by exact_mod_cast hcb
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hcbR; rw [pow_succ]; field_simp [hn1_ne]; linarith

/-- Exact generating function of the first-return probabilities on `[0, 1]`:
`∑' k, twoWalkFirstReturnProb k * z^k = 1 - √(1 - z)`. -/
theorem tsum_twoWalkFirstReturnProb_mul_pow {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∑' k : ℕ, twoWalkFirstReturnProb k * z ^ k = 1 - Real.sqrt (1 - z) := by
  have hf_nonneg : ∀ k, 0 ≤ twoWalkFirstReturnProb k := twoWalkFirstReturnProb_nonneg
  have hf_summable : Summable twoWalkFirstReturnProb := summable_twoWalkFirstReturnProb
  have hlt1 : ∀ x : ℝ, 0 ≤ x → x < 1 →
      ∑' k : ℕ, twoWalkFirstReturnProb k * x ^ k = 1 - Real.sqrt (1 - x) := by
    intro x hx0 hx1
    have hf_x : Summable (fun k : ℕ ↦ twoWalkFirstReturnProb k * x ^ k) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hf_nonneg k) (pow_nonneg hx0 k))
        (fun k ↦ mul_le_of_le_one_right (hf_nonneg k) (pow_le_one₀ hx0 hx1.le)) hf_summable
    have hU_has : HasSum (fun n : ℕ ↦ twoWalkReturnProb n * x ^ n)
        ((1 - x) ^ (-(1 / 2 : ℝ))) := by
      simpa only [twoWalkReturnProb_eq_centralBinom] using hasSum_centralBinom_div_four_pow hx0 hx1
    have hU_sum : Summable (fun n : ℕ ↦ twoWalkReturnProb n * x ^ n) := hU_has.summable
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        (twoWalkFirstReturnProb p.1 * x ^ p.1) * (twoWalkReturnProb p.2 * x ^ p.2)) :=
      hf_x.mul_of_nonneg hU_sum (fun k ↦ mul_nonneg (hf_nonneg k) (pow_nonneg hx0 k))
        (fun n ↦ mul_nonneg (by rw [twoWalkReturnProb_def]; exact measureReal_nonneg)
          (pow_nonneg hx0 n))
    have hcauchy := hf_x.tsum_mul_tsum_eq_tsum_sum_range hU_sum hprod_sum
    have hterm : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          (twoWalkFirstReturnProb k * x ^ k) * (twoWalkReturnProb (n - k) * x ^ (n - k)) =
          if n = 0 then 0 else twoWalkReturnProb n * x ^ n := fun n ↦ by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hsub : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsub, Finset.sum_insert (by simp), twoWalkFirstReturnProb_zero, zero_mul, zero_mul,
          zero_add, twoWalkReturnProb_renewal (by omega), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        calc (twoWalkFirstReturnProb k * x ^ k) * (twoWalkReturnProb (m + 1 - k) * x ^ (m + 1 - k))
            = (twoWalkFirstReturnProb k * twoWalkReturnProb (m + 1 - k)) *
                (x ^ k * x ^ (m + 1 - k)) := by ring
          _ = twoWalkFirstReturnProb k * twoWalkReturnProb (m + 1 - k) * x ^ (m + 1) := by
              rw [← pow_add, Nat.add_sub_of_le hkm]
    simp_rw [hterm] at hcauchy
    have htsum_tail : (∑' n : ℕ, if n = 0 then (0 : ℝ) else twoWalkReturnProb n * x ^ n) =
        (∑' n : ℕ, twoWalkReturnProb n * x ^ n) - 1 := by
      have hsplit := hU_sum.tsum_eq_zero_add
      have hsum_ite : Summable (fun n : ℕ ↦
          if n = 0 then (0 : ℝ) else twoWalkReturnProb n * x ^ n) := by
        refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hU_sum
        · by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte]
            exact mul_nonneg (by rw [twoWalkReturnProb_def]; exact measureReal_nonneg)
              (pow_nonneg hx0 n)
        · by_cases hn : n = 0
          · simp only [hn, ↓reduceIte]
            exact mul_nonneg (by rw [twoWalkReturnProb_def]; exact measureReal_nonneg)
              (pow_nonneg hx0 0)
          · simp [hn]
      rw [hsum_ite.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add]
      have hsub_eq : (∑' n : ℕ, if n + 1 = 0 then (0 : ℝ) else
          twoWalkReturnProb (n + 1) * x ^ (n + 1)) =
          ∑' n : ℕ, twoWalkReturnProb (n + 1) * x ^ (n + 1) := tsum_congr fun n ↦ by simp
      rw [hsub_eq]; simp only [twoWalkReturnProb_zero, pow_zero, mul_one] at hsplit; linarith
    rw [htsum_tail, hU_has.tsum_eq] at hcauchy
    have h1x_pos : 0 < 1 - x := by linarith
    have hU_pos : 0 < (1 - x) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1x_pos _
    have hinv : ((1 - x) ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt (1 - x) := by
      rw [← Real.rpow_neg h1x_pos.le, neg_neg, Real.sqrt_eq_rpow]
    have hsolve : ∑' k : ℕ, twoWalkFirstReturnProb k * x ^ k =
        1 - ((1 - x) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      have hc : (∑' k : ℕ, twoWalkFirstReturnProb k * x ^ k) * (1 - x) ^ (-(1 / 2 : ℝ)) =
          (1 - x) ^ (-(1 / 2 : ℝ)) - 1 := hcauchy
      rw [eq_sub_iff_add_eq]; apply mul_right_cancel₀ hU_pos.ne'
      calc (∑' k : ℕ, twoWalkFirstReturnProb k * x ^ k + ((1 - x) ^ (-(1 / 2 : ℝ)))⁻¹) *
              (1 - x) ^ (-(1 / 2 : ℝ))
          = (∑' k : ℕ, twoWalkFirstReturnProb k * x ^ k) * (1 - x) ^ (-(1 / 2 : ℝ)) +
              ((1 - x) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - x) ^ (-(1 / 2 : ℝ)) := by ring
        _ = ((1 - x) ^ (-(1 / 2 : ℝ)) - 1) + 1 := by rw [hc, inv_mul_cancel₀ hU_pos.ne']
        _ = 1 * (1 - x) ^ (-(1 / 2 : ℝ)) := by ring
    rw [hsolve, hinv]
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · simp only [one_pow, mul_one, sub_self, Real.sqrt_zero, sub_zero]
    have hlim_rhs : Tendsto (fun x : ℝ ↦ 1 - Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 1) := by
      have h : Tendsto (fun x : ℝ ↦ 1 - Real.sqrt (1 - x)) (𝓝 (1 : ℝ)) (𝓝 1) := by
        convert (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.sqrt (1 - x)).continuousAt.tendsto
          using 2; norm_num
      exact h.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    have hlim_lhs : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, twoWalkFirstReturnProb k * x ^ k)
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, twoWalkFirstReturnProb k)) := by
      refine tendsto_tsum_of_dominated_convergence hf_summable (fun k ↦ ?_) ?_
      · have h : Tendsto (fun x : ℝ ↦ twoWalkFirstReturnProb k * x ^ k) (𝓝 (1 : ℝ))
            (𝓝 (twoWalkFirstReturnProb k)) := by
          convert (by fun_prop : Continuous fun x : ℝ ↦
            twoWalkFirstReturnProb k * x ^ k).continuousAt.tendsto using 2; simp
        exact h.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx k
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nonneg k) (pow_nonneg hx.1.le k))]
        exact mul_le_of_le_one_right (hf_nonneg k) (pow_le_one₀ hx.1.le hx.2.le)
    exact tendsto_nhds_unique (hlim_lhs.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; exact hlt1 x hx.1.le hx.2)) hlim_rhs
  · exact hlt1 z hz.1 hz1

/-- The first-return probabilities sum to `1`: `∑' k, twoWalkFirstReturnProb k = 1`. -/
theorem tsum_twoWalkFirstReturnProb : ∑' k : ℕ, twoWalkFirstReturnProb k = 1 := by
  simpa using tsum_twoWalkFirstReturnProb_mul_pow (z := 1) ⟨by norm_num, le_rfl⟩

end ReturnProbabilities

/-! ### Pinning renewal equations -/

section PinningRenewal

private def pathZeroCount (n : ℕ) (w : ℕ → ℤ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i ↦ w i = 0)).card

private lemma pathZeroCount_succ (r : ℕ) (u : ℕ → ℤ) :
    pathZeroCount (r + 1) u = pathZeroCount r u + if u (r + 1) = 0 then 1 else 0 := by
  rw [pathZeroCount, pathZeroCount]
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h <;> simp [Finset.card_insert_of_notMem, h]

private lemma measurable_pathZeroCount (n : ℕ) : Measurable (pathZeroCount n) := by
  induction n with
  | zero =>
    have : pathZeroCount 0 = fun _ ↦ 0 := by ext w; simp [pathZeroCount]
    rw [this]; exact measurable_const
  | succ n ih =>
    have hstep : pathZeroCount (n + 1) = fun u ↦
        pathZeroCount n u + if u (n + 1) = 0 then 1 else 0 := by ext u; exact pathZeroCount_succ n u
    rw [hstep]
    exact ih.add (Measurable.ite ((measurable_pi_apply (n + 1)) (measurableSet_singleton 0))
      measurable_const measurable_const)

private lemma pathZeroCount_le (n : ℕ) (w : ℕ → ℤ) : pathZeroCount n w ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma pathZeroCount_add (k m : ℕ) (w : ℕ → ℤ) :
    pathZeroCount (k + m) w = pathZeroCount k w + pathZeroCount m ((shift ℤ)^[k] w) := by
  induction m with
  | zero => simp [pathZeroCount]
  | succ m ih =>
    rw [← Nat.add_assoc, pathZeroCount_succ (k + m) w, ih, pathZeroCount_succ m ((shift ℤ)^[k] w),
      shift_iterate_apply]
    have hidx : m + 1 + k = k + m + 1 := by omega
    rw [hidx, Nat.add_assoc]

private lemma integrable_exp_mul_pathZeroCount (n : ℕ) (t : ℝ) :
    Integrable (fun w : ℕ → ℤ ↦ Real.exp (t * (pathZeroCount n w : ℝ)))
      (markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)) := by
  have hm : Measurable (fun w : ℕ → ℤ ↦ Real.exp (t * (pathZeroCount n w : ℝ))) :=
    (measurable_const.mul (Measurable.of_discrete.comp (measurable_pathZeroCount n))).exp
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|t| * (n : ℝ)))
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr <| calc
    t * (pathZeroCount n w : ℝ) ≤ |t| * (pathZeroCount n w : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (Nat.cast_nonneg _)
    _ ≤ |t| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast pathZeroCount_le n w) (abs_nonneg t)

private lemma twoWalkPinningZ_eq_diffChain (n : ℕ) (t : ℝ) :
    twoWalkPinningZ n t =
      ∫ w : ℕ → ℤ, Real.exp (t * (pathZeroCount n w : ℝ))
        ∂(markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)) := by
  rw [twoWalkPinningZ_def, ← map_diff_srw1DLaw_prod]
  have hf : AEStronglyMeasurable (fun w : ℕ → ℤ ↦ Real.exp (t * (pathZeroCount n w : ℝ)))
      ((srw1DLaw.prod srw1DLaw).map (fun p ↦ fun i ↦ p.1 i - p.2 i)) :=
    (measurable_const.mul (Measurable.of_discrete.comp
      (measurable_pathZeroCount n))).exp.aestronglyMeasurable
  rw [integral_map (by fun_prop) hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [show pathIntersectionCount n p.1 p.2 = pathZeroCount n (fun i ↦ p.1 i - p.2 i) by
    simp only [pathIntersectionCount_def, pathZeroCount, sub_eq_zero]]

private lemma twoWalkPinningZConstrained_eq_diffChain (n : ℕ) (t : ℝ) :
    twoWalkPinningZConstrained n t =
      ∫ w : ℕ → ℤ, {u : ℕ → ℤ | u n = 0}.indicator
        (fun u ↦ Real.exp (t * (pathZeroCount n u : ℝ))) w
        ∂(markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)) := by
  rw [twoWalkPinningZConstrained_def, ← map_diff_srw1DLaw_prod]
  have hs : MeasurableSet {u : ℕ → ℤ | u n = 0} :=
    (measurable_pi_apply n) (measurableSet_singleton 0)
  have hf : AEStronglyMeasurable
      ({u : ℕ → ℤ | u n = 0}.indicator (fun u ↦ Real.exp (t * (pathZeroCount n u : ℝ))))
      ((srw1DLaw.prod srw1DLaw).map (fun p ↦ fun i ↦ p.1 i - p.2 i)) :=
    ((measurable_const.mul (Measurable.of_discrete.comp
      (measurable_pathZeroCount n))).exp.indicator hs).aestronglyMeasurable
  rw [integral_map (by fun_prop) hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  by_cases hp : p.1 n = p.2 n
  · simp only [Set.indicator_of_mem (show p ∈ {q : (ℕ → ℤ) × (ℕ → ℤ) | q.1 n = q.2 n} from hp),
      Set.indicator_of_mem (show (fun i ↦ p.1 i - p.2 i) ∈ {u : ℕ → ℤ | u n = 0} from
        sub_eq_zero.mpr hp)]
    rw [show pathIntersectionCount n p.1 p.2 = pathZeroCount n (fun i ↦ p.1 i - p.2 i) by
      simp only [pathIntersectionCount_def, pathZeroCount, sub_eq_zero]]
  · simp only [Set.indicator_of_notMem (show p ∉ {q : (ℕ → ℤ) × (ℕ → ℤ) | q.1 n = q.2 n} from hp),
      Set.indicator_of_notMem (show (fun i ↦ p.1 i - p.2 i) ∉ {u : ℕ → ℤ | u n = 0} from
        sub_ne_zero.mpr hp)]

/-- At horizon `n = 0`, the constrained pinning partition function equals `1`. -/
@[simp, grind =]
theorem twoWalkPinningZConstrained_zero (t : ℝ) : twoWalkPinningZConstrained 0 t = 1 := by
  rw [twoWalkPinningZConstrained_eq_diffChain]
  have hae := markovChainLaw_dirac_ae_apply_zero (srw1DKernel ^ 2) (0 : ℤ)
  have hcongr : (fun w : ℕ → ℤ ↦ {u : ℕ → ℤ | u 0 = 0}.indicator
      (fun u ↦ Real.exp (t * (pathZeroCount 0 u : ℝ))) w) =ᵐ[
        markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)] fun _ ↦ (1 : ℝ) :=
    hae.mono fun w hw ↦ by
      simp [Set.indicator_of_mem (show w ∈ {u : ℕ → ℤ | u 0 = 0} from hw), pathZeroCount]
  rw [integral_congr_ae hcongr]; simp

/-- Nonnegativity of `twoWalkPinningZConstrained n t`. -/
theorem twoWalkPinningZConstrained_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ twoWalkPinningZConstrained n t :=
  integral_nonneg fun p ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) p

/-- Exact renewal equation for the constrained pinning partition function: for `n ≥ 1`,
`Z_n^{con}(t) = ∑_{k=1}^n e^t f_k Z_{n-k}^{con}(t)`. -/
theorem twoWalkPinningZConstrained_renewal {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    twoWalkPinningZConstrained n t =
      ∑ k ∈ Finset.Icc 1 n,
        Real.exp t * twoWalkFirstReturnProb k * twoWalkPinningZConstrained (n - k) t := by
  set μ := markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)
  set F : ℕ → Set (ℕ → ℤ) := fun k ↦ {w | w k = 0 ∧ ∀ j ∈ Finset.Ioo 0 k, w j ≠ 0}
  set E : Set (ℕ → ℤ) := {w | w n = 0}
  have hE : MeasurableSet E := (measurable_pi_apply n) (measurableSet_singleton 0)
  have hpart : E = ⋃ k ∈ Finset.Icc 1 n, (F k ∩ E) := diff_firstReturn_partition n hn
  rw [twoWalkPinningZConstrained_eq_diffChain, integral_indicator hE]
  change ∫ w in E, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ = _
  rw [hpart, integral_biUnion_finset (Finset.Icc 1 n)
    (fun k _ ↦ (measurableSet_diff_firstReturn k).inter hE) (diff_firstReturn_disjoint n)
    (fun k _ ↦ (integrable_exp_mul_pathZeroCount n t).integrableOn)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  let A : Set (Fin (k + 1) → ℤ) :=
    {u | u (Fin.last k) = 0 ∧ ∀ j : Fin (k + 1), 0 < j.1 → j.1 < k → u j ≠ 0}
  have hFk_eq : F k = (fun w (i : Fin (k + 1)) ↦ w i.1) ⁻¹' A := by
    ext w; simp only [F, A, Set.mem_ofPred_eq, Set.mem_preimage, Fin.val_last, Finset.mem_Ioo]
    exact ⟨fun ⟨hwk, hne⟩ ↦ ⟨hwk, fun j h0 hlt ↦ hne j.1 ⟨h0, hlt⟩⟩,
      fun ⟨hwk, hne⟩ ↦ ⟨hwk, fun j ⟨h0, hlt⟩ ↦ hne ⟨j, by omega⟩ h0 hlt⟩⟩
  let B : Set (ℕ → ℤ) := {w | w (n - k) = 0}
  have hB : MeasurableSet B := (measurable_pi_apply (n - k)) (measurableSet_singleton 0)
  let g : (ℕ → ℤ) → ℝ := B.indicator (fun u ↦ Real.exp (t * (pathZeroCount (n - k) u : ℝ)))
  have hfac := integral_diffChain_factor_at_zero k (A := A) MeasurableSet.of_discrete
    (fun u hu ↦ hu.1) ((integrable_exp_mul_pathZeroCount (n - k) t).indicator hB)
  change ∫ w in (fun w i ↦ w i.1) ⁻¹' A, g ((shift ℤ)^[k] w) ∂μ =
      μ.real ((fun w i ↦ w i.1) ⁻¹' A) * ∫ w, g w ∂μ at hfac
  rw [← hFk_eq] at hfac
  have hcnt_on : ∀ w ∈ F k, pathZeroCount k w = 1 := fun w hw ↦ by
    rw [pathZeroCount]
    have hfilt : (Finset.Icc 1 k).filter (fun i ↦ w i = 0) = {k} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hik⟩, hwi⟩ ↦ by_contra fun hne ↦
          hw.2 i (Finset.mem_Ioo.mpr ⟨by omega, lt_of_le_of_ne hik hne⟩) hwi,
        by rintro rfl; exact ⟨⟨hk1, le_rfl⟩, hw.1⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hLHS : ∫ w in F k ∩ E, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ =
      Real.exp t * ∫ w in F k, g ((shift ℤ)^[k] w) ∂μ := by
    have hs := setIntegral_indicator (μ := μ) (s := F k)
      (f := fun u ↦ Real.exp (t * (pathZeroCount n u : ℝ))) hE
    rw [← hs, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_diff_firstReturn k) fun w hw ↦ ?_
    have hshift_eq : (shift ℤ)^[k] w (n - k) = w n := by rw [shift_iterate_apply]; congr 1; omega
    by_cases hwn : w n = 0
    · simp only [g, Set.indicator_of_mem (show w ∈ E from hwn),
        Set.indicator_of_mem (show (shift ℤ)^[k] w ∈ B by simpa [B, hshift_eq] using hwn)]
      have hadd : pathZeroCount n w = 1 + pathZeroCount (n - k) ((shift ℤ)^[k] w) := by
        conv_lhs => rw [show n = k + (n - k) from (Nat.add_sub_of_le hkn).symm]
        rw [pathZeroCount_add, hcnt_on w hw]
      rw [hadd, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
    · simp [g, Set.indicator_of_notMem (show w ∉ E from hwn),
        Set.indicator_of_notMem (show (shift ℤ)^[k] w ∉ B by simpa [B, hshift_eq] using hwn)]
  rw [hLHS, hfac, twoWalkFirstReturnProb_eq_diffChain hk1,
    twoWalkPinningZConstrained_eq_diffChain]
  ring

private lemma twoWalkPinningZ_renewal_term (n m : ℕ) (hmn : m ≤ n) (t : ℝ) :
    let μ := markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)
    let L_m : Set (ℕ → ℤ) := {w | w m = 0 ∧ ∀ j ∈ Finset.Ioc m n, w j ≠ 0}
    ∫ w in L_m, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ =
      twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m) := by
  intro μ L_m
  have hLm_meas : MeasurableSet L_m := by
    have hEq : L_m = {w | w m = 0} ∩ ⋂ j ∈ Finset.Ioc m n, {w | w j ≠ 0} := by ext w; simp [L_m]
    rw [hEq]
    exact ((measurable_pi_apply m) (measurableSet_singleton 0)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        ((measurable_pi_apply j) (measurableSet_singleton 0)).compl)
  have hcnt_eq : ∀ w ∈ L_m, pathZeroCount n w = pathZeroCount m w := by
    intro w hw; rw [pathZeroCount, pathZeroCount]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, hin⟩, hwi⟩; refine ⟨⟨hi1, ?_⟩, hwi⟩
      by_contra hgt; exact hw.2 i (Finset.mem_Ioc.mpr ⟨by omega, hin⟩) hwi
    · rintro ⟨⟨hi1, him⟩, hwi⟩; exact ⟨⟨hi1, le_trans him hmn⟩, hwi⟩
  let B : Set (ℕ → ℤ) := {v | ∀ j ∈ Finset.Icc 1 (n - m), v j ≠ 0}
  have hB : MeasurableSet B := measurableSet_diff_noReturn (n - m)
  let E_m : Set (ℕ → ℤ) := {w | w m = 0}
  have hEm : MeasurableSet E_m := (measurable_pi_apply m) (measurableSet_singleton 0)
  let A_r : ℕ → Set (Fin (m + 1) → ℤ) := fun r ↦
    {u | u (Fin.last m) = 0 ∧
      ((Finset.Icc 1 m).filter
        (fun i ↦ if hi : i ≤ m then u ⟨i, by omega⟩ = 0 else False)).card = r}
  have hAr_meas : ∀ r, MeasurableSet (A_r r) := fun _ ↦ MeasurableSet.of_discrete
  let H_r : ℕ → Set (ℕ → ℤ) := fun r ↦ (fun w (i : Fin (m + 1)) ↦ w i.1) ⁻¹' A_r r
  have hHr_meas : ∀ r, MeasurableSet (H_r r) := fun r ↦ (hAr_meas r).preimage (by fun_prop)
  have hHr_eq : ∀ r, H_r r = {w : ℕ → ℤ | w m = 0 ∧ pathZeroCount m w = r} := fun r ↦ by
    ext w; simp only [H_r, A_r, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, pathZeroCount]
    have hfilt : (Finset.Icc 1 m).filter (fun i ↦ if hi : i ≤ m then w i = 0 else False) =
        (Finset.Icc 1 m).filter (fun i ↦ w i = 0) := by
      ext i; by_cases hi : i ≤ m <;> simp [hi]
    rw [hfilt]
  have hHr_disj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) H_r := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
    rw [hHr_eq] at hw₁ hw₂; exact hne (hw₁.2.symm.trans hw₂.2)
  have hLm_eq : L_m = ⋃ r ∈ Finset.range (m + 1), (H_r r ∩ (shift ℤ)^[m] ⁻¹' B) := by
    ext w
    simp only [L_m, B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      hHr_eq, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hwm, hne⟩; refine ⟨pathZeroCount m w, pathZeroCount_le m w, ⟨hwm, rfl⟩, fun j hj ↦ ?_⟩
      rw [shift_iterate_apply]
      exact hne (j + m) (by simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj ⊢; omega)
    · rintro ⟨_, _, ⟨hwm, _⟩, hne⟩; refine ⟨hwm, fun j hj ↦ ?_⟩
      have h := hne (j - m) (by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢; omega)
      rwa [shift_iterate_apply, Nat.sub_add_cancel (le_of_lt (Finset.mem_Ioc.mp hj).1)] at h
  have hLm_disj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ)
      (fun r ↦ H_r r ∩ (shift ℤ)^[m] ⁻¹' B) := fun r₁ hr₁ r₂ hr₂ hne ↦
    (hHr_disj hr₁ hr₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hEm_eq : E_m = ⋃ r ∈ Finset.range (m + 1), H_r r := by
    ext w; simp only [E_m, Set.mem_ofPred_eq, Set.mem_iUnion, hHr_eq, Finset.mem_range,
      Nat.lt_succ_iff]
    exact ⟨fun hwm ↦ ⟨pathZeroCount m w, pathZeroCount_le m w, hwm, rfl⟩,
      fun ⟨_, _, hwm, _⟩ ↦ hwm⟩
  calc ∫ w in L_m, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ
      = ∫ w in L_m, Real.exp (t * (pathZeroCount m w : ℝ)) ∂μ :=
        setIntegral_congr_fun hLm_meas fun w hw ↦ by rw [hcnt_eq w hw]
    _ = ∑ r ∈ Finset.range (m + 1),
          ∫ w in H_r r ∩ (shift ℤ)^[m] ⁻¹' B, Real.exp (t * (pathZeroCount m w : ℝ)) ∂μ := by
        rw [hLm_eq, integral_biUnion_finset (Finset.range (m + 1))
          (fun r _ ↦ (hHr_meas r).inter (hB.preimage (measurable_shift_iterate m))) hLm_disj
          (fun r _ ↦ (integrable_exp_mul_pathZeroCount m t).integrableOn)]
    _ = ∑ r ∈ Finset.range (m + 1), Real.exp (t * (r : ℝ)) * (μ.real (H_r r) * μ.real B) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hconst : ∫ w in H_r r ∩ (shift ℤ)^[m] ⁻¹' B,
            Real.exp (t * (pathZeroCount m w : ℝ)) ∂μ = Real.exp (t * (r : ℝ)) *
              ∫ w in H_r r, B.indicator (fun _ ↦ (1 : ℝ)) ((shift ℤ)^[m] w) ∂μ := by
          have hs := setIntegral_indicator (μ := μ) (s := H_r r)
            (f := fun u ↦ Real.exp (t * (pathZeroCount m u : ℝ)))
            (hB.preimage (measurable_shift_iterate m))
          rw [← hs, ← integral_const_mul]
          refine setIntegral_congr_fun (hHr_meas r) fun w hw ↦ ?_
          rw [hHr_eq] at hw
          by_cases hBmem : (shift ℤ)^[m] w ∈ B
          · simp [Set.indicator_of_mem (show w ∈ (shift ℤ)^[m] ⁻¹' B from hBmem),
              Set.indicator_of_mem hBmem, hw.2]
          · simp [Set.indicator_of_notMem (show w ∉ (shift ℤ)^[m] ⁻¹' B from hBmem),
              Set.indicator_of_notMem hBmem]
        rw [hconst]
        have hfac := integral_diffChain_factor_at_zero m (hAr_meas r) (fun u hu ↦ hu.1)
          ((integrable_const (1 : ℝ)).indicator hB)
        have hBint : ∫ w, B.indicator (fun _ ↦ (1 : ℝ)) w ∂μ = μ.real B := integral_indicator_one hB
        change ∫ w in H_r r, B.indicator (fun _ ↦ (1 : ℝ)) ((shift ℤ)^[m] w) ∂μ =
            μ.real (H_r r) * ∫ w, B.indicator (fun _ ↦ (1 : ℝ)) w ∂μ at hfac
        rw [hfac, hBint]
    _ = (∑ r ∈ Finset.range (m + 1), Real.exp (t * (r : ℝ)) * μ.real (H_r r)) * μ.real B := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m) := by
        rw [twoWalkPinningZConstrained_eq_diffChain, twoWalkNoReturnProb_eq_diffChain]
        change (∑ r ∈ Finset.range (m + 1), Real.exp (t * (r : ℝ)) * μ.real (H_r r)) * μ.real B =
            (∫ w, E_m.indicator (fun u ↦ Real.exp (t * (pathZeroCount m u : ℝ))) w ∂μ) * μ.real B
        congr 1
        rw [integral_indicator hEm, hEm_eq,
          integral_biUnion_finset (Finset.range (m + 1)) (fun r _ ↦ hHr_meas r) hHr_disj
            (fun r _ ↦ (integrable_exp_mul_pathZeroCount m t).integrableOn)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hEq : ∫ w in H_r r, Real.exp (t * (pathZeroCount m w : ℝ)) ∂μ =
            ∫ _ in H_r r, Real.exp (t * (r : ℝ)) ∂μ :=
          setIntegral_congr_fun (hHr_meas r) fun w hw ↦ by rw [hHr_eq] at hw; rw [hw.2]
        rw [hEq, setIntegral_const, smul_eq_mul, mul_comm]

/-- Exact last-return renewal decomposition of the free pinning partition function:
`Z_n(t) = ∑_{m=0}^n Z_m^{con}(t) * twoWalkNoReturnProb (n - m)`. -/
theorem twoWalkPinningZ_renewal (n : ℕ) (t : ℝ) :
    twoWalkPinningZ n t =
      ∑ m ∈ Finset.range (n + 1),
        twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m) := by
  set μ := markovChainLaw (Measure.dirac (0 : ℤ)) (srw1DKernel ^ 2)
  set L : ℕ → Set (ℕ → ℤ) := fun m ↦ {w | w m = 0 ∧ ∀ j ∈ Finset.Ioc m n, w j ≠ 0}
  have hL : ∀ m, MeasurableSet (L m) := fun m ↦ by
    have hEq : L m = {w | w m = 0} ∩ ⋂ j ∈ Finset.Ioc m n, {w | w j ≠ 0} := by ext w; simp [L]
    rw [hEq]; exact ((measurable_pi_apply m) (measurableSet_singleton 0)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        ((measurable_pi_apply j) (measurableSet_singleton 0)).compl)
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) L := by
    intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
    have hm₁_le : m₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hm₁ |> Finset.mem_range.mp)
    have hm₂_le : m₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hm₂ |> Finset.mem_range.mp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw₁.2 m₂ (Finset.mem_Ioc.mpr ⟨hlt, hm₂_le⟩) hw₂.1
    · exact hw₂.2 m₁ (Finset.mem_Ioc.mpr ⟨hgt, hm₁_le⟩) hw₁.1
  have hcover : ∀ᵐ w ∂μ, w ∈ ⋃ m ∈ Finset.range (n + 1), L m := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (srw1DKernel ^ 2) (0 : ℤ)] with w hw0
    simp only [Set.mem_iUnion, L, Set.mem_ofPred_eq]
    let S := (Finset.range (n + 1)).filter (fun m ↦ w m = 0)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, hw0⟩⟩
    let m := S.max' hS; have hmS : m ∈ S := Finset.max'_mem S hS
    refine ⟨m, (Finset.mem_filter.mp hmS).1, (Finset.mem_filter.mp hmS).2, fun j hj hwj ↦ ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hj).2), hwj⟩
    exact absurd (Finset.le_max' S j hjS) (not_le_of_gt (Finset.mem_Ioc.mp hj).1)
  have hunion_eq : ∫ w, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ =
      ∫ w in ⋃ m ∈ Finset.range (n + 1), L m, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ := by
    rw [← integral_indicator (Finset.measurableSet_biUnion _ fun m _ ↦ hL m)]
    exact integral_congr_ae (hcover.mono fun w hw ↦
      (Set.indicator_of_mem hw (fun u ↦ Real.exp (t * (pathZeroCount n u : ℝ)))).symm)
  rw [twoWalkPinningZ_eq_diffChain]
  change ∫ w, Real.exp (t * (pathZeroCount n w : ℝ)) ∂μ = _
  rw [hunion_eq, integral_biUnion_finset (Finset.range (n + 1)) (fun m _ ↦ hL m) hdisj
    (fun m _ ↦ (integrable_exp_mul_pathZeroCount n t).integrableOn)]
  exact Finset.sum_congr rfl fun m hm ↦
    twoWalkPinningZ_renewal_term n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) t

end PinningRenewal

/-! ### Non-asymptotic two-sided bounds, exact free-energy limit, and small-`t` asymptotic -/

section BoundsAndLimits

private noncomputable def tiltedWeight (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp t * twoWalkFirstReturnProb k * (2 * Real.exp (-t) - Real.exp (-2 * t)) ^ k

private lemma tiltedWeight_zero (t : ℝ) : tiltedWeight t 0 = 0 := by simp [tiltedWeight]

private lemma tiltedWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ tiltedWeight t k := by
  unfold tiltedWeight
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg t) (twoWalkFirstReturnProb_nonneg k))
    (pow_nonneg (two_mul_exp_neg_sub_exp_neg_two_pos ht).le k)

private lemma tsum_tiltedWeight {t : ℝ} (ht : 0 ≤ t) : ∑' k : ℕ, tiltedWeight t k = 1 := by
  set z := 2 * Real.exp (-t) - Real.exp (-2 * t)
  have hz : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(two_mul_exp_neg_sub_exp_neg_two_pos ht).le, two_mul_exp_neg_sub_exp_neg_two_le_one t⟩
  have hsqrt : Real.sqrt (1 - z) = 1 - Real.exp (-t) := by
    have h1 : 1 - z = (1 - Real.exp (-t)) ^ 2 := by
      dsimp [z]; rw [two_mul_exp_neg_sub_exp_neg_two_eq]; ring
    rw [h1, Real.sqrt_sq (by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)])]
  have hpull : (∑' k : ℕ, tiltedWeight t k) =
      Real.exp t * ∑' k : ℕ, twoWalkFirstReturnProb k * z ^ k := by
    rw [← tsum_mul_left]; congr 1; ext k; unfold tiltedWeight; ring
  rw [hpull, tsum_twoWalkFirstReturnProb_mul_pow hz, hsqrt, sub_sub_cancel, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero]

private lemma summable_tiltedWeight {t : ℝ} (ht : 0 ≤ t) : Summable (tiltedWeight t) := by
  set z := 2 * Real.exp (-t) - Real.exp (-2 * t)
  refine Summable.of_nonneg_of_le (tiltedWeight_nonneg ht) (fun k ↦ ?_)
    (summable_twoWalkFirstReturnProb.mul_left (Real.exp t))
  unfold tiltedWeight
  calc Real.exp t * twoWalkFirstReturnProb k * z ^ k
      ≤ Real.exp t * twoWalkFirstReturnProb k * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (two_mul_exp_neg_sub_exp_neg_two_pos ht).le
          (two_mul_exp_neg_sub_exp_neg_two_le_one t))
          (mul_nonneg (Real.exp_nonneg t) (twoWalkFirstReturnProb_nonneg k))
    _ = Real.exp t * twoWalkFirstReturnProb k := mul_one _

private lemma sum_Icc_tiltedWeight_le_one {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, tiltedWeight t k ≤ 1 := by
  rw [← tsum_tiltedWeight ht]
  exact (summable_tiltedWeight ht).sum_le_tsum (Finset.Icc 1 m) (fun k _ ↦ tiltedWeight_nonneg ht k)

private noncomputable def tiltedConstrained (t : ℝ) (m : ℕ) : ℝ :=
  twoWalkPinningZConstrained m t * (2 * Real.exp (-t) - Real.exp (-2 * t)) ^ m

private lemma tiltedConstrained_zero (t : ℝ) : tiltedConstrained t 0 = 1 := by
  simp [tiltedConstrained]

private lemma tiltedConstrained_renewal (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    tiltedConstrained t m =
      ∑ k ∈ Finset.Icc 1 m, tiltedWeight t k * tiltedConstrained t (m - k) := by
  unfold tiltedConstrained tiltedWeight
  rw [twoWalkPinningZConstrained_renewal hm t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  set z := 2 * Real.exp (-t) - Real.exp (-2 * t)
  calc Real.exp t * twoWalkFirstReturnProb k * twoWalkPinningZConstrained (m - k) t * z ^ m
      = Real.exp t * twoWalkFirstReturnProb k * twoWalkPinningZConstrained (m - k) t *
          (z ^ k * z ^ (m - k)) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    _ = Real.exp t * twoWalkFirstReturnProb k * z ^ k *
          (twoWalkPinningZConstrained (m - k) t * z ^ (m - k)) := by ring

private lemma tiltedConstrained_bounds {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    0 ≤ tiltedConstrained t m ∧ tiltedConstrained t m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [tiltedConstrained_zero]; exact ⟨zero_le_one, le_rfl⟩
    | succ r =>
      rw [tiltedConstrained_renewal t (Nat.succ_pos r)]
      constructor
      · refine Finset.sum_nonneg fun k hk ↦ ?_
        have hlt : r + 1 - k < r + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
        exact mul_nonneg (tiltedWeight_nonneg ht k) (ih _ hlt).1
      · calc ∑ k ∈ Finset.Icc 1 (r + 1), tiltedWeight t k * tiltedConstrained t (r + 1 - k)
            ≤ ∑ k ∈ Finset.Icc 1 (r + 1), tiltedWeight t k * 1 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hlt : r + 1 - k < r + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
              exact mul_le_mul_of_nonneg_left (ih _ hlt).2 (tiltedWeight_nonneg ht k)
          _ = ∑ k ∈ Finset.Icc 1 (r + 1), tiltedWeight t k := by simp
          _ ≤ 1 := sum_Icc_tiltedWeight_le_one ht (r + 1)

private lemma sum_tiltedConstrained_mul_tail (t : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      tiltedConstrained t m * (1 - ∑ k ∈ Finset.Icc 1 (n - m), tiltedWeight t k) = 1 := by
  induction n with
  | zero => simp [tiltedConstrained_zero]
  | succ n ih =>
    have hdiff :
        (∑ m ∈ Finset.range (n + 2),
          tiltedConstrained t m * (1 - ∑ k ∈ Finset.Icc 1 (n + 1 - m), tiltedWeight t k)) -
        (∑ m ∈ Finset.range (n + 1),
          tiltedConstrained t m * (1 - ∑ k ∈ Finset.Icc 1 (n - m), tiltedWeight t k)) = 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self, show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty,
        sub_zero, mul_one, add_sub_right_comm, ← Finset.sum_sub_distrib]
      have hsub_term : ∀ m ∈ Finset.range (n + 1),
          tiltedConstrained t m * (1 - ∑ k ∈ Finset.Icc 1 (n + 1 - m), tiltedWeight t k) -
          tiltedConstrained t m * (1 - ∑ k ∈ Finset.Icc 1 (n - m), tiltedWeight t k) =
          -(tiltedConstrained t m * tiltedWeight t (n + 1 - m)) := by
        intro m hm; have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hIcc : Finset.Icc 1 (n + 1 - m) = insert (n + 1 - m) (Finset.Icc 1 (n - m)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega)]; ring
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_neg_distrib,
        tiltedConstrained_renewal t (Nat.succ_pos n)]
      have hbij : ∑ m ∈ Finset.range (n + 1),
          tiltedConstrained t m * tiltedWeight t (n + 1 - m) =
          ∑ k ∈ Finset.Icc 1 (n + 1), tiltedWeight t k * tiltedConstrained t (n + 1 - k) := by
        refine Finset.sum_bij (fun m _ ↦ n + 1 - m)
          (fun m hm ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_range] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨n + 1 - k,
            by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega,
            by simp only [Finset.mem_Icc] at hk; omega⟩)
          (fun m hm ↦ by
            have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [show n + 1 - (n + 1 - m) = m by omega, mul_comm])
      rw [hbij]
      change -(∑ k ∈ Finset.Icc 1 (n + 1), tiltedWeight t k * tiltedConstrained t (n + 1 - k)) +
          ∑ k ∈ Finset.Icc 1 (n + 1), tiltedWeight t k * tiltedConstrained t (n + 1 - k) = 0
      ring
    linarith

/-- Non-asymptotic upper bound on the homogeneous pinning partition function for `t > 0`:
`Z_n(t) ≤ (n + 1) * (2 e^{-t} - e^{-2t})^{-n}`. -/
theorem twoWalkPinningZ_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    twoWalkPinningZ n t ≤
      ((n : ℝ) + 1) * (2 * Real.exp (-t) - Real.exp (-2 * t)) ^ (-(n : ℤ)) := by
  set z := 2 * Real.exp (-t) - Real.exp (-2 * t)
  have hz_pos : 0 < z := two_mul_exp_neg_sub_exp_neg_two_pos ht.le
  have hz_le : z ≤ 1 := two_mul_exp_neg_sub_exp_neg_two_le_one t
  rw [twoWalkPinningZ_renewal]
  have hzm : ∀ m ∈ Finset.range (n + 1),
      twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m) ≤ z ^ (-(n : ℤ)) := by
    intro m hm; have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hZm : twoWalkPinningZConstrained m t ≤ (z ^ m)⁻¹ := by
      simpa using (le_mul_inv_iff₀ (pow_pos hz_pos m)).mpr (tiltedConstrained_bounds ht.le m).2
    have hnr : twoWalkNoReturnProb (n - m) ≤ 1 := by
      rw [twoWalkNoReturnProb_def]; exact measureReal_le_one
    have hpow : (z ^ m)⁻¹ ≤ z ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hz_pos n) (pow_le_pow_of_le_one hz_pos.le hz_le hmn)
    calc twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m)
        ≤ twoWalkPinningZConstrained m t * 1 :=
          mul_le_mul_of_nonneg_left hnr (twoWalkPinningZConstrained_nonneg m t)
      _ ≤ (z ^ m)⁻¹ := by simpa using hZm
      _ ≤ z ^ (-(n : ℤ)) := hpow
  calc ∑ m ∈ Finset.range (n + 1), twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m)
      ≤ ∑ _ ∈ Finset.range (n + 1), z ^ (-(n : ℤ)) := Finset.sum_le_sum hzm
    _ = ((n : ℝ) + 1) * z ^ (-(n : ℤ)) := by simp [Nat.cast_add, Nat.cast_one]

/-- Non-asymptotic lower bound on the homogeneous pinning partition function for `t > 0`:
`e^{-t} (2 e^{-t} - e^{-2t})^{-(n + 1)} ≤ Z_n(t)`. -/
theorem le_twoWalkPinningZ {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-t) * (2 * Real.exp (-t) - Real.exp (-2 * t)) ^ (-((n + 1 : ℕ) : ℤ)) ≤
      twoWalkPinningZ n t := by
  set z := 2 * Real.exp (-t) - Real.exp (-2 * t)
  have hz_pos : 0 < z := two_mul_exp_neg_sub_exp_neg_two_pos ht.le
  have hz_le : z ≤ 1 := two_mul_exp_neg_sub_exp_neg_two_le_one t
  have htail : ∀ r : ℕ, 1 - ∑ k ∈ Finset.Icc 1 r, tiltedWeight t k ≤
      Real.exp t * z ^ (r + 1) * twoWalkNoReturnProb r := by
    intro r
    have hIcc_sum : ∀ f : ℕ → ℝ, f 0 = 0 →
        ∑ k ∈ Finset.range (r + 1), f k = ∑ k ∈ Finset.Icc 1 r, f k := fun f hf0 ↦ by
      have hsub : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp), hf0, zero_add]
    have hq_tail : 1 - ∑ k ∈ Finset.Icc 1 r, tiltedWeight t k =
        ∑' k : ℕ, tiltedWeight t (k + (r + 1)) := by
      linarith [tsum_tiltedWeight ht.le,
        ((summable_tiltedWeight ht.le).sum_add_tsum_nat_add (r + 1)).symm,
        hIcc_sum (tiltedWeight t) (tiltedWeight_zero t)]
    have hf_tail : twoWalkNoReturnProb r = ∑' k : ℕ, twoWalkFirstReturnProb (k + (r + 1)) := by
      rw [twoWalkNoReturnProb_eq_one_sub_sum r]
      linarith [tsum_twoWalkFirstReturnProb,
        (summable_twoWalkFirstReturnProb.sum_add_tsum_nat_add (r + 1)).symm,
        hIcc_sum twoWalkFirstReturnProb twoWalkFirstReturnProb_zero]
    rw [hq_tail, hf_tail, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_tiltedWeight ht.le).comp_injective (add_left_injective (r + 1)))
      ((summable_twoWalkFirstReturnProb.comp_injective (add_left_injective (r + 1))).mul_left
        (Real.exp t * z ^ (r + 1)))
    unfold tiltedWeight
    calc Real.exp t * twoWalkFirstReturnProb (k + (r + 1)) * z ^ (k + (r + 1))
        ≤ Real.exp t * twoWalkFirstReturnProb (k + (r + 1)) * z ^ (r + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hz_pos.le hz_le (Nat.le_add_left (r + 1) k))
            (mul_nonneg (Real.exp_nonneg t) (twoWalkFirstReturnProb_nonneg _))
      _ = Real.exp t * z ^ (r + 1) * twoWalkFirstReturnProb (k + (r + 1)) := by ring
  have h1_le : (1 : ℝ) ≤ Real.exp t * z ^ (n + 1) * twoWalkPinningZ n t := by
    rw [twoWalkPinningZ_renewal, Finset.mul_sum, ← sum_tiltedConstrained_mul_tail t n]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc tiltedConstrained t m * (1 - ∑ k ∈ Finset.Icc 1 (n - m), tiltedWeight t k)
        ≤ tiltedConstrained t m * (Real.exp t * z ^ (n - m + 1) * twoWalkNoReturnProb (n - m)) :=
          mul_le_mul_of_nonneg_left (htail (n - m)) (tiltedConstrained_bounds ht.le m).1
      _ = Real.exp t * z ^ (n + 1) *
            (twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m)) := by
          unfold tiltedConstrained
          have hpow : z ^ m * z ^ (n - m + 1) = z ^ (n + 1) := by rw [← pow_add]; congr 1; omega
          change twoWalkPinningZConstrained m t * z ^ m *
                (Real.exp t * z ^ (n - m + 1) * twoWalkNoReturnProb (n - m)) = _
          calc twoWalkPinningZConstrained m t * z ^ m *
                (Real.exp t * z ^ (n - m + 1) * twoWalkNoReturnProb (n - m))
              = Real.exp t * (z ^ m * z ^ (n - m + 1)) *
                  (twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m)) := by ring
            _ = Real.exp t * z ^ (n + 1) *
                  (twoWalkPinningZConstrained m t * twoWalkNoReturnProb (n - m)) := by rw [hpow]
  have hinv_eq : (Real.exp t * z ^ (n + 1))⁻¹ = Real.exp (-t) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [mul_inv, Real.exp_neg, zpow_neg, zpow_natCast]
  rw [← hinv_eq, inv_le_iff_one_le_mul₀' (mul_pos (Real.exp_pos t) (pow_pos hz_pos (n + 1)))]
  exact h1_le

/-- Exact pinning free-energy limit: for all `t ≥ 0`,
`n⁻¹ * log (twoWalkPinningZ n t) → twoWalkPinningFreeEnergy t` as `n → ∞`. -/
theorem tendsto_twoWalkPinningFreeEnergy {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (twoWalkPinningZ n t))
      Filter.atTop (𝓝 (twoWalkPinningFreeEnergy t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hZ0 : ∀ n : ℕ, twoWalkPinningZ n 0 = 1 := fun n ↦ by simp [twoWalkPinningZ_def]
    simp only [hZ0, Real.log_one, mul_zero, twoWalkPinningFreeEnergy_zero]
    exact tendsto_const_nhds
  · set z := 2 * Real.exp (-t) - Real.exp (-2 * t)
    have hz_pos : 0 < z := two_mul_exp_neg_sub_exp_neg_two_pos ht
    have hlow : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ)⁻¹ * (-t - ((n : ℝ) + 1) * Real.log z) ≤
          (n : ℝ)⁻¹ * Real.log (twoWalkPinningZ n t) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos (-t)) (zpow_pos hz_pos _))
        (le_twoWalkPinningZ ht_pos n)
      rw [Real.log_mul (Real.exp_pos (-t)).ne' (zpow_pos hz_pos _).ne', Real.log_exp,
        Real.log_zpow, show ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -((n : ℝ) + 1) by push_cast; ring,
        show -t + -((n : ℝ) + 1) * Real.log z = -t - ((n : ℝ) + 1) * Real.log z by ring] at hlog
      exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    have hhigh : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ)⁻¹ * Real.log (twoWalkPinningZ n t) ≤
          (n : ℝ)⁻¹ * (Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log z) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog := Real.log_le_log (twoWalkPinningZ_pos n t) (twoWalkPinningZ_le ht_pos n)
      rw [Real.log_mul hn1_pos.ne' (zpow_pos hz_pos _).ne', Real.log_zpow,
        show ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ) by push_cast; ring,
        show Real.log ((n : ℝ) + 1) + -(n : ℝ) * Real.log z =
          Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log z by ring] at hlog
      exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    have hlim_low : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (-t - ((n : ℝ) + 1) * Real.log z))
        Filter.atTop (𝓝 (-Real.log z)) := by
      have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ * (-t - ((n : ℝ) + 1) * Real.log z)) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ -Real.log z + (-t - Real.log z) * (n : ℝ)⁻¹) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne]; ring
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).congr' hev.symm
    have hlim_high : Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log z))
        Filter.atTop (𝓝 (-Real.log z)) := by
      have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ))
          Filter.atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))
            Filter.atTop (𝓝 0) :=
          h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (𝓝 1) := by
          have hev : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[Filter.atTop]
              (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn_ne]
          simpa using (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            tendsto_natCast_atTop_atTop)).congr' hev.symm
        have hmul := h2.mul h3; rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1_ne]
      have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log z))
          =ᶠ[Filter.atTop] (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ) - Real.log z) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne]
      have hlim := hlog_div.sub (tendsto_const_nhds (x := Real.log z)); rw [zero_sub] at hlim
      exact hlim.congr' hev.symm
    rw [twoWalkPinningFreeEnergy_def]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high hlow hhigh

/-- Sharp small-`t` quadratic asymptotic of the pinning free energy:
`twoWalkPinningFreeEnergy t / t² → 1` as `t → 0⁺`. -/
theorem tendsto_twoWalkPinningFreeEnergy_div_sq :
    Filter.Tendsto (fun t : ℝ ↦ twoWalkPinningFreeEnergy t / t ^ 2) (𝓝[>] 0) (𝓝 1) := by
  let u : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) ^ 2
  have hu_ratio : Tendsto (fun t : ℝ ↦ u t / t ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
        have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        simpa [Function.comp_def] using h
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1; norm_num
    have hsq := hderiv.tendsto_slope_zero_right.mul hderiv.tendsto_slope_zero_right
    rw [one_mul] at hsq
    exact hsq.congr fun t ↦ by simp [u, div_eq_inv_mul]; ring
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto u (𝓝 (0 : ℝ)) (𝓝 0) := by
        convert (by fun_prop : Continuous u).continuousAt.tendsto using 2; simp [u]
      exact h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])))
  have hlog_ratio : Tendsto (fun x : ℝ ↦ -Real.log (1 - x) / x) (𝓝[>] 0) (𝓝 1) := by
    have hderiv : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ)) using 1; norm_num
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
        convert h1.log (by norm_num) using 1; norm_num
      convert h2.neg using 1; norm_num
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hprod := (hlog_ratio.comp hu_tendsto).mul hu_ratio; rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hu1 : 1 - Real.exp (-t) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])))
  rw [Function.comp_apply, twoWalkPinningFreeEnergy_def, two_mul_exp_neg_sub_exp_neg_two_eq]
  dsimp [u]; field_simp [hu1, ne_of_gt ht]

/-- The small-`t` quadratic coefficient of `twoWalkPinningFreeEnergy t` is `1`, not `1 / 2`. -/
theorem not_tendsto_twoWalkPinningFreeEnergy_div_sq_half :
    ¬ Filter.Tendsto (fun t : ℝ ↦ twoWalkPinningFreeEnergy t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  intro h
  have heq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_twoWalkPinningFreeEnergy_div_sq h
  norm_num at heq

end BoundsAndLimits

end PaperLib.ProbabilityTheory
