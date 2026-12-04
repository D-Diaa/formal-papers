module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.WeightShell
public import Mathlib.Algebra.Ring.BooleanRing

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Identification Codes, Finiteness Benchmarks, Low-Overlap Families, and Constant-Weight Packing

Foundational definitions, finite-cardinality bounds, extremal channel benchmarks, and
combinatorial packing lemmas for identification via discrete memoryless channels:

1. **Uniform finset distributions and block event probabilities**: `uniformFinsetPMF` via
   `PMF.ofFinset` and
   `channelBlockProb W Q D = ∑ y ∈ D, (channelOutputPMF Q (dmcExtend n W) y).toReal`,
   together with monotonicity, complementation, finite union bounds, pure-input and finite-sum
   expansions, uniform-mixture formulas, and $\ell_1$ stability.
2. **Identification codes, maximum code size, and operational capacity**: `IDCode`, missed- and
   false-identification errors `idMissedError` and `idFalseAlarmError`, validity predicate
   `IsIDCode`, coordinate-grid rounding finiteness `idCode_card_le_grid` and
   `bddAbove_idCode_size`, attainment `exists_idCode_maxIDCodeSize` of `maxIDCodeSize`,
   achievable identification rates `IsAchievableIDRate`, and `operationalIDCapacity`.
3. **Extremal channel benchmarks**: `idCode_card_le_one_of_const_channel` showing $N \le 1$ on any
   constant channel whenever $\lambda_1 + \lambda_2 < 1$, and `exists_idCode_noiselessBool_two_pow`
   constructing an $(n, 2^n, 0, 0)$ identification code on the noiseless binary channel.
4. **Maximal low-overlap subset family**: `exists_lowOverlap_family` constructing $M'$-element
   subsets with pairwise overlap strictly below $\lambda M'$ and cardinality at least
   $\binom{M'}{k}^{-1} (M')^{-1} ((1 - \varepsilon)/(2\varepsilon))^k$.
5. **Constant-weight binary Gilbert bound**: `exists_constWeightCode_gilbert_bound` constructing
   a weight-$S$ binary code in `TauCeti.weightShell (Fin T) Bool S` with pairwise overlap at most
   $\alpha S$ and size satisfying $\binom{T}{S} \le |G| \cdot 2^S \binom{T}{d - 1}$.

## Main declarations

- `PaperLib.InformationTheory.uniformFinsetPMF`,
  `PaperLib.InformationTheory.uniformFinsetPMF_def`,
  `PaperLib.InformationTheory.uniformFinsetPMF_apply`,
  `PaperLib.InformationTheory.toReal_uniformFinsetPMF_apply`.
- `PaperLib.InformationTheory.channelBlockProb`,
  `PaperLib.InformationTheory.channelBlockProb_def`,
  `PaperLib.InformationTheory.channelBlockProb_nonneg`,
  `PaperLib.InformationTheory.channelBlockProb_le_one`,
  `PaperLib.InformationTheory.channelBlockProb_compl`,
  `PaperLib.InformationTheory.channelBlockProb_mono`,
  `PaperLib.InformationTheory.channelBlockProb_biUnion_le`,
  `PaperLib.InformationTheory.channelBlockProb_pure`,
  `PaperLib.InformationTheory.channelBlockProb_eq_sum`,
  `PaperLib.InformationTheory.channelBlockProb_uniformFinsetPMF`,
  `PaperLib.InformationTheory.channelBlockProb_bind_uniformFinsetPMF`,
  `PaperLib.InformationTheory.abs_channelBlockProb_sub_le_pmfL1Dist`.
- `PaperLib.InformationTheory.IDCode`, `PaperLib.InformationTheory.idMissedError`,
  `PaperLib.InformationTheory.idFalseAlarmError`, `PaperLib.InformationTheory.IsIDCode`,
  `PaperLib.InformationTheory.idCode_card_le_grid`,
  `PaperLib.InformationTheory.bddAbove_idCode_size`,
  `PaperLib.InformationTheory.maxIDCodeSize`, `PaperLib.InformationTheory.le_maxIDCodeSize`,
  `PaperLib.InformationTheory.exists_idCode_maxIDCodeSize`,
  `PaperLib.InformationTheory.IsAchievableIDRate`,
  `PaperLib.InformationTheory.operationalIDCapacity`,
  `PaperLib.InformationTheory.le_of_isAchievableIDRate`,
  `PaperLib.InformationTheory.operationalIDCapacity_le_of_forall_idCode_le`.
- `PaperLib.InformationTheory.idCode_card_le_one_of_const_channel`,
  `PaperLib.InformationTheory.exists_idCode_noiselessBool_two_pow`.
- `PaperLib.InformationTheory.exists_lowOverlap_family`,
  `PaperLib.InformationTheory.exists_constWeightCode_gilbert_bound`.

## References

- T. S. Han, *Information-Spectrum Methods in Information Theory*, Springer, 2003,
  DOI `10.1007/978-3-662-12066-8`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN `978-0-471-24195-9`.
- R. Ahlswede and G. Dueck, *Identification via channels*, IEEE Trans. Inform. Theory 35 (1989),
  no. 1, 15–29, DOI `10.1109/18.42172`.
- R. Ahlswede and A. Winter, *Strong converse for identification via quantum channels*, IEEE
  Trans. Inform. Theory 48 (2002), no. 3, 569–579, DOI `10.1109/18.985947`.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN `0-444-85193-3`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Uniform finset distributions and block event probabilities -/

section UniformFinsetAndBlockProb

/-- Uniform probability mass function on a nonempty finite set `s : Finset α`, assigning
probability `(|s|)⁻¹` to each `a ∈ s` and `0` outside `s`. -/
def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      have hne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
      exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top s.card))
    (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha)

/-- Definitional unfolding of `uniformFinsetPMF`. -/
lemma uniformFinsetPMF_def {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    uniformFinsetPMF s hs =
      PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
        (by
          rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          have hne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
          exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top s.card))
        (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha) := by
  rfl

/-- Pointwise evaluation of `uniformFinsetPMF s hs` at `a : α`. -/
@[simp, grind =]
theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  rfl

/-- Evaluation of `uniformFinsetPMF s hs` at an element `a ∈ s`. -/
theorem uniformFinsetPMF_apply_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    uniformFinsetPMF s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

/-- Evaluation of `uniformFinsetPMF s hs` outside `s`. -/
theorem uniformFinsetPMF_apply_of_notMem {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {a : α} (ha : a ∉ s) :
    uniformFinsetPMF s hs a = 0 := by
  simp [ha]

/-- Real-valued pointwise evaluation of `uniformFinsetPMF s hs`. -/
theorem toReal_uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) :
    (uniformFinsetPMF s hs a).toReal = if a ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  rw [uniformFinsetPMF_apply]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

/-- Support of `uniformFinsetPMF s hs` equals `(s : Set α)`. -/
@[simp]
theorem support_uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    (uniformFinsetPMF s hs).support = (s : Set α) := by
  ext a
  simp [PMF.mem_support_iff]

/-- Membership characterization for `(uniformFinsetPMF s hs).support`. -/
theorem mem_support_uniformFinsetPMF_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  simp

/-- Channel block event probability $(Q W^n)(D) = \sum_{y \in D} (Q W^n)(y)$ assigned to a
decoding region `D : Finset (Fin n → Y)` under input law `Q : PMF (Fin n → X)` and the `n`-fold
memoryless extension `dmcExtend n W`. -/
def channelBlockProb {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) : ℝ :=
  ∑ y ∈ D, (channelOutputPMF Q (dmcExtend n W) y).toReal

/-- Definitional unfolding of `channelBlockProb`. -/
lemma channelBlockProb_def {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W Q D = ∑ y ∈ D, (channelOutputPMF Q (dmcExtend n W) y).toReal := by
  rfl

/-- Block event probability of the empty set is `0`. -/
@[simp, grind =]
theorem channelBlockProb_empty {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) :
    channelBlockProb W Q ∅ = 0 := by
  simp [channelBlockProb_def]

/-- Block event probability of the full output space `Finset.univ` is `1`. -/
@[simp, grind =]
theorem channelBlockProb_univ {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) :
    channelBlockProb W Q Finset.univ = 1 := by
  rw [channelBlockProb_def, (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one]

/-- Block event probability of a singleton `{y}` equals
`(channelOutputPMF Q (dmcExtend n W) y).toReal`. -/
@[simp, grind =]
theorem channelBlockProb_singleton {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) (y : Fin n → Y) :
    channelBlockProb W Q {y} = (channelOutputPMF Q (dmcExtend n W) y).toReal := by
  simp [channelBlockProb_def]

/-- Every block event probability is nonnegative. -/
theorem channelBlockProb_nonneg {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    0 ≤ channelBlockProb W Q D :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Every block event probability is at most `1`. -/
theorem channelBlockProb_le_one {X Y : Type*} [Finite Y] (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W Q D ≤ 1 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [channelBlockProb_def, ← (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Complement identity for block event probabilities:
`channelBlockProb W Q Dᶜ = 1 - channelBlockProb W Q D`. -/
theorem channelBlockProb_compl {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W Q Dᶜ = 1 - channelBlockProb W Q D := by
  rw [channelBlockProb_def, channelBlockProb_def, Finset.compl_eq_univ_sdiff,
    ← (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one,
    ← Finset.sum_sdiff (Finset.subset_univ D), add_sub_cancel_right]

/-- Monotonicity of `channelBlockProb W Q` under subset inclusion. -/
theorem channelBlockProb_mono {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (Q : PMF (Fin n → X)) {D₁ D₂ : Finset (Fin n → Y)} (hD : D₁ ⊆ D₂) :
    channelBlockProb W Q D₁ ≤ channelBlockProb W Q D₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Finite union bound for `channelBlockProb W Q`. -/
theorem channelBlockProb_biUnion_le {X Y ι : Type*} [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X))
    (s : Finset ι) (D : ι → Finset (Fin n → Y)) :
    channelBlockProb W Q (s.biUnion D) ≤ ∑ i ∈ s, channelBlockProb W Q (D i) := by
  classical
  let f : (Fin n → Y) → ℝ := fun y ↦ (channelOutputPMF Q (dmcExtend n W) y).toReal
  have hf : ∀ y, 0 ≤ f y := fun _ ↦ ENNReal.toReal_nonneg
  have hstep : ∀ i ∈ s, ∑ y ∈ D i, f y = ∑ y ∈ s.biUnion D, if y ∈ D i then f y else 0 := by
    intro i hi
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem D hi)]
  calc channelBlockProb W Q (s.biUnion D)
      = ∑ y ∈ s.biUnion D, f y := rfl
    _ ≤ ∑ y ∈ s.biUnion D, ∑ i ∈ s, if y ∈ D i then f y else 0 := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        obtain ⟨i₀, hi₀, hy₀⟩ := Finset.mem_biUnion.mp hy
        calc f y = if y ∈ D i₀ then f y else 0 := by simp [hy₀]
          _ ≤ ∑ i ∈ s, if y ∈ D i then f y else 0 :=
              Finset.single_le_sum (f := fun i ↦ if y ∈ D i then f y else 0)
                (fun i _ ↦ by split_ifs <;> [exact hf y; exact le_rfl]) hi₀
    _ = ∑ i ∈ s, ∑ y ∈ s.biUnion D, if y ∈ D i then f y else 0 := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ y ∈ D i, f y := Finset.sum_congr rfl fun i hi ↦ (hstep i hi).symm

/-- Evaluation of `channelBlockProb` on a deterministic point-mass input `PMF.pure x`. -/
theorem channelBlockProb_pure {X Y : Type*} (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (D : Finset (Fin n → Y)) :
    channelBlockProb W (PMF.pure x) D = ∑ y ∈ D, (dmcExtend n W x y).toReal := by
  rw [channelBlockProb_def]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [channelOutputPMF_pure]

/-- Finite-sum decomposition of `channelBlockProb W Q D` over input blocks `x : Fin n → X`. -/
theorem channelBlockProb_eq_sum {X Y : Type*} [Fintype X]
    (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W Q D =
      ∑ x : Fin n → X, (Q x).toReal * ∑ y ∈ D, (dmcExtend n W x y).toReal := by
  rw [channelBlockProb_def]
  simp_rw [toReal_channelOutputPMF_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

/-- Finite-sum decomposition of `channelBlockProb W Q D` into pure-input block probabilities. -/
theorem channelBlockProb_eq_sum_pure {X Y : Type*} [Fintype X]
    (W : DiscreteChannel X Y) {n : ℕ} (Q : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W Q D =
      ∑ x : Fin n → X, (Q x).toReal * channelBlockProb W (PMF.pure x) D := by
  rw [channelBlockProb_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [channelBlockProb_pure]

/-- Linearity of `channelBlockProb` under monadic bind with `uniformFinsetPMF s hs`. -/
theorem channelBlockProb_bind_uniformFinsetPMF {X Y α : Type*} [DecidableEq α]
    (W : DiscreteChannel X Y) {n : ℕ} (s : Finset α) (hs : s.Nonempty)
    (f : α → PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W ((uniformFinsetPMF s hs).bind f) D =
      (∑ a ∈ s, channelBlockProb W (f a) D) / (s.card : ℝ) := by
  have hout : ∀ y : Fin n → Y,
      (channelOutputPMF ((uniformFinsetPMF s hs).bind f) (dmcExtend n W) y).toReal =
        (∑ a ∈ s, (channelOutputPMF (f a) (dmcExtend n W) y).toReal) / (s.card : ℝ) := by
    intro y
    have hbind : channelOutputPMF ((uniformFinsetPMF s hs).bind f) (dmcExtend n W) y =
        ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * channelOutputPMF (f a) (dmcExtend n W) y := by
      rw [channelOutputPMF_def, PMF.bind_bind, PMF.bind_apply, tsum_eq_sum (s := s)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [uniformFinsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          channelOutputPMF_def]
      · intro a ha
        rw [uniformFinsetPMF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_mul]
    rw [hbind, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
        ((channelOutputPMF (f a) (dmcExtend n W)).apply_ne_top y)]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, div_eq_inv_mul]
  rw [channelBlockProb_def]
  simp_rw [hout, ← Finset.sum_div]
  rw [Finset.sum_comm]
  rfl

/-- Evaluation of `channelBlockProb` on a uniform mixture `uniformFinsetPMF s hs` of input blocks.
-/
theorem channelBlockProb_uniformFinsetPMF {X Y : Type*} [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (s : Finset (Fin n → X)) (hs : s.Nonempty)
    (D : Finset (Fin n → Y)) :
    channelBlockProb W (uniformFinsetPMF s hs) D =
      (∑ x ∈ s, channelBlockProb W (PMF.pure x) D) / (s.card : ℝ) := by
  have h := channelBlockProb_bind_uniformFinsetPMF W s hs PMF.pure D
  rwa [PMF.bind_pure] at h

/-- Evaluation of `channelBlockProb` on `(uniformFinsetPMF s hs).map g` for a deterministic
codebook map `g : α → (Fin n → X)`. -/
theorem channelBlockProb_map_uniformFinsetPMF {X Y α : Type*} [DecidableEq α]
    (W : DiscreteChannel X Y) {n : ℕ} (s : Finset α) (hs : s.Nonempty)
    (g : α → (Fin n → X)) (D : Finset (Fin n → Y)) :
    channelBlockProb W ((uniformFinsetPMF s hs).map g) D =
      (∑ a ∈ s, channelBlockProb W (PMF.pure (g a)) D) / (s.card : ℝ) :=
  channelBlockProb_bind_uniformFinsetPMF W s hs (fun a ↦ PMF.pure (g a)) D

/-- Total-variation $\ell_1$ stability of `channelBlockProb`: the difference of event probabilities
under two input laws is bounded by the $\ell_1$ distance of their induced output laws. -/
theorem abs_channelBlockProb_sub_le_pmfL1Dist {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) {n : ℕ} (Q₁ Q₂ : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    |channelBlockProb W Q₁ D - channelBlockProb W Q₂ D| ≤
      pmfL1Dist (channelOutputPMF Q₁ (dmcExtend n W))
        (channelOutputPMF Q₂ (dmcExtend n W)) := by
  rw [channelBlockProb_def, channelBlockProb_def, pmfL1Dist_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦ abs_nonneg _

/-- Output $\ell_1$ contraction for any discrete channel on finite alphabets. -/
theorem pmfL1Dist_channelOutputPMF_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : PMF X) (W : DiscreteChannel X Y) :
    pmfL1Dist (channelOutputPMF p W) (channelOutputPMF q W) ≤ pmfL1Dist p q := by
  rw [pmfL1Dist_def, pmfL1Dist_def]
  have hterm : ∀ y : Y,
      |(channelOutputPMF p W y).toReal - (channelOutputPMF q W y).toReal| ≤
        ∑ x : X, |(p x).toReal - (q x).toReal| * (W x y).toReal := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc ∑ y : Y, |(channelOutputPMF p W y).toReal - (channelOutputPMF q W y).toReal|
      ≤ ∑ y : Y, ∑ x : X, |(p x).toReal - (q x).toReal| * (W x y).toReal :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = ∑ x : X, ∑ y : Y, |(p x).toReal - (q x).toReal| * (W x y).toReal := Finset.sum_comm
    _ = ∑ x : X, |(p x).toReal - (q x).toReal| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]

/-- Input $\ell_1$ stability of `channelBlockProb` on finite input alphabets. -/
theorem abs_channelBlockProb_sub_le_pmfL1Dist_input {X Y : Type*} [Fintype X] [Finite Y]
    (W : DiscreteChannel X Y) {n : ℕ} (Q₁ Q₂ : PMF (Fin n → X)) (D : Finset (Fin n → Y)) :
    |channelBlockProb W Q₁ D - channelBlockProb W Q₂ D| ≤ pmfL1Dist Q₁ Q₂ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  exact (abs_channelBlockProb_sub_le_pmfL1Dist W Q₁ Q₂ D).trans
    (pmfL1Dist_channelOutputPMF_le Q₁ Q₂ (dmcExtend n W))

end UniformFinsetAndBlockProb

/-! ### Identification codes, error probabilities, maximum code size, and operational capacity -/

section IdentificationCodes

/-- Randomized `(n, N)` identification (ID) code for a discrete channel from `X` to `Y`,
consisting of randomized encoders `encoder : Fin N → PMF (Fin n → X)` and decoding regions
`decoder : Fin N → Finset (Fin n → Y)`. -/
@[ext]
structure IDCode (X Y : Type*) (n N : ℕ) where
  /-- Randomized encoder mapping each identity `i : Fin N` to an input distribution on `Fin n → X`.
  -/
  encoder : Fin N → PMF (Fin n → X)
  /-- Decoding region mapping each identity `i : Fin N` to an acceptance subset of `Fin n → Y`. -/
  decoder : Fin N → Finset (Fin n → Y)

section ErrorAndValidity
variable {X Y : Type*} {n N : ℕ}

/-- Missed-identification (type-I) error probability $\lambda_{1,i}(\mathcal{C}) = (Q_i W^n)(D_i^c)$
at identity `i : Fin N`. -/
def idMissedError (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i : Fin N) : ℝ :=
  1 - channelBlockProb W (C.encoder i) (C.decoder i)

/-- Definitional unfolding of `idMissedError`. -/
lemma idMissedError_def (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i : Fin N) :
    idMissedError W C i = 1 - channelBlockProb W (C.encoder i) (C.decoder i) := by
  rfl

/-- Complement form of `idMissedError`:
`idMissedError W C i = channelBlockProb W (C.encoder i) (C.decoder i)ᶜ`. -/
theorem idMissedError_eq_channelBlockProb_compl [Fintype Y] [DecidableEq Y]
    (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i : Fin N) :
    idMissedError W C i = channelBlockProb W (C.encoder i) (C.decoder i)ᶜ :=
  (channelBlockProb_compl W (C.encoder i) (C.decoder i)).symm

/-- Every missed-identification error probability is nonnegative. -/
theorem idMissedError_nonneg [Finite Y] (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i : Fin N) :
    0 ≤ idMissedError W C i := by
  let _ : Fintype Y := Fintype.ofFinite Y
  exact sub_nonneg.mpr (channelBlockProb_le_one W (C.encoder i) (C.decoder i))

/-- Every missed-identification error probability is at most `1`. -/
theorem idMissedError_le_one (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i : Fin N) :
    idMissedError W C i ≤ 1 :=
  sub_le_self 1 (channelBlockProb_nonneg W (C.encoder i) (C.decoder i))

/-- False-identification (type-II) error probability $\lambda_{2,i,j}(\mathcal{C}) = (Q_i W^n)(D_j)$
for identities `i, j : Fin N`. -/
def idFalseAlarmError (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i j : Fin N) : ℝ :=
  channelBlockProb W (C.encoder i) (C.decoder j)

/-- Definitional unfolding of `idFalseAlarmError`. -/
lemma idFalseAlarmError_def (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i j : Fin N) :
    idFalseAlarmError W C i j = channelBlockProb W (C.encoder i) (C.decoder j) := by
  rfl

/-- Every false-identification error probability is nonnegative. -/
theorem idFalseAlarmError_nonneg (W : DiscreteChannel X Y) (C : IDCode X Y n N) (i j : Fin N) :
    0 ≤ idFalseAlarmError W C i j :=
  channelBlockProb_nonneg W (C.encoder i) (C.decoder j)

/-- Every false-identification error probability is at most `1`. -/
theorem idFalseAlarmError_le_one [Finite Y] (W : DiscreteChannel X Y) (C : IDCode X Y n N)
    (i j : Fin N) :
    idFalseAlarmError W C i j ≤ 1 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  exact channelBlockProb_le_one W (C.encoder i) (C.decoder j)

/-- Predicate stating that `C : IDCode X Y n N` is an `(n, N, lam₁, lam₂)` identification code for
`W`, i.e., `idMissedError W C i ≤ lam₁` for all `i` and `idFalseAlarmError W C i j ≤ lam₂` for
all `i ≠ j`. -/
def IsIDCode (W : DiscreteChannel X Y) (C : IDCode X Y n N) (lam₁ lam₂ : ℝ) : Prop :=
  (∀ i : Fin N, idMissedError W C i ≤ lam₁) ∧
    (∀ i j : Fin N, i ≠ j → idFalseAlarmError W C i j ≤ lam₂)

/-- Definitional unfolding of `IsIDCode`. -/
lemma isIDCode_def (W : DiscreteChannel X Y) (C : IDCode X Y n N) (lam₁ lam₂ : ℝ) :
    IsIDCode W C lam₁ lam₂ =
      ((∀ i : Fin N, idMissedError W C i ≤ lam₁) ∧
        (∀ i j : Fin N, i ≠ j → idFalseAlarmError W C i j ≤ lam₂)) := by
  rfl

/-- Equivalence characterization of `IsIDCode`. -/
@[grind =]
theorem isIDCode_iff {W : DiscreteChannel X Y} {C : IDCode X Y n N} {lam₁ lam₂ : ℝ} :
    IsIDCode W C lam₁ lam₂ ↔
      (∀ i : Fin N, idMissedError W C i ≤ lam₁) ∧
        (∀ i j : Fin N, i ≠ j → idFalseAlarmError W C i j ≤ lam₂) := by
  rw [isIDCode_def]

/-- Type-I error bound extracted from `IsIDCode W C lam₁ lam₂`. -/
theorem IsIDCode.idMissedError_le {W : DiscreteChannel X Y} {C : IDCode X Y n N} {lam₁ lam₂ : ℝ}
    (hC : IsIDCode W C lam₁ lam₂) (i : Fin N) : idMissedError W C i ≤ lam₁ :=
  hC.1 i

/-- Type-II error bound extracted from `IsIDCode W C lam₁ lam₂`. -/
theorem IsIDCode.idFalseAlarmError_le {W : DiscreteChannel X Y} {C : IDCode X Y n N} {lam₁ lam₂ : ℝ}
    (hC : IsIDCode W C lam₁ lam₂) {i j : Fin N} (hij : i ≠ j) :
    idFalseAlarmError W C i j ≤ lam₂ :=
  hC.2 i j hij

/-- Correct-acceptance lower bound `1 - lam₁ ≤ channelBlockProb W (C.encoder i) (C.decoder i)` for
an `(n, N, lam₁, lam₂)` identification code. -/
theorem IsIDCode.one_sub_le_channelBlockProb {W : DiscreteChannel X Y} {C : IDCode X Y n N}
    {lam₁ lam₂ : ℝ} (hC : IsIDCode W C lam₁ lam₂) (i : Fin N) :
    1 - lam₁ ≤ channelBlockProb W (C.encoder i) (C.decoder i) := by
  have hi := hC.1 i
  rw [idMissedError_def] at hi
  linarith

/-- False-acceptance upper bound `channelBlockProb W (C.encoder i) (C.decoder j) ≤ lam₂` for
distinct identities `i ≠ j` in an `(n, N, lam₁, lam₂)` identification code. -/
theorem IsIDCode.channelBlockProb_le {W : DiscreteChannel X Y} {C : IDCode X Y n N}
    {lam₁ lam₂ : ℝ} (hC : IsIDCode W C lam₁ lam₂) {i j : Fin N} (hij : i ≠ j) :
    channelBlockProb W (C.encoder i) (C.decoder j) ≤ lam₂ :=
  hC.2 i j hij

/-- Separation lower bound `1 - lam₁ - lam₂ ≤ (Q_i W^n)(D_i) - (Q_j W^n)(D_i)` for distinct
identities `i ≠ j`. -/
theorem IsIDCode.one_sub_sub_le_channelBlockProb_sub {W : DiscreteChannel X Y} {C : IDCode X Y n N}
    {lam₁ lam₂ : ℝ} (hC : IsIDCode W C lam₁ lam₂) {i j : Fin N} (hij : i ≠ j) :
    1 - lam₁ - lam₂ ≤
      channelBlockProb W (C.encoder i) (C.decoder i) -
        channelBlockProb W (C.encoder j) (C.decoder i) := by
  linarith [hC.one_sub_le_channelBlockProb i, hC.channelBlockProb_le hij.symm]

/-- Monotonicity of `IsIDCode` in the error thresholds `lam₁` and `lam₂`. -/
theorem IsIDCode.mono {W : DiscreteChannel X Y} {C : IDCode X Y n N} {lam₁ lam₂ lam₁' lam₂' : ℝ}
    (hC : IsIDCode W C lam₁ lam₂) (h₁ : lam₁ ≤ lam₁') (h₂ : lam₂ ≤ lam₂') :
    IsIDCode W C lam₁' lam₂' :=
  ⟨fun i ↦ (hC.1 i).trans h₁, fun i j hij ↦ (hC.2 i j hij).trans h₂⟩

/-- The empty identification code (`N = 0`) is valid for arbitrary error thresholds. -/
theorem isIDCode_zero (W : DiscreteChannel X Y) (n : ℕ) (lam₁ lam₂ : ℝ) :
    IsIDCode W (⟨Fin.elim0, Fin.elim0⟩ : IDCode X Y n 0) lam₁ lam₂ :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

end ErrorAndValidity

section FinitenessAndMaxSize
variable {X Y : Type*}

/-- **Coordinate-grid rounding upper bound**: whenever `lam₁ + lam₂ < 1`, every `(n, N, lam₁, lam₂)`
identification code has size at most `(⌊1 / η⌋₊ + 1) ^ (|Y| ^ n)` where
`η = (1 - lam₁ - lam₂) / (2 * |Y| ^ n)`. -/
theorem idCode_card_le_grid [Fintype Y] (W : DiscreteChannel X Y) {n N : ℕ} {C : IDCode X Y n N}
    {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) (hC : IsIDCode W C lam₁ lam₂) :
    N ≤ (⌊1 / ((1 - lam₁ - lam₂) / (2 * (Fintype.card Y ^ n : ℝ)))⌋₊ + 1) ^
      (Fintype.card Y ^ n) := by
  classical
  rcases isEmpty_or_nonempty (Fin n → Y) with hemp | hne
  · have hcard0 : Fintype.card Y ^ n = 0 := by
      have h := Fintype.card_eq_zero (α := Fin n → Y)
      simp only [Fintype.card_fun, Fintype.card_fin] at h
      exact h
    rw [hcard0, pow_zero]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Nat.zero_le 1
    · obtain ⟨y, _⟩ := (channelOutputPMF (C.encoder ⟨0, hN⟩) (dmcExtend n W)).support_nonempty
      exact False.elim (hemp.false y)
  · set K : ℕ := Fintype.card (Fin n → Y)
    have hK_pos : 0 < K := Fintype.card_pos
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    set γ : ℝ := 1 - lam₁ - lam₂
    have hγ_pos : 0 < γ := by linarith
    set η : ℝ := γ / (2 * (K : ℝ))
    have hη_pos : 0 < η := div_pos hγ_pos (by positivity)
    let v : Fin N → (Fin n → Y) → ℝ := fun i y ↦
      (channelOutputPMF (C.encoder i) (dmcExtend n W) y).toReal
    have hv_nonneg : ∀ i y, 0 ≤ v i y := fun _ _ ↦ ENNReal.toReal_nonneg
    have hv_le_one : ∀ i y, v i y ≤ 1 := fun i y ↦ by
      simpa [v] using channelBlockProb_le_one W (C.encoder i) {y}
    let g : Fin N → (Fin n → Y) → Fin (⌊1 / η⌋₊ + 1) := fun i y ↦
      ⟨⌊v i y / η⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
        (div_le_div_of_nonneg_right (hv_le_one i y) hη_pos.le))⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_contra hne_ij
      have hdiff : ∀ y : Fin n → Y, |v i y - v j y| < η := fun y ↦ by
        have hfl : ⌊v i y / η⌋₊ = ⌊v j y / η⌋₊ := congrArg Fin.val (congrFun hij y)
        have h1 : (⌊v i y / η⌋₊ : ℝ) ≤ v i y / η :=
          Nat.floor_le (div_nonneg (hv_nonneg i y) hη_pos.le)
        have h2 : v j y / η < (⌊v j y / η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (⌊v j y / η⌋₊ : ℝ) ≤ v j y / η :=
          Nat.floor_le (div_nonneg (hv_nonneg j y) hη_pos.le)
        have h4 : v i y / η < (⌊v i y / η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hfl] at h1 h4
        have habs_div : |v i y / η - v j y / η| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [← sub_div, abs_div, abs_of_pos hη_pos, div_lt_one hη_pos] at habs_div
        exact habs_div
      have hsep := hC.one_sub_sub_le_channelBlockProb_sub hne_ij
      have hsum_le :
          channelBlockProb W (C.encoder i) (C.decoder i) -
            channelBlockProb W (C.encoder j) (C.decoder i) ≤
            ((C.decoder i).card : ℝ) * η := by
        rw [channelBlockProb_def, channelBlockProb_def, ← Finset.sum_sub_distrib]
        calc ∑ y ∈ C.decoder i, (v i y - v j y)
            ≤ ∑ y ∈ C.decoder i, |v i y - v j y| :=
              Finset.sum_le_sum fun y _ ↦ le_abs_self _
          _ ≤ ∑ _y ∈ C.decoder i, η :=
              Finset.sum_le_sum fun y _ ↦ (hdiff y).le
          _ = ((C.decoder i).card : ℝ) * η := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((C.decoder i).card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (C.decoder i).card_le_univ
      have hK_eta : (K : ℝ) * η = γ / 2 := by
        dsimp [η]
        field_simp [hK_real_pos.ne']
      have hmul_le : ((C.decoder i).card : ℝ) * η ≤ γ / 2 :=
        (mul_le_mul_of_nonneg_right hcard_le hη_pos.le).trans_eq hK_eta
      linarith
    have hcard := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at hcard
    have hK_cast : (K : ℝ) = (Fintype.card Y : ℝ) ^ n := by simp [K]
    simpa only [η, γ, hK_cast] using hcard

/-- For `lam₁ + lam₂ < 1`, the set of achievable `(n, N, lam₁, lam₂)` identification code sizes is
bounded above. -/
theorem bddAbove_idCode_size [Finite Y] (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) :
    BddAbove {N : ℕ | ∃ C : IDCode X Y n N, IsIDCode W C lam₁ lam₂} := by
  let _ : Fintype Y := Fintype.ofFinite Y
  exact ⟨_, fun _ ⟨_, hC⟩ ↦ idCode_card_le_grid W hlam hC⟩

/-- Maximum $(n, N, \lambda_1, \lambda_2)$ identification code size
$N^*(n, \lambda_1, \lambda_2) = \sup\{N \in \mathbb{N} : \exists \text{ ID code of size } N\}$. -/
def maxIDCodeSize (W : DiscreteChannel X Y) (n : ℕ) (lam₁ lam₂ : ℝ) : ℕ :=
  sSup {N : ℕ | ∃ C : IDCode X Y n N, IsIDCode W C lam₁ lam₂}

/-- Definitional unfolding of `maxIDCodeSize`. -/
lemma maxIDCodeSize_def (W : DiscreteChannel X Y) (n : ℕ) (lam₁ lam₂ : ℝ) :
    maxIDCodeSize W n lam₁ lam₂ =
      sSup {N : ℕ | ∃ C : IDCode X Y n N, IsIDCode W C lam₁ lam₂} := by
  rfl

/-- Any `(n, N, lam₁, lam₂)` identification code has `N ≤ maxIDCodeSize W n lam₁ lam₂` when
`lam₁ + lam₂ < 1`. -/
theorem le_maxIDCodeSize [Finite Y] (W : DiscreteChannel X Y) {n N : ℕ} {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) (C : IDCode X Y n N) (hC : IsIDCode W C lam₁ lam₂) :
    N ≤ maxIDCodeSize W n lam₁ lam₂ :=
  le_csSup (bddAbove_idCode_size W n hlam) ⟨C, hC⟩

/-- Upper bound on `maxIDCodeSize W n lam₁ lam₂` from a uniform upper bound on all valid codes. -/
theorem maxIDCodeSize_le_of_forall (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ} {B : ℕ}
    (hB : ∀ {N : ℕ} (C : IDCode X Y n N), IsIDCode W C lam₁ lam₂ → N ≤ B) :
    maxIDCodeSize W n lam₁ lam₂ ≤ B := by
  rw [maxIDCodeSize_def]
  rcases Set.eq_empty_or_nonempty {N : ℕ | ∃ C : IDCode X Y n N, IsIDCode W C lam₁ lam₂} with
    h0 | hne
  · rw [h0]; simp
  · exact csSup_le hne fun _ ⟨C, hC⟩ ↦ hB C hC

/-- Explicit grid upper bound on `maxIDCodeSize W n lam₁ lam₂` when `lam₁ + lam₂ < 1`. -/
theorem maxIDCodeSize_le_grid [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) :
    maxIDCodeSize W n lam₁ lam₂ ≤
      (⌊1 / ((1 - lam₁ - lam₂) / (2 * (Fintype.card Y ^ n : ℝ)))⌋₊ + 1) ^ (Fintype.card Y ^ n) :=
  maxIDCodeSize_le_of_forall W n fun _ hC ↦ idCode_card_le_grid W hlam hC

/-- Attainment of `maxIDCodeSize W n lam₁ lam₂` whenever `0 ≤ lam₁`, `0 ≤ lam₂`, and
`lam₁ + lam₂ < 1`. -/
theorem exists_idCode_maxIDCodeSize [Finite Y] (W : DiscreteChannel X Y) (n : ℕ) {lam₁ lam₂ : ℝ}
    (_hlam₁ : 0 ≤ lam₁) (_hlam₂ : 0 ≤ lam₂) (hlam : lam₁ + lam₂ < 1) :
    ∃ C : IDCode X Y n (maxIDCodeSize W n lam₁ lam₂), IsIDCode W C lam₁ lam₂ := by
  have hne : {N : ℕ | ∃ C : IDCode X Y n N, IsIDCode W C lam₁ lam₂}.Nonempty :=
    ⟨0, ⟨Fin.elim0, Fin.elim0⟩, isIDCode_zero W n lam₁ lam₂⟩
  exact Nat.sSup_mem hne (bddAbove_idCode_size W n hlam)

end FinitenessAndMaxSize

section AchievableIDRates
variable {X Y : Type*}

/-- A rate `R : ℝ` is an achievable identification rate for `W` if `0 ≤ R` and for every
`lam₁ > 0`, `lam₂ > 0`, and `η > 0`, there exists `n₀ : ℕ` such that for all `n ≥ n₀` there exist
`N : ℕ` and an `(n, N, lam₁, lam₂)` identification code `C : IDCode X Y n N` with
`(2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (R - η))) ≤ (N : ℝ)`. -/
def IsAchievableIDRate (W : DiscreteChannel X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ lam₁ lam₂ η : ℝ, 0 < lam₁ → 0 < lam₂ → 0 < η →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (C : IDCode X Y n N),
        IsIDCode W C lam₁ lam₂ ∧ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (R - η))) ≤ (N : ℝ)

/-- Definitional unfolding of `IsAchievableIDRate`. -/
lemma isAchievableIDRate_def (W : DiscreteChannel X Y) (R : ℝ) :
    IsAchievableIDRate W R =
      (0 ≤ R ∧ ∀ lam₁ lam₂ η : ℝ, 0 < lam₁ → 0 < lam₂ → 0 < η →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∃ (N : ℕ) (C : IDCode X Y n N),
            IsIDCode W C lam₁ lam₂ ∧ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (R - η))) ≤ (N : ℝ)) := by
  rfl

/-- Equivalence characterization of `IsAchievableIDRate`. -/
@[grind =]
theorem isAchievableIDRate_iff {W : DiscreteChannel X Y} {R : ℝ} :
    IsAchievableIDRate W R ↔
      0 ≤ R ∧ ∀ lam₁ lam₂ η : ℝ, 0 < lam₁ → 0 < lam₂ → 0 < η →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∃ (N : ℕ) (C : IDCode X Y n N),
            IsIDCode W C lam₁ lam₂ ∧ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (R - η))) ≤ (N : ℝ) := by
  rw [isAchievableIDRate_def]

/-- Every achievable identification rate is nonnegative. -/
theorem IsAchievableIDRate.nonneg {W : DiscreteChannel X Y} {R : ℝ}
    (hR : IsAchievableIDRate W R) : 0 ≤ R :=
  hR.1

/-- Operational identification capacity
`operationalIDCapacity W = sSup {R : ℝ | IsAchievableIDRate W R}`. -/
def operationalIDCapacity (W : DiscreteChannel X Y) : ℝ :=
  sSup {R : ℝ | IsAchievableIDRate W R}

/-- Definitional unfolding of `operationalIDCapacity`. -/
lemma operationalIDCapacity_def (W : DiscreteChannel X Y) :
    operationalIDCapacity W = sSup {R : ℝ | IsAchievableIDRate W R} := by
  rfl

/-- Doubly-exponential base-`2` monotonicity cancellation for `1 ≤ n`. -/
theorem le_of_rpow_rpow_two_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (h : (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * a)) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * b))) :
    a ≤ b := by
  have h1 : (2 : ℝ) ^ ((n : ℝ) * a) ≤ (2 : ℝ) ^ ((n : ℝ) * b) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
  have h2 : (n : ℝ) * a ≤ (n : ℝ) * b :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h1
  exact le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr hn)

/-- Upper bound `R ≤ B` on any achievable identification rate `R` from an eventual
doubly-exponential code-size upper bound at rate `B + δ`. -/
theorem le_of_isAchievableIDRate {W : DiscreteChannel X Y} {R B : ℝ}
    (hR : IsAchievableIDRate W R)
    (hbound : ∀ δ : ℝ, 0 < δ → ∃ (lam₁ lam₂ : ℝ) (n₀ : ℕ), 0 < lam₁ ∧ 0 < lam₂ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ {N : ℕ} (C : IDCode X Y n N),
        IsIDCode W C lam₁ lam₂ → (N : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (B + δ)))) :
    R ≤ B := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (R - B) / 3
  have hδ_def : δ = (R - B) / 3 := rfl
  have hδ : 0 < δ := by linarith
  obtain ⟨lam₁, lam₂, n₁, hlam₁, hlam₂, hn₁⟩ := hbound δ hδ
  obtain ⟨n₂, hn₂⟩ := hR.2 lam₁ lam₂ δ hlam₁ hlam₂ hδ
  let n : ℕ := max 1 (max n₁ n₂)
  have hn_one : 1 ≤ n := le_max_left 1 _
  have hn_n₁ : n₁ ≤ n := (le_max_left n₁ n₂).trans (le_max_right 1 _)
  have hn_n₂ : n₂ ≤ n := (le_max_right n₁ n₂).trans (le_max_right 1 _)
  obtain ⟨N, C, hC, hN_low⟩ := hn₂ n hn_n₂
  have hN_high := hn₁ n hn_n₁ C hC
  have hle := le_of_rpow_rpow_two_le hn_one (hN_low.trans hN_high)
  linarith

/-- Upper bound `operationalIDCapacity W ≤ B` when `0 ≤ B` and every achievable identification
rate satisfies `R ≤ B` via an eventual doubly-exponential code-size bound. -/
theorem operationalIDCapacity_le_of_forall_idCode_le {W : DiscreteChannel X Y} {B : ℝ}
    (hB0 : 0 ≤ B)
    (hbound : ∀ δ : ℝ, 0 < δ → ∃ (lam₁ lam₂ : ℝ) (n₀ : ℕ), 0 < lam₁ ∧ 0 < lam₂ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ {N : ℕ} (C : IDCode X Y n N),
        IsIDCode W C lam₁ lam₂ → (N : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (B + δ)))) :
    operationalIDCapacity W ≤ B := by
  rw [operationalIDCapacity_def]
  rcases Set.eq_empty_or_nonempty {R : ℝ | IsAchievableIDRate W R} with h0 | hne
  · rw [h0]; simpa using hB0
  · exact csSup_le hne fun _ hR ↦ le_of_isAchievableIDRate hR hbound

private lemma four_mul_add_one_le_two_pow (K : ℕ) : 4 * K + 1 ≤ 2 ^ (2 * K + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      calc 4 * (K + 1) + 1 = (4 * K + 1) + 4 := by ring
        _ ≤ 2 ^ (2 * K + 1) + 3 * 2 ^ (2 * K + 1) := by
            have hpow : 2 ≤ 2 ^ (2 * K + 1) := by
              simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ 2 * K + 1)
            linarith [ih, hpow]
        _ = 4 * 2 ^ (2 * K + 1) := by ring
        _ = 2 ^ (2 * (K + 1) + 1) := by
            rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by omega, pow_add 2 (2 * K + 1) 2]
            norm_num
            ring

/-- The set `{R : ℝ | IsAchievableIDRate W R}` is bounded above for every discrete channel `W`
into a finite output alphabet `Y`. -/
theorem bddAbove_isAchievableIDRate [Finite Y] (W : DiscreteChannel X Y) :
    BddAbove {R : ℝ | IsAchievableIDRate W R} := by
  let _ : Fintype Y := Fintype.ofFinite Y
  refine ⟨2 * (Fintype.card Y : ℝ) + 2, fun R hR ↦ le_of_isAchievableIDRate hR fun δ hδ ↦ ?_⟩
  refine ⟨1 / 4, 1 / 4, 1, by norm_num, by norm_num, fun n hn1 N C hC ↦ ?_⟩
  have hgrid := idCode_card_le_grid W (by norm_num : (1 / 4 : ℝ) + 1 / 4 < 1) hC
  set K : ℕ := Fintype.card Y ^ n
  have hK_cast : (K : ℝ) = (Fintype.card Y : ℝ) ^ n := by simp [K]
  have hfloor : ⌊1 / ((1 - (1 / 4 : ℝ) - 1 / 4) / (2 * (K : ℝ)))⌋₊ = 4 * K := by
    have heq : 1 / ((1 - (1 / 4 : ℝ) - 1 / 4) / (2 * (K : ℝ))) = ((4 * K : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    rw [heq, Nat.floor_natCast]
  rw [← hK_cast, hfloor] at hgrid
  have hK_le : K ≤ 2 ^ (n * Fintype.card Y) := by
    calc K = Fintype.card Y ^ n := rfl
      _ ≤ (2 ^ Fintype.card Y) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * Fintype.card Y) := by rw [← pow_mul, Nat.mul_comm]
  have h1 : (4 * K + 1) ^ K ≤ (2 ^ (2 * K + 1)) ^ K :=
    Nat.pow_le_pow_left (four_mul_add_one_le_two_pow K) K
  have h2 : (2 * K + 1) * K ≤ 2 ^ (n * (2 * Fintype.card Y + 2)) := by
    have hK_pos_pow : 1 ≤ 2 ^ (n * Fintype.card Y) := Nat.one_le_two_pow
    have hmul : (2 * K + 1) * K ≤ 2 ^ (2 * (n * Fintype.card Y) + 2) := by
      calc (2 * K + 1) * K
          ≤ (2 * 2 ^ (n * Fintype.card Y) + 2 ^ (n * Fintype.card Y)) * 2 ^ (n * Fintype.card Y) :=
            Nat.mul_le_mul (by omega) hK_le
        _ = 3 * (2 ^ (n * Fintype.card Y) * 2 ^ (n * Fintype.card Y)) := by ring
        _ ≤ 4 * (2 ^ (n * Fintype.card Y) * 2 ^ (n * Fintype.card Y)) := by omega
        _ = 2 ^ (2 * (n * Fintype.card Y) + 2) := by
            rw [show 2 * (n * Fintype.card Y) + 2 = (n * Fintype.card Y + n * Fintype.card Y) + 2
              by omega, pow_add 2 _ 2, pow_add 2 (n * Fintype.card Y)]
            norm_num
            ring
    refine hmul.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have h2n : 2 ≤ n * 2 := by omega
    calc 2 * (n * Fintype.card Y) + 2
        = n * (2 * Fintype.card Y) + 2 := by ring
      _ ≤ n * (2 * Fintype.card Y) + n * 2 := Nat.add_le_add_left h2n _
      _ = n * (2 * Fintype.card Y + 2) := by ring
  have hN_nat : N ≤ 2 ^ (2 ^ (n * (2 * Fintype.card Y + 2))) := by
    calc N ≤ (4 * K + 1) ^ K := hgrid
      _ ≤ (2 ^ (2 * K + 1)) ^ K := h1
      _ = 2 ^ ((2 * K + 1) * K) := (pow_mul 2 (2 * K + 1) K).symm
      _ ≤ 2 ^ (2 ^ (n * (2 * Fintype.card Y + 2))) := Nat.pow_le_pow_right (by norm_num) h2
  have hN_real : (N : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (2 * (Fintype.card Y : ℝ) + 2))) := by
    have hcast : (N : ℝ) ≤ ((2 ^ (2 ^ (n * (2 * Fintype.card Y + 2))) : ℕ) : ℝ) := by
      exact_mod_cast hN_nat
    simpa [← Real.rpow_natCast] using hcast
  refine hN_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)

/-- Operational identification capacity is always nonnegative. -/
theorem operationalIDCapacity_nonneg [Finite Y] (W : DiscreteChannel X Y) :
    0 ≤ operationalIDCapacity W := by
  rw [operationalIDCapacity_def]
  rcases Set.eq_empty_or_nonempty {R : ℝ | IsAchievableIDRate W R} with h0 | ⟨R, hR⟩
  · rw [h0]; simp
  · exact hR.1.trans (le_csSup (bddAbove_isAchievableIDRate W) hR)

end AchievableIDRates

end IdentificationCodes

/-! ### Extremal channel benchmarks -/

section Benchmarks

/-- **Zero-capacity constant channel benchmark**: if `W x = q₀` is independent of `x : X` and
`lam₁ + lam₂ < 1`, then every `(n, N, lam₁, lam₂)` identification code satisfies `N ≤ 1`. -/
theorem idCode_card_le_one_of_const_channel {X Y : Type*}
    {W : DiscreteChannel X Y} {q₀ : PMF Y} (hW : ∀ x : X, W x = q₀)
    {n N : ℕ} {C : IDCode X Y n N} {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1)
    (hC : IsIDCode W C lam₁ lam₂) :
    N ≤ 1 := by
  by_contra hN
  push Not at hN
  have hout : ∀ Q : PMF (Fin n → X),
      channelOutputPMF Q (dmcExtend n W) = PMF.pi (fun _ : Fin n ↦ q₀) := fun Q ↦ by
    have hext : dmcExtend n W = fun _ ↦ PMF.pi (fun _ : Fin n ↦ q₀) := by
      funext x
      rw [dmcExtend_apply]
      congr 1
      funext i
      exact hW (x i)
    rw [channelOutputPMF_def, hext, PMF.bind_const]
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, hN⟩
  have hij : i ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i, j] at hv
  have heq : channelBlockProb W (C.encoder j) (C.decoder i) =
      channelBlockProb W (C.encoder i) (C.decoder i) := by
    simp only [channelBlockProb_def, hout]
  have h1 := hC.one_sub_le_channelBlockProb i
  have h2 := hC.channelBlockProb_le hij.symm
  rw [heq] at h2
  linarith

/-- On a constant channel, `maxIDCodeSize W n lam₁ lam₂ ≤ 1` whenever `lam₁ + lam₂ < 1`. -/
theorem maxIDCodeSize_le_one_of_const_channel {X Y : Type*}
    {W : DiscreteChannel X Y} {q₀ : PMF Y} (hW : ∀ x : X, W x = q₀)
    (n : ℕ) {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) :
    maxIDCodeSize W n lam₁ lam₂ ≤ 1 :=
  maxIDCodeSize_le_of_forall W n fun _ hC ↦ idCode_card_le_one_of_const_channel hW hlam hC

/-- No rate `R : ℝ` is identification-achievable on a constant channel. -/
theorem not_isAchievableIDRate_of_const_channel {X Y : Type*}
    {W : DiscreteChannel X Y} {q₀ : PMF Y} (hW : ∀ x : X, W x = q₀) (R : ℝ) :
    ¬ IsAchievableIDRate W R := by
  intro hR
  obtain ⟨n₀, hn₀⟩ := hR.2 (1 / 4) (1 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N, C, hC, hN⟩ := hn₀ n₀ le_rfl
  have hN1 : (N : ℝ) ≤ 1 := by
    exact_mod_cast idCode_card_le_one_of_const_channel hW (by norm_num) hC
  have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ ((n₀ : ℝ) * (R - 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hgt_one : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ ((n₀ : ℝ) * (R - 1))) := by
    simpa using (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp_pos
  linarith

/-- Operational identification capacity of any constant channel equals `0`. -/
theorem operationalIDCapacity_of_const_channel {X Y : Type*}
    {W : DiscreteChannel X Y} {q₀ : PMF Y} (hW : ∀ x : X, W x = q₀) :
    operationalIDCapacity W = 0 := by
  rw [operationalIDCapacity_def]
  have hemp : {R : ℝ | IsAchievableIDRate W R} = ∅ :=
    Set.eq_empty_of_forall_notMem fun R hR ↦ not_isAchievableIDRate_of_const_channel hW R hR
  rw [hemp]
  simp

/-- **Noiseless binary channel benchmark**: for `W b = PMF.pure b` on `Bool`, there exists a
zero-error `(n, 2^n, 0, 0)` identification code for every blocklength `n : ℕ`. -/
theorem exists_idCode_noiselessBool_two_pow (n : ℕ) :
    ∃ C : IDCode Bool Bool n (2 ^ n), IsIDCode (fun b : Bool ↦ PMF.pure b) C 0 0 := by
  let W : DiscreteChannel Bool Bool := fun b ↦ PMF.pure b
  have hd : ∀ x : Fin n → Bool, dmcExtend n W x = PMF.pure x := fun x ↦ by
    ext y
    rw [dmcExtend_apply, PMF.pi_apply]
    by_cases hyx : y = x
    · subst hyx
      simp [W]
    · have hex : ∃ i : Fin n, y i ≠ x i := Function.ne_iff.mp hyx
      obtain ⟨i, hi⟩ := hex
      simp only [PMF.pure_apply, hyx, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [W, hi])
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨fun i ↦ PMF.pure (e i), fun i ↦ {e i}⟩, ?_, ?_⟩
  · intro i
    rw [idMissedError_def, channelBlockProb_pure, hd (e i)]
    simp [PMF.pure_apply]
  · intro i j hij
    rw [idFalseAlarmError_def, channelBlockProb_pure, hd (e i)]
    have hne : e j ≠ e i := fun h ↦ hij (e.injective h.symm)
    simp [PMF.pure_apply, hne]

/-- On the noiseless binary channel, `2 ^ n ≤ maxIDCodeSize W n 0 0` for every `n : ℕ`. -/
theorem two_pow_le_maxIDCodeSize_noiselessBool (n : ℕ) :
    2 ^ n ≤ maxIDCodeSize (fun b : Bool ↦ PMF.pure b) n 0 0 := by
  obtain ⟨C, hC⟩ := exists_idCode_noiselessBool_two_pow n
  exact le_maxIDCodeSize _ (by norm_num) C hC

/-- Zero rate `R = 0` is identification-achievable on the noiseless binary channel. -/
theorem isAchievableIDRate_zero_noiselessBool :
    IsAchievableIDRate (fun b : Bool ↦ PMF.pure b) 0 := by
  refine ⟨le_rfl, fun lam₁ lam₂ η hlam₁ hlam₂ hη ↦ ⟨1, fun n hn1 ↦ ?_⟩⟩
  obtain ⟨C, hC⟩ := exists_idCode_noiselessBool_two_pow n
  refine ⟨2 ^ n, C, hC.mono hlam₁.le hlam₂.le, ?_⟩
  have h1 : (2 : ℝ) ^ ((n : ℝ) * (0 - η)) ≤ 1 := by
    have hexp : (n : ℝ) * (0 - η) ≤ 0 := by nlinarith
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have h2 : (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (0 - η))) ≤ (2 : ℝ) ^ (n : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    exact h1.trans (by exact_mod_cast hn1)
  simpa [Real.rpow_natCast] using h2

end Benchmarks

/-! ### Maximal low-overlap subset family -/

section MaximalLowOverlapFamily

private lemma choose_add_mul_prod_eq (n r k : ℕ) (hrk : r + k ≤ n) :
    (n.choose (r + k) : ℝ) * (∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ)) =
      (n.choose r : ℝ) * (∏ i ∈ Finset.range k, ((n - (r + i) : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hrk' : r + k ≤ n := by omega
      have hchoose : n.choose (r + k + 1) * (r + k + 1) = n.choose (r + k) * (n - (r + k)) :=
        Nat.choose_succ_right_eq n (r + k)
      have hstep : (n.choose (r + (k + 1)) : ℝ) * ((r + k + 1 : ℕ) : ℝ) =
          (n.choose (r + k) : ℝ) * ((n - (r + k) : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]
        exact_mod_cast hchoose
      calc (n.choose (r + (k + 1)) : ℝ) * (∏ i ∈ Finset.range (k + 1), ((r + i + 1 : ℕ) : ℝ))
          = ((n.choose (r + (k + 1)) : ℝ) * ((r + k + 1 : ℕ) : ℝ)) *
              (∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ)) := by
              rw [Finset.prod_range_succ]; ring
        _ = (n.choose (r + k) : ℝ) * (∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ)) *
              ((n - (r + k) : ℕ) : ℝ) := by
              rw [hstep]; ring
        _ = (n.choose r : ℝ) * (∏ i ∈ Finset.range (k + 1), ((n - (r + i) : ℕ) : ℝ)) := by
              rw [ih hrk', Finset.prod_range_succ, mul_assoc]

/-- **Maximal low-overlap subset family**: given a finite set `α` with `|α| ≥ 1`, `λ, ε ∈ (0, 1)`
with `ε |α| ≥ 1`, `M' = ⌈ε |α|⌉₊`, and `k = ⌈λ M'⌉₊`, one has `1 ≤ k ≤ M' ≤ |α|` and there exists
a family `A : Fin N → Finset α` of `M'`-element subsets with pairwise intersection `< λ M'` and
`N ≥ (M'.choose k)⁻¹ * (M')⁻¹ * ((1 - ε) / (2 * ε)) ^ k`. -/
theorem exists_lowOverlap_family {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) {lam eps : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps0 : 0 < eps) (heps1 : eps < 1)
    (heps_card : 1 ≤ eps * (Fintype.card α : ℝ)) :
    let M' : ℕ := ⌈eps * (Fintype.card α : ℝ)⌉₊
    let k : ℕ := ⌈lam * (M' : ℝ)⌉₊
    1 ≤ M' ∧ M' ≤ Fintype.card α ∧ 1 ≤ k ∧ k ≤ M' ∧
      ∃ (N : ℕ) (A : Fin N → Finset α),
        (∀ i : Fin N, (A i).card = M') ∧
        (∀ i j : Fin N, i ≠ j → ((A i ∩ A j).card : ℝ) < lam * (M' : ℝ)) ∧
        (Nat.choose M' k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k ≤ (N : ℝ) := by
  dsimp only
  set n : ℕ := Fintype.card α
  set M' : ℕ := ⌈eps * (n : ℝ)⌉₊
  set k : ℕ := ⌈lam * (M' : ℝ)⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hα
  have hM'_one : 1 ≤ M' := by
    have hlt : 0 < eps * (n : ℝ) := by linarith
    exact Nat.ceil_pos.mpr hlt
  have hM'_le_n : M' ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hM'_pos_real : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_one
  have hk_one : 1 ≤ k := Nat.ceil_pos.mpr (mul_pos hlam0 hM'_pos_real)
  have hk_le_M' : k ≤ M' := Nat.ceil_le.mpr (by nlinarith)
  refine ⟨hM'_one, hM'_le_n, hk_one, hk_le_M', ?_⟩
  let bad : Finset α → Finset (Finset α) := fun A₀ ↦
    (Finset.univ.powersetCard M').filter fun A ↦ k ≤ (A ∩ A₀).card
  have hbad_card : ∀ A₀ : Finset α, A₀.card = M' →
      (bad A₀).card ≤ M'.choose k * n.choose (M' - k) := by
    intro A₀ hA₀
    have hcov : bad A₀ ⊆
        ((A₀.powersetCard k) ×ˢ (Finset.univ.powersetCard (M' - k))).image
          (fun p : Finset α × Finset α ↦ p.1 ∪ p.2) := by
      intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      obtain ⟨⟨_, hA_card⟩, hk_le⟩ := hA
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hk_le
      have hBA₀ : B ⊆ A₀ := hB_sub.trans Finset.inter_subset_right
      have hBA : B ⊆ A := hB_sub.trans Finset.inter_subset_left
      rw [Finset.mem_image]
      refine ⟨(B, A \ B), Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hBA⟩
      · exact Finset.mem_powersetCard.mpr ⟨hBA₀, hB_card⟩
      · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff_of_subset hBA, hA_card, hB_card]
    calc (bad A₀).card
        ≤ (((A₀.powersetCard k) ×ˢ (Finset.univ.powersetCard (M' - k))).image
            (fun p : Finset α × Finset α ↦ p.1 ∪ p.2)).card := Finset.card_le_card hcov
      _ ≤ ((A₀.powersetCard k) ×ˢ (Finset.univ.powersetCard (M' - k))).card :=
          Finset.card_image_le
      _ = (A₀.powersetCard k).card * (Finset.univ.powersetCard (M' - k)).card :=
          Finset.card_product _ _
      _ = M'.choose k * n.choose (M' - k) := by
          rw [Finset.card_powersetCard, Finset.card_powersetCard, hA₀, Finset.card_univ]
  set T : ℕ := M' * (M'.choose k * n.choose (M' - k))
  have hT_pos : 0 < T :=
    Nat.mul_pos hM'_one (Nat.mul_pos (Nat.choose_pos hk_le_M') (Nat.choose_pos (by omega)))
  have hbad_le_T : ∀ A₀ : Finset α, A₀.card = M' → (bad A₀).card ≤ T := fun A₀ hA₀ ↦
    (hbad_card A₀ hA₀).trans (Nat.le_mul_of_pos_left _ hM'_one)
  have hgreedy : ∀ m : ℕ, (∀ (_ : 0 < m), (m - 1) * T < n.choose M') →
      ∃ A : Fin m → Finset α, (∀ i : Fin m, (A i).card = M') ∧
        (∀ i j : Fin m, i ≠ j → (A i ∩ A j).card < k) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
        intro hm
        have hm_prev : ∀ (_ : 0 < m), (m - 1) * T < n.choose M' := fun _ ↦ by
          have hle : (m - 1) * T ≤ m * T := Nat.mul_le_mul_right T (Nat.sub_le m 1)
          exact hle.trans_lt (hm (Nat.succ_pos m))
        obtain ⟨A, hA_card, hA_inter⟩ := ih hm_prev
        let covered : Finset (Finset α) := Finset.univ.biUnion fun i : Fin m ↦ bad (A i)
        have hcov_lt : covered.card < ((Finset.univ : Finset α).powersetCard M').card := by
          calc covered.card
              ≤ ∑ i : Fin m, (bad (A i)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin m, T := Finset.sum_le_sum fun i _ ↦ hbad_le_T (A i) (hA_card i)
            _ = m * T := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
            _ < n.choose M' := by simpa using hm (Nat.succ_pos m)
            _ = ((Finset.univ : Finset α).powersetCard M').card := by
                rw [Finset.card_powersetCard, Finset.card_univ]
        have hsdiff_ne : ((Finset.univ : Finset α).powersetCard M' \ covered).Nonempty :=
          Finset.sdiff_nonempty.mpr fun hsub ↦
            (Finset.card_le_card hsub).not_gt hcov_lt
        obtain ⟨B, hB⟩ := hsdiff_ne
        rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hB
        obtain ⟨⟨_, hB_card⟩, hB_not_cov⟩ := hB
        have hB_lt : ∀ i : Fin m, (B ∩ A i).card < k := fun i ↦ by
          by_contra hge
          push Not at hge
          apply hB_not_cov
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩,
            hge⟩
        refine ⟨Fin.snoc A B, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hB_card]
          · simp [hA_card j]
        · intro i j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · intro hij; exact False.elim (hij rfl)
            · intro _; simpa using hB_lt j'
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · intro _; simpa [Finset.inter_comm] using hB_lt i'
            · intro hij
              have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
              simpa using hA_inter i' j' hij'
  set C : ℕ := n.choose M'
  have hC_pos : 1 ≤ C := Nat.choose_pos hM'_le_n
  set N : ℕ := (C + T - 1) / T
  have hN_eq : N = (C - 1) / T + 1 := by
    have hsplit : C + T - 1 = (C - 1) + T := by omega
    rw [show N = (C + T - 1) / T from rfl, hsplit, Nat.add_div_right _ hT_pos]
  have hN_cond : ∀ (_ : 0 < N), (N - 1) * T < C := fun _ ↦ by
    rw [hN_eq, Nat.add_sub_cancel]
    have hdiv : (C - 1) / T * T ≤ C - 1 := Nat.div_mul_le_self (C - 1) T
    omega
  obtain ⟨A, hA_card, hA_inter⟩ := hgreedy N hN_cond
  refine ⟨N, A, hA_card, fun i j hij ↦ ?_, ?_⟩
  · exact Nat.lt_ceil.mp (hA_inter i j hij)
  · have hC_le_NT : C ≤ N * T := by
      have hmod := Nat.div_add_mod (C - 1) T
      have hlt := Nat.mod_lt (C - 1) hT_pos
      rw [hN_eq]
      have hmul : ((C - 1) / T + 1) * T = T * ((C - 1) / T) + T := by ring
      omega
    have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hdiv_le_N : (C : ℝ) / (T : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hT_real_pos]
      exact_mod_cast hC_le_NT
    have hM'_lt : (M' : ℝ) < eps * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg heps0.le hn_pos.le)
    have hM'_le_two : (M' : ℝ) ≤ 2 * (eps * (n : ℝ)) := by linarith
    set r : ℕ := M' - k
    have hrk : r + k = M' := Nat.sub_add_cancel hk_le_M'
    have hprod_id : (C : ℝ) * (∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ)) =
        (n.choose r : ℝ) * (∏ i ∈ Finset.range k, ((n - (r + i) : ℕ) : ℝ)) := by
      have hid := choose_add_mul_prod_eq n r k (by omega)
      simpa [C, hrk] using hid
    have hden_pos : ∀ i ∈ Finset.range k, (0 : ℝ) < ((r + i + 1 : ℕ) : ℝ) := fun i _ ↦
      Nat.cast_pos.mpr (Nat.succ_pos _)
    have hprod_den_pos : (0 : ℝ) < ∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ) :=
      Finset.prod_pos hden_pos
    have hfactor : ∀ i ∈ Finset.range k,
        (1 - eps) / (2 * eps) ≤
          ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hden_le : ((r + i + 1 : ℕ) : ℝ) ≤ 2 * (eps * (n : ℝ)) := by
        have hnat : r + i + 1 ≤ M' := by omega
        exact (Nat.cast_le.mpr hnat).trans hM'_le_two
      have hnum_ge : (1 - eps) * (n : ℝ) ≤ ((n - (r + i) : ℕ) : ℝ) := by
        have hnat : n - M' + 1 ≤ n - (r + i) := by omega
        have hcast : ((n - M' + 1 : ℕ) : ℝ) ≤ ((n - (r + i) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        have hsub : (n : ℝ) - (M' : ℝ) + 1 = ((n - M' + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hM'_le_n, Nat.cast_one]
        linarith
      have hratio_eq : (1 - eps) / (2 * eps) = ((1 - eps) * (n : ℝ)) / (2 * (eps * (n : ℝ))) := by
        field_simp [heps0.ne', hn_pos.ne']
      rw [hratio_eq]
      exact div_le_div₀ (by nlinarith) hnum_ge (hden_pos i (Finset.mem_range.mpr hi)) hden_le
    have hpow_le : ((1 - eps) / (2 * eps)) ^ k ≤
        (∏ i ∈ Finset.range k, ((n - (r + i) : ℕ) : ℝ)) /
          (∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ)) := by
      have hprod := Finset.prod_le_prod₀ (s := Finset.range k)
        (f := fun _ ↦ (1 - eps) / (2 * eps))
        (g := fun i ↦ ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ))
        (fun _ _ ↦ div_nonneg (by linarith) (by linarith)) hfactor
      rw [Finset.prod_const, Finset.card_range, Finset.prod_div_distrib] at hprod
      exact hprod
    have hchoose_r_pos : (0 : ℝ) < (n.choose r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hchoose_k_pos : (0 : ℝ) < (M'.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hk_le_M')
    have hratio_choose :
        (∏ i ∈ Finset.range k, ((n - (r + i) : ℕ) : ℝ)) /
          (∏ i ∈ Finset.range k, ((r + i + 1 : ℕ) : ℝ)) =
          (C : ℝ) / (n.choose r : ℝ) := by
      rw [div_eq_div_iff hprod_den_pos.ne' hchoose_r_pos.ne']
      linarith
    have hT_cast : (T : ℝ) = (M' : ℝ) * ((M'.choose k : ℝ) * (n.choose r : ℝ)) := by
      dsimp [T, r]
      push_cast
      ring
    calc (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k
        ≤ (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((C : ℝ) / (n.choose r : ℝ)) := by
          rw [← hratio_choose]
          exact mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (inv_nonneg.mpr hchoose_k_pos.le) (inv_nonneg.mpr hM'_pos_real.le))
      _ = (C : ℝ) / (T : ℝ) := by
          rw [hT_cast]
          field_simp [hchoose_k_pos.ne', hM'_pos_real.ne', hchoose_r_pos.ne']
      _ ≤ (N : ℝ) := hdiv_le_N

end MaximalLowOverlapFamily

/-! ### Gilbert bound for constant-weight binary codes -/

section ConstantWeightGilbert

private lemma choose_le_choose_of_two_mul_le (T i j : ℕ) (hij : i ≤ j) (hjT : 2 * j ≤ T) :
    T.choose i ≤ T.choose j := by
  induction j with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0
      exact le_rfl
  | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
        have hjT' : 2 * j ≤ T := by omega
        refine (ih hij' hjT').trans ?_
        have hstep := Nat.choose_succ_right_eq T j
        have hle : j + 1 ≤ T - j := by omega
        have hmul : T.choose j * (j + 1) ≤ T.choose (j + 1) * (j + 1) := by
          calc T.choose j * (j + 1) ≤ T.choose j * (T - j) := Nat.mul_le_mul_left _ hle
            _ = T.choose (j + 1) * (j + 1) := hstep.symm
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

private def boolTrueSupp {T : ℕ} (a : Fin T → Bool) : Finset (Fin T) :=
  Finset.univ.filter fun i : Fin T ↦ a i = true

private lemma card_boolTrueSupp_eq_hammingNorm {T : ℕ} (a : Fin T → Bool) :
    (boolTrueSupp a).card = hammingNorm a := by
  dsimp [boolTrueSupp, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases ha : a i <;> simp

private lemma boolTrueSupp_injective (T : ℕ) :
    Function.Injective (boolTrueSupp (T := T)) := by
  intro a b h
  ext i
  have hi : i ∈ boolTrueSupp a ↔ i ∈ boolTrueSupp b := by rw [h]
  simp only [boolTrueSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases ha : a i <;> cases hb : b i <;> simp_all

private lemma hammingDist_add_two_mul_card_inter {T : ℕ} (a b : Fin T → Bool) :
    hammingDist a b + 2 * (boolTrueSupp a ∩ boolTrueSupp b).card =
      (boolTrueSupp a).card + (boolTrueSupp b).card := by
  have hpart : (Finset.univ.filter fun i : Fin T ↦ a i ≠ b i) =
      (boolTrueSupp a \ boolTrueSupp b) ∪ (boolTrueSupp b \ boolTrueSupp a) := by
    ext i
    simp only [boolTrueSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    cases a i <;> cases b i <;> simp
  have hdisj : Disjoint (boolTrueSupp a \ boolTrueSupp b) (boolTrueSupp b \ boolTrueSupp a) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hdist : hammingDist a b =
      (boolTrueSupp a \ boolTrueSupp b).card + (boolTrueSupp b \ boolTrueSupp a).card := by
    rw [hammingDist, hpart, Finset.card_union_of_disjoint hdisj]
  have hs1 := Finset.card_sdiff_add_card_inter (boolTrueSupp a) (boolTrueSupp b)
  have hs2 := Finset.card_sdiff_add_card_inter (boolTrueSupp b) (boolTrueSupp a)
  rw [Finset.inter_comm (boolTrueSupp b) (boolTrueSupp a)] at hs2
  omega

/-- **Gilbert bound for constant-weight binary codes**: for `1 ≤ S`, `2 * S ≤ T`, `0 < α < 1`,
and `d = ⌈(1 - α) * S⌉₊`, one has `1 ≤ d ≤ S` and there exists a weight-`S` binary code
`G : Finset (Fin T → Bool)` with `G ⊆ TauCeti.weightShell (Fin T) Bool S`, pairwise overlap
`|(boolTrueSupp a ∩ boolTrueSupp b)| ≤ α * S` for distinct `a, b ∈ G`, and
`Nat.choose T S ≤ G.card * (2 ^ S * Nat.choose T (d - 1))`. -/
theorem exists_constWeightCode_gilbert_bound (T S : ℕ) (hS1 : 1 ≤ S) (hST : 2 * S ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let d : ℕ := ⌈(1 - α) * (S : ℝ)⌉₊
    1 ≤ d ∧ d ≤ S ∧
      ∃ G : Finset (Fin T → Bool),
        (∀ a ∈ G, a ∈ TauCeti.weightShell (Fin T) Bool S) ∧
        (∀ a ∈ G, ∀ b ∈ G, a ≠ b →
          ((Finset.univ.filter fun i : Fin T ↦ a i = true ∧ b i = true).card : ℝ) ≤
            α * (S : ℝ)) ∧
        Nat.choose T S ≤ G.card * (2 ^ S * Nat.choose T (d - 1)) ∧
        Real.logb 2 (Nat.choose T S) - Real.logb 2 (Nat.choose T (d - 1)) - (S : ℝ) ≤
          Real.logb 2 G.card := by
  dsimp only
  set d : ℕ := ⌈(1 - α) * (S : ℝ)⌉₊
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS1
  have hd_one : 1 ≤ d := Nat.ceil_pos.mpr (by nlinarith)
  have hd_le_S : d ≤ S := Nat.ceil_le.mpr (by nlinarith)
  refine ⟨hd_one, hd_le_S, ?_⟩
  let W : Finset (Fin T → Bool) := TauCeti.weightShell (Fin T) Bool S
  have hW_card : W.card = T.choose S := by
    simp [W, TauCeti.card_weightShell]
  have hW_mem : ∀ a : Fin T → Bool, a ∈ W ↔ (boolTrueSupp a).card = S := fun a ↦ by
    rw [TauCeti.mem_weightShell, card_boolTrueSupp_eq_hammingNorm]
  have hball_bound : ∀ a ∈ W, (W.filter fun b ↦ hammingDist a b < 2 * d).card ≤
      2 ^ S * T.choose (d - 1) := by
    intro a ha
    have ha_supp : (boolTrueSupp a).card = S := (hW_mem a).mp ha
    let recon : Finset (Fin T) × Finset (Fin T) → Fin T → Bool := fun p j ↦
      decide (j ∈ (boolTrueSupp a \ p.1) ∪ p.2)
    have hcov : (W.filter fun b ↦ hammingDist a b < 2 * d) ⊆
        (Finset.range d).biUnion fun i ↦
          (((boolTrueSupp a).powersetCard i) ×ˢ
            ((Finset.univ \ boolTrueSupp a).powersetCard i)).image recon := by
      intro b hb
      rw [Finset.mem_filter, hW_mem] at hb
      obtain ⟨hb_supp, hdist_lt⟩ := hb
      let r : ℕ := (boolTrueSupp a ∩ boolTrueSupp b).card
      have hrel := hammingDist_add_two_mul_card_inter a b
      rw [ha_supp, hb_supp] at hrel
      let i : ℕ := S - r
      have hi_lt : i < d := by omega
      let E₁ : Finset (Fin T) := boolTrueSupp a \ boolTrueSupp b
      let E₂ : Finset (Fin T) := boolTrueSupp b \ boolTrueSupp a
      have hE₁_card : E₁.card = i := by
        have hs := Finset.card_sdiff_add_card_inter (boolTrueSupp a) (boolTrueSupp b)
        change (boolTrueSupp a \ boolTrueSupp b).card = S - r
        omega
      have hE₂_card : E₂.card = i := by
        have hs := Finset.card_sdiff_add_card_inter (boolTrueSupp b) (boolTrueSupp a)
        rw [Finset.inter_comm] at hs
        change (boolTrueSupp b \ boolTrueSupp a).card = S - r
        omega
      have hE₂_sub : E₂ ⊆ Finset.univ \ boolTrueSupp a := fun j hj ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
      have hrecon : recon (E₁, E₂) = b := by
        apply boolTrueSupp_injective T
        ext j
        simp only [recon, boolTrueSupp, E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.mem_union, Finset.mem_sdiff]
        cases ha_j : a j <;> cases hb_j : b j <;> simp
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_image.mpr ⟨(E₁, E₂), ?_, hrecon⟩⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hE₁_card⟩,
        Finset.mem_powersetCard.mpr ⟨hE₂_sub, hE₂_card⟩⟩
    have hcard_i : ∀ i ∈ Finset.range d,
        ((((boolTrueSupp a).powersetCard i) ×ˢ
          ((Finset.univ \ boolTrueSupp a).powersetCard i)).image recon).card ≤
          S.choose i * T.choose (d - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : (((boolTrueSupp a).powersetCard i) ×ˢ
          ((Finset.univ \ boolTrueSupp a).powersetCard i)).card =
          S.choose i * (T - S).choose i := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, ha_supp,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          ha_supp]
      have h2 : (T - S).choose i ≤ T.choose i := Nat.choose_le_choose i (Nat.sub_le T S)
      have h3 : T.choose i ≤ T.choose (d - 1) :=
        choose_le_choose_of_two_mul_le T i (d - 1) (by omega) (by omega)
      exact Finset.card_image_le.trans (h1.trans_le (Nat.mul_le_mul_left _ (h2.trans h3)))
    calc (W.filter fun b ↦ hammingDist a b < 2 * d).card
        ≤ ((Finset.range d).biUnion fun i ↦
            (((boolTrueSupp a).powersetCard i) ×ˢ
              ((Finset.univ \ boolTrueSupp a).powersetCard i)).image recon).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ i ∈ Finset.range d,
            ((((boolTrueSupp a).powersetCard i) ×ˢ
              ((Finset.univ \ boolTrueSupp a).powersetCard i)).image recon).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range d, S.choose i * T.choose (d - 1) :=
          Finset.sum_le_sum hcard_i
      _ = (∑ i ∈ Finset.range d, S.choose i) * T.choose (d - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ Finset.range (S + 1), S.choose i) * T.choose (d - 1) :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _)
      _ = 2 ^ S * T.choose (d - 1) := by rw [Nat.sum_range_choose]
  have hW_ne : W.Nonempty := Finset.card_pos.mp (hW_card ▸ Nat.choose_pos (by omega))
  obtain ⟨a₀, ha₀⟩ := hW_ne
  let fam : Finset (Finset (Fin T → Bool)) :=
    W.powerset.filter fun G ↦ ∀ a ∈ G, ∀ b ∈ G, a ≠ b → 2 * d ≤ hammingDist a b
  have hsing_mem : ({a₀} : Finset (Fin T → Bool)) ∈ fam :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha₀),
      fun _ hx _ hy hne ↦ False.elim (hne ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm))⟩
  obtain ⟨G, hG_mem, hG_max⟩ := fam.exists_max_image Finset.card ⟨{a₀}, hsing_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hG_mem
  obtain ⟨hG_sub, hG_sep⟩ := hG_mem
  have hW_cov : W ⊆ G.biUnion fun a ↦ W.filter fun b ↦ hammingDist a b < 2 * d := by
    intro b hb
    by_contra hnot
    rw [Finset.mem_biUnion] at hnot
    push Not at hnot
    have hb_not_G : b ∉ G := fun hbG ↦ by
      have hflt : ¬ hammingDist b b < 2 * d :=
        fun h ↦ hnot b hbG (Finset.mem_filter.mpr ⟨hb, h⟩)
      rw [hammingDist_self] at hflt
      omega
    have hins_mem : insert b G ∈ fam := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hG_sub), fun u hu v hv huv ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huG <;>
        rcases Finset.mem_insert.mp hv with rfl | hvG
      · exact False.elim (huv rfl)
      · have hflt : ¬ hammingDist v u < 2 * d :=
          fun h ↦ hnot v hvG (Finset.mem_filter.mpr ⟨hb, h⟩)
        rw [hammingDist_comm]
        omega
      · have hflt : ¬ hammingDist u v < 2 * d :=
          fun h ↦ hnot u huG (Finset.mem_filter.mpr ⟨hb, h⟩)
        omega
      · exact hG_sep u huG v hvG huv
    have hle := hG_max (insert b G) hins_mem
    rw [Finset.card_insert_of_notMem hb_not_G] at hle
    omega
  have hcount : T.choose S ≤ G.card * (2 ^ S * T.choose (d - 1)) := by
    calc T.choose S = W.card := hW_card.symm
      _ ≤ (G.biUnion fun a ↦ W.filter fun b ↦ hammingDist a b < 2 * d).card :=
          Finset.card_le_card hW_cov
      _ ≤ ∑ a ∈ G, (W.filter fun b ↦ hammingDist a b < 2 * d).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ G, (2 ^ S * T.choose (d - 1)) :=
          Finset.sum_le_sum fun a ha ↦ hball_bound a (hG_sub ha)
      _ = G.card * (2 ^ S * T.choose (d - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
  refine ⟨G, fun a ha ↦ hG_sub ha, fun a ha b hb hab ↦ ?_, hcount, ?_⟩
  · have hinter_eq : (Finset.univ.filter fun i : Fin T ↦ a i = true ∧ b i = true) =
        boolTrueSupp a ∩ boolTrueSupp b := by
      ext i
      simp [boolTrueSupp]
    rw [hinter_eq]
    have hrel := hammingDist_add_two_mul_card_inter a b
    rw [(hW_mem a).mp (hG_sub ha), (hW_mem b).mp (hG_sub hb)] at hrel
    have hd_le := hG_sep a ha b hb hab
    have hsum_le : d + (boolTrueSupp a ∩ boolTrueSupp b).card ≤ S := by omega
    have hcast_le : (d : ℝ) + ((boolTrueSupp a ∩ boolTrueSupp b).card : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast hsum_le
    have hd_ge : (1 - α) * (S : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
    linarith
  · have hchoose_TS_pos : (0 : ℝ) < (Nat.choose T S : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hchoose_Td_pos : (0 : ℝ) < (Nat.choose T (d - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ S := pow_pos (by norm_num) S
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
      by_contra hle0
      push Not at hle0
      have hG0 : G.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
      rw [hG0, zero_mul] at hcount
      exact (Nat.choose_pos (by omega : S ≤ T)).not_ge hcount
    have hcount_real :
        (Nat.choose T S : ℝ) ≤ (G.card : ℝ) * ((2 : ℝ) ^ S * (Nat.choose T (d - 1) : ℝ)) := by
      exact_mod_cast hcount
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hchoose_TS_pos
      (by positivity)).mpr hcount_real
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [Real.logb_mul hG_pos.ne' (mul_pos hpow_pos hchoose_Td_pos).ne',
      Real.logb_mul hpow_pos.ne' hchoose_Td_pos.ne', Real.logb_pow, hlog2, mul_one] at hlog
    linarith

end ConstantWeightGilbert

end PaperLib.InformationTheory

end
