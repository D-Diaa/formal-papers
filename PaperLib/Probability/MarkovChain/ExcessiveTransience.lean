module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication

/-!
# Excessive Measures and Transience of Irreducible Markov Chains

A measure `μ` on a measurable state space `(S, 𝒮)` is **excessive** (or **subinvariant**) for a
transition kernel `κ : Kernel S S` if `κ ∘ₘ μ ≤ μ`. Every invariant measure is excessive, and
for any Markov kernel every finite excessive measure is automatically invariant; thus any excessive
nonstationary measure of a Markov kernel must have infinite total mass.

For an irreducible s-finite transition kernel on a state space with measurable singletons, the
existence of a locally finite (`∀ x, μ {x} ≠ ∞`) excessive nonstationary measure forces the Green
function `∑' n, (κ ^ n) x {y}` to be finite at every pair `(x, y)` and hence forces every state of
an irreducible Markov chain to be transient. Equivalently, every locally finite excessive measure of
an irreducible recurrent Markov chain is invariant (Kemeny–Snell–Knapp; Norris; Durrett).

## Main declarations

* `ProbabilityTheory.Kernel.IsExcessive`: excessive (subinvariant) measure predicate `κ ∘ₘ μ ≤ μ`,
  with `isExcessive_def`, `isExcessive_iff`, `isExcessive_iff_singleton`, and closure properties
  (`Invariant.isExcessive`, `isExcessive_zero`, `IsExcessive.add`, `IsExcessive.smul`,
  `IsExcessive.comp`, `IsExcessive.pow`, `IsExcessive.antitone_pow_comp`).
* `ProbabilityTheory.Kernel.IsExcessive.invariant_of_isFiniteMeasure`,
  `ProbabilityTheory.Kernel.IsExcessive.measure_univ_eq_top_of_not_invariant`: every finite
  excessive measure of a Markov kernel is invariant; hence any excessive nonstationary measure has
  infinite total mass.
* `ProbabilityTheory.Kernel.tsum_pow_apply_singleton_ne_top_of_isExcessive_not_invariant`: finite
  Green-function bound for irreducible s-finite kernels admitting a locally finite excessive
  nonstationary measure.
* `ProbabilityTheory.Kernel.isTransient_of_isExcessive_not_invariant`,
  `ProbabilityTheory.Kernel.IsExcessive.invariant_of_isRecurrent`,
  `ProbabilityTheory.Kernel.isTransient_of_excessive_weights_not_invariant`: transience of
  irreducible Markov chains admitting a locally finite excessive nonstationary measure (both in
  measure form and in pointwise mass-weight form) and the contrapositive invariance theorem for
  irreducible recurrent chains.
* `ProbabilityTheory.Kernel.exists_excessive_not_invariant_integerWalk`,
  `ProbabilityTheory.Kernel.exists_excessive_not_invariant_reducible_recurrent`: explicit
  `[Nontrivial]` witnesses on `ℤ` (biased integer walk) and `ℕ` (reducible chain with an absorbing
  recurrent state and a locally finite excessive nonstationary measure).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory.Kernel

/-! ### 1. Excessive measures and basic structural API -/

section ExcessiveDefs

variable {S : Type*} [MeasurableSpace S]

/-- A measure `μ` on `S` is **`κ`-excessive** (or **subinvariant**) if `κ ∘ₘ μ ≤ μ`. -/
def IsExcessive (κ : Kernel S S) (μ : Measure S) : Prop :=
  κ ∘ₘ μ ≤ μ

/-- Definitional expansion of `ProbabilityTheory.Kernel.IsExcessive`. -/
theorem isExcessive_def (κ : Kernel S S) (μ : Measure S) :
    κ.IsExcessive μ = (κ ∘ₘ μ ≤ μ) := rfl

/-- Characterization of `ProbabilityTheory.Kernel.IsExcessive`. -/
@[simp, grind =]
theorem isExcessive_iff {κ : Kernel S S} {μ : Measure S} :
    κ.IsExcessive μ ↔ κ ∘ₘ μ ≤ μ := Iff.rfl

/-- Every `κ`-invariant measure is `κ`-excessive. -/
theorem Invariant.isExcessive {κ : Kernel S S} {μ : Measure S} (h : κ.Invariant μ) :
    κ.IsExcessive μ := h.le

/-- The zero measure is excessive for every transition kernel. -/
theorem isExcessive_zero (κ : Kernel S S) : κ.IsExcessive 0 := by
  simp [IsExcessive]

private lemma comp_add_measure (κ : Kernel S S) (μ ν : Measure S) :
    κ ∘ₘ (μ + ν) = κ ∘ₘ μ + κ ∘ₘ ν := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_add_measure, add_apply,
    Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable]

private lemma comp_smul_measure (κ : Kernel S S) (c : ℝ≥0∞) (μ : Measure S) :
    κ ∘ₘ (c • μ) = c • (κ ∘ₘ μ) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_smul_measure, smul_apply,
    Measure.bind_apply hs κ.aemeasurable, smul_eq_mul]

/-- Pointwise sum of two `κ`-excessive measures is `κ`-excessive. -/
theorem IsExcessive.add {κ : Kernel S S} {μ ν : Measure S}
    (hμ : κ.IsExcessive μ) (hν : κ.IsExcessive ν) : κ.IsExcessive (μ + ν) := by
  rw [isExcessive_iff, comp_add_measure]
  exact add_le_add hμ hν

/-- Nonnegative extended-real scaling preserves `κ`-excessive measures. -/
theorem IsExcessive.smul {κ : Kernel S S} {μ : Measure S}
    (hμ : κ.IsExcessive μ) (c : ℝ≥0∞) : κ.IsExcessive (c • μ) := by
  rw [isExcessive_iff, comp_smul_measure]
  exact Measure.le_iff'.mpr fun s ↦ by
    simpa only [smul_apply, smul_eq_mul] using mul_le_mul_right (hμ s) c

private lemma comp_mono_right {κ : Kernel S S} {μ ν : Measure S} (h : μ ≤ ν) :
    κ ∘ₘ μ ≤ κ ∘ₘ ν := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
  exact lintegral_mono' h le_rfl

/-- Composition of two kernels having a common excessive measure preserves excessiveness. -/
theorem IsExcessive.comp {κ η : Kernel S S} {μ : Measure S}
    (hκ : κ.IsExcessive μ) (hη : η.IsExcessive μ) : (κ ∘ₖ η).IsExcessive μ := by
  rw [isExcessive_iff, ← Measure.comp_assoc]
  exact (comp_mono_right hη).trans hκ

/-- Every `n`-fold power of a kernel preserves its excessive measures. -/
theorem IsExcessive.pow {κ : Kernel S S} {μ : Measure S} (hμ : κ.IsExcessive μ) (n : ℕ) :
    (κ ^ n).IsExcessive μ := by
  induction n with
  | zero =>
    rw [pow_zero, isExcessive_iff, Kernel.one_def]
    exact Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.bind_apply hs Kernel.id.aemeasurable]
      simp [Kernel.id_apply, hs]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one]
    exact ih.comp hμ

/-- Under a `κ`-excessive measure `μ`, every `n`-step pushforward `(κ ^ n) ∘ₘ μ` is bounded above
by `μ`. -/
theorem IsExcessive.pow_comp_le {κ : Kernel S S} {μ : Measure S} (hμ : κ.IsExcessive μ) (n : ℕ) :
    (κ ^ n) ∘ₘ μ ≤ μ :=
  hμ.pow n

/-- Under a `κ`-excessive measure `μ`, the sequence `n ↦ (κ ^ n) ∘ₘ μ` is antitone. -/
theorem IsExcessive.antitone_pow_comp {κ : Kernel S S} {μ : Measure S} (hμ : κ.IsExcessive μ) :
    Antitone (fun n : ℕ ↦ (κ ^ n) ∘ₘ μ) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    exact comp_mono_right hμ

/-- Every finite excessive measure of a Markov kernel is invariant. -/
theorem IsExcessive.invariant_of_isFiniteMeasure {κ : Kernel S S} [IsMarkovKernel κ]
    {μ : Measure S} [IsFiniteMeasure μ] (hμ : κ.IsExcessive μ) : κ.Invariant μ := by
  refine Measure.ext fun s hs ↦ le_antisymm (hμ s) ?_
  have huniv : (κ ∘ₘ μ) Set.univ = μ Set.univ := by simp
  have hsum : (κ ∘ₘ μ) s + (κ ∘ₘ μ) sᶜ = μ s + μ sᶜ := by
    rw [measure_add_measure_compl hs, measure_add_measure_compl hs, huniv]
  by_contra hlt
  have hlt' : (κ ∘ₘ μ) s < μ s := lt_of_le_of_ne (hμ s) (fun heq ↦ hlt heq.ge)
  have hfin_c : (κ ∘ₘ μ) sᶜ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ sᶜ) (hμ sᶜ)
  have hstrict : (κ ∘ₘ μ) s + (κ ∘ₘ μ) sᶜ < μ s + μ sᶜ :=
    ENNReal.add_lt_add_of_lt_of_le hfin_c hlt' (hμ sᶜ)
  exact hstrict.ne hsum

/-- Any excessive nonstationary measure of a Markov kernel has infinite total mass. -/
theorem IsExcessive.measure_univ_eq_top_of_not_invariant {κ : Kernel S S} [IsMarkovKernel κ]
    {μ : Measure S} (hμ : κ.IsExcessive μ) (hnot : ¬ κ.Invariant μ) : μ Set.univ = ∞ := by
  by_contra hfin
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  exact hnot hμ.invariant_of_isFiniteMeasure

/-- On a countable measurable space with measurable singletons, a measure `μ` is `κ`-excessive
if and only if `∑' x, μ {x} * κ x {y} ≤ μ {y}` for every state `y`. -/
theorem isExcessive_iff_singleton [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} {μ : Measure S} :
    κ.IsExcessive μ ↔ ∀ y, ∑' x, μ {x} * κ x {y} ≤ μ {y} := by
  constructor
  · intro h y
    have hy := h {y}
    rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_countable'] at hy
    simpa only [mul_comm] using hy
  · intro h
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hle : ∀ y, (κ ∘ₘ μ) {y} ≤ μ {y} := fun y ↦ by
      rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_countable']
      simpa only [mul_comm] using h y
    rw [← Measure.tsum_indicator_apply_singleton (κ ∘ₘ μ) s hs,
      ← Measure.tsum_indicator_apply_singleton μ s hs]
    exact tsum_le_tsum fun y ↦ by
      by_cases hy : y ∈ s
      · simp [hy, hle y]
      · simp [hy]

end ExcessiveDefs

/-! ### 2. Transience from excessive nonstationary measures -/

section Transience

variable {S : Type*} [MeasurableSpace S]

private lemma sum_pow_comp_add_pow_comp_le {κ : Kernel S S} {μ ν : Measure S}
    (hstep : κ ∘ₘ μ + ν ≤ μ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (κ ^ k) ∘ₘ ν) + (κ ^ N) ∘ₘ μ ≤ μ := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Kernel.one_def]
    exact Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.bind_apply hs Kernel.id.aemeasurable]
      simp [Kernel.id_apply, hs]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have htail : (κ ^ N) ∘ₘ ν + (κ ^ (N + 1)) ∘ₘ μ ≤ (κ ^ N) ∘ₘ μ := by
      rw [Kernel.pow_add, pow_one, ← Measure.comp_assoc, add_comm, ← comp_add_measure]
      exact comp_mono_right hstep
    exact (add_le_add_right htail _).trans ih

variable [MeasurableSingletonClass S]

/-- **Finite Green function from an excessive nonstationary measure.** Let `κ` be an irreducible
s-finite transition kernel on a state space with measurable singletons. If there exists a locally
finite (`∀ x, μ {x} ≠ ∞`) `κ`-excessive measure `μ` that is not `κ`-invariant, then the Green
function `∑' n, (κ ^ n) x {y}` is finite for every pair of states `x, y : S`. -/
theorem tsum_pow_apply_singleton_ne_top_of_isExcessive_not_invariant
    (κ : Kernel S S) [IsSFiniteKernel κ] [κ.IsIrreducible Measure.count]
    {μ : Measure S} (hμ_fin : ∀ x, μ {x} ≠ ∞)
    (hμ_exc : κ.IsExcessive μ) (hμ_not_inv : ¬ κ.Invariant μ) (x y : S) :
    ∑' n : ℕ, (κ ^ n) x {y} ≠ ∞ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hex : ∃ z : S, (κ ∘ₘ μ) {z} < μ {z} := by
    by_contra hall
    push Not at hall
    apply hμ_not_inv
    rw [Invariant, Measure.ext_iff_singleton]
    intro z
    exact le_antisymm (hμ_exc {z}) (hall z)
  obtain ⟨z, hz⟩ := hex
  set c : ℝ≥0∞ := μ {z} - (κ ∘ₘ μ) {z}
  have hc_pos : 0 < c := tsub_pos_of_lt hz
  have hc_ne_zero : c ≠ 0 := hc_pos.ne'
  set ν : Measure S := c • Measure.dirac z
  have hstep : κ ∘ₘ μ + ν ≤ μ := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [← Measure.tsum_indicator_apply_singleton (κ ∘ₘ μ + ν) s hs,
      ← Measure.tsum_indicator_apply_singleton μ s hs]
    refine tsum_le_tsum fun w ↦ ?_
    by_cases hw : w ∈ s
    · simp only [Set.indicator_of_mem hw, add_apply, ν, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton w)]
      by_cases hwz : z = w
      · subst hwz
        simp only [Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply, mul_one, c]
        rw [add_tsub_cancel_of_le hz.le]
      · simp [Set.mem_singleton_iff, hwz, hμ_exc {w}]
    · simp [hw]
  have hz_finite : ∀ w : S, ∑' n : ℕ, (κ ^ n) z {w} ≠ ∞ := by
    intro w
    have hmul_le : c * ∑' n : ℕ, (κ ^ n) z {w} ≤ μ {w} := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      refine iSup_le fun N ↦ ?_
      have hN := sum_pow_comp_add_pow_comp_le hstep N {w}
      have hsum_le : (∑ k ∈ Finset.range N, (κ ^ k) ∘ₘ ν) {w} ≤ μ {w} :=
        (le_self_add : _ ≤ (∑ k ∈ Finset.range N, (κ ^ k) ∘ₘ ν) {w} + ((κ ^ N) ∘ₘ μ) {w}).trans hN
      have hterm : ∀ k : ℕ, ((κ ^ k) ∘ₘ ν) {w} = c * (κ ^ k) z {w} := fun k ↦ by
        rw [comp_smul_measure, smul_apply, smul_eq_mul, Measure.dirac_bind (κ ^ k).measurable]
      simpa only [sum_apply, hterm, Finset.mul_sum] using hsum_le
    intro htop
    rw [htop, ENNReal.mul_top hc_ne_zero] at hmul_le
    exact hμ_fin w (top_unique hmul_le)
  have hreaches : κ.Reaches z x :=
    (isIrreducible_count_iff_forall_reaches.mp inferInstance) z x
  obtain ⟨a, ha⟩ := (reaches_def z x).mp hreaches
  have hbound : (κ ^ a) z {x} * ∑' n : ℕ, (κ ^ n) x {y} ≤ ∑' n : ℕ, (κ ^ n) z {y} := by
    rw [← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun n ↦ ?_).trans
      (tsum_comp_le_tsum_of_injective (f := fun n : ℕ ↦ a + n)
        (add_right_injective a) (fun n ↦ (κ ^ n) z {y}))
    exact pow_apply_singleton_mul_le_pow_add_apply κ a n z x
  intro htop
  rw [htop, ENNReal.mul_top ha.ne'] at hbound
  exact hz_finite y (top_unique hbound)

/-- **Transience from an excessive nonstationary measure.** An irreducible Markov chain on a state
space with measurable singletons that admits a locally finite (`∀ x, μ {x} ≠ ∞`) excessive
nonstationary measure is transient at every state. -/
theorem isTransient_of_isExcessive_not_invariant
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {μ : Measure S} (hμ_fin : ∀ x, μ {x} ≠ ∞)
    (hμ_exc : κ.IsExcessive μ) (hμ_not_inv : ¬ κ.Invariant μ) (x : S) :
    κ.IsTransient x := by
  rw [isTransient_iff, isRecurrent_iff_tsum_eq_top]
  exact tsum_pow_apply_singleton_ne_top_of_isExcessive_not_invariant κ hμ_fin hμ_exc hμ_not_inv x x

/-- **Invariance of excessive measures for recurrent irreducible chains.** Every locally finite
excessive measure of an irreducible recurrent Markov chain is invariant. -/
theorem IsExcessive.invariant_of_isRecurrent
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {x : S} (hx : κ.IsRecurrent x) {μ : Measure S}
    (hμ_fin : ∀ y, μ {y} ≠ ∞) (hμ_exc : κ.IsExcessive μ) :
    κ.Invariant μ := by
  by_contra hnot
  exact (isTransient_iff.mp
    (isTransient_of_isExcessive_not_invariant κ hμ_fin hμ_exc hnot x)) hx

/-- **Weight-function transience criterion.** If an irreducible Markov kernel `κ` admits a finite
nonnegative weight function `w : S → ℝ≥0∞` satisfying `∀ x, w x ≠ ∞`,
`∀ y, ∑' x, w x * κ x {y} ≤ w y`, and a strict inequality `∑' x, w x * κ x {z} < w z` at some
state `z`, then every state is transient. -/
theorem isTransient_of_excessive_weights_not_invariant
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {w : S → ℝ≥0∞} (hw_fin : ∀ x, w x ≠ ∞)
    (hw_exc : ∀ y, ∑' x, w x * κ x {y} ≤ w y)
    (hw_strict : ∃ z, ∑' x, w x * κ x {z} < w z) (x : S) :
    κ.IsTransient x := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  let μ : Measure S := Measure.sum fun s : S ↦ w s • Measure.dirac s
  have hμ_sing : ∀ s : S, μ {s} = w s := fun s ↦ by
    classical
    rw [Measure.sum_apply _ (measurableSet_singleton s)]
    rw [tsum_eq_single s]
    · simp
    · intro b hb
      simp [Measure.dirac_apply' _ (measurableSet_singleton s), hb]
  have hμ_fin : ∀ s, μ {s} ≠ ∞ := fun s ↦ by rw [hμ_sing]; exact hw_fin s
  have hμ_exc : κ.IsExcessive μ := by
    rw [isExcessive_iff_singleton]
    intro y
    simpa only [hμ_sing] using hw_exc y
  have hμ_not_inv : ¬ κ.Invariant μ := by
    rw [invariant_iff_singleton]
    intro hinv
    obtain ⟨z, hz⟩ := hw_strict
    have hzeq := hinv z
    simp only [hμ_sing] at hzeq
    exact hz.ne hzeq
  exact isTransient_of_isExcessive_not_invariant κ hμ_fin hμ_exc hμ_not_inv x

end Transience

/-! ### 3. Nontrivial positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsExcessive` on `Fin 2`. -/
example : ∃ (S : Type) (_ : Nontrivial S) (_ : MeasurableSpace S) (κ : Kernel S S)
    (_ : IsMarkovKernel κ) (μ ν : Measure S),
    μ ≠ 0 ∧ κ.IsExcessive μ ∧ ¬ κ.IsExcessive ν := by
  let κ : Kernel (Fin 2) (Fin 2) := Kernel.deterministic (fun x : Fin 2 ↦ 1 - x)
    Measurable.of_discrete
  let μ : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1
  let ν : Measure (Fin 2) := Measure.dirac 0
  refine ⟨Fin 2, inferInstance, inferInstance, κ, inferInstance, μ, ν, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun m : Measure (Fin 2) ↦ m {0}) h0
    simp [μ] at this
  · rw [isExcessive_iff_singleton]
    intro y
    fin_cases y <;>
      simp [κ, μ, tsum_fintype, Fin.sum_univ_two, Kernel.deterministic_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
  · rw [isExcessive_iff_singleton]
    push Not
    refine ⟨1, ?_⟩
    simp [κ, ν, tsum_fintype, Fin.sum_univ_two, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- **Positive `[Nontrivial]` witness on `ℤ`**: the biased nearest-neighbor integer walk
`integerWalk p` with `p = 2 / 3` admits the explicit locally finite excessive nonstationary
measure `μ {k} = 1` for `k ≥ 0` and `μ {k} = (1 / 2) ^ |k|` for `k < 0`, and is therefore
transient at every integer. -/
theorem exists_excessive_not_invariant_integerWalk :
    ∃ (p : unitInterval) (μ : Measure ℤ),
      (∀ k : ℤ, μ {k} ≠ ∞) ∧
      (integerWalk p).IsExcessive μ ∧
      ¬ (integerWalk p).Invariant μ ∧
      ∀ k : ℤ, (integerWalk p).IsTransient k := by
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hp_pos : 0 < (p : ℝ) := by norm_num [p]
  have hp_lt : (p : ℝ) < 1 := by norm_num [p]
  have : Kernel.IsIrreducible Measure.count (integerWalk p) :=
    (integerWalk_isIrreducible_iff p).2 ⟨hp_pos, hp_lt⟩
  let w : ℤ → ℝ≥0∞ := fun k ↦ if 0 ≤ k then 1 else (2⁻¹ : ℝ≥0∞) ^ k.natAbs
  let μ : Measure ℤ := Measure.sum fun k : ℤ ↦ w k • Measure.dirac k
  have hμ_sing : ∀ k : ℤ, μ {k} = w k := fun k ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
    · simp
    · intro b hb
      simp [Measure.dirac_apply' _ (measurableSet_singleton k), hb]
  have hsum_step : ∀ y : ℤ,
      ∑' x : ℤ, w x * integerWalk p x {y} =
        w (y - 1) * ENNReal.ofReal (2 / 3) + w (y + 1) * ENNReal.ofReal (1 / 3) := by
    intro y
    have hzero : ∀ x : ℤ, x ≠ y - 1 → x ≠ y + 1 → integerWalk p x {y} = 0 := fun x h1 h2 ↦ by
      rw [integerWalk_apply, bernoulliMeasure_def]
      simp [Measure.dirac_apply' _ (measurableSet_singleton y), show x + 1 ≠ y by omega,
        show x - 1 ≠ y by omega]
    have hfin : (∑' x : ℤ, w x * integerWalk p x {y}) =
        ∑ x ∈ ({y - 1, y + 1} : Finset ℤ), w x * integerWalk p x {y} := by
      refine tsum_eq_sum fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hzero x hx.1 hx.2, mul_zero]
    rw [hfin, Finset.sum_pair (by omega : y - 1 ≠ y + 1)]
    have h1 : integerWalk p (y - 1) {y} = ENNReal.ofReal (2 / 3) := by
      have hy : (y - 1) + 1 = y := by omega
      simpa [hy, p] using integerWalk_apply_add_one p (y - 1)
    have h2 : integerWalk p (y + 1) {y} = ENNReal.ofReal (1 / 3) := by
      have hy : (y + 1) - 1 = y := by omega
      have hsub : (1 : ℝ) - (2 / 3 : ℝ) = 1 / 3 := by norm_num
      simpa [hy, p, hsub] using integerWalk_apply_sub_one p (y + 1)
    rw [h1, h2]
  have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  have hw_exc : ∀ y : ℤ, ∑' x : ℤ, w x * integerWalk p x {y} ≤ w y := by
    intro y
    rw [hsum_step y]
    by_cases hy1 : 1 ≤ y
    · have h0 : 0 ≤ y := by omega
      have hm : 0 ≤ y - 1 := by omega
      have hp1 : 0 ≤ y + 1 := by omega
      simp only [w, h0, hm, hp1, ↓reduceIte, one_mul]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · by_cases hy0 : y = 0
      · subst hy0
        have hneg : ¬ (0 : ℤ) ≤ -1 := by omega
        simp only [w, le_refl, ↓reduceIte, zero_sub, hneg, Int.natAbs_neg, Int.natAbs_one,
          pow_one, zero_add, zero_le_one, one_mul, hhalf_eq]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        have : (1 / 2 : ℝ) * (2 / 3) + 1 / 3 = 2 / 3 := by norm_num
        rw [this]
        exact ENNReal.ofReal_le_one.mpr (by norm_num)
      · have hylt : y ≤ -1 := by omega
        set m : ℕ := (-y - 1).toNat
        have hym : y = -((m : ℤ) + 1) := by omega
        have hny : ¬ (0 : ℤ) ≤ y := by omega
        have hnym : ¬ (0 : ℤ) ≤ y - 1 := by omega
        have hnat_y : y.natAbs = m + 1 := by omega
        have hnat_ym : (y - 1).natAbs = m + 2 := by omega
        have hw_yp : w (y + 1) = (2⁻¹ : ℝ≥0∞) ^ m := by
          by_cases hm0 : m = 0
          · have : y + 1 = 0 := by omega
            simp [w, this, hm0]
          · have hny1 : ¬ (0 : ℤ) ≤ y + 1 := by omega
            have hnat_yp : (y + 1).natAbs = m := by omega
            simp [w, hny1, hnat_yp]
        have hw_y : w y = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by simp [w, hny, hnat_y]
        have hw_ym : w (y - 1) = (2⁻¹ : ℝ≥0∞) ^ (m + 2) := by
          simp only [w, hnym, ↓reduceIte, hnat_ym]
        rw [hw_y, hw_ym, hw_yp]
        have hpow2 : (2⁻¹ : ℝ≥0∞) ^ (m + 2) = (2⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ 2 := by
          rw [_root_.pow_add]
        have hpow1 : (2⁻¹ : ℝ≥0∞) ^ (m + 1) = (2⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) := by
          rw [_root_.pow_succ]
        rw [hpow2, hpow1, mul_assoc, ← mul_add]
        refine mul_le_mul_right ?_ _
        rw [hhalf_eq, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        have : (1 / 2 : ℝ) ^ 2 * (2 / 3) + 1 / 3 = 1 / 2 := by norm_num
        rw [this]
  have hw_strict : ∑' x : ℤ, w x * integerWalk p x {0} < w 0 := by
    rw [hsum_step 0]
    have hneg : ¬ (0 : ℤ) ≤ -1 := by omega
    simp only [w, le_refl, ↓reduceIte, zero_sub, hneg, Int.natAbs_neg, Int.natAbs_one,
      pow_one, zero_add, zero_le_one, one_mul, hhalf_eq]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    have : (1 / 2 : ℝ) * (2 / 3) + 1 / 3 = 2 / 3 := by norm_num
    rw [this, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hμ_fin : ∀ k : ℤ, μ {k} ≠ ∞ := fun k ↦ by
    rw [hμ_sing]
    dsimp [w]
    split_ifs
    · exact ENNReal.one_ne_top
    · exact ENNReal.pow_ne_top (by simp)
  have hμ_exc : (integerWalk p).IsExcessive μ := by
    rw [isExcessive_iff_singleton]
    intro y
    simpa only [hμ_sing] using hw_exc y
  have hμ_not_inv : ¬ (integerWalk p).Invariant μ := by
    rw [invariant_iff_singleton]
    intro hinv
    have h0 := hinv 0
    simp only [hμ_sing] at h0
    exact hw_strict.ne h0
  exact ⟨p, μ, hμ_fin, hμ_exc, hμ_not_inv,
    isTransient_of_isExcessive_not_invariant (integerWalk p) hμ_fin hμ_exc hμ_not_inv⟩

/-- **Sharpness witness (irreducibility cannot be omitted)**: on `ℕ`, the reducible Markov chain
absorbing at `0` and shifting `n + 1 ↦ n + 2` admits `Measure.count` as a locally finite excessive
nonstationary measure, yet state `0` is recurrent. -/
theorem exists_excessive_not_invariant_reducible_recurrent :
    ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (μ : Measure ℕ),
      (∀ n : ℕ, μ {n} ≠ ∞) ∧
      κ.IsExcessive μ ∧
      ¬ κ.Invariant μ ∧
      κ.IsRecurrent 0 := by
  let f : ℕ → ℕ := fun n ↦ if n = 0 then 0 else n + 1
  let κ : Kernel ℕ ℕ := Kernel.deterministic f Measurable.of_discrete
  let μ : Measure ℕ := Measure.count
  have hκ_sing : ∀ n y : ℕ, κ n {y} = if f n = y then 1 else 0 := fun n y ↦ by
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases h : f n = y <;> simp [h]
  refine ⟨κ, inferInstance, μ, fun n ↦ by simp [μ], ?_, ?_, ?_⟩
  · rw [isExcessive_iff_singleton]
    intro y
    have hcnt : ∀ n : ℕ, μ {n} = 1 := fun n ↦ by simp [μ]
    simp_rw [hcnt, one_mul, hκ_sing]
    rcases y with _ | _ | y
    · rw [tsum_eq_single 0]
      · simp [f]
      · intro n hn
        simp [f, hn]
    · have hzero : ∀ n : ℕ, (if f n = 1 then (1 : ℝ≥0∞) else 0) = 0 := fun n ↦ by
        rcases n with _ | n <;> simp [f]
      simp [hzero]
    · rw [tsum_eq_single (y + 1)]
      · simp [f]
      · intro n hn
        have hfn : f n ≠ y + 2 := by
          rcases n with _ | n
          · simp [f]
          · simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            intro h
            exact hn (by omega)
        simp [hfn]
  · rw [invariant_iff_singleton]
    intro hinv
    have h1 := hinv 1
    have hzero : ∀ n : ℕ, μ {n} * κ n {1} = 0 := fun n ↦ by
      rw [hκ_sing]
      rcases n with _ | n <;> simp [f]
    simp_rw [hzero] at h1
    simp [μ] at h1
  · rw [isRecurrent_iff_tsum_eq_top]
    have hpow : ∀ n : ℕ, (κ ^ n) 0 = Measure.dirac 0 := fun n ↦ by
      induction n with
      | zero => simp [Kernel.one_def, Kernel.id_apply]
      | succ n ih =>
        rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
        have hκ0 : κ 0 = Measure.dirac 0 := by simp [κ, f, Kernel.deterministic_apply]
        rw [hκ0, Measure.dirac_bind (κ ^ n).measurable, ih]
    simp_rw [hpow, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end Witnesses

end ProbabilityTheory.Kernel
