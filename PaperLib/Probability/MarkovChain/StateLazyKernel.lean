module

public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import Mathlib.Basic.Real.Basic

import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence

/-!
# State-Dependent Lazy Transition Kernels: Potential Theory, Recurrence, and Stationarity

For a transition kernel $\kappa$ on $(S, \mathcal{S})$ and a measurable acceptance profile
$\alpha : S \to \mathbb{R}$, the state-dependent lazy (rescaled) transition kernel
$$\widetilde{\kappa}_\alpha(x, \cdot)
  = (1 - \alpha(x))_+\,\delta_x + \alpha(x)_+\,\kappa(x, \cdot)$$
generalizes `ProbabilityTheory.Kernel.lazyKernel` ($\alpha \equiv 1 - \beta$) by allowing
state-dependent holding weights $1 - \alpha(x)$.

When $0 < \alpha(x) \le 1$ on $S$, $\widetilde{\kappa}_\alpha$ preserves Markov/finite closure,
reachability, communication, and counting-measure irreducibility, while inducing aperiodicity when
$\alpha(x) < 1$ everywhere. The Green potential satisfies
$\alpha(y)_+\,G_{\widetilde{\kappa}_\alpha}(\mathbf{1}_{\{y\}})(z) =
G_\kappa(\mathbf{1}_{\{y\}})(z)$, giving pointwise invariance of recurrence and transience.
Under $0 < c \le \alpha(x) \le 1$, invariant measures transform via $\alpha(x)^{-1}$, preserving
positive and null recurrence and scaling Kac's mean return time by a global constant.

## Main declarations

- `ProbabilityTheory.Kernel.rescaledKernel`, `rescaledKernel_def`, `rescaledKernel_apply`:
  state-dependent lazy kernel, evaluation, `lazyKernel` bridge, integral, and operators.
- `ProbabilityTheory.Kernel.isMarkovKernel_rescaledKernel`, `isFiniteKernel_rescaledKernel`,
  `rescaledKernel_comp_measure`: closure and pushforward decomposition.
- `ProbabilityTheory.Kernel.ofReal_pow_mul_pow_le_rescaledKernel_pow`,
  `reaches_rescaledKernel_iff`, `communicates_rescaledKernel_iff`,
  `isIrreducible_count_rescaledKernel_iff`, `isAperiodic_rescaledKernel`: $n$-step bounds,
  reachability, irreducibility, and aperiodicity.
- `ProbabilityTheory.Kernel.greenPotential_rescaledKernel_mul`,
  `mul_greenPotential_rescaledKernel_eq`, `isRecurrent_rescaledKernel_iff`,
  `isTransient_rescaledKernel_iff`, `isRecurrent_stdLazyKernel_iff`,
  `isTransient_stdLazyKernel_iff`: Green potential scaling and recurrence/transience invariance.
- `ProbabilityTheory.Kernel.invariant_withDensity_inv_rescaledKernel`,
  `invariant_withDensity_rescaledKernel`, `meanReturnTime_rescaledKernel`,
  `isPositiveRecurrent_rescaledKernel_iff`, `isNullRecurrent_rescaledKernel_iff`,
  `isPositiveRecurrent_stdLazyKernel_iff`: stationarity, Kac scaling, and positive recurrence.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology ProbabilityTheory

public section

namespace ProbabilityTheory.Kernel

private lemma ofReal_one_sub_add_ofReal {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ENNReal.ofReal (1 - r) + ENNReal.ofReal r = 1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr₁) hr₀, sub_add_cancel, ENNReal.ofReal_one]

private lemma pow_one_add_apply_eq_lintegral {S : Type*} [MeasurableSpace S] (η : Kernel S S)
    (n : ℕ) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (η ^ (n + 1)) x B = ∫⁻ y, (η ^ n) y B ∂(η x) := by
  rw [Nat.add_comm n 1, pow_add_apply_eq_lintegral η 1 n x hB, pow_one]

section DefinitionsAndIntegrals

variable {S : Type*} [MeasurableSpace S]

/-- Pointwise measurability of the state-dependent lazy transition measure family. -/
theorem measurable_rescaledKernel_measure (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α) :
    Measurable fun x : S ↦
      ENNReal.ofReal (1 - α x) • Measure.dirac x + ENNReal.ofReal (α x) • κ x := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have h_eq : (fun x : S ↦
      (ENNReal.ofReal (1 - α x) • Measure.dirac x + ENNReal.ofReal (α x) • κ x) B) = fun x ↦
      ENNReal.ofReal (1 - α x) * B.indicator 1 x + ENNReal.ofReal (α x) * κ x B := by
    ext x; simp [Measure.dirac_apply' x hB]
  rw [h_eq]
  exact ((measurable_const.sub hα).ennreal_ofReal.mul (measurable_one.indicator hB)).add
    (hα.ennreal_ofReal.mul (κ.measurable_coe hB))

/-- State-dependent lazy (rescaled) transition kernel with acceptance profile `α : S → ℝ`:
at state `x`, `(κ.rescaledKernel α hα) x = (1 - α x)₊ • δ_x + (α x)₊ • κ x`. -/
@[expose] noncomputable def rescaledKernel (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α) :
    Kernel S S where
  toFun x := ENNReal.ofReal (1 - α x) • Measure.dirac x + ENNReal.ofReal (α x) • κ x
  measurable' := measurable_rescaledKernel_measure κ hα

/-- Definitional unfolding of `ProbabilityTheory.Kernel.rescaledKernel`. -/
theorem rescaledKernel_def (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α) :
    κ.rescaledKernel α hα =
      ⟨fun x ↦ ENNReal.ofReal (1 - α x) • Measure.dirac x + ENNReal.ofReal (α x) • κ x,
        measurable_rescaledKernel_measure κ hα⟩ := rfl

/-- Pointwise measure evaluation of `ProbabilityTheory.Kernel.rescaledKernel`. -/
@[simp, grind =]
theorem rescaledKernel_apply (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α) (x : S) :
    κ.rescaledKernel α hα x =
      ENNReal.ofReal (1 - α x) • Measure.dirac x + ENNReal.ofReal (α x) • κ x := rfl

/-- Set evaluation of `ProbabilityTheory.Kernel.rescaledKernel` on any `A : Set S`. -/
theorem rescaledKernel_apply_set (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α) (x : S)
    (A : Set S) :
    κ.rescaledKernel α hα x A =
      ENNReal.ofReal (1 - α x) * Measure.dirac x A + ENNReal.ofReal (α x) * κ x A := by
  simp [rescaledKernel_apply]

/-- Singleton evaluation of `ProbabilityTheory.Kernel.rescaledKernel` under measurable
singletons. -/
theorem rescaledKernel_apply_singleton [MeasurableSingletonClass S] (κ : Kernel S S)
    (α : S → ℝ) (hα : Measurable α) (x y : S) [Decidable (x = y)] :
    κ.rescaledKernel α hα x {y} =
      (if x = y then ENNReal.ofReal (1 - α x) else 0) + ENNReal.ofReal (α x) * κ x {y} := by
  rw [rescaledKernel_apply_set, Measure.dirac_apply]
  split_ifs with hxy <;> simp [hxy]

/-- Diagonal singleton evaluation of `ProbabilityTheory.Kernel.rescaledKernel`. -/
theorem rescaledKernel_apply_singleton_self (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α)
    (x : S) :
    κ.rescaledKernel α hα x {x} = ENNReal.ofReal (1 - α x) + ENNReal.ofReal (α x) * κ x {x} := by
  rw [rescaledKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]

/-- Off-diagonal singleton evaluation of `ProbabilityTheory.Kernel.rescaledKernel` for `x ≠ y`. -/
theorem rescaledKernel_apply_singleton_of_ne [MeasurableSingletonClass S] (κ : Kernel S S)
    (α : S → ℝ) (hα : Measurable α) {x y : S} (hxy : x ≠ y) :
    κ.rescaledKernel α hα x {y} = ENNReal.ofReal (α x) * κ x {y} := by
  classical rw [rescaledKernel_apply_singleton, ite_eq_right hxy, zero_add]

/-- At constant acceptance probability `1`, `rescaledKernel` agrees with `κ`. -/
@[simp]
theorem rescaledKernel_one (κ : Kernel S S) :
    κ.rescaledKernel (fun _ ↦ 1) measurable_const = κ := by
  ext x A; simp [rescaledKernel_apply]

/-- At constant acceptance probability `0`, `rescaledKernel` agrees with `Kernel.id`. -/
@[simp]
theorem rescaledKernel_zero (κ : Kernel S S) :
    κ.rescaledKernel (fun _ ↦ 0) measurable_const = Kernel.id := by
  ext x A; simp [rescaledKernel_apply, Kernel.id_apply]

/-- A constant acceptance profile `1 - β` recovers `ProbabilityTheory.Kernel.lazyKernel β`. -/
theorem rescaledKernel_const_eq_lazyKernel (κ : Kernel S S) (β : ℝ) :
    κ.rescaledKernel (fun _ ↦ 1 - β) measurable_const = κ.lazyKernel β := by
  ext x A; simp [rescaledKernel_apply, lazyKernel_apply]

/-- A constant acceptance profile `1 / 2` recovers `ProbabilityTheory.Kernel.stdLazyKernel`. -/
theorem rescaledKernel_half_eq_stdLazyKernel (κ : Kernel S S) :
    κ.rescaledKernel (fun _ ↦ 1 / 2) measurable_const = κ.stdLazyKernel := by
  rw [stdLazyKernel_def, ← rescaledKernel_const_eq_lazyKernel κ (1 / 2)]; norm_num

/-- Lebesgue integral of a measurable nonnegative function against `rescaledKernel`. -/
theorem lintegral_rescaledKernel (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α) (x : S)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(κ.rescaledKernel α hα x) =
      ENNReal.ofReal (1 - α x) * f x + ENNReal.ofReal (α x) * ∫⁻ y, f y ∂(κ x) := by
  rw [rescaledKernel_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' x hf, smul_eq_mul, smul_eq_mul]

/-- Extended transition operator `transitionOp` evaluated on `rescaledKernel`. -/
theorem transitionOp_rescaledKernel (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α)
    {u : S → ℝ≥0∞} (hu : Measurable u) (x : S) :
    (κ.rescaledKernel α hα).transitionOp u x =
      ENNReal.ofReal (1 - α x) * u x + ENNReal.ofReal (α x) * κ.transitionOp u x :=
  lintegral_rescaledKernel κ α hα x hu

/-- For `0 ≤ α x ≤ 1` and measurable `f : S → ℝ` integrable under `κ x`,
`markovStepOp (κ.rescaledKernel α hα) f x = (1 - α x) * f x + α x * markovStepOp κ f x`. -/
theorem markovStepOp_rescaledKernel (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    (hα₀ : ∀ x, 0 ≤ α x) (hα₁ : ∀ x, α x ≤ 1) {f : S → ℝ} (hf : Measurable f) {x : S}
    (hint : Integrable f (κ x)) :
    markovStepOp (κ.rescaledKernel α hα) f x = (1 - α x) * f x + α x * markovStepOp κ f x := by
  have h1 : Integrable f (ENNReal.ofReal (1 - α x) • Measure.dirac x) :=
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (α x) • κ x) := hint.smul_measure ENNReal.ofReal_ne_top
  rw [markovStepOp_apply, rescaledKernel_apply, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac' f x hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hα₁ x)), ENNReal.toReal_ofReal (hα₀ x),
    smul_eq_mul, smul_eq_mul, ← markovStepOp_apply]

/-- Markov closure of `rescaledKernel` when `0 ≤ α x ≤ 1` for all `x : S`. -/
theorem isMarkovKernel_rescaledKernel (κ : Kernel S S) [IsMarkovKernel κ] {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ x, 0 ≤ α x) (hα₁ : ∀ x, α x ≤ 1) :
    IsMarkovKernel (κ.rescaledKernel α hα) := ⟨fun x ↦ ⟨by
  rw [rescaledKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_univ x), measure_univ,
    mul_one, mul_one, ofReal_one_sub_add_ofReal (hα₀ x) (hα₁ x)]⟩⟩

/-- Finite-kernel closure of `rescaledKernel` when `0 ≤ α x ≤ 1` for all `x : S`. -/
theorem isFiniteKernel_rescaledKernel (κ : Kernel S S) [IsFiniteKernel κ] {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ x, 0 ≤ α x) (hα₁ : ∀ x, α x ≤ 1) :
    IsFiniteKernel (κ.rescaledKernel α hα) := by
  refine ⟨⟨1 + κ.bound, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, κ.bound_lt_top⟩, fun x ↦ ?_⟩⟩
  rw [rescaledKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
  have h1 : ENNReal.ofReal (1 - α x) ≤ 1 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (sub_le_self 1 (hα₀ x))
  have h2 : ENNReal.ofReal (α x) ≤ 1 := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hα₁ x)
  calc ENNReal.ofReal (1 - α x) + ENNReal.ofReal (α x) * κ x Set.univ
      ≤ 1 + 1 * κ.bound := by gcongr; exact κ.measure_le_bound x Set.univ
    _ = 1 + κ.bound := by rw [one_mul]

/-- Pushforward decomposition of an arbitrary measure `μ` through `κ.rescaledKernel α hα`. -/
theorem rescaledKernel_comp_measure (κ : Kernel S S) (α : S → ℝ) (hα : Measurable α)
    (μ : Measure S) :
    κ.rescaledKernel α hα ∘ₘ μ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (1 - α x)) +
        κ ∘ₘ (μ.withDensity fun x ↦ ENNReal.ofReal (α x)) := by
  ext B hB
  rw [Measure.bind_apply hB (κ.rescaledKernel α hα).aemeasurable, add_apply]
  have hpt : (fun x : S ↦ κ.rescaledKernel α hα x B) = fun x : S ↦
      ENNReal.ofReal (1 - α x) * B.indicator 1 x + ENNReal.ofReal (α x) * κ x B := by
    ext x; rw [rescaledKernel_apply_set, Measure.dirac_apply' x hB]
  rw [hpt, lintegral_add_left (f := fun x : S ↦ ENNReal.ofReal (1 - α x) * B.indicator 1 x)
    ((measurable_const.sub hα).ennreal_ofReal.mul (measurable_one.indicator hB))]
  congr 1
  · rw [withDensity_apply _ hB, ← lintegral_indicator hB]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
  · rw [Measure.bind_apply hB κ.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul μ hα.ennreal_ofReal (κ.measurable_coe hB)]
    rfl

end DefinitionsAndIntegrals

section PowersAperiodicityAndReachability

variable {S : Type*} [MeasurableSpace S]

/-- One-step lower bound `ENNReal.ofReal (α x) * κ x A ≤ κ.rescaledKernel α hα x A`. -/
theorem ofReal_mul_le_rescaledKernel_apply (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    (x : S) (A : Set S) :
    ENNReal.ofReal (α x) * κ x A ≤ κ.rescaledKernel α hα x A := by
  rw [rescaledKernel_apply_set]; exact le_add_self

/-- Uniform `n`-step lower bound: if `∀ x, c ≤ α x`, then
`(ENNReal.ofReal c) ^ n * (κ ^ n) x A ≤ ((κ.rescaledKernel α hα) ^ n) x A`. -/
theorem ofReal_pow_mul_pow_le_rescaledKernel_pow (κ : Kernel S S) {α : S → ℝ}
    (hα : Measurable α) {c : ℝ} (hc : ∀ x, c ≤ α x) (n : ℕ) (x : S) (A : Set S) :
    ENNReal.ofReal c ^ n * (κ ^ n) x A ≤ ((κ.rescaledKernel α hα) ^ n) x A := by
  have hmeas : ∀ (m : ℕ) (z : S),
      ENNReal.ofReal c ^ m • (κ ^ m) z ≤ ((κ.rescaledKernel α hα) ^ m) z := fun m ↦ by
    induction m with
    | zero => intro z; simp [one_def]
    | succ m ih =>
      intro z; refine Measure.le_iff.mpr fun B hB ↦ ?_
      rw [smul_apply, smul_eq_mul, pow_one_add_apply_eq_lintegral κ m z hB,
        pow_one_add_apply_eq_lintegral (κ.rescaledKernel α hα) m z hB,
        _root_.pow_succ', mul_assoc, ← lintegral_const_mul _ ((κ ^ m).measurable_coe hB),
        lintegral_rescaledKernel κ α hα z (((κ.rescaledKernel α hα) ^ m).measurable_coe hB)]
      refine le_add_of_le_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (hc z))
        (lintegral_mono fun y ↦ ?_))
      simpa only [smul_apply, smul_eq_mul] using Measure.le_iff.mp (ih y) B hB
  simpa only [smul_apply, smul_eq_mul] using Measure.le_iff'.mp (hmeas n x) A

/-- If `((κ.rescaledKernel α hα) ^ n) x A > 0` for a measurable set `A`, then `(κ ^ k) x A > 0`
for some `k ≤ n`. -/
theorem pow_apply_pos_of_rescaledKernel_pow_pos (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    {n : ℕ} {x : S} {A : Set S} (hA : MeasurableSet A)
    (hpos : 0 < ((κ.rescaledKernel α hα) ^ n) x A) : ∃ k ≤ n, 0 < (κ ^ k) x A := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simpa [one_def] using hpos⟩
  | succ n ih =>
    rw [pow_one_add_apply_eq_lintegral (κ.rescaledKernel α hα) n x hA,
      lintegral_rescaledKernel κ α hα x (((κ.rescaledKernel α hα) ^ n).measurable_coe hA)] at hpos
    by_cases hzero : ENNReal.ofReal (1 - α x) * ((κ.rescaledKernel α hα) ^ n) x A = 0
    · rw [hzero, zero_add] at hpos
      have hint : 0 < ∫⁻ z, ((κ.rescaledKernel α hα) ^ n) z A ∂(κ x) :=
        pos_of_mul_pos_right hpos bot_le
      have hsupp : κ x {z | ((κ.rescaledKernel α hα) ^ n) z A ≠ 0} ≠ 0 := fun hz ↦ hint.ne'
        ((lintegral_eq_zero_iff (((κ.rescaledKernel α hα) ^ n).measurable_coe hA)).mpr
          (ae_iff.mpr hz))
      have hcov : {z | ((κ.rescaledKernel α hα) ^ n) z A ≠ 0} ⊆
          ⋃ k ∈ (Finset.range (n + 1) : Set ℕ), {z | (κ ^ k) z A ≠ 0} := fun z hz ↦ by
        obtain ⟨k, hk, hκ⟩ := ih (pos_iff_ne_zero.mpr hz)
        exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
          hκ.ne'
      have hunion : κ x (⋃ k ∈ (Finset.range (n + 1) : Set ℕ), {z | (κ ^ k) z A ≠ 0}) ≠ 0 :=
        fun hz ↦ hsupp (measure_mono_null hcov hz)
      simp only [Ne, measure_biUnion_null_iff (Finset.countable_toSet _)] at hunion
      push Not at hunion
      obtain ⟨k, hk_mem, hk_pos⟩ := hunion
      refine ⟨k + 1, Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)), ?_⟩
      rw [pow_one_add_apply_eq_lintegral κ k x hA]
      exact pos_iff_ne_zero.mpr fun hz ↦ hk_pos
        (ae_iff.mp ((lintegral_eq_zero_iff ((κ ^ k).measurable_coe hA)).mp hz))
    · obtain ⟨k, hk, hκ⟩ := ih (pos_of_mul_pos_right (pos_iff_ne_zero.mpr hzero) bot_le)
      exact ⟨k, hk.trans (Nat.le_succ n), hκ⟩

/-- If `∀ z, 0 < α z` and `(κ ^ n) x A > 0` for measurable `A`, then
`((κ.rescaledKernel α hα) ^ n) x A > 0`. -/
theorem pow_apply_rescaledKernel_pos_of_pow_pos (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    (hα₀ : ∀ z, 0 < α z) {n : ℕ} {x : S} {A : Set S} (hA : MeasurableSet A)
    (hpos : 0 < (κ ^ n) x A) : 0 < ((κ.rescaledKernel α hα) ^ n) x A := by
  induction n generalizing x with
  | zero => simpa [one_def] using hpos
  | succ n ih =>
    rw [pow_one_add_apply_eq_lintegral κ n x hA] at hpos
    have hsupp : κ x {z | (κ ^ n) z A ≠ 0} ≠ 0 := fun hz ↦ hpos.ne'
      ((lintegral_eq_zero_iff ((κ ^ n).measurable_coe hA)).mpr (ae_iff.mpr hz))
    have hsupp' : κ x {z | ((κ.rescaledKernel α hα) ^ n) z A ≠ 0} ≠ 0 := fun hz ↦ hsupp
      (measure_mono_null (fun z hz' ↦ (ih (pos_iff_ne_zero.mpr hz')).ne') hz)
    have hint : 0 < ∫⁻ z, ((κ.rescaledKernel α hα) ^ n) z A ∂(κ x) :=
      pos_iff_ne_zero.mpr fun hz ↦ hsupp' (ae_iff.mp
        ((lintegral_eq_zero_iff (((κ.rescaledKernel α hα) ^ n).measurable_coe hA)).mp hz))
    rw [pow_one_add_apply_eq_lintegral (κ.rescaledKernel α hα) n x hA,
      lintegral_rescaledKernel κ α hα x (((κ.rescaledKernel α hα) ^ n).measurable_coe hA)]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hα₀ x)).ne' hint.ne')
      le_add_self

/-- When `∀ z, 0 < α z`, `x` reaches `y` under `κ.rescaledKernel α hα` iff under `κ`. -/
theorem reaches_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S) {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ z, 0 < α z) (x y : S) :
    (κ.rescaledKernel α hα).Reaches x y ↔ κ.Reaches x y := by
  rw [reaches_def, reaches_def]
  refine ⟨fun ⟨_, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦
    ⟨n, pow_apply_rescaledKernel_pos_of_pow_pos κ hα hα₀ (measurableSet_singleton y) hn⟩⟩
  obtain ⟨k, _, hk⟩ := pow_apply_pos_of_rescaledKernel_pow_pos κ hα (measurableSet_singleton y) hn
  exact ⟨k, hk⟩

/-- When `∀ z, 0 < α z`, `x` and `y` communicate under `κ.rescaledKernel α hα` iff under `κ`. -/
theorem communicates_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S) {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ z, 0 < α z) (x y : S) :
    (κ.rescaledKernel α hα).Communicates x y ↔ κ.Communicates x y := by
  rw [communicates_def, communicates_def, reaches_rescaledKernel_iff κ hα hα₀,
    reaches_rescaledKernel_iff κ hα hα₀]

/-- When `∀ z, 0 < α z`, counting-measure irreducibility of `κ.rescaledKernel α hα` is
equivalent to counting-measure irreducibility of `κ`. -/
theorem isIrreducible_count_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    {α : S → ℝ} (hα : Measurable α) (hα₀ : ∀ z, 0 < α z) :
    IsIrreducible Measure.count (κ.rescaledKernel α hα) ↔ IsIrreducible Measure.count κ := by
  simp_rw [isIrreducible_count_iff_forall_reaches, reaches_rescaledKernel_iff κ hα hα₀]

/-- Counting-measure irreducibility is preserved by `rescaledKernel` when `∀ z, 0 < α z`. -/
theorem isIrreducible_count_rescaledKernel [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsIrreducible Measure.count κ] {α : S → ℝ} (hα : Measurable α) (hα₀ : ∀ z, 0 < α z) :
    IsIrreducible Measure.count (κ.rescaledKernel α hα) :=
  (isIrreducible_count_rescaledKernel_iff κ hα hα₀).mpr inferInstance

/-- The one-step holding mass `(κ.rescaledKernel α hα) x {x}` is at least `(1 - α x)₊`. -/
theorem ofReal_one_sub_le_rescaledKernel_apply_singleton_self (κ : Kernel S S) (α : S → ℝ)
    (hα : Measurable α) (x : S) :
    ENNReal.ofReal (1 - α x) ≤ κ.rescaledKernel α hα x {x} := by
  rw [rescaledKernel_apply_singleton_self]; exact le_self_add

/-- If `α x < 1`, then `(κ.rescaledKernel α hα) x {x} > 0`. -/
theorem rescaledKernel_apply_singleton_self_pos (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    {x : S} (hα₁ : α x < 1) : 0 < κ.rescaledKernel α hα x {x} :=
  (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).trans_le
    (ofReal_one_sub_le_rescaledKernel_apply_singleton_self κ α hα x)

/-- If `α x < 1`, state `x` has period `1` under `κ.rescaledKernel α hα`. -/
theorem period_rescaledKernel_eq_one (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    {x : S} (hα₁ : α x < 1) : (κ.rescaledKernel α hα).period x = 1 :=
  period_eq_one_of_pos_apply (rescaledKernel_apply_singleton_self_pos κ hα hα₁)

/-- If `∀ x, α x < 1`, then `κ.rescaledKernel α hα` is aperiodic. -/
theorem isAperiodic_rescaledKernel (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    (hα₁ : ∀ x, α x < 1) : (κ.rescaledKernel α hα).IsAperiodic :=
  isAperiodic_iff.mpr fun x ↦ period_rescaledKernel_eq_one κ hα (hα₁ x)

end PowersAperiodicityAndReachability

section GreenPotentialAndRecurrence

variable {S : Type*} [MeasurableSpace S]

/-- Constant scalar homogeneity of `ProbabilityTheory.Kernel.greenPotential`. -/
theorem greenPotential_const_mul (κ : Kernel S S) (c : ℝ≥0∞) {f : S → ℝ≥0∞}
    (hf : Measurable f) (z : S) :
    κ.greenPotential (fun x ↦ c * f x) z = c * κ.greenPotential f z := by
  simp_rw [greenPotential_apply, lintegral_const_mul _ hf, ENNReal.tsum_mul_left]

/-- Pointwise evaluation of `κ.greenPotential (Set.indicator {y} 1) z` as the visit-sum
`∑' n, (κ ^ n) z {y}` under measurable singletons. -/
theorem greenPotential_indicator_singleton [MeasurableSingletonClass S] (κ : Kernel S S)
    (y z : S) :
    κ.greenPotential (Set.indicator {y} 1) z = ∑' n : ℕ, (κ ^ n) z {y} := by
  simp_rw [greenPotential_apply, lintegral_indicator_one (measurableSet_singleton y)]

/-- **Green potential transformation law**: for `0 < α x ≤ 1` everywhere and measurable `f`,
`(κ.rescaledKernel α hα).greenPotential (fun x ↦ ENNReal.ofReal (α x) * f x) z` equals
`κ.greenPotential f z`. -/
theorem greenPotential_rescaledKernel_mul (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    (hα₀ : ∀ x, 0 < α x) (hα₁ : ∀ x, α x ≤ 1) {f : S → ℝ≥0∞} (hf : Measurable f) (z : S) :
    (κ.rescaledKernel α hα).greenPotential (fun x ↦ ENNReal.ofReal (α x) * f x) z =
      κ.greenPotential f z := by
  let κ' := κ.rescaledKernel α hα
  let g : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (α x) * f x
  have hg : Measurable g := hα.ennreal_ofReal.mul hf
  have hle₁ : κ'.greenPotential g z ≤ κ.greenPotential f z := by
    refine κ'.greenPotential_le_of_add_transitionOp_le hg (fun x ↦ ?_) z
    rw [transitionOp_rescaledKernel κ α hα (κ.measurable_greenPotential hf) x]
    calc g x + (ENNReal.ofReal (1 - α x) * κ.greenPotential f x +
            ENNReal.ofReal (α x) * κ.transitionOp (κ.greenPotential f) x)
        = ENNReal.ofReal (1 - α x) * κ.greenPotential f x +
            ENNReal.ofReal (α x) * (f x + κ.transitionOp (κ.greenPotential f) x) := by
          dsimp [g]; ring
      _ = (ENNReal.ofReal (1 - α x) + ENNReal.ofReal (α x)) * κ.greenPotential f x := by
          rw [← κ.greenPotential_eq_add_transitionOp hf x]; ring
      _ ≤ κ.greenPotential f x := by
          rw [ofReal_one_sub_add_ofReal (hα₀ x).le (hα₁ x), one_mul]
  have hle₂ : κ.greenPotential f z ≤ κ'.greenPotential g z := by
    refine κ.greenPotential_le_of_add_transitionOp_le hf (fun x ↦ ?_) z
    rcases eq_top_or_lt_top (κ'.greenPotential g x) with htop | hfin
    · rw [htop]; exact le_top
    · have hpois := κ'.greenPotential_eq_add_transitionOp hg x
      rw [transitionOp_rescaledKernel κ α hα (κ'.measurable_greenPotential hg) x] at hpois
      have hlhs : ENNReal.ofReal (1 - α x) * κ'.greenPotential g x +
            ENNReal.ofReal (α x) * κ'.greenPotential g x =
          ENNReal.ofReal (1 - α x) * κ'.greenPotential g x +
            ENNReal.ofReal (α x) * (f x + κ.transitionOp (κ'.greenPotential g) x) := by
        calc _ = (ENNReal.ofReal (1 - α x) + ENNReal.ofReal (α x)) * κ'.greenPotential g x := by
                ring
          _ = κ'.greenPotential g x := by
                rw [ofReal_one_sub_add_ofReal (hα₀ x).le (hα₁ x), one_mul]
          _ = _ := by
                conv_lhs => rw [hpois]
                dsimp [g]; ring
      have hmul := (ENNReal.add_right_inj
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)).mp hlhs
      exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (hα₀ x)).ne'
        ENNReal.ofReal_ne_top).mp hmul).ge
  exact le_antisymm hle₁ hle₂

/-- **Green potential singleton scaling**: under measurable singletons and `0 < α x ≤ 1`,
`ENNReal.ofReal (α y) * (κ.rescaledKernel α hα).greenPotential (Set.indicator {y} 1) z =
κ.greenPotential (Set.indicator {y} 1) z`. -/
theorem mul_greenPotential_rescaledKernel_eq [MeasurableSingletonClass S] (κ : Kernel S S)
    {α : S → ℝ} (hα : Measurable α) (hα₀ : ∀ x, 0 < α x) (hα₁ : ∀ x, α x ≤ 1) (y z : S) :
    ENNReal.ofReal (α y) *
        (κ.rescaledKernel α hα).greenPotential (Set.indicator {y} 1) z =
      κ.greenPotential (Set.indicator {y} 1) z := by
  have hfn : (fun x : S ↦ ENNReal.ofReal (α y) * Set.indicator {y} (1 : S → ℝ≥0∞) x) =
      fun x : S ↦ ENNReal.ofReal (α x) * Set.indicator {y} (1 : S → ℝ≥0∞) x := by
    ext x; by_cases hx : x = y <;> simp [hx]
  rw [← greenPotential_const_mul _ _ (measurable_one.indicator (measurableSet_singleton y)) z,
    hfn, greenPotential_rescaledKernel_mul κ hα hα₀ hα₁
      (measurable_one.indicator (measurableSet_singleton y)) z]

/-- **Occupation series scaling**: under measurable singletons and `0 < α x ≤ 1`,
`ENNReal.ofReal (α y) * ∑' n, ((κ.rescaledKernel α hα) ^ n) z {y} = ∑' n, (κ ^ n) z {y}`. -/
theorem mul_tsum_pow_rescaledKernel_apply_singleton_eq [MeasurableSingletonClass S]
    (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α) (hα₀ : ∀ x, 0 < α x) (hα₁ : ∀ x, α x ≤ 1)
    (y z : S) :
    ENNReal.ofReal (α y) * ∑' n : ℕ, ((κ.rescaledKernel α hα) ^ n) z {y} =
      ∑' n : ℕ, (κ ^ n) z {y} := by
  simpa only [greenPotential_indicator_singleton] using
    mul_greenPotential_rescaledKernel_eq κ hα hα₀ hα₁ y z

/-- **Recurrence invariance**: when `0 < α z ≤ 1` for all `z`, a state `x` is recurrent for
`κ.rescaledKernel α hα` if and only if it is recurrent for `κ`. -/
theorem isRecurrent_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {α : S → ℝ} (hα : Measurable α) (hα₀ : ∀ z, 0 < α z)
    (hα₁ : ∀ z, α z ≤ 1) (x : S) :
    @IsRecurrent S _ (κ.rescaledKernel α hα)
        (isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα₁) x ↔
      κ.IsRecurrent x := by
  have hm := isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα₁
  rw [@isRecurrent_iff_tsum_eq_top _ _ (κ.rescaledKernel α hα) hm x,
    isRecurrent_iff_tsum_eq_top]
  have hmul := mul_tsum_pow_rescaledKernel_apply_singleton_eq κ hα hα₀ hα₁ x x
  constructor <;> intro h
  · rw [← hmul, h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hα₀ x)).ne']
  · rw [h] at hmul
    rcases ENNReal.mul_eq_top.mp hmul with ⟨_, htop⟩ | ⟨htop, _⟩
    · exact htop
    · exact absurd htop ENNReal.ofReal_ne_top

/-- **Transience invariance**: when `0 < α z ≤ 1` for all `z`, a state `x` is transient for
`κ.rescaledKernel α hα` if and only if it is transient for `κ`. -/
theorem isTransient_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {α : S → ℝ} (hα : Measurable α) (hα₀ : ∀ z, 0 < α z)
    (hα₁ : ∀ z, α z ≤ 1) (x : S) :
    @IsTransient S _ (κ.rescaledKernel α hα)
        (isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα₁) x ↔
      κ.IsTransient x := by
  have hm := isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα₁
  rw [@isTransient_iff _ _ (κ.rescaledKernel α hα) hm x, isTransient_iff,
    isRecurrent_rescaledKernel_iff κ hα hα₀ hα₁ x]

/-- For `β ∈ [0, 1)`, a state `x` is recurrent for `κ.lazyKernel β` iff for `κ`. -/
theorem isRecurrent_lazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : S) :
    @IsRecurrent S _ (κ.lazyKernel β) (isMarkovKernel_lazyKernel hβ₀ hβ₁.le) x ↔
      κ.IsRecurrent x := by
  simpa only [rescaledKernel_const_eq_lazyKernel] using
    isRecurrent_rescaledKernel_iff κ (α := fun _ ↦ 1 - β) measurable_const
      (fun _ ↦ sub_pos.mpr hβ₁) (fun _ ↦ sub_le_self 1 hβ₀) x

/-- For `β ∈ [0, 1)`, a state `x` is transient for `κ.lazyKernel β` iff for `κ`. -/
theorem isTransient_lazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : S) :
    @IsTransient S _ (κ.lazyKernel β) (isMarkovKernel_lazyKernel hβ₀ hβ₁.le) x ↔
      κ.IsTransient x := by
  have hm := isMarkovKernel_lazyKernel (κ := κ) hβ₀ hβ₁.le
  rw [@isTransient_iff _ _ (κ.lazyKernel β) hm x, isTransient_iff,
    isRecurrent_lazyKernel_iff κ hβ₀ hβ₁ x]

/-- A state `x` is recurrent for `κ.stdLazyKernel` iff it is recurrent for `κ`. -/
@[simp, grind =]
theorem isRecurrent_stdLazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] (x : S) : κ.stdLazyKernel.IsRecurrent x ↔ κ.IsRecurrent x := by
  simpa only [stdLazyKernel_def] using
    isRecurrent_lazyKernel_iff κ (β := 1 / 2) (by norm_num) (by norm_num) x

/-- A state `x` is transient for `κ.stdLazyKernel` iff it is transient for `κ`. -/
@[simp, grind =]
theorem isTransient_stdLazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] (x : S) : κ.stdLazyKernel.IsTransient x ↔ κ.IsTransient x := by
  simpa only [stdLazyKernel_def] using
    isTransient_lazyKernel_iff κ (β := 1 / 2) (by norm_num) (by norm_num) x

end GreenPotentialAndRecurrence

section StationarityAndPositiveRecurrence

variable {S : Type*} [MeasurableSpace S]

private lemma withDensity_inv_ofReal_mul_ofReal (μ : Measure S) {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ x, 0 < α x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (α x)⁻¹).withDensity
      (fun x ↦ ENNReal.ofReal (α x)) = μ := by
  have hinv : Measurable fun x ↦ ENNReal.ofReal (α x)⁻¹ := hα.inv.ennreal_ofReal
  rw [← MeasureTheory.withDensity_mul μ hinv hα.ennreal_ofReal]
  have hfun : (fun x ↦ ENNReal.ofReal (α x)⁻¹) * (fun x ↦ ENNReal.ofReal (α x)) = 1 := by
    ext x
    simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hα₀ x).le),
      inv_mul_cancel₀ (hα₀ x).ne', ENNReal.ofReal_one]
  rw [hfun, MeasureTheory.withDensity_one]

/-- **Stationarity pushforward**: if `0 < α x ≤ 1` everywhere and `κ.Invariant μ`, then
`μ.withDensity (fun x ↦ ENNReal.ofReal (α x)⁻¹)` is invariant under `κ.rescaledKernel α hα`. -/
theorem invariant_withDensity_inv_rescaledKernel (κ : Kernel S S) {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ x, 0 < α x) (hα₁ : ∀ x, α x ≤ 1) {μ : Measure S}
    (hμ : κ.Invariant μ) :
    (κ.rescaledKernel α hα).Invariant (μ.withDensity fun x ↦ ENNReal.ofReal (α x)⁻¹) := by
  have hinv : Measurable fun x ↦ ENNReal.ofReal (α x)⁻¹ := hα.inv.ennreal_ofReal
  have h1 : Measurable fun x ↦ ENNReal.ofReal (1 - α x) :=
    (measurable_const.sub hα).ennreal_ofReal
  rw [Invariant, rescaledKernel_comp_measure, withDensity_inv_ofReal_mul_ofReal μ hα hα₀, hμ.def,
    ← MeasureTheory.withDensity_mul μ hinv h1]
  conv_lhs => rhs; rw [← withDensity_inv_ofReal_mul_ofReal μ hα hα₀]
  rw [← MeasureTheory.withDensity_mul μ hinv hα.ennreal_ofReal,
    ← MeasureTheory.withDensity_add_left (hinv.mul h1)]
  congr 1; ext x; simp only [Pi.add_apply, Pi.mul_apply]
  rw [← mul_add, ofReal_one_sub_add_ofReal (hα₀ x).le (hα₁ x), mul_one]

/-- **Stationarity pullback**: for a `σ`-finite measure `ν` and `0 ≤ α x ≤ 1` everywhere, if
`(κ.rescaledKernel α hα).Invariant ν`, then `κ.Invariant (ν.withDensity (ENNReal.ofReal ∘ α))`. -/
theorem invariant_withDensity_rescaledKernel (κ : Kernel S S) {α : S → ℝ} (hα : Measurable α)
    (hα₀ : ∀ x, 0 ≤ α x) (hα₁ : ∀ x, α x ≤ 1) {ν : Measure S} [SigmaFinite ν]
    (hν : (κ.rescaledKernel α hα).Invariant ν) :
    κ.Invariant (ν.withDensity fun x ↦ ENNReal.ofReal (α x)) := by
  have hsplit : ν = ν.withDensity (fun x ↦ ENNReal.ofReal (1 - α x)) +
      ν.withDensity (fun x ↦ ENNReal.ofReal (α x)) := by
    rw [← MeasureTheory.withDensity_add_left
        (show Measurable fun x ↦ ENNReal.ofReal (1 - α x) from
          (measurable_const.sub hα).ennreal_ofReal),
      show (fun x ↦ ENNReal.ofReal (1 - α x)) + (fun x ↦ ENNReal.ofReal (α x)) = 1 from
        funext fun x ↦ ofReal_one_sub_add_ofReal (hα₀ x) (hα₁ x), MeasureTheory.withDensity_one]
  have hbal : ν.withDensity (fun x ↦ ENNReal.ofReal (1 - α x)) +
        κ ∘ₘ (ν.withDensity fun x ↦ ENNReal.ofReal (α x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (1 - α x)) +
        ν.withDensity (fun x ↦ ENNReal.ofReal (α x)) := by
    rw [← rescaledKernel_comp_measure κ α hα ν, hν.def, ← hsplit]
  have hfin : ∀ {A : Set S}, MeasurableSet A → ν A < ∞ →
      (κ ∘ₘ (ν.withDensity fun x ↦ ENNReal.ofReal (α x))) A =
        (ν.withDensity fun x ↦ ENNReal.ofReal (α x)) A := fun {A} _ hlt ↦ by
    have heq := congrArg (fun m : Measure S ↦ m A) hbal
    simp only [add_apply] at heq
    have hle : ν.withDensity (fun x ↦ ENNReal.ofReal (1 - α x)) A ≤ ν A := by
      conv_rhs => rw [hsplit, add_apply]
      exact le_self_add
    exact (ENNReal.add_right_inj (hle.trans_lt hlt).ne).mp heq
  rw [Invariant]; ext B hB
  let D : ℕ → Set S := disjointed (spanningSets ν)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed (spanningSets ν)
  have hB_eq : B = ⋃ n, B ∩ D n := by
    rw [← Set.inter_iUnion, iUnion_disjointed, iUnion_spanningSets, Set.inter_univ]
  have hmeasB : ∀ n, MeasurableSet (B ∩ D n) :=
    fun n ↦ hB.inter (MeasurableSet.disjointed (measurableSet_spanningSets ν) n)
  have hdisjB : Pairwise (Function.onFun Disjoint fun n ↦ B ∩ D n) :=
    fun _ _ hne ↦ (hD_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  conv_lhs => rw [hB_eq, measure_iUnion hdisjB hmeasB]
  conv_rhs => rw [hB_eq, measure_iUnion hdisjB hmeasB]
  exact tsum_congr fun n ↦ hfin (hmeasB n)
    ((measure_mono (Set.inter_subset_right.trans (disjointed_subset _ n))).trans_lt
      (measure_spanningSets_lt_top ν n))

/-- Equivalence of `σ`-finite stationarity under `rescaledKernel` and `κ` when `0 < α x ≤ 1`. -/
theorem invariant_withDensity_inv_rescaledKernel_iff (κ : Kernel S S) {α : S → ℝ}
    (hα : Measurable α) (hα₀ : ∀ x, 0 < α x) (hα₁ : ∀ x, α x ≤ 1) {μ : Measure S}
    [SigmaFinite μ] :
    (κ.rescaledKernel α hα).Invariant (μ.withDensity fun x ↦ ENNReal.ofReal (α x)⁻¹) ↔
      κ.Invariant μ := by
  refine ⟨fun hν ↦ ?_, fun hμ ↦ invariant_withDensity_inv_rescaledKernel κ hα hα₀ hα₁ hμ⟩
  have : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (α x)⁻¹) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
  have hback := invariant_withDensity_rescaledKernel κ hα (fun x ↦ (hα₀ x).le) hα₁ hν
  rwa [withDensity_inv_ofReal_mul_ofReal μ hα hα₀] at hback

/-- **Weighted Kac return-time formula**: for an irreducible Markov chain `κ` with stationary
probability measure `π` and `0 < c ≤ α x ≤ 1`, the mean return time under
`κ.rescaledKernel α hα` scales as `(∫⁻ z, (α z)⁻¹ ∂π) * α x * κ.meanReturnTime x`. -/
theorem meanReturnTime_rescaledKernel [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {α : S → ℝ} (hα : Measurable α)
    {c : ℝ} (hc : 0 < c) (hα_low : ∀ z, c ≤ α z) (hα_high : ∀ z, α z ≤ 1)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x : S) :
    @meanReturnTime S _ (κ.rescaledKernel α hα)
        (isMarkovKernel_rescaledKernel κ hα (fun z ↦ hc.le.trans (hα_low z)) hα_high) x =
      (∫⁻ z, ENNReal.ofReal (α z)⁻¹ ∂π) * ENNReal.ofReal (α x) * κ.meanReturnTime x := by
  have hα₀ : ∀ z, 0 < α z := fun z ↦ hc.trans_le (hα_low z)
  have hm := isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα_high
  have hirr := isIrreducible_count_rescaledKernel κ hα hα₀
  let ν : Measure S := π.withDensity fun z ↦ ENNReal.ofReal (α z)⁻¹
  let Z : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (α z)⁻¹ ∂π
  have hZ_eq : ν Set.univ = Z := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1_le_Z : 1 ≤ Z :=
    (by simp : (1 : ℝ≥0∞) = ∫⁻ _ : S, 1 ∂π).trans_le (lintegral_mono fun z ↦
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_inv₀ (hα₀ z)).mpr (hα_high z)))
  have hZ_le : Z ≤ ENNReal.ofReal c⁻¹ :=
    (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (inv_anti₀ hc (hα_low z))).trans_eq (by simp)
  let π' : Measure S := Z⁻¹ • ν
  have hπ'_prob : IsProbabilityMeasure π' := ⟨by
    rw [smul_apply, smul_eq_mul, hZ_eq,
      ENNReal.inv_mul_cancel (zero_lt_one.trans_le h1_le_Z).ne'
        (hZ_le.trans_lt ENNReal.ofReal_lt_top).ne]⟩
  have hπ'_inv : (κ.rescaledKernel α hα).Invariant π' := by
    rw [Invariant, Measure.comp_smul,
      (invariant_withDensity_inv_rescaledKernel κ hα hα₀ hα_high hπ).def]
  have hkac' := @Invariant.meanReturnTime_eq_inv_apply_singleton S _ _ (κ.rescaledKernel α hα)
    hm hirr π' hπ'_prob hπ'_inv x
  have hνx : ν {x} = ENNReal.ofReal (α x)⁻¹ * π {x} := by
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  have hinv_ax : (ENNReal.ofReal (α x)⁻¹)⁻¹ = ENNReal.ofReal (α x) :=
    (ENNReal.eq_inv_of_mul_eq_one_left (by
      rw [← ENNReal.ofReal_mul (hα₀ x).le, mul_inv_cancel₀ (hα₀ x).ne', ENNReal.ofReal_one])).symm
  rw [hkac', hπ.meanReturnTime_eq_inv_apply_singleton x]
  change (Z⁻¹ * ν {x})⁻¹ = Z * ENNReal.ofReal (α x) * (π {x})⁻¹
  rw [hνx, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr (hZ_le.trans_lt
      ENNReal.ofReal_lt_top).ne)) (Or.inl (ENNReal.inv_ne_top.mpr
      (zero_lt_one.trans_le h1_le_Z).ne')), inv_inv,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hα₀ x))).ne')
      (Or.inl ENNReal.ofReal_ne_top), hinv_ax, mul_assoc]

/-- **Positive recurrence invariance**: for an irreducible Markov chain `κ` and
`0 < c ≤ α z ≤ 1`, `(κ.rescaledKernel α hα)` is positive recurrent at `x` iff `κ` is. -/
theorem isPositiveRecurrent_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {α : S → ℝ} (hα : Measurable α)
    {c : ℝ} (hc : 0 < c) (hα_low : ∀ z, c ≤ α z) (hα_high : ∀ z, α z ≤ 1) (x : S) :
    @IsPositiveRecurrent S _ (κ.rescaledKernel α hα)
        (isMarkovKernel_rescaledKernel κ hα (fun z ↦ hc.le.trans (hα_low z)) hα_high) x ↔
      κ.IsPositiveRecurrent x := by
  have hα₀ : ∀ z, 0 < α z := fun z ↦ hc.trans_le (hα_low z)
  have hm := isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα_high
  have hirr := isIrreducible_count_rescaledKernel κ hα hα₀
  constructor
  · intro hx
    have htfae₁ := (@tfae_isPositiveRecurrent_of_isIrreducible S _ _ (κ.rescaledKernel α hα)
      hm hirr).out 3 1
    obtain ⟨π', hprob', hinv'⟩ := htfae₁.mp ⟨x, hx⟩
    have : IsProbabilityMeasure π' := hprob'
    let μ := π'.withDensity fun z ↦ ENNReal.ofReal (α z)
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_mono fun z ↦
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hα_high z)).trans_lt (by simp)⟩
    have hμ_ne : μ ≠ 0 := fun hz ↦ (ENNReal.ofReal_pos.mpr hc).not_ge <| by
      calc ENNReal.ofReal c = ∫⁻ _ : S, ENNReal.ofReal c ∂π' := by simp
        _ ≤ μ Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hα_low z)
        _ = 0 := by simp [hz]
    have htfae₂ := (tfae_isPositiveRecurrent_of_isIrreducible κ).out 2 4
    exact (htfae₂.mp ⟨μ, hμ_fin, hμ_ne, invariant_withDensity_rescaledKernel κ hα
      (fun z ↦ (hα₀ z).le) hα_high hinv'⟩).1 x
  · intro hx
    have htfae₁ := (tfae_isPositiveRecurrent_of_isIrreducible κ).out 3 1
    obtain ⟨π, hprob, hinv⟩ := htfae₁.mp ⟨x, hx⟩
    have : IsProbabilityMeasure π := hprob
    let ν := π.withDensity fun z ↦ ENNReal.ofReal (α z)⁻¹
    have hν_fin : IsFiniteMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_mono fun z ↦
        ENNReal.ofReal_le_ofReal (inv_anti₀ hc (hα_low z))).trans_lt
        (by simp [ENNReal.ofReal_lt_top])⟩
    have hν_ne : ν ≠ 0 := fun hz ↦ one_ne_zero <| nonpos_iff_eq_zero.mp <| by
      calc (1 : ℝ≥0∞) = ∫⁻ _ : S, 1 ∂π := by simp
        _ ≤ ν Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          exact lintegral_mono fun z ↦
            ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_inv₀ (hα₀ z)).mpr (hα_high z))
        _ = 0 := by simp [hz]
    have htfae₂ := (@tfae_isPositiveRecurrent_of_isIrreducible S _ _ (κ.rescaledKernel α hα)
      hm hirr).out 2 4
    exact (htfae₂.mp ⟨ν, hν_fin, hν_ne,
      invariant_withDensity_inv_rescaledKernel κ hα hα₀ hα_high hinv⟩).1 x

/-- **Null recurrence invariance**: for an irreducible Markov chain `κ` and `0 < c ≤ α z ≤ 1`,
`κ.rescaledKernel α hα` is null recurrent at `x` iff `κ` is null recurrent at `x`. -/
theorem isNullRecurrent_rescaledKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {α : S → ℝ} (hα : Measurable α)
    {c : ℝ} (hc : 0 < c) (hα_low : ∀ z, c ≤ α z) (hα_high : ∀ z, α z ≤ 1) (x : S) :
    @IsNullRecurrent S _ (κ.rescaledKernel α hα)
        (isMarkovKernel_rescaledKernel κ hα (fun z ↦ hc.le.trans (hα_low z)) hα_high) x ↔
      κ.IsNullRecurrent x := by
  have hα₀ : ∀ z, 0 < α z := fun z ↦ hc.trans_le (hα_low z)
  have hm := isMarkovKernel_rescaledKernel κ hα (fun z ↦ (hα₀ z).le) hα_high
  have hchar (η : Kernel S S) [IsMarkovKernel η] :
      η.IsNullRecurrent x ↔ η.IsRecurrent x ∧ ¬ η.IsPositiveRecurrent x := by
    rw [isNullRecurrent_iff, isPositiveRecurrent_iff, not_lt, top_le_iff]
  rw [@hchar (κ.rescaledKernel α hα) hm, hchar κ,
    isRecurrent_rescaledKernel_iff κ hα hα₀ hα_high x,
    isPositiveRecurrent_rescaledKernel_iff κ hα hc hα_low hα_high x]

/-- For an irreducible Markov kernel `κ` and `β ∈ [0, 1)`, `κ.lazyKernel β` is positive
recurrent at `x` iff `κ` is positive recurrent at `x`. -/
theorem isPositiveRecurrent_lazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (x : S) :
    @IsPositiveRecurrent S _ (κ.lazyKernel β) (isMarkovKernel_lazyKernel hβ₀ hβ₁.le) x ↔
      κ.IsPositiveRecurrent x := by
  simpa only [rescaledKernel_const_eq_lazyKernel] using
    isPositiveRecurrent_rescaledKernel_iff κ (α := fun _ ↦ 1 - β) measurable_const
      (c := 1 - β) (sub_pos.mpr hβ₁) (fun _ ↦ le_rfl) (fun _ ↦ sub_le_self 1 hβ₀) x

/-- For an irreducible Markov kernel `κ` and `β ∈ [0, 1)`, `κ.lazyKernel β` is null recurrent
at `x` iff `κ` is null recurrent at `x`. -/
theorem isNullRecurrent_lazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (x : S) :
    @IsNullRecurrent S _ (κ.lazyKernel β) (isMarkovKernel_lazyKernel hβ₀ hβ₁.le) x ↔
      κ.IsNullRecurrent x := by
  simpa only [rescaledKernel_const_eq_lazyKernel] using
    isNullRecurrent_rescaledKernel_iff κ (α := fun _ ↦ 1 - β) measurable_const
      (c := 1 - β) (sub_pos.mpr hβ₁) (fun _ ↦ le_rfl) (fun _ ↦ sub_le_self 1 hβ₀) x

/-- For an irreducible Markov kernel `κ`, `κ.stdLazyKernel` is positive recurrent at `x` iff `κ`
is positive recurrent at `x`. -/
theorem isPositiveRecurrent_stdLazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] (x : S) :
    κ.stdLazyKernel.IsPositiveRecurrent x ↔ κ.IsPositiveRecurrent x := by
  simpa only [stdLazyKernel_def] using
    isPositiveRecurrent_lazyKernel_iff κ (β := 1 / 2) (by norm_num) (by norm_num) x

/-- For an irreducible Markov kernel `κ`, `κ.stdLazyKernel` is null recurrent at `x` iff `κ` is
null recurrent at `x`. -/
theorem isNullRecurrent_stdLazyKernel_iff [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] (x : S) :
    κ.stdLazyKernel.IsNullRecurrent x ↔ κ.IsNullRecurrent x := by
  simpa only [stdLazyKernel_def] using
    isNullRecurrent_lazyKernel_iff κ (β := 1 / 2) (by norm_num) (by norm_num) x

end StationarityAndPositiveRecurrence

section Witnesses

open TauCeti.Probability

private lemma uniformOn_fin_two_apply (i : Fin 2) :
    uniformOn (Set.univ : Set (Fin 2)) {i} = (2 : ℝ≥0∞)⁻¹ := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton i, Fintype.card_fin]
  simp [div_eq_mul_inv]

/-- Non-vacuity and separation witness on `Fin 2`: a genuinely state-dependent rescaling
`α i = if i = 0 then 1 / 2 else 1 / 3` of `cycleKernel 2` is an aperiodic, irreducible,
positive-recurrent Markov kernel whose invariant measure is non-uniform (and thus does not
leave `uniformOn Set.univ` invariant, unlike any constant lazy damping). -/
theorem exists_fin_two_rescaledKernel_positiveRecurrent_nonUniform :
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 3
    let κ' := (cycleKernel 2).rescaledKernel α Measurable.of_discrete
    ∃ hm : IsMarkovKernel κ',
      κ'.IsAperiodic ∧ IsIrreducible Measure.count κ' ∧
        @IsPositiveRecurrent (Fin 2) _ κ' hm 0 ∧
        κ'.Invariant ((uniformOn (Set.univ : Set (Fin 2))).withDensity
          fun i ↦ ENNReal.ofReal (α i)⁻¹) ∧
        ¬ κ'.Invariant (uniformOn (Set.univ : Set (Fin 2))) := by
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 3
  let κ' := (cycleKernel 2).rescaledKernel α Measurable.of_discrete
  have hα_low : ∀ i : Fin 2, (1 / 3 : ℝ) ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hα₀ : ∀ i : Fin 2, 0 < α i := fun i ↦ (by norm_num : (0 : ℝ) < 1 / 3).trans_le (hα_low i)
  have hα₁ : ∀ i : Fin 2, α i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hα_lt : ∀ i : Fin 2, α i < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  refine ⟨isMarkovKernel_rescaledKernel _ _ (fun i ↦ (hα₀ i).le) hα₁,
    isAperiodic_rescaledKernel _ _ hα_lt, isIrreducible_count_rescaledKernel _ _ hα₀,
    (isPositiveRecurrent_rescaledKernel_iff (cycleKernel 2) _ (by norm_num)
      hα_low hα₁ 0).mpr (cycleKernel_isPositiveRecurrent 2 0),
    invariant_withDensity_inv_rescaledKernel _ _ hα₀ hα₁ (cycleKernel_invariant_uniformOn 2),
    fun hinv ↦ ?_⟩
  have hbal := invariant_iff_singleton.mp hinv 0
  rw [tsum_fintype, Fin.sum_univ_two, uniformOn_fin_two_apply, uniformOn_fin_two_apply] at hbal
  have h00 : κ' 0 {0} = (2 : ℝ≥0∞)⁻¹ := by
    rw [rescaledKernel_apply_singleton_self, cycleKernel_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (by decide) _, mul_zero, add_zero,
      show (1 : ℝ) - α 0 = 2⁻¹ by norm_num [α], ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have h10 : κ' 1 {0} = (3 : ℝ≥0∞)⁻¹ := by
    rw [rescaledKernel_apply_singleton_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      cycleKernel_apply, show (1 : Fin 2) + 1 = 0 by decide,
      Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one,
      show α 1 = 3⁻¹ by norm_num [α],
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [h00, h10] at hbal
  have htr := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp))
    (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_mul] at htr
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at htr
  norm_num at htr

/-- Non-vacuity witness on `ℤ`: a spatially inhomogeneous rescaling of the symmetric
nearest-neighbor walk `integerWalk (1 / 2)` remains irreducible, becomes aperiodic, and stays
null recurrent at `0 : ℤ`. -/
theorem exists_int_rescaledKernel_nullRecurrent :
    let α : ℤ → ℝ := fun n ↦ if 0 ≤ n then 1 / 2 else 1 / 3
    let κ' := (integerWalk ⟨1 / 2, by norm_num⟩).rescaledKernel α Measurable.of_discrete
    ∃ hm : IsMarkovKernel κ',
      κ'.IsAperiodic ∧ IsIrreducible Measure.count κ' ∧
        @IsNullRecurrent ℤ _ κ' hm 0 ∧ ¬ @IsPositiveRecurrent ℤ _ κ' hm 0 ∧
        ¬ @IsTransient ℤ _ κ' hm 0 := by
  let α : ℤ → ℝ := fun n ↦ if 0 ≤ n then 1 / 2 else 1 / 3
  let κ₀ := integerWalk ⟨1 / 2, by norm_num⟩
  let κ' := κ₀.rescaledKernel α Measurable.of_discrete
  have hα_low : ∀ n : ℤ, (1 / 3 : ℝ) ≤ α n := fun n ↦ by dsimp [α]; split_ifs <;> norm_num
  have hα₀ : ∀ n : ℤ, 0 < α n := fun n ↦ (by norm_num : (0 : ℝ) < 1 / 3).trans_le (hα_low n)
  have hα₁ : ∀ n : ℤ, α n ≤ 1 := fun n ↦ by dsimp [α]; split_ifs <;> norm_num
  have hm := isMarkovKernel_rescaledKernel κ₀ Measurable.of_discrete (fun n ↦ (hα₀ n).le) hα₁
  have : IsIrreducible Measure.count κ₀ :=
    (integerWalk_isIrreducible_iff ⟨1 / 2, by norm_num⟩).mpr (by norm_num)
  have hnull : @IsNullRecurrent ℤ _ κ' hm 0 :=
    (isNullRecurrent_rescaledKernel_iff κ₀ _ (by norm_num) hα_low hα₁ 0).mpr
      ((integerWalk_isNullRecurrent_iff ⟨1 / 2, by norm_num⟩ 0).mpr rfl)
  exact ⟨hm, isAperiodic_rescaledKernel _ _ (fun n ↦ by split_ifs <;> norm_num),
    isIrreducible_count_rescaledKernel _ _ hα₀, hnull,
    @IsNullRecurrent.not_isPositiveRecurrent ℤ _ κ' hm 0 hnull,
    @IsNullRecurrent.not_isTransient ℤ _ κ' hm 0 hnull⟩

/-- Non-vacuity witness on `ℤ`: a spatially inhomogeneous rescaling of the biased walk
`integerWalk 1` becomes aperiodic while remaining transient at `0 : ℤ`. -/
theorem exists_int_rescaledKernel_transient :
    let α : ℤ → ℝ := fun n ↦ if 0 ≤ n then 1 / 2 else 1 / 3
    let κ' := (integerWalk 1).rescaledKernel α Measurable.of_discrete
    ∃ hm : IsMarkovKernel κ',
      κ'.IsAperiodic ∧ @IsTransient ℤ _ κ' hm 0 ∧ ¬ @IsRecurrent ℤ _ κ' hm 0 := by
  let α : ℤ → ℝ := fun n ↦ if 0 ≤ n then 1 / 2 else 1 / 3
  let κ' := (integerWalk 1).rescaledKernel α Measurable.of_discrete
  have hα₀ : ∀ n : ℤ, 0 < α n := fun n ↦ by dsimp [α]; split_ifs <;> norm_num
  have hα₁ : ∀ n : ℤ, α n ≤ 1 := fun n ↦ by dsimp [α]; split_ifs <;> norm_num
  have hm := isMarkovKernel_rescaledKernel (integerWalk 1) Measurable.of_discrete
    (fun n ↦ (hα₀ n).le) hα₁
  have htr : @IsTransient ℤ _ κ' hm 0 :=
    (isTransient_rescaledKernel_iff (integerWalk 1) _ hα₀ hα₁ 0).mpr
      ((integerWalk_isTransient_iff 1 0).mpr (by norm_num))
  exact ⟨hm, isAperiodic_rescaledKernel _ _ (fun n ↦ by split_ifs <;> norm_num),
    htr, (@isTransient_iff ℤ _ κ' hm 0).mp htr⟩

/-- Sharpness witness for `∀ z, 0 < α z`: setting `α 0 = 0` and `α 1 = 1` turns `0` into an
absorbing state of `(cycleKernel 2).rescaledKernel α`, destroying irreducibility. -/
theorem not_isIrreducible_rescaledKernel_cycleKernel_two_zero_one :
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    ¬ IsIrreducible Measure.count ((cycleKernel 2).rescaledKernel α Measurable.of_discrete) := by
  intro α hirr
  let κ' := (cycleKernel 2).rescaledKernel α Measurable.of_discrete
  obtain ⟨n, hn⟩ := (reaches_def 0 1).mp (isIrreducible_count_iff_forall_reaches.mp hirr 0 1)
  have hpow : ∀ m : ℕ, (κ' ^ m) 0 = Measure.dirac (0 : Fin 2) := fun m ↦ by
    induction m with
    | zero => simp [one_def, Kernel.id_apply]
    | succ m ihm =>
      ext B hB
      rw [pow_one_add_apply_eq_lintegral κ' m 0 hB,
        show κ' 0 = Measure.dirac (0 : Fin 2) by ext A _; simp [κ', α, rescaledKernel_apply],
        lintegral_dirac' 0 ((κ' ^ m).measurable_coe hB), ihm]
  rw [hpow n, Measure.dirac_apply' _ (measurableSet_singleton 1),
    Set.indicator_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Set (Fin 2)))] at hn
  exact lt_irrefl 0 hn

end Witnesses

end ProbabilityTheory.Kernel
