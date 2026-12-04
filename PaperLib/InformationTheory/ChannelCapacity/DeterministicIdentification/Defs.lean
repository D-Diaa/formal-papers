module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Deterministic Identification Codes and Linearithmic Capacity

Foundational definitions and structural properties for deterministic identification (DI) over
memoryless channels: $n$-fold channel product measures `diKernelProduct`, deterministic
identification codes `DICode` with Type-I and Type-II error predicates `IsDICode`, error-bound
monotonicity, subcode restriction, single-message triviality, constant-channel impossibility,
linearithmic code rates `linearithmicDIRate`, achievable linearithmic DI rates
`IsAchievableLinearithmicDIRate`, linearithmic DI capacity `linearithmicDICapacity`, subcode
thinning and lower-limit achievability, deterministic pre- and post-processing simulation, and
standard-axiom witnesses on subsingleton alphabets and the noiseless identity kernel on
$\mathbb{N}$.

## Main declarations

- `PaperLib.InformationTheory.diKernelProduct`, `PaperLib.InformationTheory.diKernelProduct_def`,
  `PaperLib.InformationTheory.isProbabilityMeasure_diKernelProduct`,
  `PaperLib.InformationTheory.diKernelProduct_zero`,
  `PaperLib.InformationTheory.measurePreserving_pi_map_diKernelProduct`,
  `PaperLib.InformationTheory.map_pi_diKernelProduct`: $n$-fold memoryless product measure of a
  kernel along a codeword, probability instance, zero-block specialization, and coordinatewise
  pushforward.
- `PaperLib.InformationTheory.DICode`, `PaperLib.InformationTheory.IsDICode`,
  `PaperLib.InformationTheory.isDICode_def`, `PaperLib.InformationTheory.isDICode_iff`,
  `PaperLib.InformationTheory.IsDICode.mono`, `PaperLib.InformationTheory.DICode.take`,
  `PaperLib.InformationTheory.IsDICode.take`, `PaperLib.InformationTheory.DICode.single`,
  `PaperLib.InformationTheory.isDICode_single`,
  `PaperLib.InformationTheory.card_le_one_of_isDICode_const`: deterministic identification codes,
  error predicates, monotonicity, subcodes, single-message codes, and constant-channel bound.
- `PaperLib.InformationTheory.linearithmicDIRate`,
  `PaperLib.InformationTheory.linearithmicDIRate_def`,
  `PaperLib.InformationTheory.linearithmicDIRate_zero_block`,
  `PaperLib.InformationTheory.linearithmicDIRate_one_block`,
  `PaperLib.InformationTheory.linearithmicDIRate_one_msg`,
  `PaperLib.InformationTheory.linearithmicDIRate_nonneg`,
  `PaperLib.InformationTheory.linearithmicDIRate_mono_left`: linearithmic rate
  $\log N / (n \log n)$ and its basic algebraic and monotonicity properties.
- `PaperLib.InformationTheory.IsAchievableLinearithmicDIRate`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_def`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_iff`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_nonneg`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_zero`,
  `PaperLib.InformationTheory.linearithmicDICapacity`,
  `PaperLib.InformationTheory.linearithmicDICapacity_def`,
  `PaperLib.InformationTheory.le_linearithmicDICapacity`,
  `PaperLib.InformationTheory.linearithmicDICapacity_le`,
  `PaperLib.InformationTheory.linearithmicDICapacity_nonneg`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_of_eventually_ge`: achievable
  linearithmic DI rates, linearithmic DI capacity, and subcode thinning.
- `PaperLib.InformationTheory.DICode.compDeterministic`,
  `PaperLib.InformationTheory.isDICode_compDeterministic`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_of_deterministic_simulation`,
  `PaperLib.InformationTheory.linearithmicDICapacity_le_of_deterministic_simulation`: deterministic
  pre- and post-processing simulation and capacity monotonicity.
- `PaperLib.InformationTheory.linearithmicDICapacity_le_zero_of_subsingleton_input`,
  `PaperLib.InformationTheory.linearithmicDICapacity_eq_zero_of_subsingleton_input`,
  `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_dirac_nat_one`: concrete witnesses
  under standard Lean axioms.

## References

- Rudolf Ahlswede and Gunter Dueck, *Identification via channels*, IEEE Trans. Inform. Theory
  35 (1989), no. 1, 15–29, DOI `10.1109/18.42172`.
- Mohammad J. Salariseddigh, Uzi Pereg, Holger Boche, and Christian Deppe, *Deterministic
  Identification Over Channels With Power Constraints*, IEEE ICC 2021,
  DOI `10.1109/icc42927.2021.9500406`.
- Pau Colomer, Christian Deppe, Holger Boche, and Andreas Winter, *Deterministic Identification
  Over Channels With Finite Output: A Dimensional Perspective on Superlinear Rates*, IEEE Trans.
  Inform. Theory (2025), DOI `10.1109/tit.2025.3531301`.
-/

public section

open scoped Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

/-! ### Memoryless kernel product measures -/

section KernelProduct

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The $n$-fold memoryless product measure
$W^n(\cdot \mid u) = \bigotimes_{t=0}^{n-1} W(\cdot \mid u_t)$ on `Fin n → Y` induced by a kernel
`W : ProbabilityTheory.Kernel X Y` and codeword `u : Fin n → X`. -/
noncomputable def diKernelProduct (W : ProbabilityTheory.Kernel X Y) (n : ℕ) (u : Fin n → X) :
    MeasureTheory.Measure (Fin n → Y) :=
  MeasureTheory.Measure.pi fun t ↦ W (u t)

/-- Definitional unfolding of `diKernelProduct`. -/
theorem diKernelProduct_def (W : ProbabilityTheory.Kernel X Y) (n : ℕ) (u : Fin n → X) :
    diKernelProduct W n u = MeasureTheory.Measure.pi fun t ↦ W (u t) := by
  rfl

/-- For a Markov kernel `W`, the $n$-fold memoryless product measure `diKernelProduct W n u` is a
probability measure. -/
instance isProbabilityMeasure_diKernelProduct (W : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel W] (n : ℕ) (u : Fin n → X) :
    MeasureTheory.IsProbabilityMeasure (diKernelProduct W n u) := by
  rw [diKernelProduct_def]
  infer_instance

/-- At block length `0`, `diKernelProduct W 0 u` is the Dirac measure at `Fin.elim0`. -/
@[simp, grind =]
theorem diKernelProduct_zero (W : ProbabilityTheory.Kernel X Y) (u : Fin 0 → X) :
    diKernelProduct W 0 u = MeasureTheory.Measure.dirac Fin.elim0 := by
  rw [diKernelProduct_def, MeasureTheory.Measure.pi_of_empty _ Fin.elim0]

end KernelProduct

section KernelProductMap

variable {X₁ Y₁ X₂ Y₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace Y₁]
  [MeasurableSpace X₂] [MeasurableSpace Y₂]

/-- Coordinatewise application of a measurable post-processor `g : Y₁ → Y₂` satisfying
`(W₁ (f x₂)).map g = W₂ x₂` is measure-preserving from `diKernelProduct W₁ n (fun t ↦ f (u t))`
to `diKernelProduct W₂ n u`. -/
theorem measurePreserving_pi_map_diKernelProduct
    (W₁ : ProbabilityTheory.Kernel X₁ Y₁) (W₂ : ProbabilityTheory.Kernel X₂ Y₂)
    [ProbabilityTheory.IsMarkovKernel W₂]
    (f : X₂ → X₁) (g : Y₁ → Y₂) (hg : Measurable g)
    (hsim : ∀ x₂, (W₁ (f x₂)).map g = W₂ x₂) (n : ℕ) (u : Fin n → X₂) :
    MeasureTheory.MeasurePreserving (fun y : Fin n → Y₁ ↦ fun t ↦ g (y t))
      (diKernelProduct W₁ n (fun t ↦ f (u t))) (diKernelProduct W₂ n u) := by
  refine ⟨Measurable.of_eval fun t ↦ hg.comp (measurable_pi_apply t), ?_⟩
  have hsf : ∀ t : Fin n, MeasureTheory.SigmaFinite ((W₁ (f (u t))).map g) := fun t ↦ by
    rw [hsim (u t)]
    infer_instance
  rw [diKernelProduct_def, diKernelProduct_def,
    MeasureTheory.Measure.pi_map_pi fun t ↦ hg.aemeasurable]
  exact congrArg MeasureTheory.Measure.pi (funext fun t ↦ hsim (u t))

/-- Pushforward identity for `diKernelProduct` under coordinatewise measurable post-processing. -/
theorem map_pi_diKernelProduct
    (W₁ : ProbabilityTheory.Kernel X₁ Y₁) (W₂ : ProbabilityTheory.Kernel X₂ Y₂)
    [ProbabilityTheory.IsMarkovKernel W₂]
    (f : X₂ → X₁) (g : Y₁ → Y₂) (hg : Measurable g)
    (hsim : ∀ x₂, (W₁ (f x₂)).map g = W₂ x₂) (n : ℕ) (u : Fin n → X₂) :
    (diKernelProduct W₁ n (fun t ↦ f (u t))).map (fun y t ↦ g (y t)) =
      diKernelProduct W₂ n u :=
  (measurePreserving_pi_map_diKernelProduct W₁ W₂ f g hg hsim n u).map_eq

end KernelProductMap

/-! ### Deterministic identification codes and basic structural properties -/

section Codes

/-- An `(n, N)` deterministic identification (DI) code with input alphabet `X`, output alphabet
`Y`, block length `n`, and message count `N`, consisting of deterministic codewords
`codeword : Fin N → Fin n → X` and acceptance regions `region : Fin N → Set (Fin n → Y)`. -/
@[ext]
structure DICode (X Y : Type*) (n N : ℕ) where
  /-- Deterministic codeword assigned to each message index. -/
  codeword : Fin N → Fin n → X
  /-- Output acceptance region assigned to each message index. -/
  region : Fin N → Set (Fin n → Y)

/-- Predicate asserting that `C : DICode X Y n N` is an `(n, N, lam₁, lam₂)` deterministic
identification code for channel `W`: each acceptance region is measurable, the missed-identification
probability for message `i` is at most `lam₁`, and the false-identification probability for `j ≠ i`
under codeword `i` is at most `lam₂`. -/
def IsDICode {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) {n N : ℕ} (C : DICode X Y n N)
    (lam₁ lam₂ : ℝ) : Prop :=
  (∀ i : Fin N, MeasurableSet (C.region i)) ∧
    (∀ i : Fin N, 1 - lam₁ ≤ (diKernelProduct W n (C.codeword i)).real (C.region i)) ∧
    (∀ i j : Fin N, i ≠ j → (diKernelProduct W n (C.codeword i)).real (C.region j) ≤ lam₂)

/-- Definitional unfolding of `IsDICode`. -/
theorem isDICode_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) {n N : ℕ} (C : DICode X Y n N) (lam₁ lam₂ : ℝ) :
    IsDICode W C lam₁ lam₂ =
      ((∀ i : Fin N, MeasurableSet (C.region i)) ∧
        (∀ i : Fin N, 1 - lam₁ ≤ (diKernelProduct W n (C.codeword i)).real (C.region i)) ∧
        (∀ i j : Fin N, i ≠ j →
          (diKernelProduct W n (C.codeword i)).real (C.region j) ≤ lam₂)) := by
  rfl

/-- Characterization of `IsDICode` in terms of measurability and Type-I / Type-II error bounds. -/
@[grind =]
theorem isDICode_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) {n N : ℕ} (C : DICode X Y n N) (lam₁ lam₂ : ℝ) :
    IsDICode W C lam₁ lam₂ ↔
      (∀ i : Fin N, MeasurableSet (C.region i)) ∧
        (∀ i : Fin N, 1 - lam₁ ≤ (diKernelProduct W n (C.codeword i)).real (C.region i)) ∧
        (∀ i j : Fin N, i ≠ j → (diKernelProduct W n (C.codeword i)).real (C.region j) ≤ lam₂) := by
  rfl

/-- Monotonicity of `IsDICode` in the Type-I and Type-II error thresholds `lam₁` and `lam₂`. -/
theorem IsDICode.mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : ProbabilityTheory.Kernel X Y} {n N : ℕ} {C : DICode X Y n N} {lam₁ lam₂ lam₁' lam₂' : ℝ}
    (hC : IsDICode W C lam₁ lam₂) (h₁ : lam₁ ≤ lam₁') (h₂ : lam₂ ≤ lam₂') :
    IsDICode W C lam₁' lam₂' := by
  rcases hC with ⟨hmeas, hm1, hm2⟩
  exact ⟨hmeas, fun i ↦ by linarith [hm1 i], fun i j hij ↦ (hm2 i j hij).trans h₂⟩

/-- Restrict an `(n, N)` DI code to its first `m ≤ N` messages. -/
def DICode.take {X Y : Type*} {n N : ℕ} (C : DICode X Y n N) (m : ℕ) (hm : m ≤ N) :
    DICode X Y n m where
  codeword i := C.codeword (Fin.castLE hm i)
  region i := C.region (Fin.castLE hm i)

/-- Codeword projection of `DICode.take`. -/
@[simp, grind =]
theorem DICode.take_codeword {X Y : Type*} {n N : ℕ} (C : DICode X Y n N) (m : ℕ) (hm : m ≤ N)
    (i : Fin m) :
    (C.take m hm).codeword i = C.codeword (Fin.castLE hm i) := by
  rfl

/-- Acceptance-region projection of `DICode.take`. -/
@[simp, grind =]
theorem DICode.take_region {X Y : Type*} {n N : ℕ} (C : DICode X Y n N) (m : ℕ) (hm : m ≤ N)
    (i : Fin m) :
    (C.take m hm).region i = C.region (Fin.castLE hm i) := by
  rfl

/-- Restricting an `(n, N, lam₁, lam₂)` DI code to its first `m ≤ N` messages produces an
`(n, m, lam₁, lam₂)` DI code. -/
theorem IsDICode.take {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : ProbabilityTheory.Kernel X Y} {n N : ℕ} {C : DICode X Y n N} {lam₁ lam₂ : ℝ}
    (hC : IsDICode W C lam₁ lam₂) (m : ℕ) (hm : m ≤ N) :
    IsDICode W (C.take m hm) lam₁ lam₂ := by
  rcases hC with ⟨hmeas, hm1, hm2⟩
  refine ⟨fun i ↦ hmeas (Fin.castLE hm i), fun i ↦ hm1 (Fin.castLE hm i), fun i j hij ↦ ?_⟩
  exact hm2 (Fin.castLE hm i) (Fin.castLE hm j) (fun h ↦ hij (Fin.castLE_injective hm h))

/-- Trivial single-message `(n, 1)` DI code sending constant codeword `fun _ ↦ x₀` and accepting
every output tuple (`Set.univ`). -/
def DICode.single {X Y : Type*} (x₀ : X) (n : ℕ) : DICode X Y n 1 where
  codeword _ _ := x₀
  region _ := Set.univ

/-- Codeword projection of `DICode.single`. -/
@[simp, grind =]
theorem DICode.single_codeword {X Y : Type*} (x₀ : X) (n : ℕ) (i : Fin 1) (t : Fin n) :
    (DICode.single x₀ n : DICode X Y n 1).codeword i t = x₀ := by
  rfl

/-- Acceptance-region projection of `DICode.single`. -/
@[simp, grind =]
theorem DICode.single_region {X Y : Type*} (x₀ : X) (n : ℕ) (i : Fin 1) :
    (DICode.single x₀ n : DICode X Y n 1).region i = Set.univ := by
  rfl

/-- For any Markov kernel `W`, `DICode.single x₀ n` is an `(n, 1, 0, 0)` DI code. -/
theorem isDICode_single {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    (x₀ : X) (n : ℕ) :
    IsDICode W (DICode.single x₀ n) 0 0 := by
  refine ⟨fun _ ↦ MeasurableSet.univ, fun _ ↦ ?_,
    fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  simp [MeasureTheory.probReal_univ]

/-- Any `(n, N, lam₁, lam₂)` DI code with `lam₁ + lam₂ < 1` over a constant channel `W x = μ₀` has
at most `1` message (`N ≤ 1`). -/
theorem card_le_one_of_isDICode_const {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : ProbabilityTheory.Kernel X Y} {μ₀ : MeasureTheory.Measure Y}
    (hconst : ∀ x, W x = μ₀) {n N : ℕ} {C : DICode X Y n N} {lam₁ lam₂ : ℝ}
    (hC : IsDICode W C lam₁ lam₂) (hsum : lam₁ + lam₂ < 1) :
    N ≤ 1 := by
  by_contra! hN
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hμ : diKernelProduct W n (C.codeword i) = diKernelProduct W n (C.codeword j) := by
    simp only [diKernelProduct_def, hconst]
  rcases hC with ⟨_, h1, h2⟩
  have hi := h1 i
  have hj := h2 j i hij.symm
  rw [← hμ] at hj
  linarith

end Codes

/-! ### Linearithmic rates, achievability, and capacity -/

section RatesAndCapacity

/-- The linearithmic rate $\dot{R}(N, n) = \frac{\log N}{n \log n}$ of an $N$-message
blocklength-$n$ DI code (equal to `0` when $N \le 1$ or $n \le 1$ under Mathlib's totalized
logarithm and division). -/
noncomputable def linearithmicDIRate (N n : ℕ) : ℝ :=
  Real.log (N : ℝ) / ((n : ℝ) * Real.log (n : ℝ))

/-- Definitional unfolding of `linearithmicDIRate`. -/
theorem linearithmicDIRate_def (N n : ℕ) :
    linearithmicDIRate N n = Real.log (N : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
  rfl

/-- At block length `n = 0`, `linearithmicDIRate N 0 = 0`. -/
@[simp, grind =]
theorem linearithmicDIRate_zero_block (N : ℕ) :
    linearithmicDIRate N 0 = 0 := by
  simp [linearithmicDIRate_def]

/-- At block length `n = 1`, `linearithmicDIRate N 1 = 0`. -/
@[simp, grind =]
theorem linearithmicDIRate_one_block (N : ℕ) :
    linearithmicDIRate N 1 = 0 := by
  simp [linearithmicDIRate_def]

/-- For a single message `N = 1`, `linearithmicDIRate 1 n = 0`. -/
@[simp, grind =]
theorem linearithmicDIRate_one_msg (n : ℕ) :
    linearithmicDIRate 1 n = 0 := by
  simp [linearithmicDIRate_def]

private lemma mul_log_nat_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_nonneg (Nat.cast_nonneg n)
      (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

private lemma mul_log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hn
  exact mul_pos hn0 (Real.log_pos hn1)

/-- For `1 ≤ N`, `linearithmicDIRate N n` is nonnegative for all `n : ℕ`. -/
theorem linearithmicDIRate_nonneg {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    0 ≤ linearithmicDIRate N n := by
  rw [linearithmicDIRate_def]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (mul_log_nat_nonneg n)

/-- Monotonicity of `linearithmicDIRate N n` in the message count `N ≥ 1`. -/
theorem linearithmicDIRate_mono_left {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) (n : ℕ) :
    linearithmicDIRate N₁ n ≤ linearithmicDIRate N₂ n := by
  rw [linearithmicDIRate_def, linearithmicDIRate_def]
  have h1 : (0 : ℝ) < N₁ := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN₁
  exact div_le_div_of_nonneg_right (Real.log_le_log h1 (by exact_mod_cast hN))
    (mul_log_nat_nonneg n)

/-- A real number `R` is an achievable linearithmic DI rate for channel `W` if there exists a
sequence of `(n, N n, lam₁ n, lam₂ n)` DI codes with `1 ≤ N n` eventually, `0 < lam₁ n`,
`0 < lam₂ n`, `lam₁ n → 0`, `lam₂ n → 0`, and `linearithmicDIRate (N n) n → R`. -/
def IsAchievableLinearithmicDIRate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) (R : ℝ) : Prop :=
  ∃ (N : ℕ → ℕ) (lam₁ lam₂ : ℕ → ℝ) (C : ∀ n, DICode X Y n (N n)),
    (∀ᶠ n in Filter.atTop, 1 ≤ N n) ∧
    (∀ n, 0 < lam₁ n) ∧ (∀ n, 0 < lam₂ n) ∧
    (∀ n, IsDICode W (C n) (lam₁ n) (lam₂ n)) ∧
    Filter.Tendsto lam₁ Filter.atTop (nhds 0) ∧
    Filter.Tendsto lam₂ Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n ↦ linearithmicDIRate (N n) n) Filter.atTop (nhds R)

/-- Definitional unfolding of `IsAchievableLinearithmicDIRate`. -/
theorem isAchievableLinearithmicDIRate_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) (R : ℝ) :
    IsAchievableLinearithmicDIRate W R =
      (∃ (N : ℕ → ℕ) (lam₁ lam₂ : ℕ → ℝ) (C : ∀ n, DICode X Y n (N n)),
        (∀ᶠ n in Filter.atTop, 1 ≤ N n) ∧
        (∀ n, 0 < lam₁ n) ∧ (∀ n, 0 < lam₂ n) ∧
        (∀ n, IsDICode W (C n) (lam₁ n) (lam₂ n)) ∧
        Filter.Tendsto lam₁ Filter.atTop (nhds 0) ∧
        Filter.Tendsto lam₂ Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n ↦ linearithmicDIRate (N n) n) Filter.atTop (nhds R)) := by
  rfl

/-- Equivalence characterization of `IsAchievableLinearithmicDIRate`. -/
@[grind =]
theorem isAchievableLinearithmicDIRate_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) (R : ℝ) :
    IsAchievableLinearithmicDIRate W R ↔
      ∃ (N : ℕ → ℕ) (lam₁ lam₂ : ℕ → ℝ) (C : ∀ n, DICode X Y n (N n)),
        (∀ᶠ n in Filter.atTop, 1 ≤ N n) ∧
        (∀ n, 0 < lam₁ n) ∧ (∀ n, 0 < lam₂ n) ∧
        (∀ n, IsDICode W (C n) (lam₁ n) (lam₂ n)) ∧
        Filter.Tendsto lam₁ Filter.atTop (nhds 0) ∧
        Filter.Tendsto lam₂ Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n ↦ linearithmicDIRate (N n) n) Filter.atTop (nhds R) := by
  rfl

/-- The linearithmic deterministic identification capacity $\dot{C}_{\mathrm{DI}}(W)$ of channel
`W`, defined as the supremum of all achievable linearithmic DI rates. -/
noncomputable def linearithmicDICapacity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) : ℝ :=
  sSup { R : ℝ | IsAchievableLinearithmicDIRate W R }

/-- Definitional unfolding of `linearithmicDICapacity`. -/
theorem linearithmicDICapacity_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) :
    linearithmicDICapacity W = sSup { R : ℝ | IsAchievableLinearithmicDIRate W R } := by
  rfl

/-- Every achievable linearithmic DI rate is nonnegative. -/
theorem isAchievableLinearithmicDIRate_nonneg {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {W : ProbabilityTheory.Kernel X Y} {R : ℝ}
    (hR : IsAchievableLinearithmicDIRate W R) :
    0 ≤ R := by
  obtain ⟨N, _, _, _, hN, _, _, _, _, _, hlim⟩ := hR
  exact ge_of_tendsto hlim (hN.mono fun n hn ↦ linearithmicDIRate_nonneg hn n)

/-- Zero rate `0` is an achievable linearithmic DI rate for any Markov kernel on a nonempty
input alphabet `X`. -/
theorem isAchievableLinearithmicDIRate_zero {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty X] (W : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel W] :
    IsAchievableLinearithmicDIRate W 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun _ ↦ 1, fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ 1 / ((n : ℝ) + 1),
    fun n ↦ DICode.single x₀ n, Filter.Eventually.of_forall fun _ ↦ le_rfl,
    fun n ↦ by positivity, fun n ↦ by positivity,
    fun n ↦ (isDICode_single W x₀ n).mono (by positivity) (by positivity),
    tendsto_one_div_add_atTop_nhds_zero_nat,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  simpa only [linearithmicDIRate_one_msg] using tendsto_const_nhds

/-- Any achievable linearithmic DI rate is bounded above by `linearithmicDICapacity W`, provided
the set of achievable rates is bounded above. -/
theorem le_linearithmicDICapacity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : ProbabilityTheory.Kernel X Y} {R : ℝ}
    (hbdd : BddAbove { R : ℝ | IsAchievableLinearithmicDIRate W R })
    (hR : IsAchievableLinearithmicDIRate W R) :
    R ≤ linearithmicDICapacity W :=
  le_csSup hbdd hR

/-- If every achievable linearithmic DI rate for `W` is at most `B`, then
`linearithmicDICapacity W ≤ B` whenever `X` is nonempty and `W` is a Markov kernel. -/
theorem linearithmicDICapacity_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {B : ℝ} (hB : ∀ R, IsAchievableLinearithmicDIRate W R → R ≤ B) :
    linearithmicDICapacity W ≤ B :=
  csSup_le ⟨0, isAchievableLinearithmicDIRate_zero W⟩ hB

/-- On a nonempty input alphabet `X`, `linearithmicDICapacity W` is nonnegative whenever the set
of achievable linearithmic DI rates is bounded above. -/
theorem linearithmicDICapacity_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    (hbdd : BddAbove { R : ℝ | IsAchievableLinearithmicDIRate W R }) :
    0 ≤ linearithmicDICapacity W :=
  le_csSup hbdd (isAchievableLinearithmicDIRate_zero W)

/-! ### Subcode thinning and lower-limit achievability -/

private lemma thinned_rate_le_of_pos {N n : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    linearithmicDIRate (min N (max 1 ⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊)) n ≤ R := by
  set m := min N (max 1 ⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊)
  have hm1 : 1 ≤ m := le_min hN (le_max_left 1 _)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hden : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_log_nat_pos hn
  have harg_nonneg : 0 ≤ R * (n : ℝ) * Real.log (n : ℝ) := by
    have : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hn)
    positivity
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp (R * (n : ℝ) * Real.log (n : ℝ)) :=
    Real.one_le_exp harg_nonneg
  have hfl_le : (⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) ≤
      Real.exp (R * (n : ℝ) * Real.log (n : ℝ)) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hm_le : (m : ℝ) ≤ Real.exp (R * (n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : (m : ℝ) ≤ (max 1 ⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊ : ℕ) := by
      exact_mod_cast Nat.min_le_right _ _
    rw [Nat.cast_max, Nat.cast_one] at h1
    exact h1.trans (max_le hexp_ge_one hfl_le)
  rw [linearithmicDIRate_def, div_le_iff₀ hden]
  calc Real.log (m : ℝ)
      ≤ Real.log (Real.exp (R * (n : ℝ) * Real.log (n : ℝ))) := Real.log_le_log hm_pos hm_le
    _ = R * (n : ℝ) * Real.log (n : ℝ) := Real.log_exp _
    _ = R * ((n : ℝ) * Real.log (n : ℝ)) := by ring

private lemma thinned_rate_ge_of_pos {N n : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {R δ : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < R)
    (hstep : 1 ≤ 2 * δ * ((n : ℝ) * Real.log (n : ℝ)))
    (hlow : R - δ ≤ linearithmicDIRate N n) :
    R - 2 * δ ≤
      linearithmicDIRate (min N (max 1 ⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊)) n := by
  set L := (n : ℝ) * Real.log (n : ℝ)
  set A := R * L
  set B := (R - 2 * δ) * L
  have hL : 0 < L := mul_log_nat_pos hn
  have hB_nonneg : 0 ≤ B := mul_nonneg (by linarith) hL.le
  have hexpB_ge_one : 1 ≤ Real.exp B := Real.one_le_exp hB_nonneg
  have hAB : 1 ≤ A - B := by
    have : A - B = 2 * δ * L := by dsimp [A, B]; ring
    linarith
  have hexp_diff : 2 ≤ Real.exp (A - B) := by
    linarith [Real.add_one_le_exp (A - B)]
  have hexpB_le_sub : Real.exp B ≤ Real.exp A - 1 := by
    have hmul : 2 * Real.exp B ≤ Real.exp A := by
      calc 2 * Real.exp B
          ≤ Real.exp (A - B) * Real.exp B :=
            mul_le_mul_of_nonneg_right hexp_diff (Real.exp_nonneg B)
        _ = Real.exp ((A - B) + B) := (Real.exp_add (A - B) B).symm
        _ = Real.exp A := by ring_nf
    linarith
  have hexpB_le_max : Real.exp B ≤ (max 1 ⌊Real.exp A⌋₊ : ℕ) := by
    rw [Nat.cast_max]
    exact le_max_of_le_right (hexpB_le_sub.trans (Nat.sub_one_lt_floor (Real.exp A)).le)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hlowL : (R - δ) * L ≤ Real.log (N : ℝ) := by
    rwa [linearithmicDIRate_def, le_div_iff₀ hL] at hlow
  have hexpB_le_N : Real.exp B ≤ (N : ℝ) := by
    calc Real.exp B
        ≤ Real.exp ((R - δ) * L) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith) hL.le)
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hlowL
      _ = (N : ℝ) := Real.exp_log hN_pos
  have hA : R * (n : ℝ) * Real.log (n : ℝ) = A := by dsimp [A, L]; ring
  set m := min N (max 1 ⌊Real.exp A⌋₊)
  have hexpB_le_m : Real.exp B ≤ (m : ℝ) := by
    dsimp [m]
    rw [Nat.cast_min]
    exact le_min hexpB_le_N hexpB_le_max
  rw [hA, linearithmicDIRate_def, le_div_iff₀ hL]
  calc (R - 2 * δ) * L
      = B := rfl
    _ = Real.log (Real.exp B) := (Real.log_exp B).symm
    _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos B) hexpB_le_m

/-- **Subcode thinning and lower-limit achievability**: if `R ≥ 0` and there exist
`(n, N n, lam₁ n, lam₂ n)` DI codes for a Markov kernel `W` with `1 ≤ N n` eventually, vanishing
error thresholds `lam₁ n, lam₂ n → 0`, and `R - ε ≤ linearithmicDIRate (N n) n` eventually for
every `ε > 0`, then `R` is an achievable linearithmic DI rate for `W`. -/
theorem isAchievableLinearithmicDIRate_of_eventually_ge {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {R : ℝ} (hR0 : 0 ≤ R)
    (N : ℕ → ℕ) (lam₁ lam₂ : ℕ → ℝ) (C : ∀ n, DICode X Y n (N n))
    (hN : ∀ᶠ n in Filter.atTop, 1 ≤ N n)
    (hlam₁ : ∀ n, 0 < lam₁ n) (hlam₂ : ∀ n, 0 < lam₂ n)
    (hC : ∀ n, IsDICode W (C n) (lam₁ n) (lam₂ n))
    (hlim₁ : Filter.Tendsto lam₁ Filter.atTop (nhds 0))
    (hlim₂ : Filter.Tendsto lam₂ Filter.atTop (nhds 0))
    (hlim_inf : ∀ ε > 0, ∀ᶠ n in Filter.atTop, R - ε ≤ linearithmicDIRate (N n) n) :
    IsAchievableLinearithmicDIRate W R := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
  let x₀ : X := (C (n₀ + 1)).codeword
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
    ⟨0, Nat.zero_lt_succ n₀⟩
  let codePair : ∀ n, { p : Σ m, DICode X Y n m // IsDICode W p.2 (lam₁ n) (lam₂ n) } :=
    fun n ↦
      if n ≤ 1 then
        ⟨⟨1, DICode.single x₀ n⟩,
          (isDICode_single W x₀ n).mono (le_of_lt (hlam₁ n)) (le_of_lt (hlam₂ n))⟩
      else
        let m := min (N n) (max 1 ⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊)
        ⟨⟨m, (C n).take m (Nat.min_le_left _ _)⟩, (hC n).take m (Nat.min_le_left _ _)⟩
  let N' : ℕ → ℕ := fun n ↦ (codePair n).1.1
  let C' : ∀ n, DICode X Y n (N' n) := fun n ↦ (codePair n).1.2
  have hN'_gt : ∀ n, ¬ n ≤ 1 →
      N' n = min (N n) (max 1 ⌊Real.exp (R * (n : ℝ) * Real.log (n : ℝ))⌋₊) := fun n hn ↦ by
    dsimp [N', codePair]
    simp only [hn, ↓reduceIte]
  have hN' : ∀ᶠ n in Filter.atTop, 1 ≤ N' n := by
    filter_upwards [hN] with n hn
    by_cases h1 : n ≤ 1
    · dsimp [N', codePair]
      simp only [h1, ↓reduceIte, le_rfl]
    · rw [hN'_gt n h1]
      exact le_min hn (le_max_left 1 _)
  refine ⟨N', lam₁, lam₂, C', hN', hlam₁, hlam₂, fun n ↦ (codePair n).2, hlim₁, hlim₂, ?_⟩
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · have hev : ∀ᶠ n in Filter.atTop, linearithmicDIRate (N' n) n = 0 := by
      filter_upwards [hN, eventually_ge_atTop 2] with n hn hn2
      have hnot1 : ¬ n ≤ 1 := by omega
      have hNm : N' n = 1 := by
        rw [hN'_gt n hnot1]
        simp only [zero_mul, Real.exp_zero, Nat.floor_one, max_self]
        exact Nat.min_eq_right hn
      rw [hNm, linearithmicDIRate_one_msg]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (ε / 3) (R / 3)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have h2δ_lt_R : 2 * δ < R := by
      have : δ ≤ R / 3 := min_le_right _ _
      linarith
    have h2δ_lt_ε : 2 * δ < ε := by
      have : δ ≤ ε / 3 := min_le_left _ _
      linarith
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hstep_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ 2 * δ * ((n : ℝ) * Real.log (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2,
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (2 * δ * Real.log 2))] with
        n hn2 hn_big
      have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (1 : ℝ)
          = (1 / (2 * δ * Real.log 2)) * (2 * δ * Real.log 2) := by field_simp
        _ ≤ (n : ℝ) * (2 * δ * Real.log (n : ℝ)) :=
          mul_le_mul hn_big (mul_le_mul_of_nonneg_left hlogn (by positivity))
            (by positivity) hn0
        _ = 2 * δ * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    filter_upwards [hN, eventually_ge_atTop 2, hlim_inf δ hδ, hstep_ev] with n hn hn2 hlow hstep
    have hnot1 : ¬ n ≤ 1 := by omega
    rw [Real.dist_eq, abs_lt, hN'_gt n hnot1]
    refine ⟨?_, ?_⟩
    · linarith [thinned_rate_ge_of_pos hn2 hn hδ h2δ_lt_R hstep hlow]
    · linarith [thinned_rate_le_of_pos hn2 hn hRpos]

end RatesAndCapacity

/-! ### Deterministic pre- and post-processing simulation -/

section Simulation

/-- Lift an `(n, N)` DI code `C` for a simulated channel `W₂` to an `(n, N)` DI code for `W₁`
along a deterministic pre-encoder `f : X₂ → X₁` and post-processor `g : Y₁ → Y₂`. -/
def DICode.compDeterministic {X₁ Y₁ X₂ Y₂ : Type*} {n N : ℕ}
    (C : DICode X₂ Y₂ n N) (f : X₂ → X₁) (g : Y₁ → Y₂) : DICode X₁ Y₁ n N where
  codeword i t := f (C.codeword i t)
  region i := (fun y t ↦ g (y t)) ⁻¹' C.region i

/-- Codeword projection of `DICode.compDeterministic`. -/
@[simp, grind =]
theorem DICode.compDeterministic_codeword {X₁ Y₁ X₂ Y₂ : Type*} {n N : ℕ}
    (C : DICode X₂ Y₂ n N) (f : X₂ → X₁) (g : Y₁ → Y₂) (i : Fin N) (t : Fin n) :
    (C.compDeterministic f g).codeword i t = f (C.codeword i t) := by
  rfl

/-- Acceptance-region projection of `DICode.compDeterministic`. -/
@[simp, grind =]
theorem DICode.compDeterministic_region {X₁ Y₁ X₂ Y₂ : Type*} {n N : ℕ}
    (C : DICode X₂ Y₂ n N) (f : X₂ → X₁) (g : Y₁ → Y₂) (i : Fin N) :
    (C.compDeterministic f g).region i = (fun y t ↦ g (y t)) ⁻¹' C.region i := by
  rfl

/-- If Markov kernel `W₁` simulates `W₂` via `f : X₂ → X₁` and measurable `g : Y₁ → Y₂`
(`(W₁ (f x₂)).map g = W₂ x₂`), lifting an `(n, N, lam₁, lam₂)` DI code for `W₂` yields an
`(n, N, lam₁, lam₂)` DI code for `W₁`. -/
theorem isDICode_compDeterministic {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (W₁ : ProbabilityTheory.Kernel X₁ Y₁) (W₂ : ProbabilityTheory.Kernel X₂ Y₂)
    [ProbabilityTheory.IsMarkovKernel W₂]
    (f : X₂ → X₁) (g : Y₁ → Y₂) (hg : Measurable g)
    (hsim : ∀ x₂, (W₁ (f x₂)).map g = W₂ x₂)
    {n N : ℕ} {C : DICode X₂ Y₂ n N} {lam₁ lam₂ : ℝ}
    (hC : IsDICode W₂ C lam₁ lam₂) :
    IsDICode W₁ (C.compDeterministic f g) lam₁ lam₂ := by
  rcases hC with ⟨hmeas, h1, h2⟩
  have hg_pi : Measurable (fun y : Fin n → Y₁ ↦ fun t ↦ g (y t)) :=
    Measurable.of_eval fun t ↦ hg.comp (measurable_pi_apply t)
  have hreal : ∀ (i j : Fin N),
      (diKernelProduct W₁ n ((C.compDeterministic f g).codeword i)).real
        ((C.compDeterministic f g).region j) =
      (diKernelProduct W₂ n (C.codeword i)).real (C.region j) := fun i j ↦ by
    have hmp := measurePreserving_pi_map_diKernelProduct W₁ W₂ f g hg hsim n (C.codeword i)
    change (diKernelProduct W₁ n (fun t ↦ f (C.codeword i t))).real
      ((fun y t ↦ g (y t)) ⁻¹' C.region j) = _
    rw [← MeasureTheory.map_measureReal_apply hg_pi (hmeas j), hmp.map_eq]
  refine ⟨fun i ↦ hg_pi (hmeas i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hreal i i]; exact h1 i
  · rw [hreal i j]; exact h2 i j hij

/-- Every achievable linearithmic DI rate for a simulated Markov kernel `W₂` is achievable for the
simulating Markov kernel `W₁`. -/
theorem isAchievableLinearithmicDIRate_of_deterministic_simulation {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (W₁ : ProbabilityTheory.Kernel X₁ Y₁) (W₂ : ProbabilityTheory.Kernel X₂ Y₂)
    [ProbabilityTheory.IsMarkovKernel W₂]
    (f : X₂ → X₁) (g : Y₁ → Y₂) (hg : Measurable g)
    (hsim : ∀ x₂, (W₁ (f x₂)).map g = W₂ x₂) {R : ℝ}
    (hR : IsAchievableLinearithmicDIRate W₂ R) :
    IsAchievableLinearithmicDIRate W₁ R := by
  obtain ⟨N, lam₁, lam₂, C, hN, hlam₁, hlam₂, hC, hlim₁, hlim₂, hlimR⟩ := hR
  exact ⟨N, lam₁, lam₂, fun n ↦ (C n).compDeterministic f g, hN, hlam₁, hlam₂,
    fun n ↦ isDICode_compDeterministic W₁ W₂ f g hg hsim (hC n), hlim₁, hlim₂, hlimR⟩

/-- Deterministic simulation inequality `linearithmicDICapacity W₂ ≤ linearithmicDICapacity W₁`
when the achievable rates of `W₁` are bounded above. -/
theorem linearithmicDICapacity_le_of_deterministic_simulation {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (W₁ : ProbabilityTheory.Kernel X₁ Y₁) (W₂ : ProbabilityTheory.Kernel X₂ Y₂)
    [ProbabilityTheory.IsMarkovKernel W₁] [ProbabilityTheory.IsMarkovKernel W₂]
    (f : X₂ → X₁) (g : Y₁ → Y₂) (hg : Measurable g)
    (hsim : ∀ x₂, (W₁ (f x₂)).map g = W₂ x₂)
    (hbdd₁ : BddAbove { R : ℝ | IsAchievableLinearithmicDIRate W₁ R }) :
    linearithmicDICapacity W₂ ≤ linearithmicDICapacity W₁ := by
  rcases Set.eq_empty_or_nonempty { R : ℝ | IsAchievableLinearithmicDIRate W₂ R } with hemp | hne
  · rw [linearithmicDICapacity_def, hemp, Real.sSup_empty]
    rcases isEmpty_or_nonempty X₁ with hX₁ | hX₁
    · have hemp₁ : { R : ℝ | IsAchievableLinearithmicDIRate W₁ R } = ∅ := by
        ext R
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hR₁
        obtain ⟨N, _, _, C, hN, _, _, _, _, _, _⟩ := hR₁
        obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
        exact hX₁.false ((C (n₀ + 1)).codeword
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
          ⟨0, Nat.zero_lt_succ n₀⟩)
      rw [linearithmicDICapacity_def, hemp₁, Real.sSup_empty]
    · exact linearithmicDICapacity_nonneg W₁ hbdd₁
  · exact csSup_le_csSup hbdd₁ hne fun R hR ↦
      isAchievableLinearithmicDIRate_of_deterministic_simulation W₁ W₂ f g hg hsim hR

end Simulation

/-! ### Standard-axiom witnesses -/

section Witnesses

private lemma isAchievableLinearithmicDIRate_le_zero_of_subsingleton_input {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Subsingleton X]
    {W : ProbabilityTheory.Kernel X Y} {R : ℝ}
    (hR : IsAchievableLinearithmicDIRate W R) :
    R ≤ 0 := by
  obtain ⟨N, lam₁, lam₂, C, hN, _, _, hC, hlim₁, hlim₂, hlimR⟩ := hR
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
    exact False.elim (hX.false ((C (n₀ + 1)).codeword
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
      ⟨0, Nat.zero_lt_succ n₀⟩))
  · have hconst : ∀ x : X, W x = W x₀ := fun x ↦ by rw [Subsingleton.elim x x₀]
    have hsum : Filter.Tendsto (fun n ↦ lam₁ n + lam₂ n) Filter.atTop (nhds 0) := by
      simpa using hlim₁.add hlim₂
    have hev : ∀ᶠ n in Filter.atTop, linearithmicDIRate (N n) n = 0 := by
      filter_upwards [hN, hsum.eventually (Iio_mem_nhds zero_lt_one)] with n hn hlt
      have hle : N n ≤ 1 := card_le_one_of_isDICode_const hconst (hC n) hlt
      rw [le_antisymm hle hn, linearithmicDIRate_one_msg]
    exact le_of_eq
      (tendsto_nhds_unique hlimR (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)))

/-- Any channel on a subsingleton input alphabet `X` has `linearithmicDICapacity W ≤ 0`. -/
theorem linearithmicDICapacity_le_zero_of_subsingleton_input {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Subsingleton X]
    (W : ProbabilityTheory.Kernel X Y) :
    linearithmicDICapacity W ≤ 0 := by
  rw [linearithmicDICapacity_def]
  exact Real.sSup_nonpos fun _ hR ↦ isAchievableLinearithmicDIRate_le_zero_of_subsingleton_input hR

/-- Any Markov kernel on a nonempty subsingleton input alphabet `X` has
`linearithmicDICapacity W = 0`. -/
theorem linearithmicDICapacity_eq_zero_of_subsingleton_input {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Subsingleton X] [Nonempty X]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W] :
    linearithmicDICapacity W = 0 :=
  le_antisymm (linearithmicDICapacity_le_zero_of_subsingleton_input W)
    (linearithmicDICapacity_nonneg W
      ⟨0, fun _ hR ↦ isAchievableLinearithmicDIRate_le_zero_of_subsingleton_input hR⟩)

/-- For the noiseless identity kernel on `ℕ`, linearithmic rate `R = 1` is achievable via
blocklength-`n` codes of size `N n = n ^ n` with singleton acceptance regions. -/
theorem isAchievableLinearithmicDIRate_dirac_nat_one :
    IsAchievableLinearithmicDIRate
      (ProbabilityTheory.Kernel.deterministic id measurable_id : ProbabilityTheory.Kernel ℕ ℕ)
      1 := by
  let W : ProbabilityTheory.Kernel ℕ ℕ := ProbabilityTheory.Kernel.deterministic id measurable_id
  let e : ∀ n : ℕ, Fin (n ^ n) ≃ (Fin n → Fin n) := fun n ↦
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm
  let C : ∀ n : ℕ, DICode ℕ ℕ n (n ^ n) := fun n ↦
    { codeword := fun i t ↦ ((e n i) t).val
      region := fun i ↦ {fun t ↦ ((e n i) t).val} }
  have hinj : ∀ n : ℕ, Function.Injective (C n).codeword := fun n i j hij ↦ by
    apply (e n).injective
    funext t
    exact Fin.ext (congrFun hij t)
  have hprod_dirac : ∀ (n : ℕ) (u v : Fin n → ℕ),
      diKernelProduct W n u {v} = if v = u then 1 else 0 := fun n u v ↦ by
    rw [diKernelProduct_def]
    have hsf : ∀ t : Fin n, MeasureTheory.SigmaFinite (W (u t)) := fun _ ↦ inferInstance
    rw [MeasureTheory.Measure.pi_singleton]
    split_ifs with hvu
    · subst hvu
      refine Finset.prod_eq_one fun t _ ↦ ?_
      simp [W, ProbabilityTheory.Kernel.deterministic_apply]
    · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hvu
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      simp [W, ProbabilityTheory.Kernel.deterministic_apply, ht₀]
  have hcode : ∀ n : ℕ, IsDICode W (C n) 0 0 := fun n ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp [C]
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
    · dsimp [C]
      rw [MeasureTheory.measureReal_def, hprod_dirac]
      simp
    · dsimp [C]
      have hne : (fun t ↦ ((e n j) t).val) ≠ (fun t ↦ ((e n i) t).val) :=
        fun h ↦ hij (hinj n h.symm)
      rw [MeasureTheory.measureReal_def, hprod_dirac]
      simp [hne]
  have hN : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n ^ n :=
    Filter.Eventually.of_forall fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact Nat.one_le_pow n n (Nat.pos_of_ne_zero hn)
  have hrate :
      Filter.Tendsto (fun n : ℕ ↦ linearithmicDIRate (n ^ n) n) Filter.atTop (nhds 1) := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop, linearithmicDIRate (n ^ n) n = 1 := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hden : (n : ℝ) * Real.log (n : ℝ) ≠ 0 := (mul_log_nat_pos hn2).ne'
      rw [linearithmicDIRate_def, Nat.cast_pow, Real.log_pow, div_self hden]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨fun n ↦ n ^ n, fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ 1 / ((n : ℝ) + 1), C, hN,
    fun n ↦ by positivity, fun n ↦ by positivity,
    fun n ↦ (hcode n).mono (by positivity) (by positivity),
    tendsto_one_div_add_atTop_nhds_zero_nat,
    tendsto_one_div_add_atTop_nhds_zero_nat, hrate⟩

end Witnesses

end PaperLib.InformationTheory
