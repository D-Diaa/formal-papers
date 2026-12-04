module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.RandomWalk.HypercubeHitting
public import Mathlib.Logic.Equiv.Bool

/-!
# Admissible Markovian Couplings on the Hypercube

This module develops admissible Markovian couplings for general transition kernels and analyzes
couplings of the lazy random walk `ProbabilityTheory.lazyHypercubeWalk n` on the `n`-dimensional
binary hypercube `Fin n → Bool` (Levin–Peres–Wilmer, *Markov Chains and Mixing Times*).

An **admissible Markovian coupling** of a transition kernel `κ : Kernel S S` is a transition
kernel `η : Kernel (S × S) (S × S)` whose transition laws couple `(κ x, κ y)` at every pair
`(x, y)` and that remains on the diagonal almost surely once the two coordinates coalesce
(`∀ x, ∀ᵐ q ∂(η (x, x)), q.1 = q.2`). Its **mean coupling time**
`ProbabilityTheory.Kernel.meanCouplingTime η x y` is the expected first hitting time of the
diagonal `{(q.1, q.2) | q.1 = q.2}` started from `(x, y)`.

For the lazy random walk `lazyHypercubeWalk n = (hypercubeWalk n).stdLazyKernel` on `Fin n → Bool`,
each step picks a uniform coordinate `i : Fin n` and a uniform bit `b : Bool` and sets coordinate
`i` to `b`. We construct a general state-dependent permutation coupling family
`permHypercubeCoupling n σ τ` and specialize it to two admissible Markovian couplings:

1. The **monotone (coordinatewise) coupling** `monotoneHypercubeCoupling n`, which updates the same
   coordinate `i` to the same bit `b` in both copies. It preserves the coordinatewise partial order
   (`IsMonotoneCoupling`), establishing that `lazyHypercubeWalk n` is stochastically monotone
   (`IsStochasticallyMonotoneKernel`), and has exact mean coupling time
   `∑ j ∈ Icc 1 (hammingDist x y), n / j` from any pair `(x, y)` (so `n * H_n` from `(⊤, ⊥)`).
2. A **faster admissible Markovian coupling** `fasterHypercubeCoupling n` (for `n ≥ 2`), which
   pairs `(i, b)` for the first chain with `(finRotate n i, !b)` for the second chain at the
   antipodal pair `(⊤, ⊥)` and follows `monotoneHypercubeCoupling n` everywhere else. From
   `(⊤, ⊥)`, the Hamming distance drops directly from `n` to `n - 2` with probability `1 / 2` and
   stays at `n` with probability `1 / 2`, yielding exact mean coupling time
   `2 + ∑ j ∈ Icc 1 (n - 2), n / j`, strictly smaller than the monotone coupling time `n * H_n` by
   exactly `n / (n - 1) - 1 = (n - 1)⁻¹ > 0` for every `n ≥ 2`.

## Main declarations

* `ProbabilityTheory.IsAdmissibleMarkovCoupling`: admissible Markovian coupling predicate for a
  transition kernel `κ`, with `isAdmissibleMarkovCoupling_def`, `isAdmissibleMarkovCoupling_iff`,
  `IsAdmissibleMarkovCoupling.isCoupling`, `IsAdmissibleMarkovCoupling.ae_eq_of_diag`,
  `IsAdmissibleMarkovCoupling.apply_offDiag_eq_zero`, and
  `IsAdmissibleMarkovCoupling.isMarkovKernel`.
* `ProbabilityTheory.Kernel.meanCouplingTime`: expected diagonal hitting time of a coupling
  kernel, with `meanCouplingTime_def` and `meanCouplingTime_self`.
* `ProbabilityTheory.lazyHypercubeWalk`: standard lazy hypercube random walk
  `(hypercubeWalk n).stdLazyKernel`, with `lazyHypercubeWalk_def`, `lazyHypercubeWalk_apply_of_pos`,
  and `isStochasticallyMonotoneKernel_lazyHypercubeWalk`.
* `ProbabilityTheory.permHypercubeCoupling`: state-dependent coordinate-and-bit permutation
  coupling kernel of `lazyHypercubeWalk n`, with `permHypercubeCoupling_def`,
  `permHypercubeCoupling_apply_of_pos`, `lintegral_permHypercubeCoupling`,
  `isCoupling_permHypercubeCoupling`, `instIsMarkovKernelPermHypercubeCoupling`, and
  `isAdmissibleMarkovCoupling_permHypercubeCoupling`.
* `ProbabilityTheory.monotoneHypercubeCoupling`, `ProbabilityTheory.hypercubeMonotoneCouplingTime`:
  monotone coupling of `lazyHypercubeWalk n`, its monotonicity (`IsMonotoneCoupling`),
  admissibility, and exact mean coupling time (`monotoneHypercubeCoupling_meanCouplingTime`,
  `toReal_monotoneHypercubeCoupling_meanCouplingTime`).
* `ProbabilityTheory.fasterHypercubeCoupling`: admissible Markovian coupling strictly faster than
  `monotoneHypercubeCoupling n` from `(⊤, ⊥)` for all `n ≥ 2`, with evaluation lemmas
  `fasterHypercubeCoupling_apply_of_ne` and `fasterHypercubeCoupling_apply_top_bot`, exact coupling
  time `fasterHypercubeCoupling_meanCouplingTime_top_bot`, exact speed-up gap
  `toReal_monotoneHypercubeCoupling_sub_fasterHypercubeCoupling`, and main theorem
  `exists_faster_admissibleMarkovCoupling_lazyHypercubeWalk`.
* `ProbabilityTheory.exists_markovCoupling_not_isAdmissible`: example of a Markovian coupling of
  `lazyHypercubeWalk 1` that fails the diagonal-preservation condition for admissibility.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Admissible Markovian couplings and mean coupling time -/

section AdmissibleCoupling

variable {S : Type*} [MeasurableSpace S]

/-- A transition kernel `η : Kernel (S × S) (S × S)` is an **admissible Markovian coupling** of a
transition kernel `κ : Kernel S S` if for every pair `p = (x, y)` the transition measure `η p`
couples `κ x` and `κ y` (`TauCeti.IsCoupling`), and from every diagonal state `(x, x)` the next
state remains on the diagonal `η (x, x)`-almost everywhere. -/
def IsAdmissibleMarkovCoupling (κ : Kernel S S) (η : Kernel (S × S) (S × S)) : Prop :=
  (∀ p : S × S, TauCeti.IsCoupling (η p) (κ p.1) (κ p.2)) ∧
    ∀ x : S, ∀ᵐ q ∂(η (x, x)), q.1 = q.2

/-- Definitional unfolding of `ProbabilityTheory.IsAdmissibleMarkovCoupling`. -/
theorem isAdmissibleMarkovCoupling_def (κ : Kernel S S) (η : Kernel (S × S) (S × S)) :
    IsAdmissibleMarkovCoupling κ η =
      ((∀ p : S × S, TauCeti.IsCoupling (η p) (κ p.1) (κ p.2)) ∧
        ∀ x : S, ∀ᵐ q ∂(η (x, x)), q.1 = q.2) := by rfl

/-- Characterization of `ProbabilityTheory.IsAdmissibleMarkovCoupling`. -/
theorem isAdmissibleMarkovCoupling_iff {κ : Kernel S S} {η : Kernel (S × S) (S × S)} :
    IsAdmissibleMarkovCoupling κ η ↔
      (∀ p : S × S, TauCeti.IsCoupling (η p) (κ p.1) (κ p.2)) ∧
        ∀ x : S, ∀ᵐ q ∂(η (x, x)), q.1 = q.2 := by rfl

/-- Every transition law of an admissible Markovian coupling is a coupling of the corresponding
marginals. -/
theorem IsAdmissibleMarkovCoupling.isCoupling {κ : Kernel S S} {η : Kernel (S × S) (S × S)}
    (h : IsAdmissibleMarkovCoupling κ η) (p : S × S) :
    TauCeti.IsCoupling (η p) (κ p.1) (κ p.2) :=
  h.1 p

/-- From any diagonal state `(x, x)`, an admissible Markovian coupling stays on the diagonal almost
everywhere. -/
theorem IsAdmissibleMarkovCoupling.ae_eq_of_diag {κ : Kernel S S} {η : Kernel (S × S) (S × S)}
    (h : IsAdmissibleMarkovCoupling κ η) (x : S) :
    ∀ᵐ q ∂(η (x, x)), q.1 = q.2 :=
  h.2 x

/-- Equivalent null-set formulation of diagonal preservation for an admissible Markovian coupling.
-/
theorem IsAdmissibleMarkovCoupling.apply_offDiag_eq_zero {κ : Kernel S S}
    {η : Kernel (S × S) (S × S)} (h : IsAdmissibleMarkovCoupling κ η) (x : S) :
    η (x, x) {q : S × S | q.1 ≠ q.2} = 0 :=
  ae_iff.mp (h.ae_eq_of_diag x)

/-- Every admissible Markovian coupling of a Markov kernel is itself a Markov kernel. -/
theorem IsAdmissibleMarkovCoupling.isMarkovKernel {κ : Kernel S S} [IsMarkovKernel κ]
    {η : Kernel (S × S) (S × S)} (h : IsAdmissibleMarkovCoupling κ η) :
    IsMarkovKernel η := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  have hfst : (η p).fst Set.univ = (κ p.1) Set.univ := congrArg (fun μ ↦ μ Set.univ) (h.1 p).fst_eq
  rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hfst
  exact hfst.trans measure_univ

/-- The **mean coupling time** of a Markov coupling kernel `η` started from `(x, y)`, defined as
the expected first hitting time of the diagonal `{(q.1, q.2) | q.1 = q.2}`. -/
noncomputable def Kernel.meanCouplingTime (η : Kernel (S × S) (S × S)) [IsMarkovKernel η]
    (x y : S) : ℝ≥0∞ :=
  η.meanSetHittingTime {q : S × S | q.1 = q.2} (x, y)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.meanCouplingTime`. -/
theorem Kernel.meanCouplingTime_def (η : Kernel (S × S) (S × S)) [IsMarkovKernel η] (x y : S) :
    η.meanCouplingTime x y = η.meanSetHittingTime {q : S × S | q.1 = q.2} (x, y) := by rfl

/-- Starting from a diagonal state `(x, x)`, the mean coupling time is zero. -/
@[simp, grind =]
theorem Kernel.meanCouplingTime_self [MeasurableEq S] (η : Kernel (S × S) (S × S))
    [IsMarkovKernel η] (x : S) :
    η.meanCouplingTime x x = 0 :=
  η.meanSetHittingTime_eq_zero_of_mem (measurableSet_eq_fun measurable_fst measurable_snd) rfl

end AdmissibleCoupling

/-! ### 2. Lazy hypercube random walk and permutation couplings -/

section LazyHypercubeAndPermCoupling

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

/-- The **lazy random walk** on the `n`-dimensional binary hypercube `Fin n → Bool`, defined as
the standard `1 / 2`-lazy kernel of `ProbabilityTheory.hypercubeWalk n`. -/
noncomputable def lazyHypercubeWalk (n : ℕ) : Kernel (Fin n → Bool) (Fin n → Bool) :=
  (hypercubeWalk n).stdLazyKernel

/-- Definitional unfolding of `ProbabilityTheory.lazyHypercubeWalk`. -/
theorem lazyHypercubeWalk_def (n : ℕ) :
    lazyHypercubeWalk n = (hypercubeWalk n).stdLazyKernel := by rfl

/-- `lazyHypercubeWalk n` is a Markov kernel for every dimension `n : ℕ`. -/
instance instIsMarkovKernelLazyHypercubeWalk (n : ℕ) :
    IsMarkovKernel (lazyHypercubeWalk n) := by
  rw [lazyHypercubeWalk_def]
  infer_instance

/-- For `n = 0`, `lazyHypercubeWalk 0` is the Dirac kernel at the unique vertex. -/
@[simp, grind =]
theorem lazyHypercubeWalk_zero (x : Fin 0 → Bool) :
    lazyHypercubeWalk 0 x = Measure.dirac x := by
  rw [lazyHypercubeWalk_def, Kernel.stdLazyKernel_apply, hypercubeWalk_zero, ← add_smul]
  have hhalves : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  rw [hhalves, one_smul]

/-- For `n ≥ 1`, `lazyHypercubeWalk n x` coincides with choosing a uniform coordinate `i : Fin n`
and a uniform bit `b : Bool` and setting coordinate `i` of `x` to `b`. -/
theorem lazyHypercubeWalk_apply_of_pos {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    lazyHypercubeWalk n x =
      ∑ i : Fin n, ∑ b : Bool,
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i b) := by
  ext s hs
  rw [lazyHypercubeWalk_def, Kernel.stdLazyKernel_apply, hypercubeWalk_apply_of_pos hn]
  have hinner : ∀ i : Fin n,
      (∑ b : Bool, ((2 * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i b)) s =
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * Measure.dirac x s +
          ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * Measure.dirac (Function.update x i (!x i)) s := fun i ↦ by
    rw [finset_sum_measure_apply, Fintype.sum_bool]
    cases hxi : x i
    · have hupd_f : Function.update x i false = x := by rw [← hxi, Function.update_eq_self]
      simp only [smul_apply, smul_eq_mul, Bool.not_false, hupd_f, add_comm]
    · have hupd_t : Function.update x i true = x := by rw [← hxi, Function.update_eq_self]
      simp only [smul_apply, smul_eq_mul, Bool.not_true, hupd_t]
  rw [finset_sum_measure_apply]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n : ((2 * n : ℕ) : ℝ≥0∞)⁻¹ = (1 / 2 : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), one_div]
  have hfirst : ∑ _i : Fin n, ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * Measure.dirac x s =
      (1 / 2 : ℝ≥0∞) * Measure.dirac x s := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2n, ← mul_assoc,
      mul_left_comm (n : ℝ≥0∞) (1 / 2 : ℝ≥0∞),
      ENNReal.mul_inv_cancel hn_ne (ENNReal.natCast_ne_top n), mul_one]
  have hsecond : ∑ i : Fin n,
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * Measure.dirac (Function.update x i (!x i)) s =
      (1 / 2 : ℝ≥0∞) *
        (∑ i : Fin n, (n : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i))) s := by
    rw [finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h2n, smul_apply, smul_eq_mul, mul_assoc]
  rw [hfirst, hsecond]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- The **state-dependent permutation coupling kernel** of `lazyHypercubeWalk n`: for `n ≥ 1`, from
`(x, y)` it samples `(i, b) ∈ Fin n × Bool` uniformly and moves to
`(Function.update x i b, Function.update y (σ (x, y) i) (τ (x, y) b))`; for `n = 0`, it stays at
`(x, y)`. -/
noncomputable def permHypercubeCoupling (n : ℕ)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool) :
    Kernel ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) :=
  Kernel.ofFunOfCountable fun p ↦
    if n = 0 then Measure.dirac p
    else ∑ i : Fin n, ∑ b : Bool,
      ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
        Measure.dirac (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b))

/-- Definitional unfolding of `ProbabilityTheory.permHypercubeCoupling`. -/
theorem permHypercubeCoupling_def (n : ℕ)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool) :
    permHypercubeCoupling n σ τ = Kernel.ofFunOfCountable fun p ↦
      if n = 0 then Measure.dirac p
      else ∑ i : Fin n, ∑ b : Bool,
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
          Measure.dirac (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.permHypercubeCoupling`. -/
theorem permHypercubeCoupling_apply (n : ℕ)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    permHypercubeCoupling n σ τ p =
      if n = 0 then Measure.dirac p
      else ∑ i : Fin n, ∑ b : Bool,
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
          Measure.dirac (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b)) := by rfl

/-- Pointwise evaluation of `permHypercubeCoupling` for `n = 0`. -/
@[simp, grind =]
theorem permHypercubeCoupling_zero
    (σ : (Fin 0 → Bool) × (Fin 0 → Bool) → Equiv.Perm (Fin 0))
    (τ : (Fin 0 → Bool) × (Fin 0 → Bool) → Equiv.Perm Bool)
    (p : (Fin 0 → Bool) × (Fin 0 → Bool)) :
    permHypercubeCoupling 0 σ τ p = Measure.dirac p := by
  rw [permHypercubeCoupling_apply]; simp

/-- Pointwise evaluation of `permHypercubeCoupling` for `n ≥ 1`. -/
@[simp, grind =]
theorem permHypercubeCoupling_apply_of_pos {n : ℕ} (hn : 1 ≤ n)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    permHypercubeCoupling n σ τ p =
      ∑ i : Fin n, ∑ b : Bool,
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
          Measure.dirac (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b)) := by
  have hne : n ≠ 0 := by omega
  rw [permHypercubeCoupling_apply]; simp [hne]

/-- Lebesgue integral against one step of `permHypercubeCoupling n σ τ` for `n ≥ 1`. -/
theorem lintegral_permHypercubeCoupling {n : ℕ} (hn : 1 ≤ n)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool)
    (p : (Fin n → Bool) × (Fin n → Bool))
    (f : (Fin n → Bool) × (Fin n → Bool) → ℝ≥0∞) :
    ∫⁻ q, f q ∂(permHypercubeCoupling n σ τ p) =
      ((2 * n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i : Fin n, ∑ b : Bool,
          f (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b)) := by
  rw [permHypercubeCoupling_apply_of_pos hn, lintegral_finset_sum_measure]
  simp_rw [lintegral_finset_sum_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, ← Finset.mul_sum]

private lemma permHypercubeCoupling_apply_singleton_pos {n : ℕ} (hn : 1 ≤ n)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool)
    (p : (Fin n → Bool) × (Fin n → Bool)) (i : Fin n) (b : Bool) :
    0 < permHypercubeCoupling n σ τ p
      {(Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b))} := by
  set q := (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b))
  rw [permHypercubeCoupling_apply_of_pos hn, finset_sum_measure_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j : Fin n ↦
    (∑ c : Bool, ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
      Measure.dirac (Function.update p.1 j c, Function.update p.2 (σ p j) (τ p c))) {q})
    (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  rw [finset_sum_measure_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun c : Bool ↦
    (((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
      Measure.dirac (Function.update p.1 i c, Function.update p.2 (σ p i) (τ p c))) {q})
    (fun _ _ ↦ zero_le) (Finset.mem_univ b))
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton q),
    Set.indicator_of_mem (Set.mem_singleton q), Pi.one_apply, mul_one]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (2 * n))

/-- Every state-dependent permutation coupling `permHypercubeCoupling n σ τ p` is a valid coupling
of `(lazyHypercubeWalk n p.1, lazyHypercubeWalk n p.2)`. -/
theorem isCoupling_permHypercubeCoupling (n : ℕ)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    TauCeti.IsCoupling (permHypercubeCoupling n σ τ p)
      (lazyHypercubeWalk n p.1) (lazyHypercubeWalk n p.2) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨by rw [permHypercubeCoupling_zero, lazyHypercubeWalk_zero, Measure.fst,
        Measure.map_dirac' measurable_fst],
      by rw [permHypercubeCoupling_zero, lazyHypercubeWalk_zero, Measure.snd,
        Measure.map_dirac' measurable_snd]⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    constructor
    · rw [permHypercubeCoupling_apply_of_pos hn1, lazyHypercubeWalk_apply_of_pos hn1, Measure.fst,
        map_finset_sum_measure _ _ measurable_fst]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_finset_sum_measure _ _ measurable_fst]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    · rw [permHypercubeCoupling_apply_of_pos hn1, lazyHypercubeWalk_apply_of_pos hn1, Measure.snd,
        map_finset_sum_measure _ _ measurable_snd]
      have hterm : ∀ i : Fin n,
          (∑ b : Bool, ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
            Measure.dirac (Function.update p.1 i b, Function.update p.2 (σ p i) (τ p b))).map
              Prod.snd =
            ∑ b : Bool, ((2 * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update p.2 (σ p i) b) :=
        fun i ↦ by
          rw [map_finset_sum_measure _ _ measurable_snd]
          simp_rw [Measure.map_smul _ measurable_snd.aemeasurable,
            Measure.map_dirac' measurable_snd]
          exact Equiv.sum_comp (τ p) fun b : Bool ↦
            ((2 * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update p.2 (σ p i) b)
      simp_rw [hterm]
      exact Equiv.sum_comp (σ p) fun i : Fin n ↦
        ∑ b : Bool, ((2 * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update p.2 i b)

/-- Every permutation coupling `permHypercubeCoupling n σ τ` is a Markov kernel. -/
instance instIsMarkovKernelPermHypercubeCoupling (n : ℕ)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool) :
    IsMarkovKernel (permHypercubeCoupling n σ τ) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  have hfst := congrArg (fun μ ↦ μ Set.univ) (isCoupling_permHypercubeCoupling n σ τ p).fst_eq
  rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hfst
  exact hfst.trans measure_univ

/-- Any permutation coupling that acts as the identity permutations on the diagonal is an
admissible Markovian coupling of `lazyHypercubeWalk n`. -/
theorem isAdmissibleMarkovCoupling_permHypercubeCoupling {n : ℕ}
    {σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n)}
    {τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool}
    (hdiag : ∀ x : Fin n → Bool, σ (x, x) = Equiv.refl (Fin n) ∧ τ (x, x) = Equiv.refl Bool) :
    IsAdmissibleMarkovCoupling (lazyHypercubeWalk n) (permHypercubeCoupling n σ τ) := by
  refine ⟨isCoupling_permHypercubeCoupling n σ τ, fun x ↦ ?_⟩
  rw [ae_iff]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [permHypercubeCoupling_apply_of_pos hn1, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [(hdiag x).1, (hdiag x).2, Equiv.refl_apply, Equiv.refl_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem (by simp),
      mul_zero]

end LazyHypercubeAndPermCoupling

/-! ### 3. Monotone coupling and its exact harmonic coupling time -/

section MonotoneHypercubeCoupling

/-- The **monotone (coordinatewise) coupling** of `lazyHypercubeWalk n`: at each step both copies
update the same uniformly chosen coordinate `i : Fin n` to the same uniformly chosen bit `b : Bool`.
-/
noncomputable def monotoneHypercubeCoupling (n : ℕ) :
    Kernel ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) :=
  permHypercubeCoupling n (fun _ ↦ Equiv.refl (Fin n)) (fun _ ↦ Equiv.refl Bool)

/-- Definitional unfolding of `ProbabilityTheory.monotoneHypercubeCoupling`. -/
theorem monotoneHypercubeCoupling_def (n : ℕ) :
    monotoneHypercubeCoupling n =
      permHypercubeCoupling n (fun _ ↦ Equiv.refl (Fin n)) (fun _ ↦ Equiv.refl Bool) := by rfl

/-- `monotoneHypercubeCoupling n` is a Markov kernel. -/
instance instIsMarkovKernelMonotoneHypercubeCoupling (n : ℕ) :
    IsMarkovKernel (monotoneHypercubeCoupling n) := by
  rw [monotoneHypercubeCoupling_def]
  infer_instance

/-- `monotoneHypercubeCoupling n` is an admissible Markovian coupling of `lazyHypercubeWalk n`. -/
theorem isAdmissibleMarkovCoupling_monotoneHypercubeCoupling (n : ℕ) :
    IsAdmissibleMarkovCoupling (lazyHypercubeWalk n) (monotoneHypercubeCoupling n) :=
  isAdmissibleMarkovCoupling_permHypercubeCoupling fun _ ↦ ⟨rfl, rfl⟩

/-- When `x ≤ y` coordinatewise on `Fin n → Bool`, `monotoneHypercubeCoupling n (x, y)` is a
monotone coupling (`ProbabilityTheory.IsMonotoneCoupling`) of the lazy walk transitions from `x`
and `y`. -/
theorem isMonotoneCoupling_monotoneHypercubeCoupling (n : ℕ) {x y : Fin n → Bool} (hxy : x ≤ y) :
    IsMonotoneCoupling (monotoneHypercubeCoupling n (x, y))
      (lazyHypercubeWalk n x) (lazyHypercubeWalk n y) := by
  rw [isMonotoneCoupling_iff]
  refine ⟨isCoupling_permHypercubeCoupling n _ _ (x, y), ?_⟩
  rw [ae_iff]
  by_cases hn : n = 0
  · subst hn
    rw [monotoneHypercubeCoupling_def, permHypercubeCoupling_zero,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [monotoneHypercubeCoupling_def, permHypercubeCoupling_apply_of_pos hn1,
      finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hle : Function.update x i b ≤ Function.update y i b := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simpa [hji] using hxy j
    rw [Equiv.refl_apply, Equiv.refl_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (by simp [hle]), mul_zero]

/-- The lazy hypercube random walk is stochastically monotone with respect to the coordinatewise
partial order on `Fin n → Bool`. -/
theorem isStochasticallyMonotoneKernel_lazyHypercubeWalk (n : ℕ) :
    IsStochasticallyMonotoneKernel (lazyHypercubeWalk n) := by
  rw [isStochasticallyMonotoneKernel_iff]
  exact fun _ _ hxy ↦
    (isMonotoneCoupling_monotoneHypercubeCoupling n hxy).isStochasticallyDominated

/-- The exact expected coupling time of `monotoneHypercubeCoupling n` from two vertices at Hamming
distance `k`: `n * H_k = ∑ j ∈ Icc 1 k, (n : ℝ) / (j : ℝ)`. -/
noncomputable def hypercubeMonotoneCouplingTime (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, (n : ℝ) / (j : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.hypercubeMonotoneCouplingTime`. -/
theorem hypercubeMonotoneCouplingTime_def (n k : ℕ) :
    hypercubeMonotoneCouplingTime n k = ∑ j ∈ Finset.Icc 1 k, (n : ℝ) / (j : ℝ) := by rfl

/-- At Hamming distance `0`, the monotone coupling time is `0`. -/
@[simp, grind =]
theorem hypercubeMonotoneCouplingTime_zero (n : ℕ) :
    hypercubeMonotoneCouplingTime n 0 = 0 := by
  simp [hypercubeMonotoneCouplingTime_def]

/-- Step-up identity `n * H_{k + 1} = n * H_k + n / (k + 1)`. -/
theorem hypercubeMonotoneCouplingTime_succ (n k : ℕ) :
    hypercubeMonotoneCouplingTime n (k + 1) =
      hypercubeMonotoneCouplingTime n k + (n : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  rw [hypercubeMonotoneCouplingTime_def, hypercubeMonotoneCouplingTime_def]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- `hypercubeMonotoneCouplingTime n k` is nonnegative for all `n, k`. -/
theorem hypercubeMonotoneCouplingTime_nonneg (n k : ℕ) :
    0 ≤ hypercubeMonotoneCouplingTime n k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma hammingDist_update_same {n : ℕ} (x y : Fin n → Bool) (i : Fin n) (b : Bool) :
    hammingDist (Function.update x i b) (Function.update y i b) =
      if x i ≠ y i then hammingDist x y - 1 else hammingDist x y := by
  unfold hammingDist
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      Function.update x i b j ≠ Function.update y i b j) =
      (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j).erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfilt]
  by_cases hxy : x i ≠ y i
  · rw [Finset.card_erase_of_mem (by simp [hxy])]; simp [hxy]
  · rw [Finset.erase_eq_of_notMem (by simp [hxy])]; simp [hxy]

private lemma monotone_step_poisson {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool} (hxy : x ≠ y) :
    ENNReal.ofReal (hypercubeMonotoneCouplingTime n (hammingDist x y)) =
      1 + ((2 * n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i : Fin n, ∑ b : Bool,
          ENNReal.ofReal (hypercubeMonotoneCouplingTime n
            (hammingDist (Function.update x i b) (Function.update y i b))) := by
  set k : ℕ := hammingDist x y
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp hxy)
  have hk_le : k ≤ n := by simpa [k] using hammingDist_le_card_fintype (x := x) (y := y)
  set D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
  have hDccard : (Finset.univ \ D).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; rfl
  have hinner : ∀ i : Fin n,
      (∑ b : Bool, ENNReal.ofReal (hypercubeMonotoneCouplingTime n
        (hammingDist (Function.update x i b) (Function.update y i b)))) =
        2 * ENNReal.ofReal (hypercubeMonotoneCouplingTime n
          (if x i ≠ y i then k - 1 else k)) := fun i ↦ by
    simp_rw [hammingDist_update_same, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat]; rfl
  simp_rw [hinner, ← Finset.mul_sum]
  have hpart :
      ∑ i : Fin n, ENNReal.ofReal (hypercubeMonotoneCouplingTime n
        (if x i ≠ y i then k - 1 else k)) =
      (k : ℝ≥0∞) * ENNReal.ofReal (hypercubeMonotoneCouplingTime n (k - 1)) +
        ((n - k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (hypercubeMonotoneCouplingTime n k) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ D), add_comm]
    have hDsum : ∑ i ∈ D, ENNReal.ofReal (hypercubeMonotoneCouplingTime n
        (if x i ≠ y i then k - 1 else k)) =
        (k : ℝ≥0∞) * ENNReal.ofReal (hypercubeMonotoneCouplingTime n (k - 1)) := by
      trans ∑ _i ∈ D, ENNReal.ofReal (hypercubeMonotoneCouplingTime n (k - 1))
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      · simp [D, k, hammingDist]
    have hDcsum : ∑ i ∈ Finset.univ \ D, ENNReal.ofReal (hypercubeMonotoneCouplingTime n
        (if x i ≠ y i then k - 1 else k)) =
        ((n - k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (hypercubeMonotoneCouplingTime n k) := by
      trans ∑ _i ∈ Finset.univ \ D, ENNReal.ofReal (hypercubeMonotoneCouplingTime n k)
      · exact Finset.sum_congr rfl fun i hi ↦ by
          have hnot : ¬ x i ≠ y i := by simpa [D] using (Finset.mem_sdiff.mp hi).2
          simp [hnot]
      · simp [hDccard]
    rw [hDsum, hDcsum]
  rw [hpart, ← mul_assoc]
  have h2n_mul : ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * 2 = (n : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [h2n_mul, mul_add]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ (a : ℕ) (r : ℝ), 0 ≤ r →
      (n : ℝ≥0∞)⁻¹ * ((a : ℝ≥0∞) * ENNReal.ofReal r) =
        ENNReal.ofReal (((a : ℝ) / (n : ℝ)) * r) := fun a r _ ↦ by
    rw [div_eq_mul_inv, mul_comm (a : ℝ), mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg a), ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h1 : 0 ≤ ((k : ℝ) / (n : ℝ)) * hypercubeMonotoneCouplingTime n (k - 1) :=
    mul_nonneg (by positivity) (hypercubeMonotoneCouplingTime_nonneg n _)
  have h2 : 0 ≤ (((n - k : ℕ) : ℝ) / (n : ℝ)) * hypercubeMonotoneCouplingTime n k :=
    mul_nonneg (by positivity) (hypercubeMonotoneCouplingTime_nonneg n _)
  rw [hterm k _ (hypercubeMonotoneCouplingTime_nonneg n _),
    hterm (n - k) _ (hypercubeMonotoneCouplingTime_nonneg n _), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by norm_num) (add_nonneg h1 h2)]
  congr 1
  have hk_step : hypercubeMonotoneCouplingTime n k =
      hypercubeMonotoneCouplingTime n (k - 1) + (n : ℝ) / (k : ℝ) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [← hk_eq, hypercubeMonotoneCouplingTime_succ]; simp [hk_eq]
  have hk_add : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : k + (n - k) = n)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hk_step]; field_simp [hk_ne, hn_pos.ne']
  linear_combination (hypercubeMonotoneCouplingTime n (k - 1) * (k : ℝ) + (n : ℝ)) * hk_add.symm

private lemma permHypercubeCoupling_pow_diag_pos_of_id_on {n : ℕ} (hn : 1 ≤ n)
    (σ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm (Fin n))
    (τ : (Fin n → Bool) × (Fin n → Bool) → Equiv.Perm Bool)
    (P : (Fin n → Bool) × (Fin n → Bool) → Prop)
    (hstepP : ∀ p i b, P p → P (Function.update p.1 i b, Function.update p.2 i b))
    (hid : ∀ p, P p → σ p = Equiv.refl (Fin n) ∧ τ p = Equiv.refl Bool) :
    ∀ k : ℕ, ∀ p : (Fin n → Bool) × (Fin n → Bool),
      P p → hammingDist p.1 p.2 = k →
      0 < (permHypercubeCoupling n σ τ ^ k) p {q | q.1 = q.2} := by
  intro k
  induction k with
  | zero =>
    intro p _ hp
    simp [Kernel.one_def, Kernel.id_apply, hammingDist_eq_zero.mp hp]
  | succ k ih =>
    intro p hPp hp
    have hne : p.1 ≠ p.2 := fun h ↦ by simp [h] at hp
    have hex : ∃ i : Fin n, p.1 i ≠ p.2 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    set q := (Function.update p.1 i false, Function.update p.2 i false)
    have hq : hammingDist q.1 q.2 = k := by simp [q, hammingDist_update_same, hi, hp]
    have hstep : 0 < permHypercubeCoupling n σ τ p {q} := by
      have hq_eq : (Function.update p.1 i false,
          Function.update p.2 (σ p i) (τ p false)) = q := by
        simp [q, (hid p hPp).1, (hid p hPp).2]
      rw [← hq_eq]
      exact permHypercubeCoupling_apply_singleton_pos hn σ τ p i false
    have hpow_le : (permHypercubeCoupling n σ τ ^ 1) p {q} *
        (permHypercubeCoupling n σ τ ^ k) q {r | r.1 = r.2} ≤
        (permHypercubeCoupling n σ τ ^ (1 + k)) p {r | r.1 = r.2} :=
      Kernel.pow_apply_singleton_mul_le_pow_add_apply (permHypercubeCoupling n σ τ) 1 k p q
    rw [pow_one, Nat.add_comm 1 k] at hpow_le
    exact lt_of_lt_of_le
      (ENNReal.mul_pos hstep.ne' (ih q (hstepP p i false hPp) hq).ne') hpow_le

/-- **Exact mean coupling time of the monotone coupling (`ℝ≥0∞`-valued).** For every `n ≥ 1` and
every starting pair `(x, y)`, the mean coupling time of `monotoneHypercubeCoupling n` equals
`ENNReal.ofReal (n * H_{d(x, y)})`. -/
theorem monotoneHypercubeCoupling_meanCouplingTime {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → Bool) :
    (monotoneHypercubeCoupling n).meanCouplingTime x y =
      ENNReal.ofReal (hypercubeMonotoneCouplingTime n (hammingDist x y)) := by
  let g : (Fin n → Bool) × (Fin n → Bool) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (hypercubeMonotoneCouplingTime n (hammingDist p.1 p.2))
  have hEq : g (x, y) =
      (monotoneHypercubeCoupling n).meanSetHittingTime {q | q.1 = q.2} (x, y) := by
    refine (monotoneHypercubeCoupling n).eq_meanSetHittingTime_of_finite (g := g)
      MeasurableSet.of_discrete Measurable.of_discrete (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun p (hp : p.1 = p.2) ↦ by simp [g, hp])
      (fun p (hp : p.1 ≠ p.2) ↦ by
        rw [monotoneHypercubeCoupling_def, lintegral_permHypercubeCoupling hn]
        simpa [g] using monotone_step_poisson hn hp)
      (fun p ↦ ⟨hammingDist p.1 p.2, by
        rw [monotoneHypercubeCoupling_def]
        exact permHypercubeCoupling_pow_diag_pos_of_id_on hn _ _ (fun _ ↦ True)
          (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ ⟨rfl, rfl⟩) _ p trivial rfl⟩) (x, y)
  rw [Kernel.meanCouplingTime_def]
  exact hEq.symm

/-- **Exact mean coupling time of the monotone coupling (`ℝ`-valued).** -/
theorem toReal_monotoneHypercubeCoupling_meanCouplingTime {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → Bool) :
    ((monotoneHypercubeCoupling n).meanCouplingTime x y).toReal =
      hypercubeMonotoneCouplingTime n (hammingDist x y) := by
  rw [monotoneHypercubeCoupling_meanCouplingTime hn x y,
    ENNReal.toReal_ofReal (hypercubeMonotoneCouplingTime_nonneg n _)]

/-- Starting from the antipodal pair `(⊤, ⊥)`, the monotone coupling has mean coupling time
`n * H_n = ∑ j ∈ Icc 1 n, n / j`. -/
theorem toReal_monotoneHypercubeCoupling_meanCouplingTime_top_bot {n : ℕ} (hn : 1 ≤ n) :
    ((monotoneHypercubeCoupling n).meanCouplingTime ⊤ ⊥).toReal =
      hypercubeMonotoneCouplingTime n n := by
  rw [toReal_monotoneHypercubeCoupling_meanCouplingTime hn ⊤ ⊥]
  have hdist : hammingDist (⊤ : Fin n → Bool) ⊥ = n := by simp [hammingDist]
  rw [hdist]

end MonotoneHypercubeCoupling

/-! ### 4. Strictly faster admissible Markovian coupling on `{0, 1}^n` (`n ≥ 2`) -/

section FasterHypercubeCoupling

/-- The **faster admissible Markovian coupling** of `lazyHypercubeWalk n`: at the antipodal pair
`(⊤, ⊥)` it pairs `(i, b)` for the first chain with `(finRotate n i, !b)` for the second chain,
and at every other pair it follows `monotoneHypercubeCoupling n`. -/
noncomputable def fasterHypercubeCoupling (n : ℕ) :
    Kernel ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) :=
  permHypercubeCoupling n
    (fun p ↦ if p = (⊤, ⊥) then finRotate n else Equiv.refl (Fin n))
    (fun p ↦ if p = (⊤, ⊥) then Equiv.boolNot else Equiv.refl Bool)

/-- Definitional unfolding of `ProbabilityTheory.fasterHypercubeCoupling`. -/
theorem fasterHypercubeCoupling_def (n : ℕ) :
    fasterHypercubeCoupling n =
      permHypercubeCoupling n
        (fun p ↦ if p = (⊤, ⊥) then finRotate n else Equiv.refl (Fin n))
        (fun p ↦ if p = (⊤, ⊥) then Equiv.boolNot else Equiv.refl Bool) := by rfl

/-- `fasterHypercubeCoupling n` is a Markov kernel. -/
instance instIsMarkovKernelFasterHypercubeCoupling (n : ℕ) :
    IsMarkovKernel (fasterHypercubeCoupling n) := by
  rw [fasterHypercubeCoupling_def]
  infer_instance

/-- Away from `(⊤, ⊥)`, `fasterHypercubeCoupling n` coincides with `monotoneHypercubeCoupling n`. -/
@[simp, grind =]
theorem fasterHypercubeCoupling_apply_of_ne {n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)}
    (hp : p ≠ (⊤, ⊥)) :
    fasterHypercubeCoupling n p = monotoneHypercubeCoupling n p := by
  rw [fasterHypercubeCoupling_def, monotoneHypercubeCoupling_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [permHypercubeCoupling_zero]
  · rw [permHypercubeCoupling_apply_of_pos hn, permHypercubeCoupling_apply_of_pos hn]
    simp [hp]

/-- Evaluation of `fasterHypercubeCoupling n` at the antipodal pair `(⊤, ⊥)` for `n ≥ 1`. -/
theorem fasterHypercubeCoupling_apply_top_bot {n : ℕ} (hn : 1 ≤ n) :
    fasterHypercubeCoupling n (⊤, ⊥) =
      ∑ i : Fin n, ∑ b : Bool,
        ((2 * n : ℕ) : ℝ≥0∞)⁻¹ •
          Measure.dirac (Function.update (⊤ : Fin n → Bool) i b,
            Function.update (⊥ : Fin n → Bool) (finRotate n i) (!b)) := by
  rw [fasterHypercubeCoupling_def, permHypercubeCoupling_apply_of_pos hn]
  simp

private lemma diag_ne_top_bot {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    (x, x) ≠ ((⊤ : Fin n → Bool), (⊥ : Fin n → Bool)) := fun h ↦
  Bool.noConfusion ((congrFun (congrArg Prod.fst h) ⟨0, by omega⟩).symm.trans
    (congrFun (congrArg Prod.snd h) ⟨0, by omega⟩) : true = false)

/-- For every `n ≥ 1`, `fasterHypercubeCoupling n` is an admissible Markovian coupling of
`lazyHypercubeWalk n`. -/
theorem isAdmissibleMarkovCoupling_fasterHypercubeCoupling {n : ℕ} (hn : 1 ≤ n) :
    IsAdmissibleMarkovCoupling (lazyHypercubeWalk n) (fasterHypercubeCoupling n) := by
  refine isAdmissibleMarkovCoupling_permHypercubeCoupling fun x ↦ ?_
  simp [diag_ne_top_bot hn x]

private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  rcases n with _ | m
  · omega
  · intro h
    by_cases hi : i.val < m
    · have heq := congrArg Fin.val h; rw [finRotate_of_lt hi] at heq; simp at heq
    · have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hlast, finRotate_last] at h; have heq := congrArg Fin.val h; simp at heq; omega

private lemma update_same_ne_top_bot {n : ℕ} (x y : Fin n → Bool) (i : Fin n) (b : Bool) :
    (Function.update x i b, Function.update y i b) ≠ ((⊤ : Fin n → Bool), (⊥ : Fin n → Bool)) :=
  fun h ↦ Bool.noConfusion ((by simpa using congrFun (congrArg Prod.fst h) i : b = true).symm.trans
    (by simpa using congrFun (congrArg Prod.snd h) i : b = false))

private lemma update_top_false_ne_top_bot {n : ℕ} (i : Fin n) (y : Fin n → Bool) :
    (Function.update (⊤ : Fin n → Bool) i false, y) ≠ ((⊤ : Fin n → Bool), (⊥ : Fin n → Bool)) :=
  fun h ↦ Bool.noConfusion (by simpa using congrFun (congrArg Prod.fst h) i : false = true)

private lemma hammingDist_top_bot_update_two {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    hammingDist (Function.update (⊤ : Fin n → Bool) i false)
      (Function.update (⊥ : Fin n → Bool) j true) = n - 2 := by
  unfold hammingDist
  have hfilt : (Finset.univ.filter fun k : Fin n ↦
      Function.update (⊤ : Fin n → Bool) i false k ≠
        Function.update (⊥ : Fin n → Bool) j true k) =
      (Finset.univ.erase i).erase j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega

private lemma fasterHypercubeCoupling_pow_diag_pos_of_ne {n : ℕ} (hn : 1 ≤ n)
    (p : (Fin n → Bool) × (Fin n → Bool)) (hpne : p ≠ (⊤, ⊥)) :
    0 < (fasterHypercubeCoupling n ^ hammingDist p.1 p.2) p {q | q.1 = q.2} := by
  rw [fasterHypercubeCoupling_def]
  exact permHypercubeCoupling_pow_diag_pos_of_id_on hn _ _
    (fun q ↦ q ≠ (⊤, ⊥)) (fun q i b _ ↦ update_same_ne_top_bot q.1 q.2 i b)
    (fun q hq ↦ by simp [hq]) _ p hpne rfl

private lemma fasterHypercubeCoupling_exists_pow_diag_pos {n : ℕ} (hn : 2 ≤ n)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    ∃ k : ℕ, 0 < (fasterHypercubeCoupling n ^ k) p {q | q.1 = q.2} := by
  have hn1 : 1 ≤ n := by omega
  by_cases hp : p = (⊤, ⊥)
  · subst hp
    let i0 : Fin n := ⟨0, by omega⟩
    let q : (Fin n → Bool) × (Fin n → Bool) :=
      (Function.update (⊤ : Fin n → Bool) i0 false,
        Function.update (⊥ : Fin n → Bool) (finRotate n i0) true)
    have hqne : q ≠ (⊤, ⊥) := update_top_false_ne_top_bot i0 _
    have hstep : 0 < fasterHypercubeCoupling n (⊤, ⊥) {q} := by
      have hq_eq : (Function.update (⊤ : Fin n → Bool) i0 false,
          Function.update (⊥ : Fin n → Bool) (finRotate n i0) (Equiv.boolNot false)) = q := by
        simp [q]
      rw [fasterHypercubeCoupling_def]
      simpa only [↓reduceIte, hq_eq] using permHypercubeCoupling_apply_singleton_pos hn1
        (fun p ↦ if p = (⊤, ⊥) then finRotate n else Equiv.refl (Fin n))
        (fun p ↦ if p = (⊤, ⊥) then Equiv.boolNot else Equiv.refl Bool) (⊤, ⊥) i0 false
    refine ⟨1 + hammingDist q.1 q.2, ?_⟩
    have hpow_le := Kernel.pow_apply_singleton_mul_le_pow_add_apply (fasterHypercubeCoupling n) 1
      (hammingDist q.1 q.2) (⊤, ⊥) q (s := {r | r.1 = r.2})
    rw [pow_one] at hpow_le
    exact lt_of_lt_of_le
      (ENNReal.mul_pos hstep.ne' (fasterHypercubeCoupling_pow_diag_pos_of_ne hn1 q hqne).ne')
      hpow_le
  · exact ⟨hammingDist p.1 p.2, fasterHypercubeCoupling_pow_diag_pos_of_ne hn1 p hp⟩

/-- **Exact mean coupling time of `fasterHypercubeCoupling n` from `(⊤, ⊥)` (`ℝ≥0∞`-valued).** For
every `n ≥ 2`, `(fasterHypercubeCoupling n).meanCouplingTime ⊤ ⊥ = 2 + n * H_{n - 2}`. -/
theorem fasterHypercubeCoupling_meanCouplingTime_top_bot {n : ℕ} (hn : 2 ≤ n) :
    (fasterHypercubeCoupling n).meanCouplingTime ⊤ ⊥ =
      ENNReal.ofReal (2 + hypercubeMonotoneCouplingTime n (n - 2)) := by
  have hn1 : 1 ≤ n := by omega
  let g : (Fin n → Bool) × (Fin n → Bool) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (if p = (⊤, ⊥) then 2 + hypercubeMonotoneCouplingTime n (n - 2)
      else hypercubeMonotoneCouplingTime n (hammingDist p.1 p.2))
  have hEq : g (⊤, ⊥) =
      (fasterHypercubeCoupling n).meanSetHittingTime {q | q.1 = q.2} (⊤, ⊥) := by
    refine (fasterHypercubeCoupling n).eq_meanSetHittingTime_of_finite (g := g)
      MeasurableSet.of_discrete Measurable.of_discrete (fun _ ↦ ENNReal.ofReal_ne_top)
      ?_ ?_ ?_ (⊤, ⊥)
    · intro p hp
      have heq : p.1 = p.2 := hp
      rcases p with ⟨x, y⟩; dsimp only at heq; subst heq
      simp [g, diag_ne_top_bot hn1 x]
    · intro p hp
      have hne : p.1 ≠ p.2 := hp
      rw [fasterHypercubeCoupling_def, lintegral_permHypercubeCoupling hn1]
      by_cases htop : p = (⊤, ⊥)
      · subst htop
        have hinner : ∀ i : Fin n,
            (∑ b : Bool, g (Function.update (⊤ : Fin n → Bool) i b,
              Function.update (⊥ : Fin n → Bool) (finRotate n i) (Equiv.boolNot b))) =
              ENNReal.ofReal (2 + hypercubeMonotoneCouplingTime n (n - 2)) +
                ENNReal.ofReal (hypercubeMonotoneCouplingTime n (n - 2)) := fun i ↦ by
          rw [Fintype.sum_bool]
          have htop_upd : Function.update (⊤ : Fin n → Bool) i true = ⊤ :=
            Function.update_eq_self i _
          have hbot_upd : Function.update (⊥ : Fin n → Bool) (finRotate n i) false = ⊥ :=
            Function.update_eq_self (finRotate n i) _
          have hqne := update_top_false_ne_top_bot i
            (Function.update (⊥ : Fin n → Bool) (finRotate n i) true)
          have hqdist := hammingDist_top_bot_update_two (finRotate_ne_self hn i)
          simp only [Equiv.boolNot_apply, Bool.not_true, Bool.not_false,
            htop_upd, hbot_upd, g, hqne, hqdist, ↓reduceIte]
        simp only [↓reduceIte]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        have h2n_n : ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl two_ne_zero)
            (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n),
            mul_one]
        have hnn := hypercubeMonotoneCouplingTime_nonneg n (n - 2)
        have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [h2n_n, ← ENNReal.ofReal_add (by linarith) hnn, hhalf,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        simp only [g, ↓reduceIte]; congr 1; ring
      · have hcongr : ∀ i : Fin n, ∀ b : Bool,
            g (Function.update p.1 i b, Function.update p.2 i b) =
              ENNReal.ofReal (hypercubeMonotoneCouplingTime n
                (hammingDist (Function.update p.1 i b) (Function.update p.2 i b))) := fun i b ↦ by
          simp [g, update_same_ne_top_bot p.1 p.2 i b]
        simp only [htop, ↓reduceIte, Equiv.refl_apply, hcongr]
        simpa [g, htop] using monotone_step_poisson hn1 hne
    · exact fasterHypercubeCoupling_exists_pow_diag_pos hn
  rw [Kernel.meanCouplingTime_def]
  simpa [g] using hEq.symm

/-- **Exact mean coupling time of `fasterHypercubeCoupling n` from `(⊤, ⊥)` (`ℝ`-valued).** -/
theorem toReal_fasterHypercubeCoupling_meanCouplingTime_top_bot {n : ℕ} (hn : 2 ≤ n) :
    ((fasterHypercubeCoupling n).meanCouplingTime ⊤ ⊥).toReal =
      2 + hypercubeMonotoneCouplingTime n (n - 2) := by
  rw [fasterHypercubeCoupling_meanCouplingTime_top_bot hn,
    ENNReal.toReal_ofReal (by linarith [hypercubeMonotoneCouplingTime_nonneg n (n - 2)])]

/-- Exact additive speed-up identity: from `(⊤, ⊥)`, `fasterHypercubeCoupling n` improves on
`monotoneHypercubeCoupling n` by `n / (n - 1) - 1 = (n - 1)⁻¹ > 0`. -/
theorem toReal_fasterHypercubeCoupling_meanCouplingTime_top_bot_add {n : ℕ} (hn : 2 ≤ n) :
    ((fasterHypercubeCoupling n).meanCouplingTime ⊤ ⊥).toReal +
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1) =
      ((monotoneHypercubeCoupling n).meanCouplingTime ⊤ ⊥).toReal := by
  rw [toReal_fasterHypercubeCoupling_meanCouplingTime_top_bot hn,
    toReal_monotoneHypercubeCoupling_meanCouplingTime_top_bot (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := hypercubeMonotoneCouplingTime_succ (m + 2) m
  have h2 := hypercubeMonotoneCouplingTime_succ (m + 2) (m + 1)
  have hdiv : ((m + 2 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) = 1 := div_self (by positivity)
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  linarith

/-- Exact speed-up difference: from `(⊤, ⊥)`, `fasterHypercubeCoupling n` reduces the mean coupling
time below `monotoneHypercubeCoupling n` by `((n - 1 : ℕ) : ℝ)⁻¹`. -/
theorem toReal_monotoneHypercubeCoupling_sub_fasterHypercubeCoupling {n : ℕ} (hn : 2 ≤ n) :
    ((monotoneHypercubeCoupling n).meanCouplingTime ⊤ ⊥).toReal -
      ((fasterHypercubeCoupling n).meanCouplingTime ⊤ ⊥).toReal =
      ((n - 1 : ℕ) : ℝ)⁻¹ := by
  have hadd := toReal_fasterHypercubeCoupling_meanCouplingTime_top_bot_add hn
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hnum : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = n - 1 + 1)
  have hgap : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = ((n - 1 : ℕ) : ℝ)⁻¹ := by
    rw [hnum]; field_simp [hne]; ring
  linarith

/-- For every `n ≥ 2`, `fasterHypercubeCoupling n` has strictly smaller mean coupling time from
`(⊤, ⊥)` than `monotoneHypercubeCoupling n`. -/
theorem fasterHypercubeCoupling_meanCouplingTime_lt_monotone {n : ℕ} (hn : 2 ≤ n) :
    (fasterHypercubeCoupling n).meanCouplingTime ⊤ ⊥ <
      (monotoneHypercubeCoupling n).meanCouplingTime ⊤ ⊥ := by
  have hsub := toReal_monotoneHypercubeCoupling_sub_fasterHypercubeCoupling hn
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (by omega : 0 < n - 1))
  rw [fasterHypercubeCoupling_meanCouplingTime_top_bot hn,
    monotoneHypercubeCoupling_meanCouplingTime (by omega) ⊤ ⊥,
    show hammingDist (⊤ : Fin n → Bool) ⊥ = n by simp [hammingDist]]
  rw [toReal_fasterHypercubeCoupling_meanCouplingTime_top_bot hn,
    toReal_monotoneHypercubeCoupling_meanCouplingTime_top_bot (by omega)] at hsub
  exact (ENNReal.ofReal_lt_ofReal_iff (by
    linarith [hypercubeMonotoneCouplingTime_nonneg n (n - 2)])).mpr (by linarith)

/-- **Existence of a strictly faster admissible Markovian coupling on the hypercube**: for every
`n ≥ 2`, there exists an admissible Markovian coupling of `lazyHypercubeWalk n` with strictly
smaller mean coupling time from `(⊤, ⊥)` than the monotone coupling `monotoneHypercubeCoupling n`.
-/
theorem exists_faster_admissibleMarkovCoupling_lazyHypercubeWalk {n : ℕ} (hn : 2 ≤ n) :
    ∃ η : Kernel ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)),
      ∃ _ : IsMarkovKernel η,
        IsAdmissibleMarkovCoupling (lazyHypercubeWalk n) η ∧
          η.meanCouplingTime ⊤ ⊥ < (monotoneHypercubeCoupling n).meanCouplingTime ⊤ ⊥ :=
  ⟨fasterHypercubeCoupling n, inferInstance,
    isAdmissibleMarkovCoupling_fasterHypercubeCoupling (by omega),
    fasterHypercubeCoupling_meanCouplingTime_lt_monotone hn⟩

end FasterHypercubeCoupling

/-! ### 5. Non-admissible Markovian coupling -/

section NonAdmissibleExample

/-- A Markovian coupling need not be admissible: flipping the bit in the second coordinate
everywhere gives a valid Markovian coupling of `lazyHypercubeWalk 1` that is not admissible (it
leaves the diagonal with probability `1`). -/
theorem exists_markovCoupling_not_isAdmissible :
    ∃ η : Kernel ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)),
      (∀ p, TauCeti.IsCoupling (η p) (lazyHypercubeWalk 1 p.1) (lazyHypercubeWalk 1 p.2)) ∧
        ¬ IsAdmissibleMarkovCoupling (lazyHypercubeWalk 1) η := by
  let η := permHypercubeCoupling 1 (fun _ ↦ Equiv.refl (Fin 1)) (fun _ ↦ Equiv.boolNot)
  refine ⟨η, isCoupling_permHypercubeCoupling 1 _ _, fun hadm ↦ ?_⟩
  let q : (Fin 1 → Bool) × (Fin 1 → Bool) :=
    (Function.update (⊥ : Fin 1 → Bool) 0 true, Function.update (⊥ : Fin 1 → Bool) 0 false)
  have hq_mem : q ∈ {r : (Fin 1 → Bool) × (Fin 1 → Bool) | r.1 ≠ r.2} := fun h ↦ by
    have h0 := congrFun h 0; simp [q] at h0
  have hpos : 0 < η (⊥, ⊥) {q | q.1 ≠ q.2} :=
    lt_of_lt_of_le (permHypercubeCoupling_apply_singleton_pos le_rfl _ _ (⊥, ⊥) 0 true)
      (measure_mono (Set.singleton_subset_iff.mpr hq_mem))
  exact hpos.ne' (hadm.apply_offDiag_eq_zero (⊥ : Fin 1 → Bool))

end NonAdmissibleExample

end ProbabilityTheory
