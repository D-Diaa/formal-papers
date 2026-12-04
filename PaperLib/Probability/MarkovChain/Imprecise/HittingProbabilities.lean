module

public import PaperLib.Probability.MarkovChain.Imprecise.Basic
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Imprecise Markov Chains: Hitting Probabilities, Dirichlet Systems, and Finiteness Equivalence

This module develops the theory of precise and imprecise hitting probabilities for discrete-time
Markov chains on finite state spaces and establishes the equivalence between finite mean hitting
time and unit hitting probability:

1. **Matrix hitting probabilities and boundary equations**: extended-real and real hitting
   probabilities `matrixHittingProb` and `realMatrixHittingProb`, bounds in `[0, 1]`, `toReal`
   identities, boundary conditions on `A` and `∅`, one-step harmonic equations outside `A`,
   minimal nonnegative superharmonic characterizations (`isLeast_matrixHittingProb` and
   `isLeast_realMatrixHittingProb`), and characterization of zero hitting probability via multi-step
   transition powers.
2. **Lower and upper hitting probabilities**: credal infimum and supremum hitting probabilities
   `lowerHittingProb` and `upperHittingProb` in `ℝ≥0∞` together with their real counterparts
   `realLowerHittingProb` and `realUpperHittingProb`, `toReal` bridge identities, and boundary
   characterizations at `0` and `1`.
3. **Pre-hit reachability and hitting time–probability equivalence**: the pre-hit reachable state
   set `preHitReachableStates`, invariance of unit hitting probability along pre-hit reachable
   states, uniform block-threshold geometric tail contraction
   (`tail_mul_le_pow_of_preHitReachableStates`), and the equivalence between finite mean hitting
   time and unit hitting probability (`matrixMeanHittingTime_lt_top_iff_matrixHittingProb_eq_one`
   and `matrixMeanHittingTime_lt_top_iff_realMatrixHittingProb_eq_one`).

## Main declarations

* `PaperLib.ProbabilityTheory.matrixHittingProb`,
  `PaperLib.ProbabilityTheory.realMatrixHittingProb`.
* `PaperLib.ProbabilityTheory.matrixHittingProb_eq_sum`,
  `PaperLib.ProbabilityTheory.isLeast_matrixHittingProb`,
  `PaperLib.ProbabilityTheory.realMatrixHittingProb_eq_sum`,
  `PaperLib.ProbabilityTheory.isLeast_realMatrixHittingProb`.
* `PaperLib.ProbabilityTheory.matrixHittingProb_eq_zero_iff_forall_kernel_pow_eq_zero`,
  `PaperLib.ProbabilityTheory.matrixHittingProb_eq_zero_iff_forall_pow_mulVec_eq_zero`.
* `PaperLib.ProbabilityTheory.lowerHittingProb`, `PaperLib.ProbabilityTheory.upperHittingProb`,
  `PaperLib.ProbabilityTheory.realLowerHittingProb`,
  `PaperLib.ProbabilityTheory.realUpperHittingProb`.
* `PaperLib.ProbabilityTheory.preHitReachableStates`,
  `PaperLib.ProbabilityTheory.matrixHittingProb_eq_one_of_mem_preHitReachableStates`,
  `PaperLib.ProbabilityTheory.tail_mul_le_pow_of_preHitReachableStates`.
* `PaperLib.ProbabilityTheory.matrixMeanHittingTime_lt_top_iff_matrixHittingProb_eq_one`,
  `PaperLib.ProbabilityTheory.matrixMeanHittingTime_lt_top_iff_realMatrixHittingProb_eq_one`.
-/

public section

open MeasureTheory Matrix Finset Set Filter TauCeti.Probability ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Matrix Hitting Probabilities and Basic Properties -/

section MatrixHittingProbDefs

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The extended-real **hitting probability** $p^T(x) = \mathbb{P}_x^T(\tau_A < \infty) \in [0, 1]$
of a target set $A \subseteq X$ starting from state $x \in X$ under a row-stochastic transition
matrix $T \in \mathbb{R}^{X \times X}$. -/
noncomputable def matrixHittingProb (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) : ℝ≥0∞ :=
  (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb A ∅ x

/-- The real-valued **hitting probability** $p^T(x) \in [0, 1]$ of a target set $A \subseteq X$
starting from state $x \in X$ under a row-stochastic transition matrix
$T \in \mathbb{R}^{X \times X}$. -/
noncomputable def realMatrixHittingProb (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) : ℝ :=
  (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb A ∅ x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.matrixHittingProb`. -/
lemma matrixHittingProb_def (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    matrixHittingProb T hT A x =
      (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb A ∅ x := by rfl

/-- Definitional expansion of `PaperLib.ProbabilityTheory.realMatrixHittingProb`. -/
lemma realMatrixHittingProb_def (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    realMatrixHittingProb T hT A x =
      (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb A ∅ x := by rfl

/-- Characterization of `matrixHittingProb` as the canonical path law measure of finite entrance
time $\tau_A < \infty$. -/
theorem matrixHittingProb_eq_markovChainLaw (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    matrixHittingProb T hT A x =
      markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
        {ω | hittingAfter (fun n ω' ↦ ω' n) A 0 ω ≠ ⊤} := by
  rw [matrixHittingProb_def, Kernel.ennrealHitBeforeProb_def, hitBeforeEvent_def]
  congr 1
  ext ω
  simp [lt_top_iff_ne_top]

/-- `realMatrixHittingProb` equals the real projection `(matrixHittingProb T hT A x).toReal`. -/
theorem realMatrixHittingProb_eq_toReal (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    realMatrixHittingProb T hT A x = (matrixHittingProb T hT A x).toReal := by
  exact (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb_eq_toReal_ennrealHitBeforeProb A ∅ x

/-- Every `ℝ≥0∞`-valued matrix hitting probability is at most `1`. -/
theorem matrixHittingProb_le_one (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    matrixHittingProb T hT A x ≤ 1 := by
  exact (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_le_one A ∅ x

/-- Every `ℝ≥0∞`-valued matrix hitting probability is finite (`≠ ⊤`). -/
theorem matrixHittingProb_ne_top (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    matrixHittingProb T hT A x ≠ ⊤ := by
  exact (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_ne_top A ∅ x

/-- Every real-valued matrix hitting probability is nonnegative. -/
theorem realMatrixHittingProb_nonneg (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    0 ≤ realMatrixHittingProb T hT A x := by
  exact (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb_nonneg A ∅ x

/-- Every real-valued matrix hitting probability is at most `1`. -/
theorem realMatrixHittingProb_le_one (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    realMatrixHittingProb T hT A x ≤ 1 := by
  exact (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb_le_one A ∅ x

/-- Lifting `realMatrixHittingProb` via `ENNReal.ofReal` recovers `matrixHittingProb`. -/
theorem ofReal_realMatrixHittingProb (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    ENNReal.ofReal (realMatrixHittingProb T hT A x) = matrixHittingProb T hT A x := by
  exact ((IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_eq_ofReal_hitBeforeProb
    A ∅ x).symm

/-- `realMatrixHittingProb T hT A x = 1` if and only if `matrixHittingProb T hT A x = 1`. -/
theorem realMatrixHittingProb_eq_one_iff (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    realMatrixHittingProb T hT A x = 1 ↔ matrixHittingProb T hT A x = 1 := by
  rw [realMatrixHittingProb_eq_toReal, ENNReal.toReal_eq_one_iff]

/-- `realMatrixHittingProb T hT A x = 0` if and only if `matrixHittingProb T hT A x = 0`. -/
theorem realMatrixHittingProb_eq_zero_iff (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    realMatrixHittingProb T hT A x = 0 ↔ matrixHittingProb T hT A x = 0 := by
  rw [realMatrixHittingProb_eq_toReal, ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (matrixHittingProb_ne_top T hT A x)

/-- Hitting probability into the empty set is `0` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem matrixHittingProb_empty (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (x : X) :
    matrixHittingProb T hT ∅ x = 0 := by
  exact (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_empty_left ∅ x

/-- Hitting probability into the empty set is `0` in `ℝ`. -/
@[simp, grind =]
theorem realMatrixHittingProb_empty (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (x : X) :
    realMatrixHittingProb T hT ∅ x = 0 := by
  exact (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb_empty_left ∅ x

/-- Starting inside $A$, `matrixHittingProb T hT A x = 1`. -/
@[simp, grind =]
theorem matrixHittingProb_eq_one_of_mem (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {x : X} (hx : x ∈ A) :
    matrixHittingProb T hT A x = 1 := by
  exact (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_of_mem_left
    (Set.toFinite A).measurableSet MeasurableSet.empty hx (Set.notMem_empty x)

/-- Starting inside $A$, `realMatrixHittingProb T hT A x = 1`. -/
@[simp, grind =]
theorem realMatrixHittingProb_eq_one_of_mem (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {x : X} (hx : x ∈ A) :
    realMatrixHittingProb T hT A x = 1 := by
  exact (IsStochasticMatrix.toMarkovKernel hT).hitBeforeProb_of_mem_left
    (Set.toFinite A).measurableSet MeasurableSet.empty hx (Set.notMem_empty x)

end MatrixHittingProbDefs

/-! ### 2. Dirichlet Boundary Systems, Minimal Superharmonicity, and Reachability -/

section DirichletAndReachability

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **One-step harmonic equation in $\mathbb{R}_{\ge 0}^\infty$**: for $x \notin A$,
$p^T(x) = \sum_y \mathrm{ofReal}(T(x, y)) p^T(y)$. -/
theorem matrixHittingProb_eq_sum (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {x : X} (hx : x ∉ A) :
    matrixHittingProb T hT A x =
      ∑ y, ENNReal.ofReal (T x y) * matrixHittingProb T hT A y := by
  rw [matrixHittingProb_def,
    (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_eq_lintegral
      (Set.toFinite A).measurableSet MeasurableSet.empty (fun h ↦ h.elim hx id),
    IsStochasticMatrix.lintegral_toMarkovKernel hT]
  rfl

/-- **Minimal nonnegative superharmonic bound in $\mathbb{R}_{\ge 0}^\infty$**: any function
$g : X \to \mathbb{R}_{\ge 0}^\infty$ satisfying $1 \le g(x)$ on $A$ and
$\sum_y \mathrm{ofReal}(T(x, y)) g(y) \le g(x)$ outside $A$ dominates `matrixHittingProb T hT A`
everywhere. -/
theorem matrixHittingProb_le_of_superharmonic (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {g : X → ℝ≥0∞} (hone : ∀ x ∈ A, 1 ≤ g x)
    (hstep : ∀ x ∉ A, ∑ y, ENNReal.ofReal (T x y) * g y ≤ g x) (x : X) :
    matrixHittingProb T hT A x ≤ g x := by
  exact (IsStochasticMatrix.toMarkovKernel hT).ennrealHitBeforeProb_le_of_superharmonic
    (Set.toFinite A).measurableSet MeasurableSet.empty (measurable_of_countable g)
    (fun z hz ↦ hone z hz.1)
    (fun z hz ↦ by
      rw [IsStochasticMatrix.lintegral_toMarkovKernel hT]
      exact hstep z fun hzA ↦ hz (Or.inl hzA))
    x

/-- **Minimal nonnegative Dirichlet characterization in $\mathbb{R}_{\ge 0}^\infty$**:
`matrixHittingProb T hT A` is the pointwise least solution in $X \to \mathbb{R}_{\ge 0}^\infty$
to the Dirichlet system $g = 1$ on $A$ and $g(x) = \sum_y \mathrm{ofReal}(T(x, y)) g(y)$ outside
$A$. -/
theorem isLeast_matrixHittingProb (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) :
    IsLeast
      {g : X → ℝ≥0∞ |
        (∀ x ∈ A, g x = 1) ∧ ∀ x ∉ A, g x = ∑ y, ENNReal.ofReal (T x y) * g y}
      (matrixHittingProb T hT A) := by
  refine ⟨⟨fun x hx ↦ matrixHittingProb_eq_one_of_mem T hT hx,
    fun x hx ↦ matrixHittingProb_eq_sum T hT hx⟩, ?_⟩
  rintro g ⟨hgA, hgStep⟩ x
  exact matrixHittingProb_le_of_superharmonic T hT
    (fun z hz ↦ (hgA z hz).symm.le) (fun z hz ↦ (hgStep z hz).symm.le) x

/-- **Real one-step harmonic equation**: for $x \notin A$,
$p^T(x) = \sum_y T(x, y) p^T(y)$. -/
theorem realMatrixHittingProb_eq_sum (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {x : X} (hx : x ∉ A) :
    realMatrixHittingProb T hT A x =
      ∑ y, T x y * realMatrixHittingProb T hT A y := by
  have hterm : ∀ y : X, ENNReal.ofReal (T x y) * matrixHittingProb T hT A y ≠ ⊤ :=
    fun y ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (matrixHittingProb_ne_top T hT A y)
  rw [realMatrixHittingProb_eq_toReal, matrixHittingProb_eq_sum T hT hx,
    ENNReal.toReal_sum fun y _ ↦ hterm y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hT.nonneg x y), realMatrixHittingProb_eq_toReal]

/-- **Minimal nonnegative real superharmonic bound**: any nonnegative function
$g : X \to \mathbb{R}$ satisfying $1 \le g(x)$ on $A$ and $\sum_y T(x, y) g(y) \le g(x)$ outside
$A$ dominates `realMatrixHittingProb T hT A` everywhere. -/
theorem realMatrixHittingProb_le_of_superharmonic (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {g : X → ℝ} (hnonneg : ∀ x, 0 ≤ g x) (hone : ∀ x ∈ A, 1 ≤ g x)
    (hstep : ∀ x ∉ A, ∑ y, T x y * g y ≤ g x) (x : X) :
    realMatrixHittingProb T hT A x ≤ g x := by
  have hle : matrixHittingProb T hT A x ≤ ENNReal.ofReal (g x) := by
    refine matrixHittingProb_le_of_superharmonic T hT (g := fun z ↦ ENNReal.ofReal (g z))
      (fun z hz ↦ ENNReal.one_le_ofReal.mpr (hone z hz)) (fun z hz ↦ ?_) x
    have hmul : ∀ y : X, ENNReal.ofReal (T z y) * ENNReal.ofReal (g y) =
        ENNReal.ofReal (T z y * g y) := fun y ↦
      (ENNReal.ofReal_mul (hT.nonneg z y)).symm
    simp_rw [hmul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hT.nonneg z y) (hnonneg y)]
    exact ENNReal.ofReal_le_ofReal (hstep z hz)
  calc realMatrixHittingProb T hT A x
      = (matrixHittingProb T hT A x).toReal := realMatrixHittingProb_eq_toReal T hT A x
    _ ≤ (ENNReal.ofReal (g x)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = g x := ENNReal.toReal_ofReal (hnonneg x)

/-- **Minimal nonnegative Dirichlet characterization in $\mathbb{R}$**:
`realMatrixHittingProb T hT A` is the pointwise least nonnegative solution in $X \to \mathbb{R}$
to the Dirichlet system $g = 1$ on $A$ and $g(x) = \sum_y T(x, y) g(y)$ outside $A$. -/
theorem isLeast_realMatrixHittingProb (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) :
    IsLeast
      {g : X → ℝ |
        (∀ x, 0 ≤ g x) ∧ (∀ x ∈ A, g x = 1) ∧ ∀ x ∉ A, g x = ∑ y, T x y * g y}
      (realMatrixHittingProb T hT A) := by
  refine ⟨⟨fun x ↦ realMatrixHittingProb_nonneg T hT A x,
    fun x hx ↦ realMatrixHittingProb_eq_one_of_mem T hT hx,
    fun x hx ↦ realMatrixHittingProb_eq_sum T hT hx⟩, ?_⟩
  rintro g ⟨hg_nn, hgA, hgStep⟩ x
  exact realMatrixHittingProb_le_of_superharmonic T hT hg_nn
    (fun z hz ↦ (hgA z hz).symm.le) (fun z hz ↦ (hgStep z hz).symm.le) x

/-- Vanishing of `matrixHittingProb T hT A x` is equivalent to vanishing of every $n$-step kernel
transition mass `(IsStochasticMatrix.toMarkovKernel hT ^ n) x A`. -/
theorem matrixHittingProb_eq_zero_iff_forall_kernel_pow_eq_zero (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixHittingProb T hT A x = 0 ↔
      ∀ n : ℕ, (IsStochasticMatrix.toMarkovKernel hT ^ n) x A = 0 := by
  set P := markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hcoord : ∀ n : ℕ,
      P ((fun ω : ℕ → X ↦ ω n) ⁻¹' A) = (IsStochasticMatrix.toMarkovKernel hT ^ n) x A :=
    fun n ↦ by
      rw [← Measure.map_apply (measurable_pi_apply n) hA,
        Measure.markovChainLaw_map_eval,
        Measure.dirac_bind (IsStochasticMatrix.toMarkovKernel hT ^ n).measurable]
  have hunion : {ω : ℕ → X | hittingAfter (fun k ω ↦ ω k) A 0 ω ≠ ⊤} =
      ⋃ n : ℕ, (fun ω : ℕ → X ↦ ω n) ⁻¹' A := by
    ext ω
    simp [hittingAfter_eq_top_iff]
  rw [matrixHittingProb_eq_markovChainLaw, hunion]
  refine ⟨fun hzero n ↦ ?_, fun hzero ↦ measure_iUnion_null fun n ↦ (hcoord n).trans (hzero n)⟩
  rw [← hcoord n]
  exact le_antisymm ((measure_mono (Set.subset_iUnion _ n)).trans hzero.le) bot_le

/-- Vanishing of `matrixHittingProb T hT A x` is equivalent to vanishing of every $n$-step matrix
entry `((T ^ n) *ᵥ A.indicator 1) x`. -/
theorem matrixHittingProb_eq_zero_iff_forall_pow_mulVec_eq_zero [DecidableEq X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixHittingProb T hT A x = 0 ↔ ∀ n : ℕ, ((T ^ n) *ᵥ A.indicator 1) x = 0 := by
  rw [matrixHittingProb_eq_zero_iff_forall_kernel_pow_eq_zero]
  refine forall_congr' fun n ↦ ?_
  rw [IsStochasticMatrix.toMarkovKernel_pow_apply_eq_ENNReal_ofReal hT n A x,
    ENNReal.ofReal_eq_zero]
  refine ⟨fun hle ↦ le_antisymm hle ?_, fun h0 ↦ h0.le⟩
  rw [mulVec, dotProduct]
  refine Finset.sum_nonneg fun y _ ↦
    mul_nonneg ((IsStochasticMatrix.matrixPow hT n).nonneg x y) ?_
  by_cases hy : y ∈ A <;> simp [hy]

end DirichletAndReachability

/-! ### 3. Lower and Upper Credal Hitting Probabilities -/

section CredalHittingProbDefs

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The **lower hitting probability** $\underline{p}_A^{\mathcal{T}}(x) = \inf_{T \in
\mathcal{T}} p^T(x) \in [0, 1]$ across a credal set $\mathcal{T}$ of row-stochastic matrices. -/
noncomputable def lowerHittingProb (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ≥0∞ :=
  ⨅ T : 𝒯, matrixHittingProb T.1 (h𝒯 T.1 T.2) A x

/-- The **upper hitting probability** $\overline{p}_A^{\mathcal{T}}(x) = \sup_{T \in
\mathcal{T}} p^T(x) \in [0, 1]$ across a credal set $\mathcal{T}$ of row-stochastic matrices. -/
noncomputable def upperHittingProb (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ≥0∞ :=
  ⨆ T : 𝒯, matrixHittingProb T.1 (h𝒯 T.1 T.2) A x

/-- The real-valued **lower hitting probability** $\inf_{T \in \mathcal{T}}
\mathrm{toReal}(p^T(x))$. -/
noncomputable def realLowerHittingProb (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ :=
  sInf (Set.range fun T : 𝒯 ↦ realMatrixHittingProb T.1 (h𝒯 T.1 T.2) A x)

/-- The real-valued **upper hitting probability** $\sup_{T \in \mathcal{T}}
\mathrm{toReal}(p^T(x))$. -/
noncomputable def realUpperHittingProb (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ :=
  sSup (Set.range fun T : 𝒯 ↦ realMatrixHittingProb T.1 (h𝒯 T.1 T.2) A x)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.lowerHittingProb`. -/
lemma lowerHittingProb_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerHittingProb 𝒯 h𝒯 A x = ⨅ T : 𝒯, matrixHittingProb T.1 (h𝒯 T.1 T.2) A x := by rfl

/-- Definitional expansion of `PaperLib.ProbabilityTheory.upperHittingProb`. -/
lemma upperHittingProb_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    upperHittingProb 𝒯 h𝒯 A x = ⨆ T : 𝒯, matrixHittingProb T.1 (h𝒯 T.1 T.2) A x := by rfl

/-- Definitional expansion of `PaperLib.ProbabilityTheory.realLowerHittingProb`. -/
lemma realLowerHittingProb_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realLowerHittingProb 𝒯 h𝒯 A x =
      sInf (Set.range fun T : 𝒯 ↦ realMatrixHittingProb T.1 (h𝒯 T.1 T.2) A x) := by rfl

/-- Definitional expansion of `PaperLib.ProbabilityTheory.realUpperHittingProb`. -/
lemma realUpperHittingProb_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realUpperHittingProb 𝒯 h𝒯 A x =
      sSup (Set.range fun T : 𝒯 ↦ realMatrixHittingProb T.1 (h𝒯 T.1 T.2) A x) := by rfl

/-- `lowerHittingProb` bounds `matrixHittingProb` from below for every member
$T \in \mathcal{T}$. -/
lemma lowerHittingProb_le_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (hT_st : IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerHittingProb 𝒯 h𝒯 A x ≤ matrixHittingProb T hT_st A x := by
  rw [lowerHittingProb_def]
  exact iInf_le_of_le ⟨T, hT⟩ le_rfl

/-- `upperHittingProb` bounds `matrixHittingProb` from above for every member
$T \in \mathcal{T}$. -/
lemma le_upperHittingProb_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (hT_st : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixHittingProb T hT_st A x ≤ upperHittingProb 𝒯 h𝒯 A x := by
  rw [upperHittingProb_def]
  exact le_iSup_of_le ⟨T, hT⟩ le_rfl

/-- On any nonempty credal set, `lowerHittingProb` is at most `1`. -/
lemma lowerHittingProb_le_one {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerHittingProb 𝒯 h𝒯 A x ≤ 1 := by
  obtain ⟨T, hT⟩ := hne
  exact (lowerHittingProb_le_of_mem h𝒯 hT (h𝒯 T hT) A x).trans
    (matrixHittingProb_le_one T (h𝒯 T hT) A x)

/-- `upperHittingProb` is always at most `1`. -/
lemma upperHittingProb_le_one {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    upperHittingProb 𝒯 h𝒯 A x ≤ 1 := by
  rw [upperHittingProb_def]
  exact iSup_le fun T ↦ matrixHittingProb_le_one T.1 (h𝒯 T.1 T.2) A x

/-- On any nonempty credal set, `lowerHittingProb` is finite (`≠ ⊤`). -/
lemma lowerHittingProb_ne_top {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerHittingProb 𝒯 h𝒯 A x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (lowerHittingProb_le_one hne h𝒯 A x)

/-- `upperHittingProb` is always finite (`≠ ⊤`). -/
lemma upperHittingProb_ne_top {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    upperHittingProb 𝒯 h𝒯 A x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (upperHittingProb_le_one h𝒯 A x)

/-- On a nonempty credal set, `lowerHittingProb 𝒯 h𝒯 A x = 1` if and only if every member
$T \in \mathcal{T}$ has `matrixHittingProb T hT A x = 1`. -/
theorem lowerHittingProb_eq_one_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerHittingProb 𝒯 h𝒯 A x = 1 ↔
      ∀ T ∈ 𝒯, ∀ hT : IsStochasticMatrix T, matrixHittingProb T hT A x = 1 := by
  have : Nonempty 𝒯 := hne.to_subtype
  refine ⟨fun h1 T hT_mem hT ↦ ?_, fun hall ↦ ?_⟩
  · exact le_antisymm (matrixHittingProb_le_one T hT A x)
      (h1.symm.le.trans (lowerHittingProb_le_of_mem h𝒯 hT_mem hT A x))
  · rw [lowerHittingProb_def]
    have hfun : (fun T : 𝒯 ↦ matrixHittingProb T.1 (h𝒯 T.1 T.2) A x) = fun _ ↦ 1 :=
      funext fun T ↦ hall T.1 T.2 (h𝒯 T.1 T.2)
    rw [hfun, iInf_const]

/-- Bridge between `(lowerHittingProb 𝒯 h𝒯 A x).toReal` and `realLowerHittingProb 𝒯 h𝒯 A x` on a
nonempty credal set. -/
theorem lowerHittingProb_toReal_eq_realLowerHittingProb {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    (lowerHittingProb 𝒯 h𝒯 A x).toReal = realLowerHittingProb 𝒯 h𝒯 A x := by
  have : Nonempty 𝒯 := hne.to_subtype
  rw [lowerHittingProb_def,
    ENNReal.toReal_iInf (fun T : 𝒯 ↦ matrixHittingProb_ne_top T.1 (h𝒯 T.1 T.2) A x),
    realLowerHittingProb_def, sInf_range]
  simp_rw [← realMatrixHittingProb_eq_toReal]

/-- Bridge between `(upperHittingProb 𝒯 h𝒯 A x).toReal` and `realUpperHittingProb 𝒯 h𝒯 A x` on a
nonempty credal set. -/
theorem upperHittingProb_toReal_eq_realUpperHittingProb {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    (upperHittingProb 𝒯 h𝒯 A x).toReal = realUpperHittingProb 𝒯 h𝒯 A x := by
  have : Nonempty 𝒯 := hne.to_subtype
  rw [upperHittingProb_def,
    ENNReal.toReal_iSup (fun T : 𝒯 ↦ matrixHittingProb_ne_top T.1 (h𝒯 T.1 T.2) A x),
    realUpperHittingProb_def, sSup_range]
  simp_rw [← realMatrixHittingProb_eq_toReal]

/-- `realLowerHittingProb 𝒯 h𝒯 A x = 1` if and only if `lowerHittingProb 𝒯 h𝒯 A x = 1`. -/
theorem realLowerHittingProb_eq_one_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realLowerHittingProb 𝒯 h𝒯 A x = 1 ↔ lowerHittingProb 𝒯 h𝒯 A x = 1 := by
  rw [← lowerHittingProb_toReal_eq_realLowerHittingProb hne h𝒯 A x, ENNReal.toReal_eq_one_iff]

/-- `realUpperHittingProb 𝒯 h𝒯 A x = 1` if and only if `upperHittingProb 𝒯 h𝒯 A x = 1`. -/
theorem realUpperHittingProb_eq_one_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realUpperHittingProb 𝒯 h𝒯 A x = 1 ↔ upperHittingProb 𝒯 h𝒯 A x = 1 := by
  rw [← upperHittingProb_toReal_eq_realUpperHittingProb hne h𝒯 A x, ENNReal.toReal_eq_one_iff]

/-- `realLowerHittingProb 𝒯 h𝒯 A x = 0` if and only if `lowerHittingProb 𝒯 h𝒯 A x = 0`. -/
theorem realLowerHittingProb_eq_zero_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realLowerHittingProb 𝒯 h𝒯 A x = 0 ↔ lowerHittingProb 𝒯 h𝒯 A x = 0 := by
  rw [← lowerHittingProb_toReal_eq_realLowerHittingProb hne h𝒯 A x, ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (lowerHittingProb_ne_top hne h𝒯 A x)

/-- `realUpperHittingProb 𝒯 h𝒯 A x = 0` if and only if `upperHittingProb 𝒯 h𝒯 A x = 0`. -/
theorem realUpperHittingProb_eq_zero_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realUpperHittingProb 𝒯 h𝒯 A x = 0 ↔ upperHittingProb 𝒯 h𝒯 A x = 0 := by
  rw [← upperHittingProb_toReal_eq_realUpperHittingProb hne h𝒯 A x, ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (upperHittingProb_ne_top h𝒯 A x)

/-- Starting inside $A$, `lowerHittingProb 𝒯 h𝒯 A x = 1` on any nonempty credal set. -/
@[simp, grind =]
lemma lowerHittingProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    lowerHittingProb 𝒯 h𝒯 A x = 1 :=
  (lowerHittingProb_eq_one_iff hne h𝒯 A x).mpr fun T _ hT ↦ matrixHittingProb_eq_one_of_mem T hT hx

/-- Starting inside $A$, `upperHittingProb 𝒯 h𝒯 A x = 1` on any nonempty credal set. -/
@[simp, grind =]
lemma upperHittingProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    upperHittingProb 𝒯 h𝒯 A x = 1 := by
  obtain ⟨T, hT⟩ := hne
  exact le_antisymm (upperHittingProb_le_one h𝒯 A x)
    ((matrixHittingProb_eq_one_of_mem T (h𝒯 T hT) hx).symm.le.trans
      (le_upperHittingProb_of_mem h𝒯 hT (h𝒯 T hT) A x))

/-- Starting inside $A$, `realLowerHittingProb 𝒯 h𝒯 A x = 1` on any nonempty credal set. -/
@[simp, grind =]
lemma realLowerHittingProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    realLowerHittingProb 𝒯 h𝒯 A x = 1 :=
  (realLowerHittingProb_eq_one_iff hne h𝒯 A x).mpr (lowerHittingProb_eq_one_of_mem hne h𝒯 hx)

/-- Starting inside $A$, `realUpperHittingProb 𝒯 h𝒯 A x = 1` on any nonempty credal set. -/
@[simp, grind =]
lemma realUpperHittingProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    realUpperHittingProb 𝒯 h𝒯 A x = 1 :=
  (realUpperHittingProb_eq_one_iff hne h𝒯 A x).mpr (upperHittingProb_eq_one_of_mem hne h𝒯 hx)

end CredalHittingProbDefs

/-! ### 4. Pre-Hit Reachability and Hitting Time–Probability Equivalence -/

section PreHitReachabilityAndEquivalence

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The set of states $y \in X$ reachable from $x$ at some step $n \in \mathbb{N}$ without having
entered $A$ strictly before time $n$, i.e. with
$0 < \mathbb{P}_x^T(n \le \tau_A \wedge X_n = y)$. -/
def preHitReachableStates (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) : Set X :=
  {y : X | ∃ n : ℕ, 0 < markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
    {ω | (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω ∧ ω n = y}}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.preHitReachableStates`. -/
lemma preHitReachableStates_def (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    preHitReachableStates T hT A x =
      {y : X | ∃ n : ℕ, 0 < markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
        {ω | (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω ∧ ω n = y}} := by rfl

/-- Every starting state $x$ belongs to `preHitReachableStates T hT A x` (witnessed at $n = 0$). -/
theorem mem_preHitReachableStates_self (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    x ∈ preHitReachableStates T hT A x := by
  refine ⟨0, ?_⟩
  have hset : {ω : ℕ → X | ((0 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω ∧
      ω 0 = x} = (fun ω : ℕ → X ↦ ω 0) ⁻¹' {x} := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
    markovChainLaw_map_eval_zero, Measure.dirac_apply' x (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x)]
  exact zero_lt_one

private lemma ae_imp_mem_preHitReachableStates (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) (n : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT),
      (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω →
        ω n ∈ preHitReachableStates T hT A x := by
  classical
  rw [ae_iff]
  have hsub : {ω : ℕ → X | ¬ ((n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω →
      ω n ∈ preHitReachableStates T hT A x)} =
      ⋃ y ∈ (Finset.univ.filter fun y ↦ y ∉ preHitReachableStates T hT A x),
        {ω : ℕ → X | (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω ∧ ω n = y} := by
    ext ω
    simp
  rw [hsub]
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
  refine Finset.sum_nonpos fun y hy ↦ ?_
  have hy_not : y ∉ preHitReachableStates T hT A x := (Finset.mem_filter.mp hy).2
  by_contra hlt
  push Not at hlt
  exact hy_not ⟨n, hlt⟩

/-- If `matrixHittingProb T hT A x = 1`, then every state $y \in \mathrm{preHitReachableStates}$
also satisfies `matrixHittingProb T hT A y = 1`. -/
theorem matrixHittingProb_eq_one_of_mem_preHitReachableStates (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x y : X}
    (hx : matrixHittingProb T hT A x = 1) (hy : y ∈ preHitReachableStates T hT A x) :
    matrixHittingProb T hT A y = 1 := by
  obtain ⟨n, hn⟩ := hy
  set P := markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
  set E : Set (ℕ → X) :=
    {ω | (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω ∧ ω n = y}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hτ_meas : Measurable (hittingAfter (fun k (ω' : ℕ → X) ↦ ω' k) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hE_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ X) n] E := by
    have h1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ X) n]
        {ω : ℕ → X | (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω} := by
      simpa only [Nat.cast_withTop] using
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter
          (n := 0) hA).measurableSet_ge_of_countable n
    have h2 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ X) n]
        {ω : ℕ → X | ω n = y} :=
      Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) n (measurableSet_singleton y)
    exact h1.inter h2
  obtain ⟨C, hC, hCE⟩ := (Filtration.piLE_eq_comap_prefix (α := X) n) ▸ hE_pi
  have hB_meas : MeasurableSet {ω : ℕ → X | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤} :=
    hτ_meas (measurableSet_singleton ⊤)
  have hB_compl : MeasurableSet {ω : ℕ → X | hittingAfter (fun k ω' ↦ ω' k) A 0 ω ≠ ⊤} :=
    hB_meas.compl
  have htop_zero : P {ω | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤} = 0 := by
    have hcompl : {ω : ℕ → X | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤} =
        {ω : ℕ → X | hittingAfter (fun k ω' ↦ ω' k) A 0 ω ≠ ⊤}ᶜ := by
      ext ω
      simp
    rw [hcompl, prob_compl_eq_zero_iff hB_compl]
    exact (matrixHittingProb_eq_markovChainLaw T hT A x).symm.trans hx
  have hsub : E ∩ (shift X)^[n] ⁻¹' {ω | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤} ⊆
      {ω | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤} := by
    intro ω ⟨hωE, hωS⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hωE hωS ⊢
    rw [hittingAfter_eq_top_iff] at hωS ⊢
    intro j _
    by_cases hjn : j < n
    · exact notMem_of_lt_hittingAfter (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hjn) hωE.1)
        (Nat.zero_le j)
    · have hjeq : j = n + (j - n) := by omega
      rw [hjeq]
      simpa [shift_iterate_apply, Nat.add_comm] using hωS (j - n) (Nat.zero_le _)
  have hprod_zero : P E * (1 - matrixHittingProb T hT A y) = 0 := by
    have hmap : ((P.restrict E).map fun ω ↦ ω n) = P E • Measure.dirac y := by
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply n) hs, Measure.restrict_apply
        (hs.preimage (measurable_pi_apply n)), smul_apply, smul_eq_mul,
        Measure.dirac_apply' y hs]
      by_cases hys : y ∈ s
      · have hinter : (fun ω : ℕ → X ↦ ω n) ⁻¹' s ∩ E = E :=
          Set.inter_eq_right.mpr fun ω hω ↦ by simpa [hω.2] using hys
        rw [hinter, Set.indicator_of_mem hys, Pi.one_apply, mul_one]
      · have hinter : (fun ω : ℕ → X ↦ ω n) ⁻¹' s ∩ E = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro h1 h2
          exact hys (h2.2 ▸ h1)
        rw [hinter, Set.indicator_of_notMem hys, measure_empty, mul_zero]
    have hshift : P (E ∩ (shift X)^[n] ⁻¹' {ω | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤}) =
        P E * (1 - matrixHittingProb T hT A y) := by
      rw [Set.inter_comm, ← Measure.restrict_apply (hB_meas.preimage (measurable_shift_iterate n)),
        ← Measure.map_apply (measurable_shift_iterate n) hB_meas, ← hCE,
        Measure.markovChainLaw_restrict_map_shift_iterate
          (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT) n hC,
        hCE, hmap, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hB_meas
          (IsStochasticMatrix.toMarkovKernel hT).markovChainKernel.measurable.aemeasurable,
        lintegral_smul_measure,
        lintegral_dirac' y
          ((IsStochasticMatrix.toMarkovKernel hT).markovChainKernel.measurable_coe hB_meas),
        Kernel.markovChainKernel_apply, smul_eq_mul]
      congr 1
      have hcompl : {ω : ℕ → X | hittingAfter (fun k ω' ↦ ω' k) A 0 ω = ⊤} =
          {ω | hittingAfter (fun k ω' ↦ ω' k) A 0 ω ≠ ⊤}ᶜ := by
        ext ω
        simp
      rw [hcompl, prob_compl_eq_one_sub hB_compl,
        ← matrixHittingProb_eq_markovChainLaw T hT A y]
    exact hshift.symm.trans (le_antisymm ((measure_mono hsub).trans htop_zero.le) bot_le)
  have hsub1 : 1 - matrixHittingProb T hT A y = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left hn.ne'
  exact le_antisymm (matrixHittingProb_le_one T hT A y) (tsub_eq_zero_iff_le.mp hsub1)

/-- Uniform block-threshold bound for the tail probability $\mathbb{P}_x^T(\tau_A \ge k m) \le q^k$
whenever $\mathbb{P}_y^T(\tau_A \ge m) \le q$ holds for every
$y \in \mathrm{preHitReachableStates}(T, A, x)$. -/
theorem tail_mul_le_pow_of_preHitReachableStates (T : Matrix X X ℝ) (hT : IsStochasticMatrix T)
    {A : Set X} {x : X} {m : ℕ} {q : ℝ≥0∞}
    (hq : ∀ y ∈ preHitReachableStates T hT A x,
      markovChainLaw (Measure.dirac y) (IsStochasticMatrix.toMarkovKernel hT)
        {ω | (m : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω} ≤ q)
    (k : ℕ) :
    markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
      {ω | ((k * m : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω} ≤ q ^ k := by
  set P := markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
  set τ := hittingAfter (fun k (ω' : ℕ → X) ↦ ω' k) A 0
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ X)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : (k + 1) * m = k * m + m := Nat.succ_mul k m
    rw [hsucc, pow_succ]
    set Em : Set (ℕ → X) := {ω | ((k * m : ℕ) : WithTop ℕ) ≤ τ ω}
    set Bn : Set (ℕ → X) := {ω | (m : WithTop ℕ) ≤ τ ω}
    set Hmn : Set (ℕ → X) := {ω | ((k * m + m : ℕ) : WithTop ℕ) ≤ τ ω}
    have hEm_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ X) (k * m)] Em := by
      dsimp only [Em]
      simpa only [Nat.cast_withTop] using hτ.measurableSet_ge_of_countable (k * m)
    have hEm : MeasurableSet Em := Filtration.le _ (k * m) _ hEm_pi
    have hBn : MeasurableSet Bn :=
      Filtration.le _ m _ (by
        dsimp only [Bn]
        simpa only [Nat.cast_withTop] using hτ.measurableSet_ge_of_countable m)
    obtain ⟨C, hC, hCE⟩ := (Filtration.piLE_eq_comap_prefix (α := X) (k * m)) ▸ hEm_pi
    have hsub : Hmn ⊆ (shift X)^[k * m] ⁻¹' Bn ∩ Em := by
      intro ω hω
      refine ⟨?_, le_trans (WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)) hω⟩
      rw [Set.mem_preimage]
      change (m : WithTop ℕ) ≤ hittingAfter (fun j ω' ↦ ω' j) A 0 ((shift X)^[k * m] ω)
      by_contra! hlt
      rw [← WithTop.coe_natCast, hittingAfter_lt_iff] at hlt
      obtain ⟨j, ⟨_, hjm⟩, hjA⟩ := hlt
      simp only [Nat.cast_id] at hjm
      have hhit : hittingAfter (fun r ω' ↦ ω' r) A 0 ω ≤ ((k * m + j : ℕ) : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le _) (by
          simpa [shift_iterate_apply, Nat.add_comm] using hjA)
      have hle : k * m + m ≤ k * m + j := WithTop.coe_le_coe.mp (hω.trans hhit)
      omega
    calc P Hmn
        ≤ P ((shift X)^[k * m] ⁻¹' Bn ∩ Em) := measure_mono hsub
      _ = (P.restrict Em) ((shift X)^[k * m] ⁻¹' Bn) :=
          (Measure.restrict_apply (hBn.preimage (measurable_shift_iterate (k * m)))).symm
      _ = ((P.restrict Em).map (shift X)^[k * m]) Bn :=
          (Measure.map_apply (measurable_shift_iterate (k * m)) hBn).symm
      _ = (markovChainLaw ((P.restrict Em).map fun ω ↦ ω (k * m))
            (IsStochasticMatrix.toMarkovKernel hT)) Bn := by
          rw [← hCE, Measure.markovChainLaw_restrict_map_shift_iterate
            (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT) (k * m) hC]
      _ = ∫⁻ y, (IsStochasticMatrix.toMarkovKernel hT).markovChainKernel y Bn
            ∂((P.restrict Em).map fun ω ↦ ω (k * m)) := by
          rw [Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hBn
              (IsStochasticMatrix.toMarkovKernel hT).markovChainKernel.measurable.aemeasurable]
      _ = ∫⁻ ω in Em,
            (IsStochasticMatrix.toMarkovKernel hT).markovChainKernel (ω (k * m)) Bn ∂P :=
          MeasureTheory.lintegral_map
            ((IsStochasticMatrix.toMarkovKernel hT).markovChainKernel.measurable_coe hBn)
            (measurable_pi_apply (k * m))
      _ ≤ ∫⁻ _ in Em, q ∂P := by
          refine setLIntegral_mono_ae (measurable_const.aemeasurable) ?_
          filter_upwards [ae_imp_mem_preHitReachableStates T hT A x (k * m)] with ω hω hEmω
          rw [Kernel.markovChainKernel_apply]
          exact hq (ω (k * m)) (hω hEmω)
      _ = q * P Em := MeasureTheory.setLIntegral_const Em q
      _ = P Em * q := mul_comm q (P Em)
      _ ≤ q ^ k * q := mul_le_mul_left ih q

/-- Finite mean hitting time (`≠ ⊤`) implies unit hitting probability
`matrixHittingProb T hT A x = 1`. -/
theorem matrixHittingProb_eq_one_of_matrixMeanHittingTime_ne_top (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hmean : matrixMeanHittingTime T hT A x ≠ ⊤) :
    matrixHittingProb T hT A x = 1 := by
  rw [matrixHittingProb_eq_markovChainLaw]
  rw [matrixMeanHittingTime_def] at hmean
  exact (IsStochasticMatrix.toMarkovKernel hT).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    (Set.toFinite A).measurableSet hmean

/-- Finite mean hitting time (`< ⊤`) implies unit hitting probability
`matrixHittingProb T hT A x = 1`. -/
theorem matrixHittingProb_eq_one_of_matrixMeanHittingTime_lt_top (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hmean : matrixMeanHittingTime T hT A x < ⊤) :
    matrixHittingProb T hT A x = 1 :=
  matrixHittingProb_eq_one_of_matrixMeanHittingTime_ne_top T hT hmean.ne

/-- Finite mean hitting time (`< ⊤`) implies unit real hitting probability
`realMatrixHittingProb T hT A x = 1`. -/
theorem realMatrixHittingProb_eq_one_of_matrixMeanHittingTime_lt_top (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hmean : matrixMeanHittingTime T hT A x < ⊤) :
    realMatrixHittingProb T hT A x = 1 :=
  (realMatrixHittingProb_eq_one_iff T hT A x).mpr
    (matrixHittingProb_eq_one_of_matrixMeanHittingTime_lt_top T hT hmean)

/-- On a finite state space $X$, unit hitting probability `matrixHittingProb T hT A x = 1` implies
finite mean hitting time `matrixMeanHittingTime T hT A x ≠ ⊤`. -/
theorem matrixMeanHittingTime_ne_top_of_matrixHittingProb_eq_one (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hprob : matrixHittingProb T hT A x = 1) :
    matrixMeanHittingTime T hT A x ≠ ⊤ := by
  have hreach_prob : ∀ y ∈ preHitReachableStates T hT A x, matrixHittingProb T hT A y = 1 :=
    fun y hy ↦ matrixHittingProb_eq_one_of_mem_preHitReachableStates T hT hprob hy
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hτ_meas : Measurable (hittingAfter (fun k (ω' : ℕ → X) ↦ ω' k) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hex_m : ∀ y ∈ preHitReachableStates T hT A x, ∃ m : ℕ,
      markovChainLaw (Measure.dirac y) (IsStochasticMatrix.toMarkovKernel hT)
        {ω | (m : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω} ≤ (2 : ℝ≥0∞)⁻¹ := by
    intro y hy
    set Py := markovChainLaw (Measure.dirac y) (IsStochasticMatrix.toMarkovKernel hT)
    let E : ℕ → Set (ℕ → X) :=
      fun n ↦ {ω | (n : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω}
    have hEm : ∀ n, MeasurableSet (E n) :=
      fun n ↦ (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage hτ_meas
    have hInter : (⋂ n : ℕ, E n) =
        {ω | hittingAfter (fun k ω' ↦ ω' k) A 0 ω ≠ ⊤}ᶜ := by
      ext ω
      simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
      induction hittingAfter (fun k ω' ↦ ω' k) A 0 ω using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        simp only [WithTop.coe_ne_top, iff_false, not_forall, not_le]
        exact ⟨k + 1, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)⟩
    have hB_compl : MeasurableSet {ω : ℕ → X | hittingAfter (fun k ω' ↦ ω' k) A 0 ω ≠ ⊤} :=
      (hτ_meas (measurableSet_singleton ⊤)).compl
    have hnull : Py (⋂ n : ℕ, E n) = 0 := by
      rw [hInter, prob_compl_eq_zero_iff hB_compl]
      exact (matrixHittingProb_eq_markovChainLaw T hT A y).symm.trans (hreach_prob y hy)
    have hE_anti : Antitone E := fun i j hij ω hω ↦
      le_trans (WithTop.coe_le_coe.mpr hij) hω
    have htend : Filter.Tendsto (fun n ↦ Py (E n)) Filter.atTop (nhds 0) := by
      rw [← hnull]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hEm n).nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top Py (E 0)⟩
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
    rw [tendsto_order] at htend
    have hev := htend.2 (2 : ℝ≥0∞)⁻¹ hpos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m, hm⟩ := hev
    exact ⟨m, (hm m le_rfl).le⟩
  classical
  choose m hm using fun y : preHitReachableStates T hT A x ↦ hex_m y.1 y.2
  let Rfin : Finset (preHitReachableStates T hT A x) := Finset.univ
  let M : ℕ := 1 + Rfin.sup m
  have hM_pos : 0 < M := by omega
  have hM_bound : ∀ y ∈ preHitReachableStates T hT A x,
      markovChainLaw (Measure.dirac y) (IsStochasticMatrix.toMarkovKernel hT)
        {ω | (M : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω} ≤ (2 : ℝ≥0∞)⁻¹ := by
    intro y hy
    have hle_m : m ⟨y, hy⟩ ≤ M :=
      (Finset.le_sup (f := m) (Finset.mem_univ ⟨y, hy⟩)).trans (Nat.le_add_left _ _)
    refine (measure_mono fun ω hω ↦ ?_).trans (hm ⟨y, hy⟩)
    exact le_trans (WithTop.coe_le_coe.mpr hle_m) hω
  have hgeom_sum : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  rw [matrixMeanHittingTime_def, Kernel.meanSetHittingTime_def]
  have hblock := lintegral_toENNReal_le_mul_tsum_measure_ge_mul
    (markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)) hτ_meas hM_pos
  have hseries : ∑' k : ℕ, markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT)
      {ω | ((k * M : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω' ↦ ω' k) A 0 ω} ≤
      ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k :=
    tsum_le_tsum fun k ↦ tail_mul_le_pow_of_preHitReachableStates T hT hM_bound k
  have hlt : ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω' ↦ ω' n) A 0 ω)
      ∂markovChainLaw (Measure.dirac x) (IsStochasticMatrix.toMarkovKernel hT) < ⊤ :=
    hblock.trans_lt ((mul_le_mul_right hseries (M : ℝ≥0∞)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) hgeom_sum))
  exact hlt.ne

/-- On a finite state space $X$, unit hitting probability `matrixHittingProb T hT A x = 1` implies
finite mean hitting time `matrixMeanHittingTime T hT A x < ⊤`. -/
theorem matrixMeanHittingTime_lt_top_of_matrixHittingProb_eq_one (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hprob : matrixHittingProb T hT A x = 1) :
    matrixMeanHittingTime T hT A x < ⊤ :=
  lt_top_iff_ne_top.mpr (matrixMeanHittingTime_ne_top_of_matrixHittingProb_eq_one T hT hprob)

/-- On a finite state space $X$, unit real hitting probability `realMatrixHittingProb T hT A x = 1`
implies finite mean hitting time `matrixMeanHittingTime T hT A x < ⊤`. -/
theorem matrixMeanHittingTime_lt_top_of_realMatrixHittingProb_eq_one (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hprob : realMatrixHittingProb T hT A x = 1) :
    matrixMeanHittingTime T hT A x < ⊤ :=
  matrixMeanHittingTime_lt_top_of_matrixHittingProb_eq_one T hT
    ((realMatrixHittingProb_eq_one_iff T hT A x).mp hprob)

/-- **Equivalence between finite mean hitting time and unit `ℝ≥0∞` hitting probability** on a
finite state space $X$: $\mathbb{E}_x^T[\tau_A] < \infty \iff p^T(x) = 1$. -/
theorem matrixMeanHittingTime_lt_top_iff_matrixHittingProb_eq_one (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixMeanHittingTime T hT A x < ⊤ ↔ matrixHittingProb T hT A x = 1 :=
  ⟨matrixHittingProb_eq_one_of_matrixMeanHittingTime_lt_top T hT,
    matrixMeanHittingTime_lt_top_of_matrixHittingProb_eq_one T hT⟩

/-- **Equivalence between finite mean hitting time and unit real hitting probability** on a
finite state space $X$: $\mathbb{E}_x^T[\tau_A] < \infty \iff p^T(x) = 1$. -/
theorem matrixMeanHittingTime_lt_top_iff_realMatrixHittingProb_eq_one (T : Matrix X X ℝ)
    (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixMeanHittingTime T hT A x < ⊤ ↔ realMatrixHittingProb T hT A x = 1 :=
  (matrixMeanHittingTime_lt_top_iff_matrixHittingProb_eq_one T hT A x).trans
    (realMatrixHittingProb_eq_one_iff T hT A x).symm

end PreHitReachabilityAndEquivalence

end PaperLib.ProbabilityTheory
