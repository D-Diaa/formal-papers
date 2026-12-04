module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.RandomWalk.SymmetricLazyWalk

/-!
# One-Dimensional Lazy Sinai Random Walk in a Random Environment

Foundational definitions and algebraic, analytic, and measure-theoretic identities for
one-dimensional lazy nearest-neighbor random walks in i.i.d. uniformly elliptic recurrent
random environments (Sinai environments), rescaled transition kernels, lattice finite-difference
operators, symmetric recurrence criteria, and an explicit non-vacuity witness under standard
Lean axioms.

## Main declarations

- `ProbabilityTheory.sinaiLogRatio`, `ProbabilityTheory.sinaiLogRatio_symm`,
  `ProbabilityTheory.sinai_prob_eq_logistic`: log-ratio and logistic inversion.
- `ProbabilityTheory.HasPiecewiseC1Density`, `ProbabilityTheory.hasPiecewiseC1Density_uniform`,
  `ProbabilityTheory.IsSinaiEnvironment`: piecewise $C^1$ densities with algebraic singularities
  and the Sinai environment predicate.
- `ProbabilityTheory.lazyRWREKernel`, `ProbabilityTheory.isMarkovKernel_lazyRWREKernel`,
  `ProbabilityTheory.lazyRWREPathLaw`, `ProbabilityTheory.isProbabilityMeasure_lazyRWREPathLaw`:
  quenched 1D lazy RWRE transition kernel and path law on `ℕ → ℤ`.
- `ProbabilityTheory.lazyRWRETransitionOp`, `ProbabilityTheory.lazyRWREGenerator`,
  `ProbabilityTheory.discreteLaplacian1D`, `ProbabilityTheory.centeredDiscreteGrad1D`,
  `ProbabilityTheory.discreteDrift`, `ProbabilityTheory.lazyRWREGenerator_eq_laplacian_add_drift`,
  `ProbabilityTheory.lazyRWRETransitionOp_eq_integral`: discrete operators and integral formula.
- `ProbabilityTheory.rescaledSinaiProb`, `ProbabilityTheory.rescaledSinaiProb_eq_tanh`,
  `ProbabilityTheory.rescaledForwardDiff`, `ProbabilityTheory.rescaledCenteredDiff`,
  `ProbabilityTheory.rescaledSecondDiff`, `ProbabilityTheory.rescaledThirdDiff`,
  `ProbabilityTheory.rescaledFourthDiff`, `ProbabilityTheory.rescaledTimeDiff`,
  `ProbabilityTheory.rescaledLazyLaplacian`, `ProbabilityTheory.timeAcceleratedWalk`,
  `ProbabilityTheory.gridFloorSpace`, `ProbabilityTheory.gridFloorTime`,
  `ProbabilityTheory.lazySymWalkKernel`, `ProbabilityTheory.lazySymWalkProb`,
  `ProbabilityTheory.rescaledDiscreteHeatKernel`: rescaled transition probabilities, lattice
  finite differences, space-time grid floor maps, and rescaled symmetric discrete heat kernel.
- `ProbabilityTheory.integral_sinaiLogRatio_eq_zero_of_symm`,
  `ProbabilityTheory.integrableOn_log_ratio_beta_symm`,
  `ProbabilityTheory.integral_log_ratio_beta_symm_eq_zero`,
  `ProbabilityTheory.exists_isSinaiEnvironment`: symmetric recurrence, Beta$(a, a)$ integrability
  and vanishing, and an explicit i.i.d. uniform witness on `ℤ → ℝ`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Sinai log-ratio and logistic inversion -/

section SinaiLogRatio

/-- The Sinai log-ratio `log ((1 - ε - p) / p)` for laziness `ε` and right-jump probability `p`. -/
noncomputable def sinaiLogRatio (ε p : ℝ) : ℝ := Real.log ((1 - ε - p) / p)

/-- Definitional expansion of `sinaiLogRatio`. -/
theorem sinaiLogRatio_def :
    sinaiLogRatio = fun ε p : ℝ ↦ Real.log ((1 - ε - p) / p) := by rfl

@[simp] theorem sinaiLogRatio_apply (ε p : ℝ) :
    sinaiLogRatio ε p = Real.log ((1 - ε - p) / p) := by rfl

/-- Reflection antisymmetry of the Sinai log-ratio around `(1 - ε) / 2`. -/
theorem sinaiLogRatio_symm (ε p : ℝ) :
    sinaiLogRatio ε (1 - ε - p) = -sinaiLogRatio ε p := by
  simp only [sinaiLogRatio_apply]
  have hsub : 1 - ε - (1 - ε - p) = p := by ring
  rw [hsub, ← Real.log_inv, inv_div]

/-- Logistic inversion identity recovering `p` from `sinaiLogRatio ε p` for `0 < p < 1 - ε`. -/
theorem sinai_prob_eq_logistic {ε p : ℝ} (hp : 0 < p) (hp' : p < 1 - ε) :
    (1 - ε) / (1 + Real.exp (sinaiLogRatio ε p)) = p := by
  have hpos : 0 < (1 - ε - p) / p := div_pos (sub_pos.mpr hp') hp
  simp only [sinaiLogRatio_apply]
  rw [Real.exp_log hpos]
  have h1 : 1 + (1 - ε - p) / p = (1 - ε) / p := by field_simp [ne_of_gt hp]; ring
  rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt (lt_trans hp hp'))]

/-- `sinaiLogRatio ε` is Borel measurable for every laziness parameter `ε`. -/
theorem measurable_sinaiLogRatio (ε : ℝ) : Measurable (sinaiLogRatio ε) := by
  rw [sinaiLogRatio_def]
  exact Real.measurable_log.comp ((measurable_const.sub measurable_id).div measurable_id)

/-- `sinaiLogRatio ε` is continuous on the open interval `(0, 1 - ε)`. -/
theorem continuousOn_sinaiLogRatio (ε : ℝ) : ContinuousOn (sinaiLogRatio ε) (Ioo 0 (1 - ε)) := by
  rw [sinaiLogRatio_def]
  intro p hp
  have hdiv : ContinuousAt (fun x : ℝ ↦ (1 - ε - x) / x) p :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id (ne_of_gt hp.1)
  have hne : (1 - ε - p) / p ≠ 0 := ne_of_gt (div_pos (sub_pos.mpr hp.2) hp.1)
  have hcomp : ContinuousAt (fun x : ℝ ↦ Real.log ((1 - ε - x) / x)) p :=
    (Real.continuousAt_log hne).comp (f := fun x : ℝ ↦ (1 - ε - x) / x) hdiv
  exact hcomp.continuousWithinAt

end SinaiLogRatio

/-! ### Piecewise `C¹` densities and Sinai random environments -/

section SinaiEnvironmentDef

/-- A measure `ν` on `ℝ` has a piecewise `C¹` density on `(a, b)` with finitely many
algebraically bounded singularities if it admits a nonnegative density `f` supported in `(a, b)`
that is `C¹` away from a finite set `S` and satisfies `|f x| + |f' x| ≤ C |x - s|^{-α}`
near each `s ∈ S`. -/
def HasPiecewiseC1Density (ν : Measure ℝ) (a b : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (S : Finset ℝ),
    ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    ContDiffOn ℝ 1 f (Ioo a b \ (S : Set ℝ)) ∧
    (∀ x ∈ Ioo a b, 0 ≤ f x) ∧
    (∀ x ∉ Ioo a b, f x = 0) ∧
    ∃ (C α : ℝ), 0 ≤ C ∧ 0 ≤ α ∧
      ∀ s ∈ S, ∃ δ > 0, ∀ x ∈ Ioo a b \ (S : Set ℝ),
        |x - s| < δ → |f x| + |deriv f x| ≤ C * |x - s| ^ (-α)

/-- Definitional expansion of `HasPiecewiseC1Density`. -/
theorem hasPiecewiseC1Density_def :
    HasPiecewiseC1Density = fun (ν : Measure ℝ) (a b : ℝ) ↦
      ∃ (f : ℝ → ℝ) (S : Finset ℝ),
        ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ContDiffOn ℝ 1 f (Ioo a b \ (S : Set ℝ)) ∧
        (∀ x ∈ Ioo a b, 0 ≤ f x) ∧
        (∀ x ∉ Ioo a b, f x = 0) ∧
        ∃ (C α : ℝ), 0 ≤ C ∧ 0 ≤ α ∧
          ∀ s ∈ S, ∃ δ > 0, ∀ x ∈ Ioo a b \ (S : Set ℝ),
            |x - s| < δ → |f x| + |deriv f x| ≤ C * |x - s| ^ (-α) := by rfl

@[simp] theorem hasPiecewiseC1Density_iff (ν : Measure ℝ) (a b : ℝ) :
    HasPiecewiseC1Density ν a b ↔
      ∃ (f : ℝ → ℝ) (S : Finset ℝ),
        ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ContDiffOn ℝ 1 f (Ioo a b \ (S : Set ℝ)) ∧
        (∀ x ∈ Ioo a b, 0 ≤ f x) ∧
        (∀ x ∉ Ioo a b, f x = 0) ∧
        ∃ (C α : ℝ), 0 ≤ C ∧ 0 ≤ α ∧
          ∀ s ∈ S, ∃ δ > 0, ∀ x ∈ Ioo a b \ (S : Set ℝ),
            |x - s| < δ → |f x| + |deriv f x| ≤ C * |x - s| ^ (-α) := by rfl

/-- The uniform probability measure on `(a, b)` for `a < b` has a piecewise `C¹` density
with empty singular set. -/
theorem hasPiecewiseC1Density_uniform {a b : ℝ} (hab : a < b) :
    HasPiecewiseC1Density
      (volume.withDensity fun x ↦
        ENNReal.ofReal (Set.indicator (Ioo a b) (fun _ ↦ (b - a)⁻¹) x)) a b := by
  refine ⟨Set.indicator (Ioo a b) (fun _ ↦ (b - a)⁻¹), ∅, rfl, ?_, ?_, ?_,
    0, 0, le_rfl, le_rfl, fun s hs ↦ (Finset.notMem_empty s hs).elim⟩
  · exact (contDiffOn_const (c := (b - a)⁻¹)).congr fun x hx ↦ by simp [hx.1]
  · intro x hx; rw [Set.indicator_of_mem hx]; exact inv_nonneg.mpr (le_of_lt (sub_pos.mpr hab))
  · intro x hx; exact Set.indicator_of_notMem hx _

/-- A one-dimensional lazy Sinai random environment on `(Ω, P)` with laziness `ε ∈ (0, 1)` and
ellipticity margin `κ ∈ (0, (1 - ε) / 2)`: i.i.d. measurable right-jump probabilities supported
a.s. in `[κ, 1 - ε - κ]`, recurrent (`E[sinaiLogRatio ε (ωPlus x)] = 0`), with piecewise `C¹`
marginal density on `(κ, 1 - ε - κ)`. -/
structure IsSinaiEnvironment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ε κ : ℝ) (ωPlus : ℤ → Ω → ℝ) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- The laziness parameter `ε` lies in `(0, 1)`. -/
  eps_mem : ε ∈ Ioo (0 : ℝ) 1
  /-- The ellipticity margin `κ` is strictly positive. -/
  kappa_pos : 0 < κ
  /-- The ellipticity interval `[κ, 1 - ε - κ]` has strictly positive length. -/
  kappa_lt : 2 * κ < 1 - ε
  /-- The site transition probabilities are mutually independent. -/
  indep : iIndepFun ωPlus P
  /-- The site transition probabilities are identically distributed. -/
  identDistrib : ∀ x y : ℤ, IdentDistrib (ωPlus x) (ωPlus y) P P
  /-- Each site transition probability is measurable. -/
  measurable : ∀ x : ℤ, Measurable (ωPlus x)
  /-- Uniform ellipticity: each `ωPlus x` lies in `[κ, 1 - ε - κ]` almost surely. -/
  elliptic : ∀ x : ℤ, ∀ᵐ ω ∂P, ωPlus x ω ∈ Icc κ (1 - ε - κ)
  /-- Sinai recurrence: the expected log-ratio vanishes at every site. -/
  recurrent : ∀ x : ℤ, ∫ ω, sinaiLogRatio ε (ωPlus x ω) ∂P = 0
  /-- Regularity: the marginal law of `ωPlus 0` has a piecewise `C¹` density. -/
  regular : HasPiecewiseC1Density (P.map (ωPlus 0)) κ (1 - ε - κ)

/-- Each site right-jump probability in a Sinai environment lies in `(0, 1 - ε)` a.s. -/
theorem IsSinaiEnvironment.ae_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε κ : ℝ} {ωPlus : ℤ → Ω → ℝ} (h : IsSinaiEnvironment P ε κ ωPlus) (x : ℤ) :
    ∀ᵐ ω ∂P, ωPlus x ω ∈ Ioo 0 (1 - ε) := by
  filter_upwards [h.elliptic x] with ω hω
  exact ⟨lt_of_lt_of_le h.kappa_pos hω.1, by linarith [hω.2, h.kappa_pos]⟩

/-- The Sinai log-ratio at every site is integrable under `P`. -/
theorem IsSinaiEnvironment.integrable_sinaiLogRatio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε κ : ℝ} {ωPlus : ℤ → Ω → ℝ} (h : IsSinaiEnvironment P ε κ ωPlus)
    (x : ℤ) :
    Integrable (fun ω ↦ sinaiLogRatio ε (ωPlus x ω)) P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have hsub : Icc κ (1 - ε - κ) ⊆ Ioo 0 (1 - ε) := fun y hy ↦
    ⟨lt_of_lt_of_le h.kappa_pos hy.1, by linarith [hy.2, h.kappa_pos]⟩
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_sinaiLogRatio ε).mono hsub)
  refine Integrable.of_bound
    ((measurable_sinaiLogRatio ε).comp (h.measurable x)).aestronglyMeasurable C ?_
  filter_upwards [h.elliptic x] with ω hω
  exact hC (ωPlus x ω) hω

end SinaiEnvironmentDef

/-! ### Quenched 1D lazy RWRE transition kernel and path law -/

section LazyRWREKernel

/-- Quenched transition kernel on `ℤ` for a 1D lazy nearest-neighbor RWRE with laziness `ε`
and site right-jump probabilities `p : ℤ → ℝ`. -/
noncomputable def lazyRWREKernel (ε : ℝ) (p : ℤ → ℝ) : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun x ↦
    ENNReal.ofReal (p x) • Measure.dirac (x + 1) +
      ENNReal.ofReal (1 - ε - p x) • Measure.dirac (x - 1) +
      ENNReal.ofReal ε • Measure.dirac x

/-- Definitional expansion of `lazyRWREKernel`. -/
theorem lazyRWREKernel_def (ε : ℝ) (p : ℤ → ℝ) :
    lazyRWREKernel ε p = Kernel.ofFunOfCountable fun x ↦
      ENNReal.ofReal (p x) • Measure.dirac (x + 1) +
        ENNReal.ofReal (1 - ε - p x) • Measure.dirac (x - 1) +
        ENNReal.ofReal ε • Measure.dirac x := by rfl

@[simp] theorem lazyRWREKernel_apply (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) :
    lazyRWREKernel ε p x =
      ENNReal.ofReal (p x) • Measure.dirac (x + 1) +
        ENNReal.ofReal (1 - ε - p x) • Measure.dirac (x - 1) +
        ENNReal.ofReal ε • Measure.dirac x := by rfl

/-- Right-jump singleton transition probability for `lazyRWREKernel`. -/
theorem lazyRWREKernel_apply_singleton_right (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) :
    lazyRWREKernel ε p x {x + 1} = ENNReal.ofReal (p x) := by
  have h1 : x - 1 ≠ x + 1 := by omega
  have h2 : x ≠ x + 1 := by omega
  simp [lazyRWREKernel_apply, h1, h2]

/-- Left-jump singleton transition probability for `lazyRWREKernel`. -/
theorem lazyRWREKernel_apply_singleton_left (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) :
    lazyRWREKernel ε p x {x - 1} = ENNReal.ofReal (1 - ε - p x) := by
  have h1 : x + 1 ≠ x - 1 := by omega
  have h2 : x ≠ x - 1 := by omega
  simp [lazyRWREKernel_apply, h1, h2]

/-- Lazy stay-put singleton transition probability for `lazyRWREKernel`. -/
theorem lazyRWREKernel_apply_singleton_self (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) :
    lazyRWREKernel ε p x {x} = ENNReal.ofReal ε := by
  have h1 : x + 1 ≠ x := by omega
  have h2 : x - 1 ≠ x := by omega
  simp [lazyRWREKernel_apply, h1, h2]

/-- The quenched lazy RWRE kernel assigns zero mass outside `{x - 1, x, x + 1}`. -/
theorem lazyRWREKernel_apply_singleton_of_ne {ε : ℝ} {p : ℤ → ℝ} {x y : ℤ}
    (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) (h3 : y ≠ x) :
    lazyRWREKernel ε p x {y} = 0 := by
  simp [lazyRWREKernel_apply, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- Exact singleton transition probability formula for `lazyRWREKernel`. -/
theorem lazyRWREKernel_apply_singleton (ε : ℝ) (p : ℤ → ℝ) (x y : ℤ) :
    lazyRWREKernel ε p x {y} =
      if y = x + 1 then ENNReal.ofReal (p x)
      else if y = x - 1 then ENNReal.ofReal (1 - ε - p x)
      else if y = x then ENNReal.ofReal ε
      else 0 := by
  split_ifs with h1 h2 h3
  · rw [h1]; exact lazyRWREKernel_apply_singleton_right ε p x
  · rw [h2]; exact lazyRWREKernel_apply_singleton_left ε p x
  · rw [h3]; exact lazyRWREKernel_apply_singleton_self ε p x
  · exact lazyRWREKernel_apply_singleton_of_ne h1 h2 h3

/-- Each transition measure `lazyRWREKernel ε p x` is finite. -/
theorem isFiniteMeasure_lazyRWREKernel (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) :
    IsFiniteMeasure (lazyRWREKernel ε p x) :=
  ⟨by simp [lazyRWREKernel_apply, ENNReal.add_lt_top]⟩

/-- When `0 ≤ ε` and `0 ≤ p x ≤ 1 - ε` at every site `x`, `lazyRWREKernel ε p` is a
Markov kernel. -/
theorem isMarkovKernel_lazyRWREKernel {ε : ℝ} {p : ℤ → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε) :
    IsMarkovKernel (lazyRWREKernel ε p) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [lazyRWREKernel_apply, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  have h1 : 0 ≤ p x := (hp x).1
  have h2 : 0 ≤ 1 - ε - p x := sub_nonneg.mpr (hp x).2
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) hε]
  have hsum : p x + (1 - ε - p x) + ε = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- The quenched path law on `ℕ → ℤ` of the 1D lazy RWRE started at `x₀`. -/
noncomputable def lazyRWREPathLaw (ε : ℝ) (p : ℤ → ℝ)
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε) (x₀ : ℤ) : Measure (ℕ → ℤ) :=
  let _ := isMarkovKernel_lazyRWREKernel hε hp
  TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (lazyRWREKernel ε p)

/-- Definitional expansion of `lazyRWREPathLaw`. -/
theorem lazyRWREPathLaw_def (ε : ℝ) (p : ℤ → ℝ)
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε) (x₀ : ℤ) :
    lazyRWREPathLaw ε p hε hp x₀ =
      let _ := isMarkovKernel_lazyRWREKernel hε hp
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (lazyRWREKernel ε p) := by rfl

/-- Identification of `lazyRWREPathLaw` with `TauCeti.Probability.markovChainLaw`. -/
theorem lazyRWREPathLaw_eq_markovChainLaw {ε : ℝ} {p : ℤ → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε)
    [IsMarkovKernel (lazyRWREKernel ε p)] (x₀ : ℤ) :
    lazyRWREPathLaw ε p hε hp x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (lazyRWREKernel ε p) := by rfl

/-- The quenched lazy RWRE path law is a probability measure. -/
theorem isProbabilityMeasure_lazyRWREPathLaw {ε : ℝ} {p : ℤ → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε) (x₀ : ℤ) :
    IsProbabilityMeasure (lazyRWREPathLaw ε p hε hp x₀) := by
  let _ := isMarkovKernel_lazyRWREKernel hε hp
  rw [lazyRWREPathLaw_eq_markovChainLaw hε hp]
  infer_instance

/-- Under the quenched path law started at `x₀`, the walk starts at `x₀` almost surely. -/
theorem lazyRWREPathLaw_ae_eval_zero {ε : ℝ} {p : ℤ → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε) (x₀ : ℤ) :
    ∀ᵐ w ∂(lazyRWREPathLaw ε p hε hp x₀), w 0 = x₀ := by
  let _ := isMarkovKernel_lazyRWREKernel hε hp
  rw [lazyRWREPathLaw_eq_markovChainLaw hε hp]
  exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (lazyRWREKernel ε p) x₀

end LazyRWREKernel

/-! ### Transition operator, discrete generator, and finite-difference operators on `ℤ` -/

section DiscreteOperators

/-- One-step transition operator of the 1D lazy RWRE acting on observables `f : ℤ → ℝ`. -/
def lazyRWRETransitionOp (ε : ℝ) (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  p x * f (x + 1) + (1 - ε - p x) * f (x - 1) + ε * f x

/-- Definitional expansion of `lazyRWRETransitionOp`. -/
theorem lazyRWRETransitionOp_def :
    lazyRWRETransitionOp = fun (ε : ℝ) (p f : ℤ → ℝ) (x : ℤ) ↦
      p x * f (x + 1) + (1 - ε - p x) * f (x - 1) + ε * f x := by rfl

@[simp] theorem lazyRWRETransitionOp_apply (ε : ℝ) (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) :
    lazyRWRETransitionOp ε p f x =
      p x * f (x + 1) + (1 - ε - p x) * f (x - 1) + ε * f x := by rfl

/-- Discrete generator `P - I` of the 1D lazy RWRE. -/
def lazyRWREGenerator (ε : ℝ) (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  lazyRWRETransitionOp ε p f x - f x

/-- Definitional expansion of `lazyRWREGenerator`. -/
theorem lazyRWREGenerator_def :
    lazyRWREGenerator = fun (ε : ℝ) (p f : ℤ → ℝ) (x : ℤ) ↦
      lazyRWRETransitionOp ε p f x - f x := by rfl

@[simp] theorem lazyRWREGenerator_apply (ε : ℝ) (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) :
    lazyRWREGenerator ε p f x =
      p x * f (x + 1) + (1 - ε - p x) * f (x - 1) + ε * f x - f x := by rfl

/-- One-dimensional discrete Laplacian `f (x + 1) + f (x - 1) - 2 f x` on `ℤ`. -/
def discreteLaplacian1D (f : ℤ → ℝ) (x : ℤ) : ℝ := f (x + 1) + f (x - 1) - 2 * f x

/-- Definitional expansion of `discreteLaplacian1D`. -/
theorem discreteLaplacian1D_def :
    discreteLaplacian1D = fun (f : ℤ → ℝ) (x : ℤ) ↦ f (x + 1) + f (x - 1) - 2 * f x := by rfl

@[simp] theorem discreteLaplacian1D_apply (f : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian1D f x = f (x + 1) + f (x - 1) - 2 * f x := by rfl

/-- Centered discrete first difference `(f (x + 1) - f (x - 1)) / 2` on `ℤ`. -/
noncomputable def centeredDiscreteGrad1D (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  (1 / 2) * (f (x + 1) - f (x - 1))

/-- Definitional expansion of `centeredDiscreteGrad1D`. -/
theorem centeredDiscreteGrad1D_def :
    centeredDiscreteGrad1D = fun (f : ℤ → ℝ) (x : ℤ) ↦ (1 / 2) * (f (x + 1) - f (x - 1)) := by rfl

@[simp] theorem centeredDiscreteGrad1D_apply (f : ℤ → ℝ) (x : ℤ) :
    centeredDiscreteGrad1D f x = (1 / 2) * (f (x + 1) - f (x - 1)) := by rfl

/-- Local one-step drift `2 p x - (1 - ε)` of the 1D lazy RWRE. -/
def discreteDrift (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) : ℝ := 2 * p x - (1 - ε)

/-- Definitional expansion of `discreteDrift`. -/
theorem discreteDrift_def :
    discreteDrift = fun (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) ↦ 2 * p x - (1 - ε) := by rfl

@[simp] theorem discreteDrift_apply (ε : ℝ) (p : ℤ → ℝ) (x : ℤ) :
    discreteDrift ε p x = 2 * p x - (1 - ε) := by rfl

/-- Decomposition of the discrete generator into symmetric diffusion plus local drift. -/
theorem lazyRWREGenerator_eq_laplacian_add_drift (ε : ℝ) (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) :
    lazyRWREGenerator ε p f x =
      ((1 - ε) / 2) * discreteLaplacian1D f x +
        discreteDrift ε p x * centeredDiscreteGrad1D f x := by
  simp only [lazyRWREGenerator_apply, discreteLaplacian1D_apply, discreteDrift_apply,
    centeredDiscreteGrad1D_apply]
  ring

/-- The one-step integral against `lazyRWREKernel ε p x` equals `lazyRWRETransitionOp ε p f x`. -/
theorem lazyRWRETransitionOp_eq_integral {ε : ℝ} {p : ℤ → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 - ε) (f : ℤ → ℝ) (x : ℤ) :
    ∫ y, f y ∂(lazyRWREKernel ε p x) = lazyRWRETransitionOp ε p f x := by
  have h1 : 0 ≤ p x := (hp x).1
  have h2 : 0 ≤ 1 - ε - p x := sub_nonneg.mpr (hp x).2
  have hi_r : Integrable f (ENNReal.ofReal (p x) • Measure.dirac (x + 1)) :=
    (integrable_dirac (a := x + 1) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi_l : Integrable f (ENNReal.ofReal (1 - ε - p x) • Measure.dirac (x - 1)) :=
    (integrable_dirac (a := x - 1) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi_s : Integrable f (ENNReal.ofReal ε • Measure.dirac x) :=
    (integrable_dirac (a := x) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [lazyRWREKernel_apply, integral_add_measure (hi_r.add_measure hi_l) hi_s,
    integral_add_measure hi_r hi_l]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal hε,
    lazyRWRETransitionOp_apply]

end DiscreteOperators

/-! ### Rescaled Sinai environment and lattice finite-difference operators -/

section RescaledOperators

/-- Rescaled Sinai right-jump probability `(1 - ε) / (1 + exp (√δ · sinaiLogRatio ε (p k)))`. -/
noncomputable def rescaledSinaiProb (ε δ : ℝ) (p : ℤ → ℝ) (k : ℤ) : ℝ :=
  (1 - ε) / (1 + Real.exp (Real.sqrt δ * sinaiLogRatio ε (p k)))

/-- Definitional expansion of `rescaledSinaiProb`. -/
theorem rescaledSinaiProb_def :
    rescaledSinaiProb = fun (ε δ : ℝ) (p : ℤ → ℝ) (k : ℤ) ↦
      (1 - ε) / (1 + Real.exp (Real.sqrt δ * sinaiLogRatio ε (p k))) := by rfl

/-- Logistic expression for `rescaledSinaiProb` in terms of `sinaiLogRatio`. -/
theorem rescaledSinaiProb_eq_logistic (ε δ : ℝ) (p : ℤ → ℝ) (k : ℤ) :
    rescaledSinaiProb ε δ p k =
      (1 - ε) / (1 + Real.exp (Real.sqrt δ * sinaiLogRatio ε (p k))) := by rfl

@[simp] theorem rescaledSinaiProb_apply (ε δ : ℝ) (p : ℤ → ℝ) (k : ℤ) :
    rescaledSinaiProb ε δ p k =
      (1 - ε) / (1 + Real.exp (Real.sqrt δ * Real.log ((1 - ε - p k) / p k))) := by rfl

/-- For `ε < 1`, the rescaled Sinai right-jump probability is strictly positive. -/
theorem rescaledSinaiProb_pos {ε δ : ℝ} {p : ℤ → ℝ} (hε : ε < 1) (k : ℤ) :
    0 < rescaledSinaiProb ε δ p k := by
  rw [rescaledSinaiProb_eq_logistic]; exact div_pos (sub_pos.mpr hε) (by positivity)

/-- For `ε < 1`, the rescaled Sinai right-jump probability is strictly less than `1 - ε`. -/
theorem rescaledSinaiProb_lt {ε δ : ℝ} {p : ℤ → ℝ} (hε : ε < 1) (k : ℤ) :
    rescaledSinaiProb ε δ p k < 1 - ε := by
  rw [rescaledSinaiProb_eq_logistic]
  have h2 : 1 < 1 + Real.exp (Real.sqrt δ * sinaiLogRatio ε (p k)) :=
    lt_add_of_pos_right 1 (Real.exp_pos _)
  exact (div_lt_iff₀ (by linarith)).mpr (lt_mul_of_one_lt_right (sub_pos.mpr hε) h2)

/-- At unit scale `δ = 1`, `rescaledSinaiProb` recovers `p k` for `0 < p k < 1 - ε`. -/
theorem rescaledSinaiProb_one {ε : ℝ} {p : ℤ → ℝ} {k : ℤ}
    (hp : 0 < p k) (hp' : p k < 1 - ε) :
    rescaledSinaiProb ε 1 p k = p k := by
  rw [rescaledSinaiProb_eq_logistic, Real.sqrt_one, one_mul]
  exact sinai_prob_eq_logistic hp hp'

/-- At `δ = 0`, `rescaledSinaiProb` equals `(1 - ε) / 2`. -/
theorem rescaledSinaiProb_zero (ε : ℝ) (p : ℤ → ℝ) (k : ℤ) :
    rescaledSinaiProb ε 0 p k = (1 - ε) / 2 := by
  rw [rescaledSinaiProb_eq_logistic, Real.sqrt_zero, zero_mul, Real.exp_zero]; norm_num

/-- Hyperbolic-tangent representation of the rescaled Sinai transition probability. -/
theorem rescaledSinaiProb_eq_tanh (ε δ : ℝ) (p : ℤ → ℝ) (k : ℤ) :
    rescaledSinaiProb ε δ p k =
      ((1 - ε) / 2) * (1 - Real.tanh (Real.sqrt δ * sinaiLogRatio ε (p k) / 2)) := by
  set u := Real.sqrt δ * sinaiLogRatio ε (p k) / 2
  have h2u : Real.sqrt δ * sinaiLogRatio ε (p k) = u + u := by ring
  rw [rescaledSinaiProb_eq_logistic, h2u, Real.exp_add, Real.tanh_eq, Real.exp_neg]
  have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
  have hden1 : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hden2 : 1 + Real.exp u * Real.exp u ≠ 0 := ne_of_gt (by positivity)
  field_simp [he, hden1, hden2]; ring

/-- Local drift of the rescaled Sinai environment in hyperbolic-tangent form. -/
theorem discreteDrift_rescaledSinaiProb (ε δ : ℝ) (p : ℤ → ℝ) (k : ℤ) :
    discreteDrift ε (rescaledSinaiProb ε δ p) k =
      -(1 - ε) * Real.tanh (Real.sqrt δ * sinaiLogRatio ε (p k) / 2) := by
  rw [discreteDrift_apply, rescaledSinaiProb_eq_tanh]; ring

/-- Forward finite-difference quotient `(f (x + δ) - f x) / δ` at mesh size `δ`. -/
noncomputable def rescaledForwardDiff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (f (x + δ) - f x) / δ

/-- Definitional expansion of `rescaledForwardDiff`. -/
theorem rescaledForwardDiff_def :
    rescaledForwardDiff = fun (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) ↦ (f (x + δ) - f x) / δ := by rfl

@[simp] theorem rescaledForwardDiff_apply (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledForwardDiff δ f x = (f (x + δ) - f x) / δ := by rfl

/-- Centered finite-difference quotient `(f (x + δ) - f (x - δ)) / (2 δ)` at mesh size `δ`. -/
noncomputable def rescaledCenteredDiff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + δ) - f (x - δ)) / (2 * δ)

/-- Definitional expansion of `rescaledCenteredDiff`. -/
theorem rescaledCenteredDiff_def :
    rescaledCenteredDiff = fun (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) ↦
      (f (x + δ) - f (x - δ)) / (2 * δ) := by rfl

@[simp] theorem rescaledCenteredDiff_apply (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledCenteredDiff δ f x = (f (x + δ) - f (x - δ)) / (2 * δ) := by rfl

/-- Second-order centered finite difference `(f (x + δ) + f (x - δ) - 2 f x) / δ^2`. -/
noncomputable def rescaledSecondDiff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + δ) + f (x - δ) - 2 * f x) / δ ^ 2

/-- Definitional expansion of `rescaledSecondDiff`. -/
theorem rescaledSecondDiff_def :
    rescaledSecondDiff = fun (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) ↦
      (f (x + δ) + f (x - δ) - 2 * f x) / δ ^ 2 := by rfl

@[simp] theorem rescaledSecondDiff_apply (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledSecondDiff δ f x = (f (x + δ) + f (x - δ) - 2 * f x) / δ ^ 2 := by rfl

/-- Third-order finite difference `rescaledForwardDiff δ (rescaledSecondDiff δ f)`. -/
noncomputable def rescaledThirdDiff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  rescaledForwardDiff δ (rescaledSecondDiff δ f) x

/-- Definitional expansion of `rescaledThirdDiff`. -/
theorem rescaledThirdDiff_def :
    rescaledThirdDiff = fun (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) ↦
      rescaledForwardDiff δ (rescaledSecondDiff δ f) x := by rfl

/-- Composition formula for `rescaledThirdDiff`. -/
theorem rescaledThirdDiff_eq (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledThirdDiff δ f x = rescaledForwardDiff δ (rescaledSecondDiff δ f) x := by rfl

@[simp] theorem rescaledThirdDiff_apply (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledThirdDiff δ f x =
      ((f (x + δ + δ) + f x - 2 * f (x + δ)) / δ ^ 2 -
        (f (x + δ) + f (x - δ) - 2 * f x) / δ ^ 2) / δ := by
  simp only [rescaledThirdDiff_eq, rescaledForwardDiff_apply, rescaledSecondDiff_apply,
    add_sub_cancel_right]

/-- Fourth-order centered finite difference at mesh size `δ`. -/
noncomputable def rescaledFourthDiff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + 2 * δ) - 4 * f (x + δ) + 6 * f x - 4 * f (x - δ) + f (x - 2 * δ)) / δ ^ 4

/-- Definitional expansion of `rescaledFourthDiff`. -/
theorem rescaledFourthDiff_def :
    rescaledFourthDiff = fun (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) ↦
      (f (x + 2 * δ) - 4 * f (x + δ) + 6 * f x - 4 * f (x - δ) + f (x - 2 * δ)) / δ ^ 4 := by rfl

@[simp] theorem rescaledFourthDiff_apply (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledFourthDiff δ f x =
      (f (x + 2 * δ) - 4 * f (x + δ) + 6 * f x - 4 * f (x - δ) + f (x - 2 * δ)) / δ ^ 4 := by rfl

/-- Iterating `rescaledSecondDiff` twice produces `rescaledFourthDiff`. -/
theorem rescaledSecondDiff_rescaledSecondDiff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledSecondDiff δ (rescaledSecondDiff δ f) x = rescaledFourthDiff δ f x := by
  simp only [rescaledSecondDiff_apply, rescaledFourthDiff_apply]
  have h1 : x + δ + δ = x + 2 * δ := by ring
  have h2 : x + δ - δ = x := by ring
  have h3 : x - δ + δ = x := by ring
  have h4 : x - δ - δ = x - 2 * δ := by ring
  rw [h1, h2, h3, h4]
  by_cases hδ : δ = 0
  · subst hδ; simp
  · field_simp [hδ]; ring

/-- Forward time finite-difference quotient `(f (t + δ^2) x - f t x) / δ^2`. -/
noncomputable def rescaledTimeDiff (δ : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (f (t + δ ^ 2) x - f t x) / δ ^ 2

/-- Definitional expansion of `rescaledTimeDiff`. -/
theorem rescaledTimeDiff_def :
    rescaledTimeDiff = fun (δ : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) ↦
      (f (t + δ ^ 2) x - f t x) / δ ^ 2 := by rfl

@[simp] theorem rescaledTimeDiff_apply (δ : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    rescaledTimeDiff δ f t x = (f (t + δ ^ 2) x - f t x) / δ ^ 2 := by rfl

/-- Rescaled symmetric lazy discrete Laplacian `((1 - ε) / 2) · Δ_δ f`. -/
noncomputable def rescaledLazyLaplacian (ε δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 - ε) / 2) * rescaledSecondDiff δ f x

/-- Definitional expansion of `rescaledLazyLaplacian`. -/
theorem rescaledLazyLaplacian_def :
    rescaledLazyLaplacian = fun (ε δ : ℝ) (f : ℝ → ℝ) (x : ℝ) ↦
      ((1 - ε) / 2) * rescaledSecondDiff δ f x := by rfl

/-- Scalar-multiple representation of `rescaledLazyLaplacian`. -/
theorem rescaledLazyLaplacian_eq (ε δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledLazyLaplacian ε δ f x = ((1 - ε) / 2) * rescaledSecondDiff δ f x := by rfl

@[simp] theorem rescaledLazyLaplacian_apply (ε δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaledLazyLaplacian ε δ f x =
      (1 - ε) / 2 * ((f (x + δ) + f (x - δ) - 2 * f x) / δ ^ 2) := by rfl

/-- Diffusively time-accelerated process `t ↦ Xhat ⌊t / δ^2⌋₊ ω`. -/
noncomputable def timeAcceleratedWalk {Ω : Type*} (δ : ℝ) (Xhat : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ℝ := Xhat ⌊t / δ ^ 2⌋₊ ω

/-- Definitional expansion of `timeAcceleratedWalk`. -/
theorem timeAcceleratedWalk_def {Ω : Type*} :
    timeAcceleratedWalk (Ω := Ω) = fun (δ : ℝ) (Xhat : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) ↦
      Xhat ⌊t / δ ^ 2⌋₊ ω := by rfl

@[simp] theorem timeAcceleratedWalk_apply {Ω : Type*} (δ : ℝ) (Xhat : ℕ → Ω → ℝ) (t : ℝ)
    (ω : Ω) : timeAcceleratedWalk δ Xhat t ω = Xhat ⌊t / δ ^ 2⌋₊ ω := by rfl

/-- Spatial grid floor map `⌊x / δ⌋ · δ` onto the lattice `δ ℤ`. -/
noncomputable def gridFloorSpace (δ x : ℝ) : ℝ := (⌊x / δ⌋ : ℝ) * δ

/-- Definitional expansion of `gridFloorSpace`. -/
theorem gridFloorSpace_def : gridFloorSpace = fun δ x : ℝ ↦ (⌊x / δ⌋ : ℝ) * δ := by rfl

@[simp] theorem gridFloorSpace_apply (δ x : ℝ) : gridFloorSpace δ x = (⌊x / δ⌋ : ℝ) * δ := by rfl

/-- For `δ > 0`, `gridFloorSpace δ x ≤ x`. -/
theorem gridFloorSpace_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : gridFloorSpace δ x ≤ x :=
  (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))

/-- For `δ > 0`, `x < gridFloorSpace δ x + δ`. -/
theorem lt_gridFloorSpace_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : x < gridFloorSpace δ x + δ := by
  have h' : x < ((⌊x / δ⌋ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  rw [gridFloorSpace_apply]; linarith

/-- Temporal grid floor map `⌊t / δ^2⌋₊ · δ^2` onto the lattice `δ^2 ℕ`. -/
noncomputable def gridFloorTime (δ t : ℝ) : ℝ := (⌊t / δ ^ 2⌋₊ : ℝ) * δ ^ 2

/-- Definitional expansion of `gridFloorTime`. -/
theorem gridFloorTime_def : gridFloorTime = fun δ t : ℝ ↦ (⌊t / δ ^ 2⌋₊ : ℝ) * δ ^ 2 := by rfl

@[simp] theorem gridFloorTime_apply (δ t : ℝ) :
    gridFloorTime δ t = (⌊t / δ ^ 2⌋₊ : ℝ) * δ ^ 2 := by rfl

/-- For `δ ≠ 0` and `0 ≤ t`, `gridFloorTime δ t ≤ t`. -/
theorem gridFloorTime_le {δ t : ℝ} (hδ : δ ≠ 0) (ht : 0 ≤ t) : gridFloorTime δ t ≤ t := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  exact (le_div_iff₀ hδ2).mp (Nat.floor_le (div_nonneg ht (le_of_lt hδ2)))

/-- For `δ ≠ 0`, `t < gridFloorTime δ t + δ^2`. -/
theorem lt_gridFloorTime_add {δ t : ℝ} (hδ : δ ≠ 0) : t < gridFloorTime δ t + δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have h' : t < ((⌊t / δ ^ 2⌋₊ : ℝ) + 1) * δ ^ 2 :=
    (div_lt_iff₀ hδ2).mp (Nat.lt_floor_add_one (t / δ ^ 2))
  rw [gridFloorTime_apply]; linarith

/-- Homogeneous symmetric lazy random walk transition kernel on `ℤ` with laziness `ε`. -/
noncomputable def lazySymWalkKernel (ε : ℝ) : Kernel ℤ ℤ :=
  lazyRWREKernel ε (fun _ ↦ (1 - ε) / 2)

/-- Definitional expansion of `lazySymWalkKernel`. -/
theorem lazySymWalkKernel_def (ε : ℝ) :
    lazySymWalkKernel ε = lazyRWREKernel ε (fun _ ↦ (1 - ε) / 2) := by rfl

@[simp] theorem lazySymWalkKernel_apply (ε : ℝ) (x : ℤ) :
    lazySymWalkKernel ε x =
      ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac (x + 1) +
        ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac (x - 1) +
        ENNReal.ofReal ε • Measure.dirac x := by
  rw [lazySymWalkKernel_def, lazyRWREKernel_apply]
  have hsub : 1 - ε - (1 - ε) / 2 = (1 - ε) / 2 := by ring
  rw [hsub]

/-- For `ε ∈ [0, 1]`, `lazySymWalkKernel ε` is a Markov kernel. -/
theorem isMarkovKernel_lazySymWalkKernel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovKernel (lazySymWalkKernel ε) :=
  isMarkovKernel_lazyRWREKernel hε0 (fun _ ↦ ⟨by linarith, by linarith⟩)

/-- The `n`-step transition probability `P(S_n = k)` of the symmetric lazy random walk on `ℤ`
with laziness `ε`. -/
noncomputable def lazySymWalkProb (ε : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  (lazyWalkPrefixMeasure (1 - ε) n).real {w | lazyWalkPartialSum w n = k}

/-- Definitional expansion of `lazySymWalkProb`. -/
theorem lazySymWalkProb_def :
    lazySymWalkProb = fun (ε : ℝ) (n : ℕ) (k : ℤ) ↦
      (lazyWalkPrefixMeasure (1 - ε) n).real {w | lazyWalkPartialSum w n = k} := by rfl

@[simp] theorem lazySymWalkProb_apply (ε : ℝ) (n : ℕ) (k : ℤ) :
    lazySymWalkProb ε n k =
      (lazyWalkPrefixMeasure (1 - ε) n).real {w | lazyWalkPartialSum w n = k} := by rfl

/-- The symmetric lazy walk transition probability is nonnegative. -/
theorem lazySymWalkProb_nonneg (ε : ℝ) (n : ℕ) (k : ℤ) : 0 ≤ lazySymWalkProb ε n k :=
  measureReal_nonneg

/-- Uniform `O(((1 - ε)(n + 1))^{-1/2})` upper bound for `lazySymWalkProb`. -/
theorem lazySymWalkProb_le_div_sqrt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (n : ℕ) (k : ℤ) :
    lazySymWalkProb ε n k ≤ 1 / Real.sqrt ((1 - ε) * (n + 1)) :=
  measureReal_lazyWalk_partialSum_eq_le_div_sqrt (sub_pos.mpr hε1) (by linarith) n k

/-- Diffusively rescaled discrete heat kernel `(1 / δ) P(S_{⌊t / δ^2⌋₊} = ⌊x / δ⌋)`. -/
noncomputable def rescaledDiscreteHeatKernel (ε δ t x : ℝ) : ℝ :=
  (1 / δ) * lazySymWalkProb ε ⌊t / δ ^ 2⌋₊ ⌊x / δ⌋

/-- Definitional expansion of `rescaledDiscreteHeatKernel`. -/
theorem rescaledDiscreteHeatKernel_def :
    rescaledDiscreteHeatKernel = fun ε δ t x : ℝ ↦
      (1 / δ) * lazySymWalkProb ε ⌊t / δ ^ 2⌋₊ ⌊x / δ⌋ := by rfl

/-- Expression of `rescaledDiscreteHeatKernel` in terms of `lazySymWalkProb`. -/
theorem rescaledDiscreteHeatKernel_eq (ε δ t x : ℝ) :
    rescaledDiscreteHeatKernel ε δ t x =
      (1 / δ) * lazySymWalkProb ε ⌊t / δ ^ 2⌋₊ ⌊x / δ⌋ := by rfl

@[simp] theorem rescaledDiscreteHeatKernel_apply (ε δ t x : ℝ) :
    rescaledDiscreteHeatKernel ε δ t x =
      δ⁻¹ * (lazyWalkPrefixMeasure (1 - ε) ⌊t / δ ^ 2⌋₊).real
        {w | lazyWalkPartialSum w ⌊t / δ ^ 2⌋₊ = ⌊x / δ⌋} := by
  simp only [rescaledDiscreteHeatKernel_eq, one_div, lazySymWalkProb_apply]

/-- For `δ > 0`, the rescaled discrete heat kernel is nonnegative. -/
theorem rescaledDiscreteHeatKernel_nonneg {ε δ : ℝ} (hδ : 0 < δ) (t x : ℝ) :
    0 ≤ rescaledDiscreteHeatKernel ε δ t x :=
  mul_nonneg (one_div_nonneg.mpr (le_of_lt hδ)) (lazySymWalkProb_nonneg _ _ _)

end RescaledOperators

/-! ### Symmetric recurrence, symmetric Beta law, and non-vacuity witness -/

section RecurrenceAndWitness

/-- Any measure `ν` on `ℝ` invariant under `x ↦ (1 - ε) - x` satisfies
`∫ sinaiLogRatio ε dν = 0`. -/
theorem integral_sinaiLogRatio_eq_zero_of_symm {ε : ℝ} {ν : Measure ℝ}
    (hsymm : ν.map (fun x ↦ (1 - ε) - x) = ν) :
    ∫ x, sinaiLogRatio ε x ∂ν = 0 := by
  have hmeas : Measurable (fun x : ℝ ↦ (1 - ε) - x) := measurable_const.sub measurable_id
  have hmap : ∫ x, sinaiLogRatio ε x ∂ν = ∫ x, sinaiLogRatio ε ((1 - ε) - x) ∂ν := by
    conv_lhs => rw [← hsymm]
    rw [integral_map hmeas.aemeasurable (measurable_sinaiLogRatio ε).aestronglyMeasurable]
  have hneg : ∫ x, sinaiLogRatio ε ((1 - ε) - x) ∂ν = -(∫ x, sinaiLogRatio ε x ∂ν) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ sinaiLogRatio_symm ε x)
  linarith

private lemma measurePreserving_sub_left_volume (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ c - x) volume volume := by
  have hneg : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    ⟨measurable_neg, by
      simpa [neg_one_mul] using Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)⟩
  have hcomp : ((fun x : ℝ ↦ c + x) ∘ fun x : ℝ ↦ -x) = fun x : ℝ ↦ c - x := by
    ext x; simp [sub_eq_add_neg]
  rw [← hcomp]; exact (measurePreserving_add_left volume c).comp hneg

private lemma measurePreserving_sub_left_Ioo {a b : ℝ} :
    MeasurePreserving (fun x : ℝ ↦ (a + b) - x) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo a b)) := by
  have hpre : (fun x : ℝ ↦ (a + b) - x) ⁻¹' Ioo a b = Ioo a b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hres :=
    (measurePreserving_sub_left_volume (a + b)).restrict_preimage (s := Ioo a b) measurableSet_Ioo
  rwa [hpre] at hres

private lemma rpow_le_max_on_half_one {a y : ℝ} (hy0 : (1 / 2 : ℝ) ≤ y) (hy1 : y ≤ 1) :
    y ^ (a - 1) ≤ max (1 : ℝ) ((1 / 2 : ℝ) ^ (a - 1)) := by
  by_cases ha1 : 1 ≤ a
  · have hle := Real.rpow_le_rpow (by linarith) hy1 (sub_nonneg.mpr ha1)
    rw [Real.one_rpow] at hle; exact le_trans hle (le_max_left _ _)
  · push Not at ha1
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hy0 (le_of_lt (sub_neg.mpr ha1)))
      (le_max_right _ _)

private lemma integrableOn_log_mul_beta_left {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.log x * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (Ioo (0 : ℝ) 1) volume := by
  have hmp01 : MeasurePreserving (fun x : ℝ ↦ 1 - x) (volume.restrict (Ioo (0 : ℝ) 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [zero_add] using (measurePreserving_sub_left_Ioo (a := (0 : ℝ)) (b := 1))
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.log x * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Real.measurable_log.mul
      ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _))).aestronglyMeasurable
  set M := max (1 : ℝ) ((1 / 2 : ℝ) ^ (a - 1))
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.log x * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (Ioc (0 : ℝ) (1 / 2)) volume := by
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (a / 2 - 1)) (Ioc (0 : ℝ) (1 / 2)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (by linarith)).1
    have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    refine (hrpow.const_mul ((2 / a) * M)).mono' (hmeas.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x ⟨hx0, hx12⟩
    have hpow1x : (1 - x) ^ (a - 1) ≤ M := rpow_le_max_on_half_one (by linarith) (by linarith)
    have hlog_bound : |Real.log x| ≤ (2 / a) * x ^ (-(a / 2)) := by
      rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hx0) (by linarith))]
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (-(a / 2)))
      rw [Real.log_rpow hx0] at hle
      have hneg : -(a / 2) * Real.log x ≤ x ^ (-(a / 2)) := by linarith
      calc -Real.log x = (2 / a) * (-(a / 2) * Real.log x) := by field_simp [ne_of_gt ha]
        _ ≤ (2 / a) * x ^ (-(a / 2)) := mul_le_mul_of_nonneg_left hneg (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx0) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) _)]
    have hpow_comb : x ^ (-(a / 2)) * x ^ (a - 1) = x ^ (a / 2 - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hmul_nn : 0 ≤ x ^ (a - 1) * (1 - x) ^ (a - 1) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hx0) _) (Real.rpow_nonneg (by linarith) _)
    calc |Real.log x| * (x ^ (a - 1) * (1 - x) ^ (a - 1))
        ≤ ((2 / a) * x ^ (-(a / 2))) * (x ^ (a - 1) * M) :=
          mul_le_mul hlog_bound
            (mul_le_mul_of_nonneg_left hpow1x (Real.rpow_nonneg (le_of_lt hx0) _)) hmul_nn
            (by positivity)
      _ = (2 / a) * M * (x ^ (-(a / 2)) * x ^ (a - 1)) := by ring
      _ = (2 / a) * M * x ^ (a / 2 - 1) := by rw [hpow_comb]
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.log x * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (Ioo (1 / 2 : ℝ) 1) volume := by
    have hIoo : Integrable (fun y : ℝ ↦ y ^ (a - 1)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1.mono_set
        Ioo_subset_Ioc_self
    have hpow_sub : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (a - 1)) (Ioo (1 / 2 : ℝ) 1) volume :=
      IntegrableOn.mono_set (hmp01.integrable_comp_of_integrable hIoo)
        (Ioo_subset_Ioo_left (by norm_num))
    set L := |Real.log (1 / 2)|
    refine (hpow_sub.const_mul (L * M)).mono'
      (hmeas.mono_set (Ioo_subset_Ioo_left (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx12, hx1⟩
    have hx0 : 0 < x := by linarith
    have hlog_le : |Real.log x| ≤ L := by
      have hL : L = -Real.log (1 / 2) :=
        abs_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num))
      rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hx0) (le_of_lt hx1)), hL]
      linarith [Real.log_le_log (by norm_num) (le_of_lt hx12)]
    have hpowx : x ^ (a - 1) ≤ M := rpow_le_max_on_half_one (le_of_lt hx12) (le_of_lt hx1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx0) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) _)]
    calc |Real.log x| * (x ^ (a - 1) * (1 - x) ^ (a - 1))
        ≤ L * (M * (1 - x) ^ (a - 1)) := by gcongr
      _ = L * M * (1 - x) ^ (a - 1) := by ring
  have hunion : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 := by
    ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ⟨h0, h1⟩; rcases le_or_gt x (1 / 2) with hx | hx
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr ⟨hx, h1⟩
    · rintro (⟨h0, h2⟩ | ⟨h2, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]; exact h1.union h2

/-- For every `a > 0`, the symmetric Beta$(a, a)$ log-ratio integrand is integrable on `(0, 1)`. -/
theorem integrableOn_log_ratio_beta_symm {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.log ((1 - x) / x) * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (Ioo (0 : ℝ) 1) volume := by
  have hmp01 : MeasurePreserving (fun x : ℝ ↦ 1 - x) (volume.restrict (Ioo (0 : ℝ) 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [zero_add] using (measurePreserving_sub_left_Ioo (a := (0 : ℝ)) (b := 1))
  have hL : Integrable (fun x : ℝ ↦ Real.log x * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := integrableOn_log_mul_beta_left ha
  have hR : IntegrableOn
      (fun x : ℝ ↦ Real.log (1 - x) * (x ^ (a - 1) * (1 - x) ^ (a - 1)))
      (Ioo (0 : ℝ) 1) volume := by
    refine (hmp01.integrable_comp_of_integrable hL).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    simp only [Function.comp_apply, sub_sub_cancel]; ring
  refine (hR.sub hL).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.sub_apply]
  rw [Real.log_div (ne_of_gt (sub_pos.mpr hx.2)) (ne_of_gt hx.1)]; ring

/-- For every `a > 0`, the symmetric Beta$(a, a)$ log-ratio integral over `(0, 1)` vanishes. -/
theorem integral_log_ratio_beta_symm_eq_zero {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioo (0 : ℝ) 1,
      Real.log ((1 - x) / x) * (x ^ (a - 1) * (1 - x) ^ (a - 1)) = 0 := by
  have hint := integrableOn_log_ratio_beta_symm ha
  have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) (volume.restrict (Ioo (0 : ℝ) 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [zero_add] using (measurePreserving_sub_left_Ioo (a := (0 : ℝ)) (b := 1))
  have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have h1 :
      ∫ x in Ioo (0 : ℝ) 1, Real.log ((1 - x) / x) * (x ^ (a - 1) * (1 - x) ^ (a - 1)) =
      ∫ x in Ioo (0 : ℝ) 1, Real.log ((1 - (1 - x)) / (1 - x)) *
          ((1 - x) ^ (a - 1) * (1 - (1 - x)) ^ (a - 1)) := by
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmeas.aemeasurable
      (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)]
  have h2 :
      ∫ x in Ioo (0 : ℝ) 1, Real.log ((1 - (1 - x)) / (1 - x)) *
          ((1 - x) ^ (a - 1) * (1 - (1 - x)) ^ (a - 1)) =
      -(∫ x in Ioo (0 : ℝ) 1, Real.log ((1 - x) / x) * (x ^ (a - 1) * (1 - x) ^ (a - 1))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hsub : 1 - (1 - x) = x := by ring
    have hlog : Real.log (x / (1 - x)) = -Real.log ((1 - x) / x) := by
      rw [← Real.log_inv, inv_div]
    rw [hsub, hlog]; ring
  linarith

/-- Non-vacuity witness for `IsSinaiEnvironment`: on `ℤ → ℝ`, the i.i.d. uniform law on
`(1 / 8, 5 / 8)` is a Sinai environment with laziness `ε = 1 / 4` and ellipticity `κ = 1 / 8`. -/
theorem exists_isSinaiEnvironment :
    ∃ (P : Measure (ℤ → ℝ)) (ε κ : ℝ) (ωPlus : ℤ → (ℤ → ℝ) → ℝ),
      IsSinaiEnvironment P ε κ ωPlus := by
  let I : Set ℝ := Ioo (1 / 8 : ℝ) (5 / 8)
  let μ₀ : Measure ℝ := ENNReal.ofReal 2 • volume.restrict I
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, I, Real.volume_Ioo]
    have hlen : (5 / 8 : ℝ) - 1 / 8 = 1 / 2 := by norm_num
    rw [hlen, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ μ₀)
  let ωPlus : ℤ → (ℤ → ℝ) → ℝ := fun x ω ↦ ω x
  have hmp_eval : ∀ x : ℤ, MeasurePreserving (ωPlus x) P μ₀ := fun x ↦
    measurePreserving_eval_infinitePi (fun _ : ℤ ↦ μ₀) x
  have hμ₀_symm : μ₀.map (fun y : ℝ ↦ (1 - (1 / 4 : ℝ)) - y) = μ₀ := by
    have hmp := measurePreserving_sub_left_Ioo (a := (1 / 8 : ℝ)) (b := 5 / 8)
    have hEq : (fun y : ℝ ↦ (1 - (1 / 4 : ℝ)) - y) = fun y : ℝ ↦ (1 / 8 + 5 / 8 : ℝ) - y := by
      ext y; ring
    rw [hEq]
    change (ENNReal.ofReal 2 • volume.restrict I).map _ = ENNReal.ofReal 2 • volume.restrict I
    rw [Measure.map_smul, hmp.map_eq]
    exact hmp.measurable.aemeasurable
  have hμ₀_Ioo : ∀ᵐ y ∂μ₀, y ∈ I := by
    rw [ae_iff]
    change (ENNReal.ofReal 2 • volume.restrict I) Iᶜ = 0
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  refine ⟨P, 1 / 4, 1 / 8, ωPlus,
    { isProb := inferInstance
      eps_mem := ⟨by norm_num, by norm_num⟩
      kappa_pos := by norm_num
      kappa_lt := by norm_num
      indep := iIndepFun_infinitePi (fun _ : ℤ ↦ measurable_id)
      identDistrib := fun x y ↦
        ⟨(measurable_pi_apply x).aemeasurable, (measurable_pi_apply y).aemeasurable,
          by rw [(hmp_eval x).map_eq, (hmp_eval y).map_eq]⟩
      measurable := fun x ↦ measurable_pi_apply x
      elliptic := fun x ↦ by
        filter_upwards [(hmp_eval x).quasiMeasurePreserving.ae hμ₀_Ioo] with ω hω
        exact ⟨le_of_lt hω.1, by linarith [hω.2]⟩
      recurrent := fun x ↦ by
        have hmap : ∫ ω, sinaiLogRatio (1 / 4) (ωPlus x ω) ∂P =
            ∫ y, sinaiLogRatio (1 / 4) y ∂μ₀ := by
          conv_rhs => rw [← (hmp_eval x).map_eq]
          rw [integral_map (measurable_pi_apply x).aemeasurable
            (measurable_sinaiLogRatio (1 / 4)).aestronglyMeasurable]
        rw [hmap]
        exact integral_sinaiLogRatio_eq_zero_of_symm hμ₀_symm
      regular := by
        rw [(hmp_eval 0).map_eq]
        have hEq : (1 - (1 / 4 : ℝ) - 1 / 8) = 5 / 8 := by norm_num
        rw [hEq]
        have hμ₀_eq : μ₀ = volume.withDensity fun x ↦
            ENNReal.ofReal (Set.indicator (Ioo (1 / 8 : ℝ) (5 / 8))
              (fun _ ↦ ((5 / 8 : ℝ) - 1 / 8)⁻¹) x) := by
          have h2 : ((5 / 8 : ℝ) - 1 / 8)⁻¹ = 2 := by norm_num
          have hind : (fun x ↦ ENNReal.ofReal
              (Set.indicator I (fun _ ↦ ((5 / 8 : ℝ) - 1 / 8)⁻¹) x)) =
              Set.indicator I (fun _ ↦ ENNReal.ofReal 2) := by
            ext x
            by_cases hx : x ∈ I
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2]
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
          change ENNReal.ofReal 2 • volume.restrict I = _
          rw [hind, withDensity_indicator measurableSet_Ioo, withDensity_const]
        rw [hμ₀_eq]
        exact hasPiecewiseC1Density_uniform (by norm_num) }⟩

end RecurrenceAndWitness

end ProbabilityTheory
